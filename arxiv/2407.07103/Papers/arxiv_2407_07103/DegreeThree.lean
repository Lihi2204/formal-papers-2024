module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubham, "The p-adic valuation of the
   general degree-2 and degree-3 polynomial in 2 variables", arXiv:2407.07103 (v2),
   https://arxiv.org/abs/2407.07103. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2407_07103.ValuationTree

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# $p$-adic Valuation Tree of General Degree-$3$ Bivariate Polynomials

Formalization of Section 4 (`main.tex:204-259`, Theorem 4.1) of Shubham, *The $p$-adic valuation of
the general degree-$2$ and degree-$3$ polynomial in $2$ variables* (`arXiv:2407.07103v2`).

## Main declarations

* `Papers.arxiv_2407_07103.coeffBivarDegThree`: coefficient $a_{lm}$ of $X_0^l X_1^m$ in a
  bivariate integer polynomial $f \in \mathbb{Z}[X_0, X_1]$.
* `Papers.arxiv_2407_07103.eq_sum_monomials_of_totalDegree_le_three`: explicit $10$-monomial
  expansion of any bivariate integer polynomial of total degree at most $3$.
* `Papers.arxiv_2407_07103.evalBivar_pderiv_zero_of_totalDegree_le_three`,
  `Papers.arxiv_2407_07103.evalBivar_pderiv_one_of_totalDegree_le_three`, and
  `Papers.arxiv_2407_07103.eq_nine_congruence_of_totalDegree_le_three`: explicit first-order
  partial derivatives at $(i_0, j_0)$ and child-star congruence (`main.tex:224-228`, compiled
  equation (9), LaTeX label `equ 11`).
* `Papers.arxiv_2407_07103.eq_ten_congruence_mod_two`: reduced child-star congruence modulo
  $p = 2$ (`main.tex:229-231`, compiled equation (10), LaTeX label `equ 12`).
* `Papers.arxiv_2407_07103.eq_thirteen_congruence_mod_three`: reduced child-star congruence modulo
  $p = 3$ (`main.tex:242-244`, compiled equation (13), LaTeX label `equ 15`).
* `Papers.arxiv_2407_07103.theorem_4_1` and `Papers.arxiv_2407_07103.theorem_4_1_eq_three`:
  child-label trichotomy at level $k + 1$ ($k \ge 1$) above any non-terminating level-$k$ vertex
  for any prime $p$ and any bivariate integer polynomial of degree at most $3$ (or equal to $3$).

## Source correspondence

* Section 4 (`main.tex:215`): `coeffBivarDegThree`, `eq_sum_monomials_of_totalDegree_le_three`.
* Section 4, eq. (9) (`\label{equ 11}`, `main.tex:224-228`):
  `evalBivar_pderiv_zero_of_totalDegree_le_three`,
  `evalBivar_pderiv_one_of_totalDegree_le_three`, `eq_nine_congruence_of_totalDegree_le_three`.
* Section 4, eq. (10) (`\label{equ 12}`, `main.tex:229-231`): `eq_ten_congruence_mod_two`.
* Section 4, eq. (13) (`\label{equ 15}`, `main.tex:242-244`): `eq_thirteen_congruence_mod_three`.
* Theorem 4.1 (`\label{theorem 4.1}`, `main.tex:206-213`, proof `main.tex:214-259`):
  `theorem_4_1`, `theorem_4_1_eq_three`.
-/

public section

namespace Papers.arxiv_2407_07103

/-! ### Monomial Expansion of General Degree-$3$ Bivariate Polynomials -/

/-- Coefficient $a_{lm}$ of $X_0^l X_1^m$ in a bivariate integer polynomial
$f \in \mathbb{Z}[X_0, X_1]$ (`main.tex:215`). -/
@[expose] noncomputable def coeffBivarDegThree (f : MvPolynomial (Fin 2) ℤ) (l m : ℕ) : ℤ :=
  f.coeff (Finsupp.single 0 l + Finsupp.single 1 m)

theorem coeffBivarDegThree_def (f : MvPolynomial (Fin 2) ℤ) (l m : ℕ) :
    coeffBivarDegThree f l m = f.coeff (Finsupp.single 0 l + Finsupp.single 1 m) :=
  rfl

private theorem fin2_finsupp_eq_single_add_single (d : Fin 2 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
  ext i
  fin_cases i <;> simp

private theorem fin2_finsupp_sum_eq (d : Fin 2 →₀ ℕ) :
    (d.sum fun _ e => e) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private theorem coeff_eq_zero_of_totalDegree_lt_sum {f : MvPolynomial (Fin 2) ℤ}
    {d : Fin 2 →₀ ℕ} (hlt : f.totalDegree < d 0 + d 1) :
    f.coeff d = 0 := by
  by_contra hne
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
  rw [fin2_finsupp_sum_eq] at hle
  omega

private theorem coeff_bivar_monomial_term (c : ℤ) (l m : ℕ) (d : Fin 2 →₀ ℕ) :
    (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ l *
      MvPolynomial.X (1 : Fin 2) ^ m).coeff d =
      if d 0 = l ∧ d 1 = m then c else 0 := by
  have hmon :
      MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ l * MvPolynomial.X (1 : Fin 2) ^ m =
        MvPolynomial.monomial (Finsupp.single 0 l + Finsupp.single 1 m) c := by
    rw [MvPolynomial.C_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
      zero_add, mul_one, mul_one]
  rw [hmon, MvPolynomial.coeff_monomial]
  have heq : Finsupp.single 0 l + Finsupp.single 1 m = d ↔ d 0 = l ∧ d 1 = m := by
    refine ⟨fun h => ?_, fun ⟨hl, hm⟩ => hl ▸ hm ▸ (fin2_finsupp_eq_single_add_single d).symm⟩
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp at h0 h1
    exact ⟨h0.symm, h1.symm⟩
  by_cases h : d 0 = l ∧ d 1 = m
  · have h' : Finsupp.single 0 l + Finsupp.single 1 m = d := heq.mpr h
    simp [h, h']
  · have h' : ¬ (Finsupp.single 0 l + Finsupp.single 1 m = d) := fun hp => h (heq.mp hp)
    simp [h, h']

/-- Any bivariate integer polynomial $f \in \mathbb{Z}[X_0, X_1]$ with `f.totalDegree ≤ 3`
decomposes explicitly as the sum of its $10$ monomials of total degree at most $3$
(`main.tex:215`). -/
theorem eq_sum_monomials_of_totalDegree_le_three {f : MvPolynomial (Fin 2) ℤ}
    (hdeg : f.totalDegree ≤ 3) :
    f =
      MvPolynomial.C (coeffBivarDegThree f 0 0) *
        MvPolynomial.X (0 : Fin 2) ^ 0 * MvPolynomial.X (1 : Fin 2) ^ 0 +
      MvPolynomial.C (coeffBivarDegThree f 1 0) *
        MvPolynomial.X (0 : Fin 2) ^ 1 * MvPolynomial.X (1 : Fin 2) ^ 0 +
      MvPolynomial.C (coeffBivarDegThree f 0 1) *
        MvPolynomial.X (0 : Fin 2) ^ 0 * MvPolynomial.X (1 : Fin 2) ^ 1 +
      MvPolynomial.C (coeffBivarDegThree f 2 0) *
        MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X (1 : Fin 2) ^ 0 +
      MvPolynomial.C (coeffBivarDegThree f 1 1) *
        MvPolynomial.X (0 : Fin 2) ^ 1 * MvPolynomial.X (1 : Fin 2) ^ 1 +
      MvPolynomial.C (coeffBivarDegThree f 0 2) *
        MvPolynomial.X (0 : Fin 2) ^ 0 * MvPolynomial.X (1 : Fin 2) ^ 2 +
      MvPolynomial.C (coeffBivarDegThree f 3 0) *
        MvPolynomial.X (0 : Fin 2) ^ 3 * MvPolynomial.X (1 : Fin 2) ^ 0 +
      MvPolynomial.C (coeffBivarDegThree f 2 1) *
        MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X (1 : Fin 2) ^ 1 +
      MvPolynomial.C (coeffBivarDegThree f 1 2) *
        MvPolynomial.X (0 : Fin 2) ^ 1 * MvPolynomial.X (1 : Fin 2) ^ 2 +
      MvPolynomial.C (coeffBivarDegThree f 0 3) *
        MvPolynomial.X (0 : Fin 2) ^ 0 * MvPolynomial.X (1 : Fin 2) ^ 3 := by
  ext d
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_bivar_monomial_term]
  by_cases hgt : 3 < d 0 + d 1
  · rw [coeff_eq_zero_of_totalDegree_lt_sum (by omega)]
    split_ifs <;> omega
  · have hle : d 0 + d 1 ≤ 3 := by omega
    have h0le : d 0 ≤ 3 := by omega
    have h1le : d 1 ≤ 3 := by omega
    rw [fin2_finsupp_eq_single_add_single d] at hle ⊢
    interval_cases h0 : d 0 <;> interval_cases h1 : d 1 <;>
      simp [coeffBivarDegThree_def] at hle ⊢

/-! ### Explicit Partial Derivatives and Modular Reductions (Equations (9), (10), (13)) -/

/-- Explicit first partial derivative $\partial_0 f(i_0, j_0)$ for a bivariate integer polynomial
of total degree at most $3$ (`main.tex:224-225`, compiled equation (9), LaTeX label `equ 11`). -/
theorem evalBivar_pderiv_zero_of_totalDegree_le_three {f : MvPolynomial (Fin 2) ℤ}
    (hdeg : f.totalDegree ≤ 3) (i₀ j₀ : ℤ) :
    evalBivar (MvPolynomial.pderiv 0 f) i₀ j₀ =
      3 * coeffBivarDegThree f 3 0 * i₀ ^ 2 +
      2 * coeffBivarDegThree f 2 1 * i₀ * j₀ +
      coeffBivarDegThree f 1 2 * j₀ ^ 2 +
      2 * coeffBivarDegThree f 2 0 * i₀ +
      coeffBivarDegThree f 1 1 * j₀ +
      coeffBivarDegThree f 1 0 := by
  conv_lhs => rw [eq_sum_monomials_of_totalDegree_le_three hdeg]
  simp [evalBivar_def, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    bivarVec_zero, bivarVec_one]
  ring

/-- Explicit second partial derivative $\partial_1 f(i_0, j_0)$ for a bivariate integer polynomial
of total degree at most $3$ (`main.tex:226-227`, compiled equation (9), LaTeX label `equ 11`). -/
theorem evalBivar_pderiv_one_of_totalDegree_le_three {f : MvPolynomial (Fin 2) ℤ}
    (hdeg : f.totalDegree ≤ 3) (i₀ j₀ : ℤ) :
    evalBivar (MvPolynomial.pderiv 1 f) i₀ j₀ =
      3 * coeffBivarDegThree f 0 3 * j₀ ^ 2 +
      2 * coeffBivarDegThree f 1 2 * i₀ * j₀ +
      coeffBivarDegThree f 2 1 * i₀ ^ 2 +
      2 * coeffBivarDegThree f 0 2 * j₀ +
      coeffBivarDegThree f 1 1 * i₀ +
      coeffBivarDegThree f 0 1 := by
  conv_lhs => rw [eq_sum_monomials_of_totalDegree_le_three hdeg]
  simp [evalBivar_def, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
    bivarVec_zero, bivarVec_one]
  ring

/-- Child-node star-divisibility congruence for a degree-$\le 3$ polynomial (`main.tex:224-228`,
compiled equation (9), LaTeX label `equ 11`). -/
theorem eq_nine_congruence_of_totalDegree_le_three {f : MvPolynomial (Fin 2) ℤ}
    (hdeg : f.totalDegree ≤ 3) {p k : ℕ} (hk : 1 ≤ k)
    (v : ValuationNode f p k) (hv : nodeLabel f v = .star)
    {α : ℤ} (hα : evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ) = α * (p : ℤ) ^ k)
    (ij : Fin p × Fin p) :
    let i₀ : ℤ := (((v.fst : ℕ) % p : ℕ) : ℤ)
    let j₀ : ℤ := (((v.snd : ℕ) % p : ℕ) : ℤ)
    nodeLabel f (childNode v hv ij) = .star ↔
      (p : ℤ) ∣
        α +
          (3 * coeffBivarDegThree f 3 0 * i₀ ^ 2 +
            2 * coeffBivarDegThree f 2 1 * i₀ * j₀ +
            coeffBivarDegThree f 1 2 * j₀ ^ 2 +
            2 * coeffBivarDegThree f 2 0 * i₀ +
            coeffBivarDegThree f 1 1 * j₀ +
            coeffBivarDegThree f 1 0) * ((ij.1 : ℕ) : ℤ) +
          (3 * coeffBivarDegThree f 0 3 * j₀ ^ 2 +
            2 * coeffBivarDegThree f 1 2 * i₀ * j₀ +
            coeffBivarDegThree f 2 1 * i₀ ^ 2 +
            2 * coeffBivarDegThree f 0 2 * j₀ +
            coeffBivarDegThree f 1 1 * i₀ +
            coeffBivarDegThree f 0 1) * ((ij.2 : ℕ) : ℤ) := by
  dsimp only
  rw [childNode_label_star_iff_pderiv hk v hv hα ij,
    evalBivar_pderiv_zero_of_totalDegree_le_three hdeg,
    evalBivar_pderiv_one_of_totalDegree_le_three hdeg]

/-- Reduction of $\partial_0 f(i_0, j_0)$ modulo $2$ using $3 \equiv 1$, $2 \equiv 0$, and
$x^2 \equiv x \pmod 2$ (`main.tex:229-231`, compiled equation (10), LaTeX label `equ 12`). -/
theorem evalBivar_pderiv_zero_mod_two_of_totalDegree_le_three {f : MvPolynomial (Fin 2) ℤ}
    (hdeg : f.totalDegree ≤ 3) (i₀ j₀ : ℤ) :
    (2 : ℤ) ∣
      evalBivar (MvPolynomial.pderiv 0 f) i₀ j₀ -
        (coeffBivarDegThree f 3 0 * i₀ +
          coeffBivarDegThree f 1 2 * j₀ +
          coeffBivarDegThree f 1 1 * j₀ +
          coeffBivarDegThree f 1 0) := by
  rw [evalBivar_pderiv_zero_of_totalDegree_le_three hdeg]
  obtain ⟨qi, hqi⟩ := Int.even_mul_pred_self i₀
  obtain ⟨qj, hqj⟩ := Int.even_mul_pred_self j₀
  refine ⟨coeffBivarDegThree f 3 0 * i₀ ^ 2 + coeffBivarDegThree f 3 0 * qi +
      coeffBivarDegThree f 2 1 * i₀ * j₀ +
      coeffBivarDegThree f 1 2 * qj + coeffBivarDegThree f 2 0 * i₀, ?_⟩
  have hsqi : i₀ ^ 2 - i₀ = 2 * qi := by linear_combination hqi
  have hsqj : j₀ ^ 2 - j₀ = 2 * qj := by linear_combination hqj
  calc
    3 * coeffBivarDegThree f 3 0 * i₀ ^ 2 + 2 * coeffBivarDegThree f 2 1 * i₀ * j₀ +
        coeffBivarDegThree f 1 2 * j₀ ^ 2 + 2 * coeffBivarDegThree f 2 0 * i₀ +
        coeffBivarDegThree f 1 1 * j₀ + coeffBivarDegThree f 1 0 -
        (coeffBivarDegThree f 3 0 * i₀ + coeffBivarDegThree f 1 2 * j₀ +
          coeffBivarDegThree f 1 1 * j₀ + coeffBivarDegThree f 1 0)
      = 2 * (coeffBivarDegThree f 3 0 * i₀ ^ 2 + coeffBivarDegThree f 2 1 * i₀ * j₀ +
          coeffBivarDegThree f 2 0 * i₀) +
        coeffBivarDegThree f 3 0 * (i₀ ^ 2 - i₀) +
        coeffBivarDegThree f 1 2 * (j₀ ^ 2 - j₀) := by ring
    _ = 2 * (coeffBivarDegThree f 3 0 * i₀ ^ 2 + coeffBivarDegThree f 3 0 * qi +
          coeffBivarDegThree f 2 1 * i₀ * j₀ +
          coeffBivarDegThree f 1 2 * qj + coeffBivarDegThree f 2 0 * i₀) := by
        rw [hsqi, hsqj]; ring

/-- Reduction of $\partial_1 f(i_0, j_0)$ modulo $2$ (`main.tex:229-231`, compiled equation (10),
LaTeX label `equ 12`). -/
theorem evalBivar_pderiv_one_mod_two_of_totalDegree_le_three {f : MvPolynomial (Fin 2) ℤ}
    (hdeg : f.totalDegree ≤ 3) (i₀ j₀ : ℤ) :
    (2 : ℤ) ∣
      evalBivar (MvPolynomial.pderiv 1 f) i₀ j₀ -
        (coeffBivarDegThree f 0 3 * j₀ +
          coeffBivarDegThree f 2 1 * i₀ +
          coeffBivarDegThree f 1 1 * i₀ +
          coeffBivarDegThree f 0 1) := by
  rw [evalBivar_pderiv_one_of_totalDegree_le_three hdeg]
  obtain ⟨qi, hqi⟩ := Int.even_mul_pred_self i₀
  obtain ⟨qj, hqj⟩ := Int.even_mul_pred_self j₀
  refine ⟨coeffBivarDegThree f 0 3 * j₀ ^ 2 + coeffBivarDegThree f 0 3 * qj +
      coeffBivarDegThree f 1 2 * i₀ * j₀ +
      coeffBivarDegThree f 2 1 * qi + coeffBivarDegThree f 0 2 * j₀, ?_⟩
  have hsqi : i₀ ^ 2 - i₀ = 2 * qi := by linear_combination hqi
  have hsqj : j₀ ^ 2 - j₀ = 2 * qj := by linear_combination hqj
  calc
    3 * coeffBivarDegThree f 0 3 * j₀ ^ 2 + 2 * coeffBivarDegThree f 1 2 * i₀ * j₀ +
        coeffBivarDegThree f 2 1 * i₀ ^ 2 + 2 * coeffBivarDegThree f 0 2 * j₀ +
        coeffBivarDegThree f 1 1 * i₀ + coeffBivarDegThree f 0 1 -
        (coeffBivarDegThree f 0 3 * j₀ + coeffBivarDegThree f 2 1 * i₀ +
          coeffBivarDegThree f 1 1 * i₀ + coeffBivarDegThree f 0 1)
      = 2 * (coeffBivarDegThree f 0 3 * j₀ ^ 2 + coeffBivarDegThree f 1 2 * i₀ * j₀ +
          coeffBivarDegThree f 0 2 * j₀) +
        coeffBivarDegThree f 0 3 * (j₀ ^ 2 - j₀) +
        coeffBivarDegThree f 2 1 * (i₀ ^ 2 - i₀) := by ring
    _ = 2 * (coeffBivarDegThree f 0 3 * j₀ ^ 2 + coeffBivarDegThree f 0 3 * qj +
          coeffBivarDegThree f 1 2 * i₀ * j₀ +
          coeffBivarDegThree f 2 1 * qi + coeffBivarDegThree f 0 2 * j₀) := by
        rw [hsqi, hsqj]; ring

/-- Compiled equation (10) (LaTeX label `equ 12`, `main.tex:229-231`): child-node
star-divisibility congruence for $p = 2$. -/
theorem eq_ten_congruence_mod_two {f : MvPolynomial (Fin 2) ℤ}
    (hdeg : f.totalDegree ≤ 3) {k : ℕ} (hk : 1 ≤ k)
    (v : ValuationNode f 2 k) (hv : nodeLabel f v = .star)
    {α : ℤ} (hα : evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ) = α * (2 : ℤ) ^ k)
    (ij : Fin 2 × Fin 2) :
    let i₀ : ℤ := (((v.fst : ℕ) % 2 : ℕ) : ℤ)
    let j₀ : ℤ := (((v.snd : ℕ) % 2 : ℕ) : ℤ)
    nodeLabel f (childNode v hv ij) = .star ↔
      (2 : ℤ) ∣
        α +
          (coeffBivarDegThree f 3 0 * i₀ +
            coeffBivarDegThree f 1 2 * j₀ +
            coeffBivarDegThree f 1 1 * j₀ +
            coeffBivarDegThree f 1 0) * ((ij.1 : ℕ) : ℤ) +
          (coeffBivarDegThree f 0 3 * j₀ +
            coeffBivarDegThree f 2 1 * i₀ +
            coeffBivarDegThree f 1 1 * i₀ +
            coeffBivarDegThree f 0 1) * ((ij.2 : ℕ) : ℤ) := by
  dsimp only
  rw [childNode_label_star_iff_pderiv hk v hv hα ij]
  set i₀ : ℤ := (((v.fst : ℕ) % 2 : ℕ) : ℤ)
  set j₀ : ℤ := (((v.snd : ℕ) % 2 : ℕ) : ℤ)
  have hd0 := evalBivar_pderiv_zero_mod_two_of_totalDegree_le_three hdeg i₀ j₀
  have hd1 := evalBivar_pderiv_one_mod_two_of_totalDegree_le_three hdeg i₀ j₀
  have hsum := dvd_add (dvd_mul_of_dvd_left hd0 ((ij.1 : ℕ) : ℤ))
    (dvd_mul_of_dvd_left hd1 ((ij.2 : ℕ) : ℤ))
  have hdiff :
      (2 : ℤ) ∣
        (α + evalBivar (MvPolynomial.pderiv 0 f) i₀ j₀ * ((ij.1 : ℕ) : ℤ) +
          evalBivar (MvPolynomial.pderiv 1 f) i₀ j₀ * ((ij.2 : ℕ) : ℤ)) -
        (α +
          (coeffBivarDegThree f 3 0 * i₀ + coeffBivarDegThree f 1 2 * j₀ +
            coeffBivarDegThree f 1 1 * j₀ + coeffBivarDegThree f 1 0) * ((ij.1 : ℕ) : ℤ) +
          (coeffBivarDegThree f 0 3 * j₀ + coeffBivarDegThree f 2 1 * i₀ +
            coeffBivarDegThree f 1 1 * i₀ + coeffBivarDegThree f 0 1) * ((ij.2 : ℕ) : ℤ)) := by
    convert hsum using 1
    ring
  exact dvd_iff_dvd_of_dvd_sub hdiff

/-- Reduction of $\partial_0 f(i_0, j_0)$ modulo $3$ using $3 \equiv 0 \pmod 3$
(`main.tex:242-244`, compiled equation (13), LaTeX label `equ 15`). -/
theorem evalBivar_pderiv_zero_mod_three_of_totalDegree_le_three {f : MvPolynomial (Fin 2) ℤ}
    (hdeg : f.totalDegree ≤ 3) (i₀ j₀ : ℤ) :
    (3 : ℤ) ∣
      evalBivar (MvPolynomial.pderiv 0 f) i₀ j₀ -
        (2 * coeffBivarDegThree f 2 1 * i₀ * j₀ +
          coeffBivarDegThree f 1 2 * j₀ ^ 2 +
          2 * coeffBivarDegThree f 2 0 * i₀ +
          coeffBivarDegThree f 1 1 * j₀ +
          coeffBivarDegThree f 1 0) := by
  rw [evalBivar_pderiv_zero_of_totalDegree_le_three hdeg]
  exact ⟨coeffBivarDegThree f 3 0 * i₀ ^ 2, by ring⟩

/-- Reduction of $\partial_1 f(i_0, j_0)$ modulo $3$ (`main.tex:242-244`, compiled equation (13),
LaTeX label `equ 15`). -/
theorem evalBivar_pderiv_one_mod_three_of_totalDegree_le_three {f : MvPolynomial (Fin 2) ℤ}
    (hdeg : f.totalDegree ≤ 3) (i₀ j₀ : ℤ) :
    (3 : ℤ) ∣
      evalBivar (MvPolynomial.pderiv 1 f) i₀ j₀ -
        (2 * coeffBivarDegThree f 1 2 * i₀ * j₀ +
          coeffBivarDegThree f 2 1 * i₀ ^ 2 +
          2 * coeffBivarDegThree f 0 2 * j₀ +
          coeffBivarDegThree f 1 1 * i₀ +
          coeffBivarDegThree f 0 1) := by
  rw [evalBivar_pderiv_one_of_totalDegree_le_three hdeg]
  exact ⟨coeffBivarDegThree f 0 3 * j₀ ^ 2, by ring⟩

/-- Compiled equation (13) (LaTeX label `equ 15`, `main.tex:242-244`): child-node
star-divisibility congruence for $p = 3$. -/
theorem eq_thirteen_congruence_mod_three {f : MvPolynomial (Fin 2) ℤ}
    (hdeg : f.totalDegree ≤ 3) {k : ℕ} (hk : 1 ≤ k)
    (v : ValuationNode f 3 k) (hv : nodeLabel f v = .star)
    {α : ℤ} (hα : evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ) = α * (3 : ℤ) ^ k)
    (ij : Fin 3 × Fin 3) :
    let i₀ : ℤ := (((v.fst : ℕ) % 3 : ℕ) : ℤ)
    let j₀ : ℤ := (((v.snd : ℕ) % 3 : ℕ) : ℤ)
    nodeLabel f (childNode v hv ij) = .star ↔
      (3 : ℤ) ∣
        α +
          (2 * coeffBivarDegThree f 2 1 * i₀ * j₀ +
            coeffBivarDegThree f 1 2 * j₀ ^ 2 +
            2 * coeffBivarDegThree f 2 0 * i₀ +
            coeffBivarDegThree f 1 1 * j₀ +
            coeffBivarDegThree f 1 0) * ((ij.1 : ℕ) : ℤ) +
          (2 * coeffBivarDegThree f 1 2 * i₀ * j₀ +
            coeffBivarDegThree f 2 1 * i₀ ^ 2 +
            2 * coeffBivarDegThree f 0 2 * j₀ +
            coeffBivarDegThree f 1 1 * i₀ +
            coeffBivarDegThree f 0 1) * ((ij.2 : ℕ) : ℤ) := by
  dsimp only
  rw [childNode_label_star_iff_pderiv hk v hv hα ij]
  set i₀ : ℤ := (((v.fst : ℕ) % 3 : ℕ) : ℤ)
  set j₀ : ℤ := (((v.snd : ℕ) % 3 : ℕ) : ℤ)
  have hd0 := evalBivar_pderiv_zero_mod_three_of_totalDegree_le_three hdeg i₀ j₀
  have hd1 := evalBivar_pderiv_one_mod_three_of_totalDegree_le_three hdeg i₀ j₀
  have hsum := dvd_add (dvd_mul_of_dvd_left hd0 ((ij.1 : ℕ) : ℤ))
    (dvd_mul_of_dvd_left hd1 ((ij.2 : ℕ) : ℤ))
  have hdiff :
      (3 : ℤ) ∣
        (α + evalBivar (MvPolynomial.pderiv 0 f) i₀ j₀ * ((ij.1 : ℕ) : ℤ) +
          evalBivar (MvPolynomial.pderiv 1 f) i₀ j₀ * ((ij.2 : ℕ) : ℤ)) -
        (α +
          (2 * coeffBivarDegThree f 2 1 * i₀ * j₀ + coeffBivarDegThree f 1 2 * j₀ ^ 2 +
            2 * coeffBivarDegThree f 2 0 * i₀ + coeffBivarDegThree f 1 1 * j₀ +
            coeffBivarDegThree f 1 0) * ((ij.1 : ℕ) : ℤ) +
          (2 * coeffBivarDegThree f 1 2 * i₀ * j₀ + coeffBivarDegThree f 2 1 * i₀ ^ 2 +
            2 * coeffBivarDegThree f 0 2 * j₀ + coeffBivarDegThree f 1 1 * i₀ +
            coeffBivarDegThree f 0 1) * ((ij.2 : ℕ) : ℤ)) := by
    convert hsum using 1
    ring
  exact dvd_iff_dvd_of_dvd_sub hdiff

/-! ### Prime-Case Proofs and Theorem 4.1 (`main.tex:206-213`, `229-259`) -/

private theorem trichotomy_of_linear_congruence_iff {f : MvPolynomial (Fin 2) ℤ}
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (v : ValuationNode f p k) (hv : nodeLabel f v = .star)
    (α A B : ℤ)
    (hiff_star : ∀ ij : Fin p × Fin p,
      nodeLabel f (childNode v hv ij) = .star ↔
        (p : ℤ) ∣ α + A * ((ij.1 : ℕ) : ℤ) + B * ((ij.2 : ℕ) : ℤ)) :
    (∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .star) ∨
    (∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .terminal k) ∨
    ((Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .star)).card = p ∧
     (Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .terminal k)).card = p ^ 2 - p) := by
  have hiff_term : ∀ ij : Fin p × Fin p,
      nodeLabel f (childNode v hv ij) = .terminal k ↔
        ¬ (p : ℤ) ∣ α + A * ((ij.1 : ℕ) : ℤ) + B * ((ij.2 : ℕ) : ℤ) := by
    intro ij
    have h1 := nodeLabel_eq_terminal_iff (by omega : 1 ≤ k + 1) (childNode v hv ij)
    have h2 := nodeLabel_eq_star_iff (by omega : 1 ≤ k + 1) (childNode v hv ij)
    rw [Nat.add_sub_cancel] at h1
    rw [h1, ← h2, hiff_star ij]
  rcases affineCongruence_trichotomy hp α A B with hall | hnone | ⟨hsat, hnsat⟩
  · left
    exact fun ij => (hiff_star ij).mpr (hall ij)
  · right; left
    exact fun ij => (hiff_term ij).mpr (hnone ij)
  · right; right
    constructor
    · convert hsat using 2; ext ij; simp [hiff_star ij]
    · convert hnsat using 2; ext ij; simp [hiff_term ij]

/-- Theorem 4.1 for prime $p = 2$, proved via compiled equation (10) (LaTeX label `equ 12`) and
subcase analysis on $(i_0, j_0) = (0, 0)$ vs $(i_0, j_0) \ne (0, 0)$ (`main.tex:229-241`). -/
theorem theorem_4_1_prime_two {f : MvPolynomial (Fin 2) ℤ}
    (hdeg : f.totalDegree ≤ 3) {k : ℕ} (hk : 1 ≤ k)
    (v : ValuationNode f 2 k) (hv : nodeLabel f v = .star) :
    (∀ ij : Fin 2 × Fin 2, nodeLabel f (childNode v hv ij) = .star) ∨
    (∀ ij : Fin 2 × Fin 2, nodeLabel f (childNode v hv ij) = .terminal k) ∨
    ((Finset.univ.filter (fun ij : Fin 2 × Fin 2 =>
        nodeLabel f (childNode v hv ij) = .star)).card = 2 ∧
     (Finset.univ.filter (fun ij : Fin 2 × Fin 2 =>
        nodeLabel f (childNode v hv ij) = .terminal k)).card = 2 ^ 2 - 2) := by
  obtain ⟨α, hα0⟩ := (nodeLabel_eq_star_iff hk v).mp hv
  have hα : evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ) = α * (2 : ℤ) ^ k :=
    hα0.trans (mul_comm _ _)
  set i₀ : ℤ := (((v.fst : ℕ) % 2 : ℕ) : ℤ)
  set j₀ : ℤ := (((v.snd : ℕ) % 2 : ℕ) : ℤ)
  by_cases hzero : i₀ = 0 ∧ j₀ = 0
  · obtain ⟨hi₀, hj₀⟩ := hzero
    apply trichotomy_of_linear_congruence_iff Nat.prime_two hk v hv α
      (coeffBivarDegThree f 1 0) (coeffBivarDegThree f 0 1)
    intro ij
    have h10 := eq_ten_congruence_mod_two hdeg hk v hv hα ij
    change nodeLabel f (childNode v hv ij) = .star ↔
      (2 : ℤ) ∣
        α +
          (coeffBivarDegThree f 3 0 * i₀ + coeffBivarDegThree f 1 2 * j₀ +
            coeffBivarDegThree f 1 1 * j₀ + coeffBivarDegThree f 1 0) * (ij.1 : ℤ) +
          (coeffBivarDegThree f 0 3 * j₀ + coeffBivarDegThree f 2 1 * i₀ +
            coeffBivarDegThree f 1 1 * i₀ + coeffBivarDegThree f 0 1) * (ij.2 : ℤ) at h10
    rw [h10, hi₀, hj₀]
    simp only [mul_zero, zero_add]
    rfl
  · exact trichotomy_of_linear_congruence_iff Nat.prime_two hk v hv α
      (coeffBivarDegThree f 3 0 * i₀ + coeffBivarDegThree f 1 2 * j₀ +
        coeffBivarDegThree f 1 1 * j₀ + coeffBivarDegThree f 1 0)
      (coeffBivarDegThree f 0 3 * j₀ + coeffBivarDegThree f 2 1 * i₀ +
        coeffBivarDegThree f 1 1 * i₀ + coeffBivarDegThree f 0 1)
      (fun ij => eq_ten_congruence_mod_two hdeg hk v hv hα ij)

/-- Theorem 4.1 for prime $p = 3$, proved via compiled equation (13) (LaTeX label `equ 15`) and
subcase analysis on $(i_0, j_0) = (0, 0)$ vs $(i_0, j_0) \ne (0, 0)$ (`main.tex:242-251`). -/
theorem theorem_4_1_prime_three {f : MvPolynomial (Fin 2) ℤ}
    (hdeg : f.totalDegree ≤ 3) {k : ℕ} (hk : 1 ≤ k)
    (v : ValuationNode f 3 k) (hv : nodeLabel f v = .star) :
    (∀ ij : Fin 3 × Fin 3, nodeLabel f (childNode v hv ij) = .star) ∨
    (∀ ij : Fin 3 × Fin 3, nodeLabel f (childNode v hv ij) = .terminal k) ∨
    ((Finset.univ.filter (fun ij : Fin 3 × Fin 3 =>
        nodeLabel f (childNode v hv ij) = .star)).card = 3 ∧
     (Finset.univ.filter (fun ij : Fin 3 × Fin 3 =>
        nodeLabel f (childNode v hv ij) = .terminal k)).card = 3 ^ 2 - 3) := by
  obtain ⟨α, hα0⟩ := (nodeLabel_eq_star_iff hk v).mp hv
  have hα : evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ) = α * (3 : ℤ) ^ k :=
    hα0.trans (mul_comm _ _)
  set i₀ : ℤ := (((v.fst : ℕ) % 3 : ℕ) : ℤ)
  set j₀ : ℤ := (((v.snd : ℕ) % 3 : ℕ) : ℤ)
  by_cases hzero : i₀ = 0 ∧ j₀ = 0
  · obtain ⟨hi₀, hj₀⟩ := hzero
    apply trichotomy_of_linear_congruence_iff Nat.prime_three hk v hv α
      (coeffBivarDegThree f 1 0) (coeffBivarDegThree f 0 1)
    intro ij
    have h13 := eq_thirteen_congruence_mod_three hdeg hk v hv hα ij
    change nodeLabel f (childNode v hv ij) = .star ↔
      (3 : ℤ) ∣
        α +
          (2 * coeffBivarDegThree f 2 1 * i₀ * j₀ + coeffBivarDegThree f 1 2 * j₀ ^ 2 +
            2 * coeffBivarDegThree f 2 0 * i₀ + coeffBivarDegThree f 1 1 * j₀ +
            coeffBivarDegThree f 1 0) * (ij.1 : ℤ) +
          (2 * coeffBivarDegThree f 1 2 * i₀ * j₀ + coeffBivarDegThree f 2 1 * i₀ ^ 2 +
            2 * coeffBivarDegThree f 0 2 * j₀ + coeffBivarDegThree f 1 1 * i₀ +
            coeffBivarDegThree f 0 1) * (ij.2 : ℤ) at h13
    rw [h13, hi₀, hj₀]
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    rfl
  · exact trichotomy_of_linear_congruence_iff Nat.prime_three hk v hv α
      (2 * coeffBivarDegThree f 2 1 * i₀ * j₀ + coeffBivarDegThree f 1 2 * j₀ ^ 2 +
        2 * coeffBivarDegThree f 2 0 * i₀ + coeffBivarDegThree f 1 1 * j₀ +
        coeffBivarDegThree f 1 0)
      (2 * coeffBivarDegThree f 1 2 * i₀ * j₀ + coeffBivarDegThree f 2 1 * i₀ ^ 2 +
        2 * coeffBivarDegThree f 0 2 * j₀ + coeffBivarDegThree f 1 1 * i₀ +
        coeffBivarDegThree f 0 1)
      (fun ij => eq_thirteen_congruence_mod_three hdeg hk v hv hα ij)

/-- Theorem 4.1 for primes $p > 3$, proved via compiled equation (9) (LaTeX label `equ 11`) and
subcase analysis on $(i_0, j_0) = (0, 0)$ vs $(i_0, j_0) \ne (0, 0)$ (`main.tex:252-258`). -/
theorem theorem_4_1_prime_gt_three {f : MvPolynomial (Fin 2) ℤ}
    (hdeg : f.totalDegree ≤ 3) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (v : ValuationNode f p k) (hv : nodeLabel f v = .star) :
    (∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .star) ∨
    (∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .terminal k) ∨
    ((Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .star)).card = p ∧
     (Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .terminal k)).card = p ^ 2 - p) := by
  obtain ⟨α, hα0⟩ := (nodeLabel_eq_star_iff hk v).mp hv
  have hα : evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ) = α * (p : ℤ) ^ k :=
    hα0.trans (mul_comm _ _)
  set i₀ : ℤ := (((v.fst : ℕ) % p : ℕ) : ℤ)
  set j₀ : ℤ := (((v.snd : ℕ) % p : ℕ) : ℤ)
  by_cases hzero : i₀ = 0 ∧ j₀ = 0
  · obtain ⟨hi₀, hj₀⟩ := hzero
    apply trichotomy_of_linear_congruence_iff hp hk v hv α
      (coeffBivarDegThree f 1 0) (coeffBivarDegThree f 0 1)
    intro ij
    have h9 := eq_nine_congruence_of_totalDegree_le_three hdeg hk v hv hα ij
    change nodeLabel f (childNode v hv ij) = .star ↔
      (p : ℤ) ∣
        α +
          (3 * coeffBivarDegThree f 3 0 * i₀ ^ 2 + 2 * coeffBivarDegThree f 2 1 * i₀ * j₀ +
            coeffBivarDegThree f 1 2 * j₀ ^ 2 + 2 * coeffBivarDegThree f 2 0 * i₀ +
            coeffBivarDegThree f 1 1 * j₀ + coeffBivarDegThree f 1 0) * (ij.1 : ℤ) +
          (3 * coeffBivarDegThree f 0 3 * j₀ ^ 2 + 2 * coeffBivarDegThree f 1 2 * i₀ * j₀ +
            coeffBivarDegThree f 2 1 * i₀ ^ 2 + 2 * coeffBivarDegThree f 0 2 * j₀ +
            coeffBivarDegThree f 1 1 * i₀ + coeffBivarDegThree f 0 1) * (ij.2 : ℤ) at h9
    rw [h9, hi₀, hj₀]
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
  · exact trichotomy_of_linear_congruence_iff hp hk v hv α
      (3 * coeffBivarDegThree f 3 0 * i₀ ^ 2 + 2 * coeffBivarDegThree f 2 1 * i₀ * j₀ +
        coeffBivarDegThree f 1 2 * j₀ ^ 2 + 2 * coeffBivarDegThree f 2 0 * i₀ +
        coeffBivarDegThree f 1 1 * j₀ + coeffBivarDegThree f 1 0)
      (3 * coeffBivarDegThree f 0 3 * j₀ ^ 2 + 2 * coeffBivarDegThree f 1 2 * i₀ * j₀ +
        coeffBivarDegThree f 2 1 * i₀ ^ 2 + 2 * coeffBivarDegThree f 0 2 * j₀ +
        coeffBivarDegThree f 1 1 * i₀ + coeffBivarDegThree f 0 1)
      (fun ij => eq_nine_congruence_of_totalDegree_le_three hdeg hk v hv hα ij)

/-- **Theorem 4.1 (`\label{theorem 4.1}`, `main.tex:206-213`)**: For any bivariate integer
polynomial $f \in \mathbb{Z}[X_0, X_1]$ with `f.totalDegree ≤ 3`, any prime $p$, and any
non-terminating vertex $v$ at level $k \ge 1$ in the $p$-adic valuation tree of $f$, the $p^2$
children of $v$ at level $k + 1$ satisfy one of three label distributions:
1. All $p^2$ children are non-terminating (`ValuationLabel.star`);
2. All $p^2$ children terminate with $p$-adic valuation $k$ (`ValuationLabel.terminal k`);
3. Exactly $p$ children are non-terminating and the remaining $p^2 - p$ terminate with
   valuation $k$. -/
theorem theorem_4_1 {f : MvPolynomial (Fin 2) ℤ}
    (hdeg : f.totalDegree ≤ 3) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (v : ValuationNode f p k) (hv : nodeLabel f v = .star) :
    (∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .star) ∨
    (∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .terminal k) ∨
    ((Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .star)).card = p ∧
     (Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .terminal k)).card = p ^ 2 - p) := by
  by_cases hp2 : p = 2
  · subst hp2
    exact theorem_4_1_prime_two hdeg hk v hv
  · by_cases hp3 : p = 3
    · subst hp3
      exact theorem_4_1_prime_three hdeg hk v hv
    · exact theorem_4_1_prime_gt_three hdeg hp hk v hv

/-- Specialization of Theorem 4.1 to bivariate integer polynomials of exact total degree
`f.totalDegree = 3` (`main.tex:206-213`). -/
theorem theorem_4_1_eq_three {f : MvPolynomial (Fin 2) ℤ}
    (hdeg : f.totalDegree = 3) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (v : ValuationNode f p k) (hv : nodeLabel f v = .star) :
    (∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .star) ∨
    (∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .terminal k) ∨
    ((Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .star)).card = p ∧
     (Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .terminal k)).card = p ^ 2 - p) :=
  theorem_4_1 (le_of_eq hdeg) hp hk v hv

/-! ### Non-Vacuity Benchmarks at $p = 2$, $p = 3$, and $p = 5$ -/

/-- Non-degenerate degree-$3$ benchmark polynomial $p^2 (X_0^3 + X_1^3)$, whose level-$1$ vertex
$(0, 0)$ splits into $p^2$ non-terminating children at level $2$. -/
noncomputable def benchDegThreeAllStar (p : ℕ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.C ((p : ℤ) ^ 2) * MvPolynomial.X 0 ^ 3 +
    MvPolynomial.C ((p : ℤ) ^ 2) * MvPolynomial.X 1 ^ 3

/-- Non-degenerate degree-$3$ benchmark polynomial $p (X_0^3 + X_1^3 + 1)$, whose level-$1$
vertex $(0, 0)$ splits into $p^2$ terminating children at level $2$. -/
noncomputable def benchDegThreeAllTerminal (p : ℕ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.C (p : ℤ) * MvPolynomial.X 0 ^ 3 +
    MvPolynomial.C (p : ℤ) * MvPolynomial.X 1 ^ 3 + MvPolynomial.C (p : ℤ)

/-- Non-degenerate degree-$3$ benchmark polynomial $X_0^3 + X_1^3 + X_0$, whose level-$1$ vertex
$(0, 0)$ splits into $p$ non-terminating and $p^2 - p$ terminating children at level $2$. -/
noncomputable def benchDegThreeMixed : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 0

private theorem totalDegree_C_mul_X_pow (c : ℤ) (hc : c ≠ 0) (i : Fin 2) (n : ℕ) :
    (MvPolynomial.C c * MvPolynomial.X i ^ n).totalDegree = n := by
  have hmon : MvPolynomial.C c * MvPolynomial.X i ^ n =
      MvPolynomial.monomial (Finsupp.single i n) c := by
    rw [MvPolynomial.C_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
      zero_add, mul_one]
  rw [hmon, MvPolynomial.totalDegree_monomial _ hc, Finsupp.sum_single_index rfl]

private theorem le_totalDegree_of_coeff_ne_zero {f : MvPolynomial (Fin 2) ℤ} {l m : ℕ}
    (hne : f.coeff (Finsupp.single 0 l + Finsupp.single 1 m) ≠ 0) :
    l + m ≤ f.totalDegree := by
  have htd := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
  rw [fin2_finsupp_sum_eq] at htd
  simpa using htd

private theorem coeff_C_mul_X_pow_zero (c : ℤ) (n : ℕ) (d : Fin 2 →₀ ℕ) :
    (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ n).coeff d =
      if d 0 = n ∧ d 1 = 0 then c else 0 := by
  have h := coeff_bivar_monomial_term c n 0 d
  simpa using h

private theorem coeff_C_mul_X_pow_one (c : ℤ) (n : ℕ) (d : Fin 2 →₀ ℕ) :
    (MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ n).coeff d =
      if d 0 = 0 ∧ d 1 = n then c else 0 := by
  have h := coeff_bivar_monomial_term c 0 n d
  simpa using h

private theorem totalDegree_benchDegThreeAllStar {p : ℕ} (hp : p.Prime) :
    (benchDegThreeAllStar p).totalDegree = 3 := by
  have hc : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
  unfold benchDegThreeAllStar
  refine le_antisymm ?_ (le_totalDegree_of_coeff_ne_zero (l := 3) (m := 0) ?_)
  · exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (by rw [totalDegree_C_mul_X_pow _ hc]) (by rw [totalDegree_C_mul_X_pow _ hc]))
  · simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      coeff_C_mul_X_pow_zero, coeff_C_mul_X_pow_one]
    simp [hc]

private theorem totalDegree_benchDegThreeAllTerminal {p : ℕ} (hp : p.Prime) :
    (benchDegThreeAllTerminal p).totalDegree = 3 := by
  have hc : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  unfold benchDegThreeAllTerminal
  refine le_antisymm ?_ (le_totalDegree_of_coeff_ne_zero (l := 3) (m := 0) ?_)
  · exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le
      (le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (by rw [totalDegree_C_mul_X_pow _ hc]) (by rw [totalDegree_C_mul_X_pow _ hc])))
      (by rw [MvPolynomial.totalDegree_C]; decide))
  · have hC : (MvPolynomial.C (p : ℤ) : MvPolynomial (Fin 2) ℤ).coeff
        (Finsupp.single 0 3 + Finsupp.single 1 0) = 0 := by
      simp
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      coeff_C_mul_X_pow_zero, coeff_C_mul_X_pow_one, hC]
    simpa using hp.ne_zero

private theorem totalDegree_benchDegThreeMixed :
    benchDegThreeMixed.totalDegree = 3 := by
  unfold benchDegThreeMixed
  refine le_antisymm ?_ (le_totalDegree_of_coeff_ne_zero (l := 3) (m := 0) ?_)
  · exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) (by simp))) (by simp))
  · simp [MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]

private theorem benchDegThreeAllStar_realizes_outcome1 {p : ℕ} (hp : p.Prime) :
    let f := benchDegThreeAllStar p
    let v : ValuationNode f p 1 := ValuationNode.levelOne f p ⟨0, hp.pos⟩ ⟨0, hp.pos⟩
    ∃ hv : nodeLabel f v = .star,
      ∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .star := by
  dsimp only
  set f := benchDegThreeAllStar p
  set v : ValuationNode f p 1 := ValuationNode.levelOne f p ⟨0, hp.pos⟩ ⟨0, hp.pos⟩
  have hv : nodeLabel f v = .star := by
    rw [nodeLabel_eq_star_iff le_rfl]
    simp [f, v, benchDegThreeAllStar, evalBivar_def]
  refine ⟨hv, fun ij => ?_⟩
  rw [nodeLabel_eq_star_iff (by omega : 1 ≤ 1 + 1)]
  simp only [childNode_fst_val, childNode_snd_val, v, ValuationNode.levelOne_fst_val,
    ValuationNode.levelOne_snd_val, pow_one, zero_add, Nat.cast_mul, f, benchDegThreeAllStar,
    evalBivar_def, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    bivarVec_zero, bivarVec_one]
  exact ⟨(p : ℤ) ^ 3 * (((ij.1 : ℕ) : ℤ) ^ 3 + ((ij.2 : ℕ) : ℤ) ^ 3), by ring⟩

private theorem benchDegThreeAllTerminal_realizes_outcome2 {p : ℕ} (hp : p.Prime) :
    let f := benchDegThreeAllTerminal p
    let v : ValuationNode f p 1 := ValuationNode.levelOne f p ⟨0, hp.pos⟩ ⟨0, hp.pos⟩
    ∃ hv : nodeLabel f v = .star,
      ∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .terminal 1 := by
  dsimp only
  set f := benchDegThreeAllTerminal p
  set v : ValuationNode f p 1 := ValuationNode.levelOne f p ⟨0, hp.pos⟩ ⟨0, hp.pos⟩
  have hv : nodeLabel f v = .star := by
    rw [nodeLabel_eq_star_iff le_rfl]
    simp [f, v, benchDegThreeAllTerminal, evalBivar_def]
  refine ⟨hv, fun ij => ?_⟩
  have h1 := nodeLabel_eq_terminal_iff (by omega : 1 ≤ 1 + 1) (childNode v hv ij)
  rw [Nat.add_sub_cancel] at h1
  rw [h1]
  simp only [childNode_fst_val, childNode_snd_val, v, ValuationNode.levelOne_fst_val,
    ValuationNode.levelOne_snd_val, pow_one, zero_add, Nat.cast_mul, f, benchDegThreeAllTerminal,
    evalBivar_def, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    bivarVec_zero, bivarVec_one]
  intro hdvd
  have hdvd_cube : (p : ℤ) ^ 2 ∣
      (p : ℤ) * ((p : ℤ) * ((ij.1 : ℕ) : ℤ)) ^ 3 +
        (p : ℤ) * ((p : ℤ) * ((ij.2 : ℕ) : ℤ)) ^ 3 :=
    ⟨(p : ℤ) ^ 2 * (((ij.1 : ℕ) : ℤ) ^ 3 + ((ij.2 : ℕ) : ℤ) ^ 3), by ring⟩
  have hdvd_p : (p : ℤ) ^ 2 ∣ (p : ℤ) := by simpa using dvd_sub hdvd hdvd_cube
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos (Int.ofNat_dvd.mp hdvd_p)
  nlinarith [hp.two_le]

private theorem benchDegThreeMixed_realizes_outcome3 {p : ℕ} (hp : p.Prime) :
    let f := benchDegThreeMixed
    let v : ValuationNode f p 1 := ValuationNode.levelOne f p ⟨0, hp.pos⟩ ⟨0, hp.pos⟩
    ∃ hv : nodeLabel f v = .star,
      (Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .star)).card = p ∧
      (Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .terminal 1)).card = p ^ 2 - p := by
  dsimp only
  set f := benchDegThreeMixed
  set v : ValuationNode f p 1 := ValuationNode.levelOne f p ⟨0, hp.pos⟩ ⟨0, hp.pos⟩
  have hv : nodeLabel f v = .star := by
    rw [nodeLabel_eq_star_iff le_rfl]
    simp [f, v, benchDegThreeMixed, evalBivar_def]
  refine ⟨hv, ?_⟩
  have hstar_iff : ∀ ij : Fin p × Fin p,
      nodeLabel f (childNode v hv ij) = .star ↔ ij.1 = ⟨0, hp.pos⟩ := by
    intro ij
    rw [nodeLabel_eq_star_iff (by omega : 1 ≤ 1 + 1)]
    simp only [childNode_fst_val, childNode_snd_val, v, ValuationNode.levelOne_fst_val,
      ValuationNode.levelOne_snd_val, pow_one, zero_add, Nat.cast_mul, f, benchDegThreeMixed,
      evalBivar_def, map_add, map_pow, MvPolynomial.eval_X, bivarVec_zero, bivarVec_one]
    have hdvd_cube : (p : ℤ) ^ 2 ∣
        ((p : ℤ) * ((ij.1 : ℕ) : ℤ)) ^ 3 + ((p : ℤ) * ((ij.2 : ℕ) : ℤ)) ^ 3 :=
      ⟨(p : ℤ) * (((ij.1 : ℕ) : ℤ) ^ 3 + ((ij.2 : ℕ) : ℤ) ^ 3), by ring⟩
    rw [add_comm (((p : ℤ) * ((ij.1 : ℕ) : ℤ)) ^ 3 + ((p : ℤ) * ((ij.2 : ℕ) : ℤ)) ^ 3),
      dvd_add_left hdvd_cube, sq, mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.ne_zero),
      Int.ofNat_dvd, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt ij.1.isLt, Fin.ext_iff]
  have hcard_star :
      (Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .star)).card = p := by
    simp_rw [hstar_iff]
    have hset :
        Finset.univ.filter (fun ij : Fin p × Fin p => ij.1 = ⟨0, hp.pos⟩) =
          Finset.univ.image (fun j : Fin p => (⟨0, hp.pos⟩, j)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun hi => ⟨j, hi.symm, rfl⟩, fun ⟨_, hi, hj⟩ => hi.symm⟩
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
      Finset.card_univ, Fintype.card_fin]
  refine ⟨hcard_star, ?_⟩
  have hterm_iff : ∀ ij : Fin p × Fin p,
      nodeLabel f (childNode v hv ij) = .terminal 1 ↔
        ¬ (nodeLabel f (childNode v hv ij) = .star) := by
    intro ij
    have h1 := nodeLabel_eq_terminal_iff (by omega : 1 ≤ 1 + 1) (childNode v hv ij)
    have h2 := nodeLabel_eq_star_iff (by omega : 1 ≤ 1 + 1) (childNode v hv ij)
    rw [Nat.add_sub_cancel] at h1
    rw [h1, ← h2]
  simp_rw [hterm_iff]
  have hdiff :
      Finset.univ.filter (fun ij : Fin p × Fin p =>
        ¬ nodeLabel f (childNode v hv ij) = .star) =
        Finset.univ \
          Finset.univ.filter (fun ij : Fin p × Fin p =>
            nodeLabel f (childNode v hv ij) = .star) := by
    ext ij
    simp
  rw [hdiff, Finset.card_sdiff]
  simp [hcard_star, sq]

/-- Non-vacuity check at prime $p = 2$: concrete polynomials of exact total degree $3$ realizing
all three outcomes of Theorem 4.1 (`theorem_4_1_eq_three`). -/
theorem nonvacuity_prime_two :
    ((benchDegThreeAllStar 2).totalDegree = 3 ∧
      ∃ (v : ValuationNode (benchDegThreeAllStar 2) 2 1) (hv : nodeLabel _ v = .star),
        ∀ ij : Fin 2 × Fin 2, nodeLabel _ (childNode v hv ij) = .star) ∧
    ((benchDegThreeAllTerminal 2).totalDegree = 3 ∧
      ∃ (v : ValuationNode (benchDegThreeAllTerminal 2) 2 1) (hv : nodeLabel _ v = .star),
        ∀ ij : Fin 2 × Fin 2, nodeLabel _ (childNode v hv ij) = .terminal 1) ∧
    (benchDegThreeMixed.totalDegree = 3 ∧
      ∃ (v : ValuationNode benchDegThreeMixed 2 1) (hv : nodeLabel _ v = .star),
        (Finset.univ.filter (fun ij : Fin 2 × Fin 2 =>
          nodeLabel _ (childNode v hv ij) = .star)).card = 2 ∧
        (Finset.univ.filter (fun ij : Fin 2 × Fin 2 =>
          nodeLabel _ (childNode v hv ij) = .terminal 1)).card = 2 ^ 2 - 2) := by
  have hp : Nat.Prime 2 := Nat.prime_two
  refine ⟨⟨totalDegree_benchDegThreeAllStar hp, _, benchDegThreeAllStar_realizes_outcome1 hp⟩,
    ⟨totalDegree_benchDegThreeAllTerminal hp, _, benchDegThreeAllTerminal_realizes_outcome2 hp⟩,
    ⟨totalDegree_benchDegThreeMixed, _, benchDegThreeMixed_realizes_outcome3 hp⟩⟩

/-- Non-vacuity check at prime $p = 3$: concrete polynomials of exact total degree $3$ realizing
all three outcomes of Theorem 4.1 (`theorem_4_1_eq_three`). -/
theorem nonvacuity_prime_three :
    ((benchDegThreeAllStar 3).totalDegree = 3 ∧
      ∃ (v : ValuationNode (benchDegThreeAllStar 3) 3 1) (hv : nodeLabel _ v = .star),
        ∀ ij : Fin 3 × Fin 3, nodeLabel _ (childNode v hv ij) = .star) ∧
    ((benchDegThreeAllTerminal 3).totalDegree = 3 ∧
      ∃ (v : ValuationNode (benchDegThreeAllTerminal 3) 3 1) (hv : nodeLabel _ v = .star),
        ∀ ij : Fin 3 × Fin 3, nodeLabel _ (childNode v hv ij) = .terminal 1) ∧
    (benchDegThreeMixed.totalDegree = 3 ∧
      ∃ (v : ValuationNode benchDegThreeMixed 3 1) (hv : nodeLabel _ v = .star),
        (Finset.univ.filter (fun ij : Fin 3 × Fin 3 =>
          nodeLabel _ (childNode v hv ij) = .star)).card = 3 ∧
        (Finset.univ.filter (fun ij : Fin 3 × Fin 3 =>
          nodeLabel _ (childNode v hv ij) = .terminal 1)).card = 3 ^ 2 - 3) := by
  have hp : Nat.Prime 3 := Nat.prime_three
  refine ⟨⟨totalDegree_benchDegThreeAllStar hp, _, benchDegThreeAllStar_realizes_outcome1 hp⟩,
    ⟨totalDegree_benchDegThreeAllTerminal hp, _, benchDegThreeAllTerminal_realizes_outcome2 hp⟩,
    ⟨totalDegree_benchDegThreeMixed, _, benchDegThreeMixed_realizes_outcome3 hp⟩⟩

/-- Non-vacuity check at prime $p = 5$: concrete polynomials of exact total degree $3$ realizing
all three outcomes of Theorem 4.1 (`theorem_4_1_eq_three`). -/
theorem nonvacuity_prime_five :
    ((benchDegThreeAllStar 5).totalDegree = 3 ∧
      ∃ (v : ValuationNode (benchDegThreeAllStar 5) 5 1) (hv : nodeLabel _ v = .star),
        ∀ ij : Fin 5 × Fin 5, nodeLabel _ (childNode v hv ij) = .star) ∧
    ((benchDegThreeAllTerminal 5).totalDegree = 3 ∧
      ∃ (v : ValuationNode (benchDegThreeAllTerminal 5) 5 1) (hv : nodeLabel _ v = .star),
        ∀ ij : Fin 5 × Fin 5, nodeLabel _ (childNode v hv ij) = .terminal 1) ∧
    (benchDegThreeMixed.totalDegree = 3 ∧
      ∃ (v : ValuationNode benchDegThreeMixed 5 1) (hv : nodeLabel _ v = .star),
        (Finset.univ.filter (fun ij : Fin 5 × Fin 5 =>
          nodeLabel _ (childNode v hv ij) = .star)).card = 5 ∧
        (Finset.univ.filter (fun ij : Fin 5 × Fin 5 =>
          nodeLabel _ (childNode v hv ij) = .terminal 1)).card = 5 ^ 2 - 5) := by
  have hp : Nat.Prime 5 := by decide
  refine ⟨⟨totalDegree_benchDegThreeAllStar hp, _, benchDegThreeAllStar_realizes_outcome1 hp⟩,
    ⟨totalDegree_benchDegThreeAllTerminal hp, _, benchDegThreeAllTerminal_realizes_outcome2 hp⟩,
    ⟨totalDegree_benchDegThreeMixed, _, benchDegThreeMixed_realizes_outcome3 hp⟩⟩

end Papers.arxiv_2407_07103
