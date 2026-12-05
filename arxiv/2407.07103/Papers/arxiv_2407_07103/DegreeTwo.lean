module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubham, "The p-adic valuation of the
   general degree-2 and degree-3 polynomial in 2 variables", arXiv:2407.07103 (v1),
   https://arxiv.org/abs/2407.07103. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07103.ValuationTree
public import Mathlib.Algebra.MvPolynomial.Degrees

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $p$-adic Valuation Tree of General Degree-$2$ Bivariate Polynomials

Formalization of Section 3 (`main.tex:168-203`) of Shubham, *The $p$-adic valuation of the
general degree-$2$ and degree-$3$ polynomial in $2$ variables* (`arXiv:2407.07103v1`).

## Main declarations

* `Papers.arxiv_2407_07103.coeffBivar`: coefficient $a_{l,m}$ of $X_0^l X_1^m$ in a bivariate
  integer polynomial $f \in \mathbb{Z}[X_0, X_1]$.
* `Papers.arxiv_2407_07103.eq_explicit_of_totalDegree_le_two`: explicit six-monomial expansion
  of any $f \in \mathbb{Z}[X_0, X_1]$ with $\deg(f) \le 2$.
* `Papers.arxiv_2407_07103.evalBivar_pderiv_zero_of_totalDegree_le_two` and
  `Papers.arxiv_2407_07103.evalBivar_pderiv_one_of_totalDegree_le_two`: explicit formulas
  $2 a_{20} i_0 + a_{11} j_0 + a_{10}$ and $2 a_{02} j_0 + a_{11} i_0 + a_{01}$ for the partial
  derivatives of a degree-$2$ polynomial at $(i_0, j_0)$.
* `Papers.arxiv_2407_07103.childNode_label_star_iff_degTwo`: explicit linear congruence
  governing non-terminating children at level $k + 1$ (`main.tex:190`).
* `Papers.arxiv_2407_07103.degTwo_case_one`, `Papers.arxiv_2407_07103.degTwo_case_two`, and
  `Papers.arxiv_2407_07103.degTwo_case_three`: the three residue-class cases analyzed in
  Section 3 (`main.tex:192-201`).
* `Papers.arxiv_2407_07103.theorem_3_1` and `Papers.arxiv_2407_07103.theorem_3_1_eq_two`:
  child-label trichotomy at level $k + 1$ ($p^2$ stars, $p^2$ terminal leaves, or $p$ stars and
  $p^2 - p$ terminal leaves) for odd primes $p > 2$.

## Source correspondence

* Section 3, equation (4) (`main.tex:190`): `childNode_label_star_iff_degTwo`.
* Section 3, Case 1 (`main.tex:193-195`): `degTwo_case_one`.
* Section 3, Case 2 (`main.tex:196-199`): `degTwo_case_two`.
* Section 3, Case 3 (`main.tex:200`): `degTwo_case_three`.
* Theorem 3.1 (`\label{theorem 3.1}`, `main.tex:170-177`): `theorem_3_1`, `theorem_3_1_eq_two`.
-/

public section

namespace Papers.arxiv_2407_07103

/-! ### Bivariate Coefficients and Explicit Degree-$2$ Decomposition -/

/-- Coefficient of $X_0^l X_1^m$ in a bivariate integer polynomial $f \in \mathbb{Z}[X_0, X_1]$. -/
@[expose] noncomputable def coeffBivar (f : MvPolynomial (Fin 2) ℤ) (l m : ℕ) : ℤ :=
  f.coeff (Finsupp.single 0 l + Finsupp.single 1 m)

theorem coeffBivar_def (f : MvPolynomial (Fin 2) ℤ) (l m : ℕ) :
    coeffBivar f l m = f.coeff (Finsupp.single 0 l + Finsupp.single 1 m) :=
  rfl

private theorem single_zero_add_single_one_inj {l₁ m₁ l₂ m₂ : ℕ} :
    (Finsupp.single (0 : Fin 2) l₁ + Finsupp.single 1 m₁ =
      Finsupp.single (0 : Fin 2) l₂ + Finsupp.single 1 m₂) ↔ l₁ = l₂ ∧ m₁ = m₂ := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem finsupp_fin2_eq_single_add (d : Fin 2 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
  ext i
  fin_cases i <;> simp

private theorem finsupp_fin2_sum_eq (l m : ℕ) :
    (Finsupp.single (0 : Fin 2) l + Finsupp.single 1 m).sum (fun _ e => e) = l + m := by
  rw [Finsupp.sum_add_index (by simp) (by intros; simp)]
  simp

@[simp]
theorem coeffBivar_zero (l m : ℕ) : coeffBivar 0 l m = 0 := by
  simp [coeffBivar_def]

@[simp]
theorem coeffBivar_add (f g : MvPolynomial (Fin 2) ℤ) (l m : ℕ) :
    coeffBivar (f + g) l m = coeffBivar f l m + coeffBivar g l m := by
  simp [coeffBivar_def]

theorem coeffBivar_C_mul (a : ℤ) (f : MvPolynomial (Fin 2) ℤ) (l m : ℕ) :
    coeffBivar (MvPolynomial.C a * f) l m = a * coeffBivar f l m := by
  rw [coeffBivar_def, MvPolynomial.C_mul', MvPolynomial.coeff_smul, smul_eq_mul, coeffBivar_def]

@[simp]
theorem coeffBivar_monomial (a : ℤ) (l₁ m₁ l₂ m₂ : ℕ) :
    coeffBivar (MvPolynomial.monomial (Finsupp.single 0 l₁ + Finsupp.single 1 m₁) a) l₂ m₂ =
      if l₁ = l₂ ∧ m₁ = m₂ then a else 0 := by
  simp [coeffBivar_def, MvPolynomial.coeff_monomial, single_zero_add_single_one_inj]

theorem coeffBivar_C (a : ℤ) (l m : ℕ) :
    coeffBivar (MvPolynomial.C a) l m = if l = 0 ∧ m = 0 then a else 0 := by
  have h0 : (0 : Fin 2 →₀ ℕ) = Finsupp.single 0 0 + Finsupp.single 1 0 := by simp
  rw [← MvPolynomial.monomial_zero', h0, coeffBivar_monomial]
  simp only [eq_comm]

@[simp]
theorem coeffBivar_X_zero (l m : ℕ) :
    coeffBivar (MvPolynomial.X 0) l m = if l = 1 ∧ m = 0 then 1 else 0 := by
  have h1 : Finsupp.single (0 : Fin 2) 1 = Finsupp.single 0 1 + Finsupp.single 1 0 := by simp
  rw [← pow_one (MvPolynomial.X 0), MvPolynomial.X_pow_eq_monomial, h1, coeffBivar_monomial]
  simp only [eq_comm]

@[simp]
theorem coeffBivar_X_one (l m : ℕ) :
    coeffBivar (MvPolynomial.X 1) l m = if l = 0 ∧ m = 1 then 1 else 0 := by
  have h1 : Finsupp.single (1 : Fin 2) 1 = Finsupp.single 0 0 + Finsupp.single 1 1 := by simp
  rw [← pow_one (MvPolynomial.X 1), MvPolynomial.X_pow_eq_monomial, h1, coeffBivar_monomial]
  simp only [eq_comm]

@[simp]
theorem coeffBivar_X_zero_sq (l m : ℕ) :
    coeffBivar (MvPolynomial.X 0 ^ 2) l m = if l = 2 ∧ m = 0 then 1 else 0 := by
  have h2 : Finsupp.single (0 : Fin 2) 2 = Finsupp.single 0 2 + Finsupp.single 1 0 := by simp
  rw [MvPolynomial.X_pow_eq_monomial, h2, coeffBivar_monomial]
  simp only [eq_comm]

@[simp]
theorem coeffBivar_X_one_sq (l m : ℕ) :
    coeffBivar (MvPolynomial.X 1 ^ 2) l m = if l = 0 ∧ m = 2 then 1 else 0 := by
  have h2 : Finsupp.single (1 : Fin 2) 2 = Finsupp.single 0 0 + Finsupp.single 1 2 := by simp
  rw [MvPolynomial.X_pow_eq_monomial, h2, coeffBivar_monomial]
  simp only [eq_comm]

@[simp]
theorem coeffBivar_X_zero_mul_X_one (l m : ℕ) :
    coeffBivar (MvPolynomial.X 0 * MvPolynomial.X 1) l m = if l = 1 ∧ m = 1 then 1 else 0 := by
  rw [← pow_one (MvPolynomial.X 0), ← pow_one (MvPolynomial.X 1),
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, coeffBivar_monomial]
  simp only [eq_comm]

/-- Any bivariate integer polynomial $f \in \mathbb{Z}[X_0, X_1]$ of total degree at most $2$
decomposes explicitly as $a_{00} + a_{10} X_0 + a_{01} X_1 + a_{20} X_0^2 + a_{11} X_0 X_1 +
a_{02} X_1^2$. -/
theorem eq_explicit_of_totalDegree_le_two (f : MvPolynomial (Fin 2) ℤ)
    (hdeg : f.totalDegree ≤ 2) :
    f =
      MvPolynomial.C (coeffBivar f 0 0) +
      MvPolynomial.C (coeffBivar f 1 0) * MvPolynomial.X 0 +
      MvPolynomial.C (coeffBivar f 0 1) * MvPolynomial.X 1 +
      MvPolynomial.C (coeffBivar f 2 0) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (coeffBivar f 1 1) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
      MvPolynomial.C (coeffBivar f 0 2) * MvPolynomial.X 1 ^ 2 := by
  ext d
  rw [finsupp_fin2_eq_single_add d]
  change coeffBivar f (d 0) (d 1) = coeffBivar _ (d 0) (d 1)
  simp only [coeffBivar_add, coeffBivar_C, coeffBivar_C_mul, coeffBivar_X_zero,
    coeffBivar_X_one, coeffBivar_X_zero_sq, coeffBivar_X_zero_mul_X_one, coeffBivar_X_one_sq]
  by_cases hsum : d 0 + d 1 ≤ 2
  · have hcases :
        (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) ∨
        (d 0 = 2 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 1) ∨ (d 0 = 0 ∧ d 1 = 2) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp [h0, h1]
  · have hcoeff0 : coeffBivar f (d 0) (d 1) = 0 := by
      by_contra hne
      have hsupp : Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) ∈ f.support :=
        MvPolynomial.mem_support_iff.mpr hne
      have hle := MvPolynomial.le_totalDegree hsupp
      rw [finsupp_fin2_sum_eq] at hle
      omega
    rw [hcoeff0]
    simp only [mul_ite, mul_one, mul_zero]
    split_ifs <;> omega

/-! ### Partial Derivatives and Linear Congruence at Level $k + 1$ -/

/-- Explicit evaluation of $\partial f / \partial X_0$ at $(i_0, j_0)$ for a bivariate polynomial
$f$ of total degree at most $2$. -/
theorem evalBivar_pderiv_zero_of_totalDegree_le_two
    (f : MvPolynomial (Fin 2) ℤ) (hdeg : f.totalDegree ≤ 2) (i₀ j₀ : ℤ) :
    evalBivar (MvPolynomial.pderiv 0 f) i₀ j₀ =
      2 * coeffBivar f 2 0 * i₀ + coeffBivar f 1 1 * j₀ + coeffBivar f 1 0 := by
  conv_lhs => rw [eq_explicit_of_totalDegree_le_two f hdeg]
  simp [evalBivar_def, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Derivation.leibniz_pow, Derivation.leibniz, bivarVec_zero, bivarVec_one]
  ring

/-- Explicit evaluation of $\partial f / \partial X_1$ at $(i_0, j_0)$ for a bivariate polynomial
$f$ of total degree at most $2$. -/
theorem evalBivar_pderiv_one_of_totalDegree_le_two
    (f : MvPolynomial (Fin 2) ℤ) (hdeg : f.totalDegree ≤ 2) (i₀ j₀ : ℤ) :
    evalBivar (MvPolynomial.pderiv 1 f) i₀ j₀ =
      2 * coeffBivar f 0 2 * j₀ + coeffBivar f 1 1 * i₀ + coeffBivar f 0 1 := by
  conv_lhs => rw [eq_explicit_of_totalDegree_le_two f hdeg]
  simp [evalBivar_def, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Derivation.leibniz_pow, Derivation.leibniz, bivarVec_zero, bivarVec_one]
  ring

/-- Explicit linear congruence modulo $p$ characterizing non-terminating children at level
$k + 1$ for any bivariate integer polynomial $f$ of total degree at most $2$ (`main.tex:190`). -/
theorem childNode_label_star_iff_degTwo (f : MvPolynomial (Fin 2) ℤ)
    (hdeg : f.totalDegree ≤ 2) {p k : ℕ} (hk : 1 ≤ k)
    (v : ValuationNode f p k) (hv : nodeLabel f v = .star)
    {α : ℤ} (hα : evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ) = α * (p : ℤ) ^ k)
    (ij : Fin p × Fin p) :
    nodeLabel f (childNode v hv ij) = .star ↔
      (p : ℤ) ∣
        α +
          (2 * coeffBivar f 2 0 * (((v.fst : ℕ) % p : ℕ) : ℤ) +
            coeffBivar f 1 1 * (((v.snd : ℕ) % p : ℕ) : ℤ) +
            coeffBivar f 1 0) * ((ij.1 : ℕ) : ℤ) +
          (2 * coeffBivar f 0 2 * (((v.snd : ℕ) % p : ℕ) : ℤ) +
            coeffBivar f 1 1 * (((v.fst : ℕ) % p : ℕ) : ℤ) +
            coeffBivar f 0 1) * ((ij.2 : ℕ) : ℤ) := by
  rw [childNode_label_star_iff_pderiv hk v hv hα ij,
    evalBivar_pderiv_zero_of_totalDegree_le_two f hdeg,
    evalBivar_pderiv_one_of_totalDegree_le_two f hdeg]

/-! ### Case Analysis (Cases 1–3) and Theorem 3.1 -/

private theorem two_not_dvd_of_prime_gt_two {p : ℕ} (hp2 : 2 < p) : ¬ (p : ℤ) ∣ 2 := by
  intro hdvd
  have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by decide) hdvd
  omega

private theorem prime_not_dvd_mod_of_ne_zero {p n : ℕ} (hp : p.Prime) (hn : n % p ≠ 0) :
    ¬ (p : ℤ) ∣ ((n % p : ℕ) : ℤ) := by
  intro hdvd
  have hmod_lt : n % p < p := Nat.mod_lt n hp.pos
  have hle : (p : ℤ) ≤ ((n % p : ℕ) : ℤ) :=
    Int.le_of_dvd (Int.ofNat_lt.mpr (Nat.pos_of_ne_zero hn)) hdvd
  omega

private theorem trichotomy_of_child_star_congruence {f : MvPolynomial (Fin 2) ℤ}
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
    · convert hsat using 2
      ext ij
      simp [hiff_star ij]
    · convert hnsat using 2
      ext ij
      simp [hiff_term ij]

/-- Case 1 (`main.tex:193-195`): when $(i_0, j_0) = (0, 0)$, the child-label congruence reduces
to $\alpha + a_{10} i_k + a_{01} j_k \equiv 0 \pmod p$, yielding the child-label trichotomy. -/
theorem degTwo_case_one (f : MvPolynomial (Fin 2) ℤ) (hdeg : f.totalDegree ≤ 2)
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (v : ValuationNode f p k) (hv : nodeLabel f v = .star)
    (hi₀ : (v.fst : ℕ) % p = 0) (hj₀ : (v.snd : ℕ) % p = 0) :
    (∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .star) ∨
    (∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .terminal k) ∨
    ((Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .star)).card = p ∧
     (Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .terminal k)).card = p ^ 2 - p) := by
  obtain ⟨α, hα0⟩ := (nodeLabel_eq_star_iff hk v).mp hv
  have hα : evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ) = α * (p : ℤ) ^ k :=
    hα0.trans (mul_comm _ _)
  apply trichotomy_of_child_star_congruence hp hk v hv α (coeffBivar f 1 0) (coeffBivar f 0 1)
  intro ij
  have h4 := childNode_label_star_iff_degTwo f hdeg hk v hv hα ij
  simp only [h4, hi₀, hj₀, Nat.cast_zero, mul_zero, zero_add]

/-- Case 2 (`main.tex:196-199`): when $p$ divides all five non-constant coefficients
$a_{20}, a_{11}, a_{10}, a_{02}, a_{01}$, the congruence reduces to $\alpha \equiv 0 \pmod p$,
so either all $p^2$ children are `*` or all $p^2$ children are terminal. -/
theorem degTwo_case_two (f : MvPolynomial (Fin 2) ℤ) (hdeg : f.totalDegree ≤ 2)
    {k : ℕ} (hk : 1 ≤ k) {p : ℕ}
    (v : ValuationNode f p k) (hv : nodeLabel f v = .star)
    (ha₂₀ : (p : ℤ) ∣ coeffBivar f 2 0) (ha₁₁ : (p : ℤ) ∣ coeffBivar f 1 1)
    (ha₁₀ : (p : ℤ) ∣ coeffBivar f 1 0) (ha₀₂ : (p : ℤ) ∣ coeffBivar f 0 2)
    (ha₀₁ : (p : ℤ) ∣ coeffBivar f 0 1) :
    (∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .star) ∨
    (∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .terminal k) := by
  obtain ⟨α, hα0⟩ := (nodeLabel_eq_star_iff hk v).mp hv
  have hα : evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ) = α * (p : ℤ) ^ k :=
    hα0.trans (mul_comm _ _)
  have hA :
      (p : ℤ) ∣
        2 * coeffBivar f 2 0 * (((v.fst : ℕ) % p : ℕ) : ℤ) +
          coeffBivar f 1 1 * (((v.snd : ℕ) % p : ℕ) : ℤ) +
          coeffBivar f 1 0 :=
    dvd_add
      (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha₂₀ 2) _)
        (dvd_mul_of_dvd_left ha₁₁ _))
      ha₁₀
  have hB :
      (p : ℤ) ∣
        2 * coeffBivar f 0 2 * (((v.snd : ℕ) % p : ℕ) : ℤ) +
          coeffBivar f 1 1 * (((v.fst : ℕ) % p : ℕ) : ℤ) +
          coeffBivar f 0 1 :=
    dvd_add
      (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha₀₂ 2) _)
        (dvd_mul_of_dvd_left ha₁₁ _))
      ha₀₁
  by_cases hpα : (p : ℤ) ∣ α
  · left
    intro ij
    rw [childNode_label_star_iff_degTwo f hdeg hk v hv hα ij]
    exact dvd_add (dvd_add hpα (dvd_mul_of_dvd_left hA _)) (dvd_mul_of_dvd_left hB _)
  · right
    intro ij
    have hterm := nodeLabel_eq_terminal_iff (by omega : 1 ≤ k + 1) (childNode v hv ij)
    rw [Nat.add_sub_cancel] at hterm
    rw [hterm, ← nodeLabel_eq_star_iff (by omega : 1 ≤ k + 1),
      childNode_label_star_iff_degTwo f hdeg hk v hv hα ij]
    intro hsum
    have hlin :
        (p : ℤ) ∣
          (2 * coeffBivar f 2 0 * (((v.fst : ℕ) % p : ℕ) : ℤ) +
            coeffBivar f 1 1 * (((v.snd : ℕ) % p : ℕ) : ℤ) +
            coeffBivar f 1 0) * ((ij.1 : ℕ) : ℤ) +
          (2 * coeffBivar f 0 2 * (((v.snd : ℕ) % p : ℕ) : ℤ) +
            coeffBivar f 1 1 * (((v.fst : ℕ) % p : ℕ) : ℤ) +
            coeffBivar f 0 1) * ((ij.2 : ℕ) : ℤ) :=
      dvd_add (dvd_mul_of_dvd_left hA _) (dvd_mul_of_dvd_left hB _)
    have hpα' : (p : ℤ) ∣ α := by
      have := dvd_sub hsum hlin
      simpa using this
    exact hpα hpα'

/-- Predicate asserting that among the five non-constant coefficients $a_{20}, a_{11}, a_{10},
$a_{02}, a_{01}$, the prime $p$ fails to divide exactly one of them. -/
@[expose] def ExactlyOneNonDvd (p : ℕ) (a₂₀ a₁₁ a₁₀ a₀₂ a₀₁ : ℤ) : Prop :=
  (¬ (p : ℤ) ∣ a₂₀ ∧ (p : ℤ) ∣ a₁₁ ∧ (p : ℤ) ∣ a₁₀ ∧ (p : ℤ) ∣ a₀₂ ∧ (p : ℤ) ∣ a₀₁) ∨
  ((p : ℤ) ∣ a₂₀ ∧ ¬ (p : ℤ) ∣ a₁₁ ∧ (p : ℤ) ∣ a₁₀ ∧ (p : ℤ) ∣ a₀₂ ∧ (p : ℤ) ∣ a₀₁) ∨
  ((p : ℤ) ∣ a₂₀ ∧ (p : ℤ) ∣ a₁₁ ∧ ¬ (p : ℤ) ∣ a₁₀ ∧ (p : ℤ) ∣ a₀₂ ∧ (p : ℤ) ∣ a₀₁) ∨
  ((p : ℤ) ∣ a₂₀ ∧ (p : ℤ) ∣ a₁₁ ∧ (p : ℤ) ∣ a₁₀ ∧ ¬ (p : ℤ) ∣ a₀₂ ∧ (p : ℤ) ∣ a₀₁) ∨
  ((p : ℤ) ∣ a₂₀ ∧ (p : ℤ) ∣ a₁₁ ∧ (p : ℤ) ∣ a₁₀ ∧ (p : ℤ) ∣ a₀₂ ∧ ¬ (p : ℤ) ∣ a₀₁)

/-- When $(i_0, j_0) \neq (0, 0)$, $p > 2$ is prime, and $p$ fails to divide a unique coefficient
among $a_{20}, a_{11}, a_{10}, a_{02}, a_{01}$ (excluding the boundary subcases
$a_{20} \not\equiv 0$ with $i_0 = 0$ and $a_{02} \not\equiv 0$ with $j_0 = 0$), at least one of the
two partial derivatives $\partial_0 f(i_0, j_0)$ or $\partial_1 f(i_0, j_0)$ is not divisible by
$p$. -/
theorem pderiv_not_dvd_of_exactlyOneNonDvd
    (f : MvPolynomial (Fin 2) ℤ) (hdeg : f.totalDegree ≤ 2)
    {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (i₀ j₀ : ℕ)
    (hne : ¬ (i₀ % p = 0 ∧ j₀ % p = 0))
    (hex : ExactlyOneNonDvd p (coeffBivar f 2 0) (coeffBivar f 1 1)
      (coeffBivar f 1 0) (coeffBivar f 0 2) (coeffBivar f 0 1))
    (hbnd₁ : ¬ (coeffBivar f 2 0 ≠ 0 ∧ i₀ % p = 0 ∧ (p : ℤ) ∣ coeffBivar f 1 1 ∧
      (p : ℤ) ∣ coeffBivar f 1 0))
    (hbnd₂ : ¬ (coeffBivar f 0 2 ≠ 0 ∧ j₀ % p = 0 ∧ (p : ℤ) ∣ coeffBivar f 1 1 ∧
      (p : ℤ) ∣ coeffBivar f 0 1)) :
    ¬ (p : ℤ) ∣
        evalBivar (MvPolynomial.pderiv 0 f) ((i₀ % p : ℕ) : ℤ) ((j₀ % p : ℕ) : ℤ) ∨
    ¬ (p : ℤ) ∣
        evalBivar (MvPolynomial.pderiv 1 f) ((i₀ % p : ℕ) : ℤ) ((j₀ % p : ℕ) : ℤ) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2 : ¬ (p : ℤ) ∣ 2 := two_not_dvd_of_prime_gt_two hp2
  rw [evalBivar_pderiv_zero_of_totalDegree_le_two f hdeg,
    evalBivar_pderiv_one_of_totalDegree_le_two f hdeg]
  rcases hex with ⟨ha₂₀, ha₁₁, ha₁₀, _, _⟩ | ⟨ha₂₀, ha₁₁, ha₁₀, ha₀₂, ha₀₁⟩ |
      ⟨ha₂₀, ha₁₁, ha₁₀, _, _⟩ | ⟨_, ha₁₁, _, ha₀₂, ha₀₁⟩ | ⟨_, ha₁₁, _, ha₀₂, ha₀₁⟩
  · left
    have hi₀ : i₀ % p ≠ 0 := by
      intro hi0
      have ha₂₀_ne : coeffBivar f 2 0 ≠ 0 := fun h0 => ha₂₀ (h0 ▸ dvd_zero _)
      exact hbnd₁ ⟨ha₂₀_ne, hi0, ha₁₁, ha₁₀⟩
    have hprod : ¬ (p : ℤ) ∣ 2 * coeffBivar f 2 0 * ((i₀ % p : ℕ) : ℤ) := by
      rw [hpZ.dvd_mul, hpZ.dvd_mul]
      push Not
      exact ⟨⟨h2, ha₂₀⟩, prime_not_dvd_mod_of_ne_zero hp hi₀⟩
    intro hdvd
    have hrest : (p : ℤ) ∣ coeffBivar f 1 1 * ((j₀ % p : ℕ) : ℤ) + coeffBivar f 1 0 :=
      dvd_add (dvd_mul_of_dvd_left ha₁₁ _) ha₁₀
    simpa using hprod (by simpa using dvd_sub hdvd hrest)
  · by_cases hj₀ : j₀ % p = 0
    · right
      have hi₀ : i₀ % p ≠ 0 := fun hi0 => hne ⟨hi0, hj₀⟩
      have hprod : ¬ (p : ℤ) ∣ coeffBivar f 1 1 * ((i₀ % p : ℕ) : ℤ) := by
        rw [hpZ.dvd_mul]
        push Not
        exact ⟨ha₁₁, prime_not_dvd_mod_of_ne_zero hp hi₀⟩
      intro hdvd
      have hrest : (p : ℤ) ∣ 2 * coeffBivar f 0 2 * ((j₀ % p : ℕ) : ℤ) + coeffBivar f 0 1 :=
        dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha₀₂ 2) _) ha₀₁
      have hsub := dvd_sub hdvd hrest
      have hrew :
          2 * coeffBivar f 0 2 * ((j₀ % p : ℕ) : ℤ) +
            coeffBivar f 1 1 * ((i₀ % p : ℕ) : ℤ) + coeffBivar f 0 1 -
          (2 * coeffBivar f 0 2 * ((j₀ % p : ℕ) : ℤ) + coeffBivar f 0 1) =
          coeffBivar f 1 1 * ((i₀ % p : ℕ) : ℤ) := by ring
      rw [hrew] at hsub
      exact hprod hsub
    · left
      have hprod : ¬ (p : ℤ) ∣ coeffBivar f 1 1 * ((j₀ % p : ℕ) : ℤ) := by
        rw [hpZ.dvd_mul]
        push Not
        exact ⟨ha₁₁, prime_not_dvd_mod_of_ne_zero hp hj₀⟩
      intro hdvd
      have hrest : (p : ℤ) ∣ 2 * coeffBivar f 2 0 * ((i₀ % p : ℕ) : ℤ) + coeffBivar f 1 0 :=
        dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha₂₀ 2) _) ha₁₀
      have hsub := dvd_sub hdvd hrest
      have hrew :
          2 * coeffBivar f 2 0 * ((i₀ % p : ℕ) : ℤ) +
            coeffBivar f 1 1 * ((j₀ % p : ℕ) : ℤ) + coeffBivar f 1 0 -
          (2 * coeffBivar f 2 0 * ((i₀ % p : ℕ) : ℤ) + coeffBivar f 1 0) =
          coeffBivar f 1 1 * ((j₀ % p : ℕ) : ℤ) := by ring
      rw [hrew] at hsub
      exact hprod hsub
  · left
    intro hdvd
    have hrest :
        (p : ℤ) ∣
          2 * coeffBivar f 2 0 * ((i₀ % p : ℕ) : ℤ) +
            coeffBivar f 1 1 * ((j₀ % p : ℕ) : ℤ) :=
      dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha₂₀ 2) _)
        (dvd_mul_of_dvd_left ha₁₁ _)
    have hsub := dvd_sub hdvd hrest
    have hrew :
        2 * coeffBivar f 2 0 * ((i₀ % p : ℕ) : ℤ) +
          coeffBivar f 1 1 * ((j₀ % p : ℕ) : ℤ) + coeffBivar f 1 0 -
        (2 * coeffBivar f 2 0 * ((i₀ % p : ℕ) : ℤ) +
          coeffBivar f 1 1 * ((j₀ % p : ℕ) : ℤ)) =
        coeffBivar f 1 0 := by ring
    rw [hrew] at hsub
    exact ha₁₀ hsub
  · right
    have hj₀ : j₀ % p ≠ 0 := by
      intro hj0
      have ha₀₂_ne : coeffBivar f 0 2 ≠ 0 := fun h0 => ha₀₂ (h0 ▸ dvd_zero _)
      exact hbnd₂ ⟨ha₀₂_ne, hj0, ha₁₁, ha₀₁⟩
    have hprod : ¬ (p : ℤ) ∣ 2 * coeffBivar f 0 2 * ((j₀ % p : ℕ) : ℤ) := by
      rw [hpZ.dvd_mul, hpZ.dvd_mul]
      push Not
      exact ⟨⟨h2, ha₀₂⟩, prime_not_dvd_mod_of_ne_zero hp hj₀⟩
    intro hdvd
    have hrest : (p : ℤ) ∣ coeffBivar f 1 1 * ((i₀ % p : ℕ) : ℤ) + coeffBivar f 0 1 :=
      dvd_add (dvd_mul_of_dvd_left ha₁₁ _) ha₀₁
    simpa using hprod (by simpa using dvd_sub hdvd hrest)
  · right
    intro hdvd
    have hrest :
        (p : ℤ) ∣
          2 * coeffBivar f 0 2 * ((j₀ % p : ℕ) : ℤ) +
            coeffBivar f 1 1 * ((i₀ % p : ℕ) : ℤ) :=
      dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha₀₂ 2) _)
        (dvd_mul_of_dvd_left ha₁₁ _)
    have hsub := dvd_sub hdvd hrest
    have hrew :
        2 * coeffBivar f 0 2 * ((j₀ % p : ℕ) : ℤ) +
          coeffBivar f 1 1 * ((i₀ % p : ℕ) : ℤ) + coeffBivar f 0 1 -
        (2 * coeffBivar f 0 2 * ((j₀ % p : ℕ) : ℤ) +
          coeffBivar f 1 1 * ((i₀ % p : ℕ) : ℤ)) =
        coeffBivar f 0 1 := by ring
    rw [hrew] at hsub
    exact ha₀₁ hsub

/-- Case 3 (`main.tex:200`): when $(i_0, j_0) \neq (0, 0)$, $p > 2$, and $p$ fails to divide
exactly one of $a_{20}, a_{11}, a_{10}, a_{02}, a_{01}$ (excluding the boundary subcases
$a_{20} \not\equiv 0$ with $i_0 = 0$ and $a_{02} \not\equiv 0$ with $j_0 = 0$), the child-label
trichotomy holds at level $k + 1$. -/
theorem degTwo_case_three (f : MvPolynomial (Fin 2) ℤ) (hdeg : f.totalDegree ≤ 2)
    {p k : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hk : 1 ≤ k)
    (v : ValuationNode f p k) (hv : nodeLabel f v = .star)
    (hne : ¬ ((v.fst : ℕ) % p = 0 ∧ (v.snd : ℕ) % p = 0))
    (hex : ExactlyOneNonDvd p (coeffBivar f 2 0) (coeffBivar f 1 1)
      (coeffBivar f 1 0) (coeffBivar f 0 2) (coeffBivar f 0 1))
    (hbnd₁ : ¬ (coeffBivar f 2 0 ≠ 0 ∧ (v.fst : ℕ) % p = 0 ∧ (p : ℤ) ∣ coeffBivar f 1 1 ∧
      (p : ℤ) ∣ coeffBivar f 1 0))
    (hbnd₂ : ¬ (coeffBivar f 0 2 ≠ 0 ∧ (v.snd : ℕ) % p = 0 ∧ (p : ℤ) ∣ coeffBivar f 1 1 ∧
      (p : ℤ) ∣ coeffBivar f 0 1)) :
    (∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .star) ∨
    (∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .terminal k) ∨
    ((Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .star)).card = p ∧
     (Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .terminal k)).card = p ^ 2 - p) := by
  have hpderiv := pderiv_not_dvd_of_exactlyOneNonDvd f hdeg hp hp2
    (v.fst : ℕ) (v.snd : ℕ) hne hex hbnd₁ hbnd₂
  obtain ⟨α, hα0⟩ := (nodeLabel_eq_star_iff hk v).mp hv
  have hα : evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ) = α * (p : ℤ) ^ k :=
    hα0.trans (mul_comm _ _)
  rcases hpderiv with _ | _ <;>
    exact trichotomy_of_child_star_congruence hp hk v hv α
      (evalBivar (MvPolynomial.pderiv 0 f)
        (((v.fst : ℕ) % p : ℕ) : ℤ) (((v.snd : ℕ) % p : ℕ) : ℤ))
      (evalBivar (MvPolynomial.pderiv 1 f)
        (((v.fst : ℕ) % p : ℕ) : ℤ) (((v.snd : ℕ) % p : ℕ) : ℤ))
      (fun ij => childNode_label_star_iff_pderiv hk v hv hα ij)

/-- Child-label trichotomy at level $k + 1$ for any bivariate integer polynomial $f$ of total
degree at most $2$ and any prime $p > 2$ (`\label{theorem 3.1}`, `main.tex:170-177`). -/
theorem theorem_3_1 (f : MvPolynomial (Fin 2) ℤ) (hdeg : f.totalDegree ≤ 2)
    {p k : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hk : 1 ≤ k)
    (v : ValuationNode f p k) (hv : nodeLabel f v = .star) :
    (∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .star) ∨
    (∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .terminal k) ∨
    ((Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .star)).card = p ∧
     (Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .terminal k)).card = p ^ 2 - p) := by
  by_cases hzero : (v.fst : ℕ) % p = 0 ∧ (v.snd : ℕ) % p = 0
  · exact degTwo_case_one f hdeg hp hk v hv hzero.1 hzero.2
  · by_cases hall :
        (p : ℤ) ∣ coeffBivar f 2 0 ∧ (p : ℤ) ∣ coeffBivar f 1 1 ∧
        (p : ℤ) ∣ coeffBivar f 1 0 ∧ (p : ℤ) ∣ coeffBivar f 0 2 ∧
        (p : ℤ) ∣ coeffBivar f 0 1
    · rcases hall with ⟨ha₂₀, ha₁₁, ha₁₀, ha₀₂, ha₀₁⟩
      rcases degTwo_case_two f hdeg hk v hv ha₂₀ ha₁₁ ha₁₀ ha₀₂ ha₀₁ with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · by_cases hex :
          ExactlyOneNonDvd p (coeffBivar f 2 0) (coeffBivar f 1 1)
            (coeffBivar f 1 0) (coeffBivar f 0 2) (coeffBivar f 0 1)
      · by_cases hbnd₁ :
            coeffBivar f 2 0 ≠ 0 ∧ (v.fst : ℕ) % p = 0 ∧ (p : ℤ) ∣ coeffBivar f 1 1 ∧
            (p : ℤ) ∣ coeffBivar f 1 0
        · exact childNode_label_trichotomy_of_pderiv hp hk v hv
        · by_cases hbnd₂ :
              coeffBivar f 0 2 ≠ 0 ∧ (v.snd : ℕ) % p = 0 ∧ (p : ℤ) ∣ coeffBivar f 1 1 ∧
              (p : ℤ) ∣ coeffBivar f 0 1
          · exact childNode_label_trichotomy_of_pderiv hp hk v hv
          · exact degTwo_case_three f hdeg hp hp2 hk v hv hzero hex hbnd₁ hbnd₂
      · exact childNode_label_trichotomy_of_pderiv hp hk v hv

/-- Specialization of the degree-$2$ child-label trichotomy to bivariate polynomials of exact
total degree $2$ (`\label{theorem 3.1}`, `main.tex:170-177`). -/
theorem theorem_3_1_eq_two (f : MvPolynomial (Fin 2) ℤ) (hdeg : f.totalDegree = 2)
    {p k : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hk : 1 ≤ k)
    (v : ValuationNode f p k) (hv : nodeLabel f v = .star) :
    (∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .star) ∨
    (∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .terminal k) ∨
    ((Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .star)).card = p ∧
     (Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .terminal k)).card = p ^ 2 - p) :=
  theorem_3_1 f (le_of_eq hdeg) hp hp2 hk v hv

/-! ### Non-Vacuity Witnesses ($p = 3$, $k = 1$, $\deg(f) = 2$) -/

private noncomputable def witnessAllStarPoly : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.C 3 * MvPolynomial.X 1 ^ 2

private theorem witnessAllStarPoly_totalDegree :
    witnessAllStarPoly.totalDegree = 2 := by
  apply le_antisymm
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X_pow]
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow]
  · have hmem : Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 0 ∈ witnessAllStarPoly.support := by
      rw [MvPolynomial.mem_support_iff]
      change coeffBivar witnessAllStarPoly 2 0 ≠ 0
      simp only [witnessAllStarPoly, coeffBivar_add, coeffBivar_C_mul, coeffBivar_X_zero_sq,
        coeffBivar_X_one_sq]
      norm_num
    have hle := MvPolynomial.le_totalDegree hmem
    rwa [finsupp_fin2_sum_eq] at hle

/-- Non-vacuity check (outcome 1): $f(X_0, X_1) = X_0^2 + 3 X_1^2$ has total degree $2$, and at
$p = 3$, $k = 1$, $v = (0, 0)$, all $9$ children at level $2$ are labelled `*`. -/
theorem nonvacuity_degTwo_all_star :
    ∃ (f : MvPolynomial (Fin 2) ℤ) (v : ValuationNode f 3 1) (hv : nodeLabel f v = .star),
      f.totalDegree = 2 ∧
      ∀ ij : Fin 3 × Fin 3, nodeLabel f (childNode v hv ij) = .star := by
  let v := ValuationNode.levelOne witnessAllStarPoly 3 ⟨0, by decide⟩ ⟨0, by decide⟩
  have hv : nodeLabel witnessAllStarPoly v = .star := by
    rw [nodeLabel_eq_star_iff (by decide)]
    simp [v, evalBivar_def, witnessAllStarPoly]
  refine ⟨witnessAllStarPoly, v, hv, witnessAllStarPoly_totalDegree, ?_⟩
  intro ij
  rw [nodeLabel_eq_star_iff (by decide)]
  simp only [childNode_fst_val, childNode_snd_val, v, ValuationNode.levelOne_fst_val,
    ValuationNode.levelOne_snd_val, evalBivar_def, witnessAllStarPoly, map_add, map_mul, map_pow,
    MvPolynomial.eval_X, MvPolynomial.eval_C, bivarVec_zero, bivarVec_one, Nat.cast_mul,
    Nat.cast_pow, zero_add]
  refine ⟨((ij.1 : ℕ) : ℤ) ^ 2 + 3 * ((ij.2 : ℕ) : ℤ) ^ 2, ?_⟩
  ring

private noncomputable def witnessAllTermPoly : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.C 3 * MvPolynomial.X 1 ^ 2 + MvPolynomial.C 3

private theorem witnessAllTermPoly_totalDegree :
    witnessAllTermPoly.totalDegree = 2 := by
  apply le_antisymm
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_of_eq witnessAllStarPoly_totalDegree
    · rw [MvPolynomial.totalDegree_C]
      decide
  · have hmem : Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 0 ∈ witnessAllTermPoly.support := by
      rw [MvPolynomial.mem_support_iff]
      change coeffBivar witnessAllTermPoly 2 0 ≠ 0
      simp only [witnessAllTermPoly, coeffBivar_add, coeffBivar_C, coeffBivar_C_mul,
        coeffBivar_X_zero_sq, coeffBivar_X_one_sq]
      norm_num
    have hle := MvPolynomial.le_totalDegree hmem
    rwa [finsupp_fin2_sum_eq] at hle

/-- Non-vacuity check (outcome 2): $f(X_0, X_1) = X_0^2 + 3 X_1^2 + 3$ has total degree $2$, and at
$p = 3$, $k = 1$, $v = (0, 0)$, all $9$ children at level $2$ are labelled `terminal 1`. -/
theorem nonvacuity_degTwo_all_terminal :
    ∃ (f : MvPolynomial (Fin 2) ℤ) (v : ValuationNode f 3 1) (hv : nodeLabel f v = .star),
      f.totalDegree = 2 ∧
      ∀ ij : Fin 3 × Fin 3, nodeLabel f (childNode v hv ij) = .terminal 1 := by
  let v := ValuationNode.levelOne witnessAllTermPoly 3 ⟨0, by decide⟩ ⟨0, by decide⟩
  have hv : nodeLabel witnessAllTermPoly v = .star := by
    rw [nodeLabel_eq_star_iff (by decide)]
    simp [v, evalBivar_def, witnessAllTermPoly]
  refine ⟨witnessAllTermPoly, v, hv, witnessAllTermPoly_totalDegree, ?_⟩
  intro ij
  have hterm := nodeLabel_eq_terminal_iff (by decide : 1 ≤ 1 + 1) (childNode v hv ij)
  rw [hterm]
  simp only [childNode_fst_val, childNode_snd_val, v, ValuationNode.levelOne_fst_val,
    ValuationNode.levelOne_snd_val, evalBivar_def, witnessAllTermPoly, map_add, map_mul, map_pow,
    MvPolynomial.eval_X, MvPolynomial.eval_C, bivarVec_zero, bivarVec_one, Nat.cast_mul,
    Nat.cast_pow, zero_add]
  intro hdvd
  have hmult :
      (3 : ℤ) ^ (1 + 1) ∣
        ((3 : ℤ) ^ 1 * ((ij.1 : ℕ) : ℤ)) ^ 2 +
          3 * ((3 : ℤ) ^ 1 * ((ij.2 : ℕ) : ℤ)) ^ 2 := by
    refine ⟨((ij.1 : ℕ) : ℤ) ^ 2 + 3 * ((ij.2 : ℕ) : ℤ) ^ 2, ?_⟩
    ring
  have hthree : (3 : ℤ) ^ (1 + 1) ∣ 3 := (dvd_add_right hmult).mp hdvd
  have hle : (9 : ℤ) ≤ 3 := Int.le_of_dvd (by decide) hthree
  omega

private noncomputable def witnessMixedPoly : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2

private theorem witnessMixedPoly_totalDegree :
    witnessMixedPoly.totalDegree = 2 := by
  apply le_antisymm
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_X_pow]
      · rw [MvPolynomial.totalDegree_X]
        decide
    · rw [MvPolynomial.totalDegree_X_pow]
  · have hmem : Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 0 ∈ witnessMixedPoly.support := by
      rw [MvPolynomial.mem_support_iff]
      change coeffBivar witnessMixedPoly 2 0 ≠ 0
      simp [witnessMixedPoly]
    have hle := MvPolynomial.le_totalDegree hmem
    rwa [finsupp_fin2_sum_eq] at hle

/-- Non-vacuity check (outcome 3): $f(X_0, X_1) = X_0^2 + X_0 + X_1^2$ has total degree $2$, and
at $p = 3$, $k = 1$, $v = (0, 0)$, exactly $3$ children at level $2$ are labelled `*` and $6$
are labelled `terminal 1`. -/
theorem nonvacuity_degTwo_mixed :
    ∃ (f : MvPolynomial (Fin 2) ℤ) (v : ValuationNode f 3 1) (hv : nodeLabel f v = .star),
      f.totalDegree = 2 ∧
      (Finset.univ.filter (fun ij : Fin 3 × Fin 3 =>
        nodeLabel f (childNode v hv ij) = .star)).card = 3 ∧
      (Finset.univ.filter (fun ij : Fin 3 × Fin 3 =>
        nodeLabel f (childNode v hv ij) = .terminal 1)).card = 6 := by
  let v := ValuationNode.levelOne witnessMixedPoly 3 ⟨0, by decide⟩ ⟨0, by decide⟩
  have hv : nodeLabel witnessMixedPoly v = .star := by
    rw [nodeLabel_eq_star_iff (by decide)]
    simp [v, evalBivar_def, witnessMixedPoly]
  refine ⟨witnessMixedPoly, v, hv, witnessMixedPoly_totalDegree, ?_⟩
  rcases theorem_3_1_eq_two witnessMixedPoly witnessMixedPoly_totalDegree
      (by decide : Nat.Prime 3) (by decide : 2 < 3) (by decide : 1 ≤ 1) v hv with
    hall | hnone | ⟨hsat, hnsat⟩
  · exfalso
    have h1 := hall (⟨1, by decide⟩, ⟨0, by decide⟩)
    rw [nodeLabel_eq_star_iff (by decide)] at h1
    simp [v, evalBivar_def, witnessMixedPoly] at h1
  · exfalso
    have h0 := hnone (⟨0, by decide⟩, ⟨0, by decide⟩)
    have hterm := nodeLabel_eq_terminal_iff (by decide : 1 ≤ 1 + 1)
      (childNode v hv (⟨0, by decide⟩, ⟨0, by decide⟩))
    rw [hterm] at h0
    apply h0
    simp [v, evalBivar_def, witnessMixedPoly]
  · exact ⟨hsat, by simpa using hnsat⟩

end Papers.arxiv_2407_07103
