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

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2407_07103.ValuationTree

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Related Work on Univariate and Bivariate $p$-adic Valuation Trees

Formalization of Section 2 of Shubham, *The $p$-adic valuation of the general degree-$2$ and
degree-$3$ polynomial in $2$ variables* (`arXiv:2407.07103v2`).

## Main declarations

* `Papers.arxiv_2407_07103.exampleTwoOnePoly`: the polynomial $x^2 + 5 \in \mathbb{Z}[X]$,
  together with the structure of its $2$-adic valuation tree (`exampleTwoOne_root_not_terminal`,
  `exampleTwoOne_levelOne_zero_terminal`, `exampleTwoOne_levelOne_one_terminal`).
* `Papers.arxiv_2407_07103.theoremTwoOnePoly`: the polynomial $x^2 + 7 \in \mathbb{Z}[X]$,
  together with the exact splitting behavior of its $2$-adic valuation tree at levels $0$, $1$,
  and $k \ge 2$ (`theoremTwoOne_splitting`).
* `Papers.arxiv_2407_07103.IsTerminalStirlingTwoAdic` and
  `Papers.arxiv_2407_07103.StirlingTwoAdicTreeConjecture`: the Amdeberhan--Manna--Moll
  conjecture on the $2$-adic valuation tree of Stirling numbers of the second kind $S(n, k)$,
  plus the unconditional valuation formulas for $k = 1, 2, 3, 4$.
* `Papers.arxiv_2407_07103.exampleTwoTwoPoly`: the bivariate polynomial
  $x^2 + y^2 + xy + x + y + 1 \in \mathbb{Z}[X_0, X_1]$, its $2$-adic valuation tree,
  closed-form valuation formula (`exampleTwoTwo_padicValInt`), and absence of an infinite branch
  (`exampleTwoTwo_hasClosedForm`).

## Source correspondence

* Example 2.1 (`\label{example: zero}`, `main.tex:79-91`, Figure 1 `\label{fig:1}`):
  `exampleTwoOnePoly`, `exampleTwoOne_root_not_terminal`,
  `exampleTwoOne_levelOne_zero_terminal`, `exampleTwoOne_levelOne_one_terminal`.
* Theorem 2.1 (`main.tex:91-93`, Byrnes et al. 2019): `theoremTwoOnePoly`,
  `theoremTwoOne_splitting`.
* Stirling formulas and Conjecture 2.1 (`main.tex:98-125`, Amdeberhan--Manna--Moll 2008):
  `padicValNat_stirlingSecond_one`, `padicValNat_stirlingSecond_two`,
  `padicValNat_stirlingSecond_three`, `padicValNat_stirlingSecond_four`,
  `IsTerminalStirlingTwoAdic`, `StirlingTwoAdicTreeConjecture`.
* Example 2.2 (`main.tex:140-167`, Figure 2 `\label{fig:2}`): `exampleTwoTwoPoly`,
  `exampleTwoTwo_levelOne_zero_zero`, `exampleTwoTwo_levelOne_zero_one`,
  `exampleTwoTwo_levelOne_one_zero`, `exampleTwoTwo_levelOne_one_one`,
  `exampleTwoTwo_levelTwo_children`, `exampleTwoTwo_padicValInt`,
  `exampleTwoTwo_hasClosedForm`.
-/

public section

namespace Papers.arxiv_2407_07103

/-! ### Elementary $2$-adic Valuation and Parity Helpers -/

private theorem two_dvd_or_odd (x : ℤ) :
    (2 : ℤ) ∣ x ∨ ∃ a : ℤ, x = 2 * a + 1 := by
  rcases Int.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact Or.inl ⟨a, by ring⟩
  · exact Or.inr ⟨a, rfl⟩

private theorem not_two_dvd_two_mul_add_one (a : ℤ) : ¬ (2 : ℤ) ∣ 2 * a + 1 := by
  rintro ⟨c, hc⟩
  omega

private theorem two_dvd_mul_add_one_int (n : ℤ) : (2 : ℤ) ∣ n * (n + 1) := by
  rcases two_dvd_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private theorem padicValInt_two_eq_zero_of_not_dvd {z : ℤ} (hz : ¬ (2 : ℤ) ∣ z) :
    padicValInt 2 z = 0 := by
  apply padicValInt_eq_of_pow_dvd_of_not_pow_succ_dvd Nat.prime_two
  · simp
  · simpa using hz

private theorem padicValInt_two_eq_one_of_two_mul_odd {m : ℤ} (hm : ¬ (2 : ℤ) ∣ m) :
    padicValInt 2 (2 * m) = 1 := by
  apply padicValInt_eq_of_pow_dvd_of_not_pow_succ_dvd Nat.prime_two
  · exact ⟨m, by ring⟩
  · rintro ⟨c, hc⟩
    norm_num at hc
    apply hm
    exact ⟨c, by omega⟩

private theorem le_padicValInt_two_of_pow_dvd {k : ℕ} {z : ℤ} (hz : z ≠ 0)
    (hdvd : (2 : ℤ) ^ k ∣ z) : k ≤ padicValInt 2 z := by
  by_contra! hlt
  have hle : padicValInt 2 z + 1 ≤ k := by omega
  have hpow : (2 : ℤ) ^ (padicValInt 2 z + 1) ∣ z :=
    dvd_trans (pow_dvd_pow (2 : ℤ) hle) hdvd
  exact not_pow_succ_padicValInt_dvd Nat.prime_two hz hpow

/-! ### Example 2.1: The $2$-adic Valuation Tree of $x^2 + 5$ -/

/-- The univariate polynomial $f(x) = x^2 + 5 \in \mathbb{Z}[X]$ (Example 2.1, `main.tex:79`). -/
@[expose] noncomputable def exampleTwoOnePoly : Polynomial ℤ :=
  Polynomial.X ^ 2 + Polynomial.C 5

theorem exampleTwoOnePoly_def :
    exampleTwoOnePoly = Polynomial.X ^ 2 + Polynomial.C 5 :=
  rfl

@[simp]
theorem exampleTwoOnePoly_eval (x : ℤ) :
    exampleTwoOnePoly.eval x = x ^ 2 + 5 := by
  simp [exampleTwoOnePoly]

/-- On the even residue class $C_{1, 0}$, $\nu_2((2i)^2 + 5) = 0$ for every $i \in \mathbb{N}$. -/
theorem exampleTwoOne_levelOne_zero_val (i : ℕ) :
    padicValInt 2 (exampleTwoOnePoly.eval ((2 * i : ℕ) : ℤ)) = 0 := by
  rw [exampleTwoOnePoly_eval]
  push_cast
  have hrew : ((2 : ℤ) * (i : ℤ)) ^ 2 + 5 = 2 * (2 * (i : ℤ) ^ 2 + 2) + 1 := by ring
  rw [hrew]
  exact padicValInt_two_eq_zero_of_not_dvd (not_two_dvd_two_mul_add_one _)

/-- The residue class $C_{1, 0}$ is terminal for $x^2 + 5$ (Example 2.1, `main.tex:80`). -/
theorem exampleTwoOne_levelOne_zero_terminal :
    IsTerminalUnivTwoAdic exampleTwoOnePoly 1 0 := by
  intro i₁ i₂
  simp only [pow_one, add_zero]
  rw [exampleTwoOne_levelOne_zero_val i₁, exampleTwoOne_levelOne_zero_val i₂]

/-- On the odd residue class $C_{1, 1}$, $\nu_2((2i + 1)^2 + 5) = 1$ for every
$i \in \mathbb{N}$. -/
theorem exampleTwoOne_levelOne_one_val (i : ℕ) :
    padicValInt 2 (exampleTwoOnePoly.eval ((2 * i + 1 : ℕ) : ℤ)) = 1 := by
  rw [exampleTwoOnePoly_eval]
  push_cast
  have hrew :
      ((2 : ℤ) * (i : ℤ) + 1) ^ 2 + 5 = 2 * (2 * ((i : ℤ) ^ 2 + (i : ℤ) + 1) + 1) := by
    ring
  rw [hrew]
  exact padicValInt_two_eq_one_of_two_mul_odd (not_two_dvd_two_mul_add_one _)

/-- The residue class $C_{1, 1}$ is terminal for $x^2 + 5$ (Example 2.1, `main.tex:80`). -/
theorem exampleTwoOne_levelOne_one_terminal :
    IsTerminalUnivTwoAdic exampleTwoOnePoly 1 1 := by
  intro i₁ i₂
  simp only [pow_one]
  rw [exampleTwoOne_levelOne_one_val i₁, exampleTwoOne_levelOne_one_val i₂]

/-- The root class $C_{0, 0} = \mathbb{N}$ is non-terminal for $x^2 + 5$, since
$\nu_2(1^2 + 5) = 1 \ne 0 = \nu_2(2^2 + 5)$ (Example 2.1, `main.tex:80`). -/
theorem exampleTwoOne_root_not_terminal :
    ¬ IsTerminalUnivTwoAdic exampleTwoOnePoly 0 0 := by
  intro hterm
  have h12 := hterm 1 2
  simp only [pow_zero, one_mul, add_zero] at h12
  have hv1 : padicValInt 2 (exampleTwoOnePoly.eval ((1 : ℕ) : ℤ)) = 1 :=
    exampleTwoOne_levelOne_one_val 0
  have hv2 : padicValInt 2 (exampleTwoOnePoly.eval ((2 : ℕ) : ℤ)) = 0 :=
    exampleTwoOne_levelOne_zero_val 1
  omega

/-! ### Theorem 2.1: Splitting Structure of the $2$-adic Valuation Tree of $n^2 + 7$ -/

/-- The univariate polynomial $f(x) = x^2 + 7 \in \mathbb{Z}[X]$ (Theorem 2.1, `main.tex:92`). -/
@[expose] noncomputable def theoremTwoOnePoly : Polynomial ℤ :=
  Polynomial.X ^ 2 + Polynomial.C 7

theorem theoremTwoOnePoly_def :
    theoremTwoOnePoly = Polynomial.X ^ 2 + Polynomial.C 7 :=
  rfl

@[simp]
theorem theoremTwoOnePoly_eval (x : ℤ) :
    theoremTwoOnePoly.eval x = x ^ 2 + 7 := by
  simp [theoremTwoOnePoly]

/-- On $C_{1, 0}$, $\nu_2((2i)^2 + 7) = 0$ for every $i \in \mathbb{N}$. -/
theorem theoremTwoOne_levelOne_zero_val (i : ℕ) :
    padicValInt 2 (theoremTwoOnePoly.eval ((2 * i : ℕ) : ℤ)) = 0 := by
  rw [theoremTwoOnePoly_eval]
  push_cast
  have hrew : ((2 : ℤ) * (i : ℤ)) ^ 2 + 7 = 2 * (2 * (i : ℤ) ^ 2 + 3) + 1 := by ring
  rw [hrew]
  exact padicValInt_two_eq_zero_of_not_dvd (not_two_dvd_two_mul_add_one _)

/-- The class $C_{1, 0}$ is terminal for $n^2 + 7$ with constant valuation $0$. -/
theorem theoremTwoOne_levelOne_zero_terminal :
    IsTerminalUnivTwoAdic theoremTwoOnePoly 1 0 := by
  intro i₁ i₂
  simp only [pow_one, add_zero]
  rw [theoremTwoOne_levelOne_zero_val i₁, theoremTwoOne_levelOne_zero_val i₂]

/-- On $C_{1, 1}$, $\nu_2((2i + 1)^2 + 7) \ge 3$ for every $i \in \mathbb{N}$. -/
theorem theoremTwoOne_levelOne_one_ge_three (i : ℕ) :
    3 ≤ padicValInt 2 (theoremTwoOnePoly.eval ((2 * i + 1 : ℕ) : ℤ)) := by
  rw [theoremTwoOnePoly_eval]
  push_cast
  obtain ⟨m, hm⟩ := two_dvd_mul_add_one_int (i : ℤ)
  have hdvd : (2 : ℤ) ^ 3 ∣ ((2 : ℤ) * (i : ℤ) + 1) ^ 2 + 7 := by
    refine ⟨m + 1, ?_⟩
    calc ((2 : ℤ) * (i : ℤ) + 1) ^ 2 + 7
        = 4 * ((i : ℤ) * ((i : ℤ) + 1)) + 8 := by ring
      _ = 4 * (2 * m) + 8 := by rw [hm]
      _ = (2 : ℤ) ^ 3 * (m + 1) := by ring
  exact le_padicValInt_two_of_pow_dvd (by positivity) hdvd

/-- The class $C_{1, 1}$ is non-terminal for $n^2 + 7$, since $\nu_2(1^2 + 7) = 3 \ne 4 =
\nu_2(3^2 + 7)$. -/
theorem theoremTwoOne_levelOne_one_not_terminal :
    ¬ IsTerminalUnivTwoAdic theoremTwoOnePoly 1 1 := by
  intro hterm
  have h01 := hterm 0 1
  simp only [pow_one, mul_zero, zero_add, mul_one, theoremTwoOnePoly_eval, Nat.cast_one] at h01
  norm_num at h01
  have hv0 : padicValInt 2 ((1 : ℤ) ^ 2 + 7) = 3 := by
    apply padicValInt_eq_of_pow_dvd_of_not_pow_succ_dvd Nat.prime_two <;> norm_num
  have hv1 : padicValInt 2 ((3 : ℤ) ^ 2 + 7) = 4 := by
    apply padicValInt_eq_of_pow_dvd_of_not_pow_succ_dvd Nat.prime_two <;> norm_num
  norm_num at hv0 hv1
  omega

/-- The root class $C_{0, 0}$ is non-terminal for $n^2 + 7$. -/
theorem theoremTwoOne_root_not_terminal :
    ¬ IsTerminalUnivTwoAdic theoremTwoOnePoly 0 0 := by
  intro hterm
  have h01 := hterm 0 1
  simp only [pow_zero, mul_zero, add_zero, mul_one, theoremTwoOnePoly_eval, Nat.cast_zero,
    Nat.cast_one] at h01
  have hv0 : padicValInt 2 ((0 : ℤ) ^ 2 + 7) = 0 := by
    apply padicValInt_eq_of_pow_dvd_of_not_pow_succ_dvd Nat.prime_two <;> norm_num
  have hv1 : padicValInt 2 ((1 : ℤ) ^ 2 + 7) = 3 := by
    apply padicValInt_eq_of_pow_dvd_of_not_pow_succ_dvd Nat.prime_two <;> norm_num
  omega

/-- On $C_{2, 1}$, $\nu_2((4i + 1)^2 + 7) \ge 3$ for every $i \in \mathbb{N}$. -/
theorem theoremTwoOne_levelTwo_one_ge_three (i : ℕ) :
    3 ≤ padicValInt 2 (theoremTwoOnePoly.eval ((4 * i + 1 : ℕ) : ℤ)) := by
  have h := theoremTwoOne_levelOne_one_ge_three (2 * i)
  have heq : 2 * (2 * i) + 1 = 4 * i + 1 := by omega
  rwa [heq] at h

/-- The level-$2$ class $C_{2, 1}$ is non-terminal for $n^2 + 7$. -/
theorem theoremTwoOne_levelTwo_one_not_terminal :
    ¬ IsTerminalUnivTwoAdic theoremTwoOnePoly 2 1 := by
  intro hterm
  have h01 := hterm 0 1
  simp only [mul_zero, zero_add, mul_one, theoremTwoOnePoly_eval, Nat.cast_one] at h01
  norm_num at h01
  have hv0 : padicValInt 2 ((1 : ℤ) ^ 2 + 7) = 3 := by
    apply padicValInt_eq_of_pow_dvd_of_not_pow_succ_dvd Nat.prime_two <;> norm_num
  have hv1 : padicValInt 2 ((5 : ℤ) ^ 2 + 7) = 5 := by
    apply padicValInt_eq_of_pow_dvd_of_not_pow_succ_dvd Nat.prime_two <;> norm_num
  norm_num at hv0 hv1
  omega

/-- On $C_{2, 3}$, $\nu_2((4i + 3)^2 + 7) \ge 3$ for every $i \in \mathbb{N}$. -/
theorem theoremTwoOne_levelTwo_three_ge_three (i : ℕ) :
    3 ≤ padicValInt 2 (theoremTwoOnePoly.eval ((4 * i + 3 : ℕ) : ℤ)) := by
  have h := theoremTwoOne_levelOne_one_ge_three (2 * i + 1)
  have heq : 2 * (2 * i + 1) + 1 = 4 * i + 3 := by omega
  rwa [heq] at h

/-- The level-$2$ class $C_{2, 3}$ is non-terminal for $n^2 + 7$. -/
theorem theoremTwoOne_levelTwo_three_not_terminal :
    ¬ IsTerminalUnivTwoAdic theoremTwoOnePoly 2 3 := by
  intro hterm
  have h01 := hterm 0 1
  simp only [mul_zero, zero_add, mul_one, theoremTwoOnePoly_eval, Nat.cast_ofNat] at h01
  norm_num at h01
  have hv0 : padicValInt 2 ((3 : ℤ) ^ 2 + 7) = 4 := by
    apply padicValInt_eq_of_pow_dvd_of_not_pow_succ_dvd Nat.prime_two <;> norm_num
  have hv1 : padicValInt 2 ((7 : ℤ) ^ 2 + 7) = 3 := by
    apply padicValInt_eq_of_pow_dvd_of_not_pow_succ_dvd Nat.prime_two <;> norm_num
  norm_num at hv0 hv1
  omega

private theorem theoremTwoOne_odd_of_not_terminal {k j : ℕ} (hk : 2 ≤ k)
    (hnt : ¬ IsTerminalUnivTwoAdic theoremTwoOnePoly k j) :
    ¬ (2 : ℤ) ∣ (j : ℤ) := by
  intro hdvd
  apply hnt
  have hzero : ∀ i : ℕ,
      padicValInt 2 (theoremTwoOnePoly.eval ((2 ^ k * i + j : ℕ) : ℤ)) = 0 := by
    intro i
    rw [theoremTwoOnePoly_eval]
    push_cast
    apply padicValInt_two_eq_zero_of_not_dvd
    have h2k : (2 : ℤ) ∣ (2 : ℤ) ^ k := dvd_pow_self (2 : ℤ) (by omega)
    obtain ⟨a, ha⟩ := dvd_add (dvd_mul_of_dvd_left h2k (i : ℤ)) hdvd
    have hrew : ((2 : ℤ) ^ k * (i : ℤ) + (j : ℤ)) ^ 2 + 7 =
        2 * (2 * a ^ 2 + 3) + 1 := by
      rw [ha]
      ring
    rw [hrew]
    exact not_two_dvd_two_mul_add_one _
  intro i₁ i₂
  rw [hzero i₁, hzero i₂]

private theorem theoremTwoOne_pow_succ_dvd_of_not_terminal {k j : ℕ} (hk : 2 ≤ k)
    (hnt : ¬ IsTerminalUnivTwoAdic theoremTwoOnePoly k j) :
    (2 : ℤ) ^ (k + 1) ∣ (j : ℤ) ^ 2 + 7 := by
  by_contra hndvd
  apply hnt
  set v : ℕ := padicValInt 2 ((j : ℤ) ^ 2 + 7)
  have hj_pos : (0 : ℤ) < (j : ℤ) ^ 2 + 7 := by positivity
  have hj_ne : (j : ℤ) ^ 2 + 7 ≠ 0 := hj_pos.ne'
  have hv_dvd : (2 : ℤ) ^ v ∣ (j : ℤ) ^ 2 + 7 := pow_padicValInt_dvd 2 ((j : ℤ) ^ 2 + 7)
  have hv_ndvd : ¬ (2 : ℤ) ^ (v + 1) ∣ (j : ℤ) ^ 2 + 7 :=
    not_pow_succ_padicValInt_dvd Nat.prime_two hj_ne
  have hv_le : v ≤ k := by
    by_contra! hgt
    exact hndvd (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : k + 1 ≤ v)) hv_dvd)
  have hpow_le : (2 : ℤ) ^ (v + 1) ∣ (2 : ℤ) ^ (k + 1) :=
    pow_dvd_pow (2 : ℤ) (by omega)
  have hconst : ∀ i : ℕ,
      padicValInt 2 (theoremTwoOnePoly.eval ((2 ^ k * i + j : ℕ) : ℤ)) = v := by
    intro i
    rw [theoremTwoOnePoly_eval]
    push_cast
    have hdiff : (2 : ℤ) ^ (k + 1) ∣
        (((2 : ℤ) ^ k * (i : ℤ) + (j : ℤ)) ^ 2 + 7) - ((j : ℤ) ^ 2 + 7) := by
      have h2k : (2 : ℤ) ^ (k + 1) ∣ (2 : ℤ) ^ (2 * k) :=
        pow_dvd_pow (2 : ℤ) (by omega)
      have hrew :
          (((2 : ℤ) ^ k * (i : ℤ) + (j : ℤ)) ^ 2 + 7) - ((j : ℤ) ^ 2 + 7) =
            (2 : ℤ) ^ (k + 1) * ((i : ℤ) * (j : ℤ)) + (2 : ℤ) ^ (2 * k) * (i : ℤ) ^ 2 := by
        rw [pow_succ, pow_mul']
        ring
      rw [hrew]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left h2k _)
    have hdiff_v : (2 : ℤ) ^ (v + 1) ∣
        (((2 : ℤ) ^ k * (i : ℤ) + (j : ℤ)) ^ 2 + 7) - ((j : ℤ) ^ 2 + 7) :=
      dvd_trans hpow_le hdiff
    apply padicValInt_eq_of_pow_dvd_of_not_pow_succ_dvd Nat.prime_two
    · have hdiff_v0 : (2 : ℤ) ^ v ∣
          (((2 : ℤ) ^ k * (i : ℤ) + (j : ℤ)) ^ 2 + 7) - ((j : ℤ) ^ 2 + 7) :=
        dvd_trans (pow_dvd_pow (2 : ℤ) (Nat.le_succ v)) hdiff_v
      have hsum := dvd_add hdiff_v0 hv_dvd
      convert hsum using 1
      ring
    · intro hd
      apply hv_ndvd
      have hsub := dvd_sub hd hdiff_v
      convert hsub using 1
      ring
  intro i₁ i₂
  rw [hconst i₁, hconst i₂]

private theorem theoremTwoOne_child_of_odd_quot {k j : ℕ} (hk : 2 ≤ k) {q : ℤ}
    (hq : (j : ℤ) ^ 2 + 7 = (2 : ℤ) ^ (k + 1) * q) (hq_odd : ¬ (2 : ℤ) ∣ q) :
    IsTerminalUnivTwoAdic theoremTwoOnePoly (k + 1) j ∧
      ∀ i : ℕ,
        padicValInt 2 (theoremTwoOnePoly.eval ((2 ^ (k + 1) * i + j : ℕ) : ℤ)) = k + 1 := by
  have hval : ∀ i : ℕ,
      padicValInt 2 (theoremTwoOnePoly.eval ((2 ^ (k + 1) * i + j : ℕ) : ℤ)) = k + 1 := by
    intro i
    rw [theoremTwoOnePoly_eval]
    push_cast
    set m : ℤ := q + 2 * ((i : ℤ) * (j : ℤ)) + (2 : ℤ) ^ (k + 1) * (i : ℤ) ^ 2
    have hfac : ((2 : ℤ) ^ (k + 1) * (i : ℤ) + (j : ℤ)) ^ 2 + 7 =
        (2 : ℤ) ^ (k + 1) * m := by
      dsimp only [m]
      calc ((2 : ℤ) ^ (k + 1) * (i : ℤ) + (j : ℤ)) ^ 2 + 7
          = ((j : ℤ) ^ 2 + 7) +
              (2 : ℤ) ^ (k + 1) * (2 * ((i : ℤ) * (j : ℤ)) + (2 : ℤ) ^ (k + 1) * (i : ℤ) ^ 2) := by
            ring
        _ = (2 : ℤ) ^ (k + 1) *
              (q + 2 * ((i : ℤ) * (j : ℤ)) + (2 : ℤ) ^ (k + 1) * (i : ℤ) ^ 2) := by
            rw [hq]
            ring
    have hm_odd : ¬ (2 : ℤ) ∣ m := by
      intro hm_dvd
      apply hq_odd
      have h2k : (2 : ℤ) ∣ (2 : ℤ) ^ (k + 1) := dvd_pow_self (2 : ℤ) (by omega)
      have hrest : (2 : ℤ) ∣
          2 * ((i : ℤ) * (j : ℤ)) + (2 : ℤ) ^ (k + 1) * (i : ℤ) ^ 2 :=
        dvd_add (dvd_mul_right 2 _) (dvd_mul_of_dvd_left h2k _)
      have hsub := dvd_sub hm_dvd hrest
      simpa [m] using hsub
    rw [hfac]
    apply padicValInt_eq_of_pow_dvd_of_not_pow_succ_dvd Nat.prime_two
    · exact dvd_mul_right _ _
    · rw [pow_succ]
      intro hd
      exact hm_odd ((mul_dvd_mul_iff_left (pow_ne_zero (k + 1) (by norm_num))).mp hd)
  refine ⟨?_, hval⟩
  intro i₁ i₂
  rw [hval i₁, hval i₂]

private theorem theoremTwoOne_child_of_even_quot {k j : ℕ} (hk : 2 ≤ k) {q : ℤ}
    (hq : (j : ℤ) ^ 2 + 7 = (2 : ℤ) ^ (k + 1) * q) (hq_odd_j : ¬ (2 : ℤ) ∣ (j : ℤ))
    (hq_even : (2 : ℤ) ∣ q) :
    ¬ IsTerminalUnivTwoAdic theoremTwoOnePoly (k + 1) j ∧
      ∀ i : ℕ,
        k + 2 ≤ padicValInt 2 (theoremTwoOnePoly.eval ((2 ^ (k + 1) * i + j : ℕ) : ℤ)) := by
  obtain ⟨r, rfl⟩ := hq_even
  have hge : ∀ i : ℕ,
      k + 2 ≤ padicValInt 2 (theoremTwoOnePoly.eval ((2 ^ (k + 1) * i + j : ℕ) : ℤ)) := by
    intro i
    rw [theoremTwoOnePoly_eval]
    push_cast
    set n : ℤ := r + (i : ℤ) * (j : ℤ) + (2 : ℤ) ^ k * (i : ℤ) ^ 2
    have hfac : ((2 : ℤ) ^ (k + 1) * (i : ℤ) + (j : ℤ)) ^ 2 + 7 =
        (2 : ℤ) ^ (k + 2) * n := by
      dsimp only [n]
      calc ((2 : ℤ) ^ (k + 1) * (i : ℤ) + (j : ℤ)) ^ 2 + 7
          = ((j : ℤ) ^ 2 + 7) +
              (2 : ℤ) ^ (k + 2) * ((i : ℤ) * (j : ℤ) + (2 : ℤ) ^ k * (i : ℤ) ^ 2) := by
            rw [pow_succ (2 : ℤ) (k + 1), pow_succ (2 : ℤ) k]
            ring
        _ = (2 : ℤ) ^ (k + 2) * (r + (i : ℤ) * (j : ℤ) + (2 : ℤ) ^ k * (i : ℤ) ^ 2) := by
            rw [hq, pow_succ (2 : ℤ) (k + 1)]
            ring
    rw [hfac]
    apply le_padicValInt_two_of_pow_dvd
    · rw [← hfac]
      positivity
    · exact dvd_mul_right _ _
  refine ⟨?_, hge⟩
  intro hterm
  have h01 := hterm 0 1
  simp only [mul_zero, zero_add, mul_one, theoremTwoOnePoly_eval] at h01
  have h2k_dvd : (2 : ℤ) ∣ (2 : ℤ) ^ k := dvd_pow_self (2 : ℤ) (by omega)
  have hstep_odd : ¬ (2 : ℤ) ∣ ((j : ℤ) + (2 : ℤ) ^ k) := by
    intro hd
    apply hq_odd_j
    simpa using dvd_sub hd h2k_dvd
  have hf0 : ((j : ℤ) ^ 2 + 7) = (2 : ℤ) ^ (k + 2) * r := by
    rw [hq, pow_succ (2 : ℤ) (k + 1)]
    ring
  have hf1 : (((2 : ℤ) ^ (k + 1) + (j : ℤ)) ^ 2 + 7) =
      (2 : ℤ) ^ (k + 2) * (r + ((j : ℤ) + (2 : ℤ) ^ k)) := by
    calc (((2 : ℤ) ^ (k + 1) + (j : ℤ)) ^ 2 + 7)
        = ((j : ℤ) ^ 2 + 7) + (2 : ℤ) ^ (k + 2) * ((j : ℤ) + (2 : ℤ) ^ k) := by
          rw [pow_succ (2 : ℤ) (k + 1), pow_succ (2 : ℤ) k]
          ring
      _ = (2 : ℤ) ^ (k + 2) * (r + ((j : ℤ) + (2 : ℤ) ^ k)) := by
          rw [hf0]
          ring
  by_cases hr_even : (2 : ℤ) ∣ r
  · have hv0 : k + 3 ≤ padicValInt 2 ((j : ℤ) ^ 2 + 7) := by
      obtain ⟨s, rfl⟩ := hr_even
      apply le_padicValInt_two_of_pow_dvd (by positivity)
      rw [hf0, pow_succ (2 : ℤ) (k + 2)]
      exact ⟨s, by ring⟩
    have hv1 : padicValInt 2 (((2 : ℤ) ^ (k + 1) + (j : ℤ)) ^ 2 + 7) = k + 2 := by
      rw [hf1]
      apply padicValInt_eq_of_pow_dvd_of_not_pow_succ_dvd Nat.prime_two
      · exact dvd_mul_right _ _
      · rw [pow_succ]
        intro hd
        apply hstep_odd
        have hsub := dvd_sub
          ((mul_dvd_mul_iff_left (pow_ne_zero (k + 2) (by norm_num))).mp hd) hr_even
        simpa using hsub
    push_cast at h01
    omega
  · have hv0 : padicValInt 2 ((j : ℤ) ^ 2 + 7) = k + 2 := by
      rw [hf0]
      apply padicValInt_eq_of_pow_dvd_of_not_pow_succ_dvd Nat.prime_two
      · exact dvd_mul_right _ _
      · rw [pow_succ]
        intro hd
        exact hr_even ((mul_dvd_mul_iff_left (pow_ne_zero (k + 2) (by norm_num))).mp hd)
    have hv1 : k + 3 ≤ padicValInt 2 (((2 : ℤ) ^ (k + 1) + (j : ℤ)) ^ 2 + 7) := by
      rcases two_dvd_or_odd r with hrev | ⟨a, rfl⟩
      · exact absurd hrev hr_even
      rcases two_dvd_or_odd ((j : ℤ) + (2 : ℤ) ^ k) with hsev | ⟨b, hb⟩
      · exact absurd hsev hstep_odd
      have h2sum : (2 : ℤ) ∣ (2 * a + 1) + ((j : ℤ) + (2 : ℤ) ^ k) := by
        rw [hb]
        exact ⟨a + b + 1, by ring⟩
      obtain ⟨s, hs⟩ := h2sum
      apply le_padicValInt_two_of_pow_dvd (by positivity)
      rw [hf1, hs, pow_succ (2 : ℤ) (k + 2)]
      exact ⟨s, by ring⟩
    push_cast at h01
    omega

/-- **Theorem 2.1** (`main.tex:91-93`, Byrnes et al. 2019): every non-terminating node $C_{k, j}$
at level $k \ge 2$ in the $2$-adic valuation tree of $n^2 + 7$ splits into two child classes
$C_{k+1, j}$ and $C_{k+1, j + 2^k}$ at level $k + 1$, of which one is terminal with constant
$2$-adic valuation $k + 1$ and the other is non-terminal with $2$-adic valuation at least
$k + 2$. -/
theorem theoremTwoOne_splitting {k j : ℕ} (hk : 2 ≤ k) (hj : j < 2 ^ k)
    (hnt : ¬ IsTerminalUnivTwoAdic theoremTwoOnePoly k j) :
    ∃ j' j'' : ℕ,
      ((j' = j ∧ j'' = j + 2 ^ k) ∨ (j' = j + 2 ^ k ∧ j'' = j)) ∧
      j' < 2 ^ (k + 1) ∧
      j'' < 2 ^ (k + 1) ∧
      IsTerminalUnivTwoAdic theoremTwoOnePoly (k + 1) j' ∧
      (∀ i : ℕ,
        padicValInt 2 (theoremTwoOnePoly.eval ((2 ^ (k + 1) * i + j' : ℕ) : ℤ)) = k + 1) ∧
      ¬ IsTerminalUnivTwoAdic theoremTwoOnePoly (k + 1) j'' ∧
      (∀ i : ℕ,
        k + 2 ≤ padicValInt 2 (theoremTwoOnePoly.eval ((2 ^ (k + 1) * i + j'' : ℕ) : ℤ))) := by
  have hj_odd : ¬ (2 : ℤ) ∣ (j : ℤ) := theoremTwoOne_odd_of_not_terminal hk hnt
  obtain ⟨q, hq⟩ := theoremTwoOne_pow_succ_dvd_of_not_terminal hk hnt
  have h2k_dvd : (2 : ℤ) ∣ (2 : ℤ) ^ k := dvd_pow_self (2 : ℤ) (by omega)
  have hj1_odd : ¬ (2 : ℤ) ∣ ((j + 2 ^ k : ℕ) : ℤ) := by
    push_cast
    intro hd
    apply hj_odd
    simpa using dvd_sub hd h2k_dvd
  set q₁ : ℤ := q + (j : ℤ) + (2 : ℤ) ^ (k - 1)
  have hq₁ : ((j + 2 ^ k : ℕ) : ℤ) ^ 2 + 7 = (2 : ℤ) ^ (k + 1) * q₁ := by
    push_cast
    dsimp only [q₁]
    have hpow1 : (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (k - 1) = (2 : ℤ) ^ (2 * k) := by
      rw [← pow_add]
      congr 1
      omega
    calc ((j : ℤ) + (2 : ℤ) ^ k) ^ 2 + 7
        = ((j : ℤ) ^ 2 + 7) + (2 : ℤ) ^ (k + 1) * (j : ℤ) + (2 : ℤ) ^ (2 * k) := by
          rw [pow_succ, pow_mul']
          ring
      _ = (2 : ℤ) ^ (k + 1) * q + (2 : ℤ) ^ (k + 1) * (j : ℤ) +
            (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (k - 1) := by
          rw [hq, hpow1]
      _ = (2 : ℤ) ^ (k + 1) * (q + (j : ℤ) + (2 : ℤ) ^ (k - 1)) := by ring
  have hlt0 : j < 2 ^ (k + 1) := by
    calc j < 2 ^ k := hj
      _ < 2 ^ k + 2 ^ k := Nat.lt_add_of_pos_right (pow_pos (by omega) k)
      _ = 2 ^ (k + 1) := by ring
  have hlt1 : j + 2 ^ k < 2 ^ (k + 1) := by
    calc j + 2 ^ k < 2 ^ k + 2 ^ k := Nat.add_lt_add_right hj _
      _ = 2 ^ (k + 1) := by ring
  by_cases hq_even : (2 : ℤ) ∣ q
  · have hq₁_odd : ¬ (2 : ℤ) ∣ q₁ := by
      intro hd
      apply hj_odd
      have h2km1 : (2 : ℤ) ∣ (2 : ℤ) ^ (k - 1) := dvd_pow_self (2 : ℤ) (by omega)
      have hsub := dvd_sub hd (dvd_add hq_even h2km1)
      have hrew : q₁ - (q + (2 : ℤ) ^ (k - 1)) = (j : ℤ) := by
        dsimp only [q₁]
        ring
      rwa [hrew] at hsub
    obtain ⟨hterm1, hval1⟩ := theoremTwoOne_child_of_odd_quot hk hq₁ hq₁_odd
    obtain ⟨hnt0, hge0⟩ := theoremTwoOne_child_of_even_quot hk hq hj_odd hq_even
    exact ⟨j + 2 ^ k, j, Or.inr ⟨rfl, rfl⟩, hlt1, hlt0, hterm1, hval1, hnt0, hge0⟩
  · have hq₁_even : (2 : ℤ) ∣ q₁ := by
      rcases two_dvd_or_odd q with hqev | ⟨a, rfl⟩
      · exact absurd hqev hq_even
      rcases two_dvd_or_odd (j : ℤ) with hjev | ⟨b, hb⟩
      · exact absurd hjev hj_odd
      have h2km1 : (2 : ℤ) ∣ (2 : ℤ) ^ (k - 1) := dvd_pow_self (2 : ℤ) (by omega)
      have hsum : (2 : ℤ) ∣ (2 * a + 1) + (j : ℤ) := by
        rw [hb]
        exact ⟨a + b + 1, by ring⟩
      have hrew : q₁ = ((2 * a + 1) + (j : ℤ)) + (2 : ℤ) ^ (k - 1) := by
        dsimp only [q₁]
      rw [hrew]
      exact dvd_add hsum h2km1
    obtain ⟨hterm0, hval0⟩ := theoremTwoOne_child_of_odd_quot hk hq hq_even
    obtain ⟨hnt1, hge1⟩ := theoremTwoOne_child_of_even_quot hk hq₁ hj1_odd hq₁_even
    exact ⟨j, j + 2 ^ k, Or.inl ⟨rfl, rfl⟩, hlt0, hlt1, hterm0, hval0, hnt1, hge1⟩

/-! ### Stirling Numbers of the Second Kind and Conjecture 2.1 -/

private theorem padicValNat_two_eq_of_pow_dvd_of_not_pow_succ_dvd {k m : ℕ}
    (hdvd : 2 ^ k ∣ m) (hndvd : ¬ 2 ^ (k + 1) ∣ m) :
    padicValNat 2 m = k := by
  have hdvdZ : (2 : ℤ) ^ k ∣ (m : ℤ) := by exact_mod_cast hdvd
  have hndvdZ : ¬ (2 : ℤ) ^ (k + 1) ∣ (m : ℤ) := by exact_mod_cast hndvd
  have h := padicValInt_eq_of_pow_dvd_of_not_pow_succ_dvd Nat.prime_two hdvdZ hndvdZ
  rw [padicValInt.of_nat, ← Nat.padicValNat_def] at h
  exact h

private theorem padicValNat_two_eq_zero_of_not_dvd {m : ℕ} (hodd : ¬ 2 ∣ m) :
    padicValNat 2 m = 0 :=
  padicValNat_two_eq_of_pow_dvd_of_not_pow_succ_dvd (one_dvd m) (by simpa using hodd)

private theorem stirlingSecond_one_right_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Nat.stirlingSecond n 1 = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show 1 + (d + 1) = (1 + d) + 1 by omega, Nat.stirlingSecond_succ_succ,
      add_comm 1 d, Nat.stirlingSecond_succ_zero, add_comm d 1, ih (by omega)]

/-- For every $n \ge 1$, the Stirling number of the second kind satisfies $S(n, 1) = 1$, hence
$\nu_2(S(n, 1)) = 0$ (`main.tex:99`). -/
theorem padicValNat_stirlingSecond_one {n : ℕ} (hn : 1 ≤ n) :
    padicValNat 2 (Nat.stirlingSecond n 1) = 0 := by
  rw [stirlingSecond_one_right_of_pos hn]
  exact padicValNat_two_eq_zero_of_not_dvd (by decide)

private theorem stirlingSecond_two_mod_four {n : ℕ} (hn : 3 ≤ n) :
    Nat.stirlingSecond n 2 % 4 = 3 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero =>
    rw [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_self,
      stirlingSecond_one_right_of_pos (by omega)]
  | succ d ih =>
    have hstep : Nat.stirlingSecond (3 + (d + 1)) 2 =
        Nat.stirlingSecond (3 + d) 1 + 2 * Nat.stirlingSecond (3 + d) 2 := by
      rw [show 3 + (d + 1) = (3 + d) + 1 by omega, Nat.stirlingSecond_succ_succ]
      ring
    rw [hstep, stirlingSecond_one_right_of_pos (by omega)]
    have hih := ih (by omega)
    omega

/-- For every $n \ge 2$, the Stirling number of the second kind $S(n, 2)$ is odd, hence
$\nu_2(S(n, 2)) = 0$ (`main.tex:99`). -/
theorem padicValNat_stirlingSecond_two {n : ℕ} (hn : 2 ≤ n) :
    padicValNat 2 (Nat.stirlingSecond n 2) = 0 := by
  have hodd : ¬ 2 ∣ Nat.stirlingSecond n 2 := by
    by_cases hn2 : n = 2
    · subst hn2
      rw [Nat.stirlingSecond_self]
      decide
    · have hm := stirlingSecond_two_mod_four (by omega : 3 ≤ n)
      omega
  exact padicValNat_two_eq_zero_of_not_dvd hodd

private theorem even_or_odd_exclusive (m : ℕ) :
    (Even m ∧ ¬ Odd m) ∨ (¬ Even m ∧ Odd m) := by
  rcases Nat.even_or_odd m with h | h
  · exact Or.inl ⟨h, Nat.not_odd_iff_even.mpr h⟩
  · exact Or.inr ⟨Nat.not_even_iff_odd.mpr h, h⟩

private theorem stirlingSecond_three_and_four_mod_four {d : ℕ} :
    Nat.stirlingSecond (4 + d) 3 % 4 = (if Even (4 + d) then 2 else 1) ∧
    Nat.stirlingSecond (4 + d) 4 % 4 = (if Odd (4 + d) then 2 else 1) := by
  induction d with
  | zero =>
    have hs3 : Nat.stirlingSecond 4 3 = 6 := by
      rw [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_self,
        Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_self,
        stirlingSecond_one_right_of_pos (by omega)]
    have hs4 : Nat.stirlingSecond 4 4 = 1 := Nat.stirlingSecond_self 4
    refine ⟨?_, ?_⟩
    · rw [hs3]
      decide
    · rw [hs4]
      decide
  | succ d ih =>
    obtain ⟨ih3, ih4⟩ := ih
    have hstep3 : Nat.stirlingSecond (4 + (d + 1)) 3 =
        Nat.stirlingSecond (4 + d) 2 + 3 * Nat.stirlingSecond (4 + d) 3 := by
      rw [show 4 + (d + 1) = (4 + d) + 1 by omega, Nat.stirlingSecond_succ_succ]
      ring
    have hstep4 : Nat.stirlingSecond (4 + (d + 1)) 4 =
        Nat.stirlingSecond (4 + d) 3 + 4 * Nat.stirlingSecond (4 + d) 4 := by
      rw [show 4 + (d + 1) = (4 + d) + 1 by omega, Nat.stirlingSecond_succ_succ]
      ring
    have hs2 : Nat.stirlingSecond (4 + d) 2 % 4 = 3 := stirlingSecond_two_mod_four (by omega)
    have hev_succ : Even (4 + (d + 1)) ↔ ¬ Even (4 + d) := by
      rw [show 4 + (d + 1) = (4 + d) + 1 by omega, Nat.even_add_one]
    have hodd_succ : Odd (4 + (d + 1)) ↔ ¬ Odd (4 + d) := by
      rw [show 4 + (d + 1) = (4 + d) + 1 by omega, Nat.odd_add_one]
    rcases even_or_odd_exclusive (4 + d) with ⟨hev, hnodd⟩ | ⟨hnev, hodd⟩
    · have hnev1 : ¬ Even (4 + (d + 1)) := fun h => hev_succ.mp h hev
      have hodd1 : Odd (4 + (d + 1)) := hodd_succ.mpr hnodd
      simp only [hev, hnodd, hnev1, hodd1, ↓reduceIte] at ih3 ih4 ⊢
      refine ⟨?_, ?_⟩ <;> omega
    · have hev1 : Even (4 + (d + 1)) := hev_succ.mpr hnev
      have hnodd1 : ¬ Odd (4 + (d + 1)) := fun h => hodd_succ.mp h hodd
      simp only [hnev, hodd, hev1, hnodd1, ↓reduceIte] at ih3 ih4 ⊢
      refine ⟨?_, ?_⟩ <;> omega

private theorem padicValNat_two_eq_one_of_mod_four_eq_two {m : ℕ} (hm : m % 4 = 2) :
    padicValNat 2 m = 1 :=
  padicValNat_two_eq_of_pow_dvd_of_not_pow_succ_dvd ⟨m / 2, by omega⟩ (by omega)

/-- Closed-form $2$-adic valuation of $S(n, 3)$ for all $n \ge 3$: $\nu_2(S(n, 3)) = 1$ when $n$
is even and $0$ when $n$ is odd (`main.tex:102-109`). -/
theorem padicValNat_stirlingSecond_three {n : ℕ} (hn : 3 ≤ n) :
    padicValNat 2 (Nat.stirlingSecond n 3) = if Even n then 1 else 0 := by
  by_cases hn3 : n = 3
  · subst hn3
    rw [Nat.stirlingSecond_self, padicValNat_two_eq_zero_of_not_dvd (by decide)]
    decide
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ n)
    have hmod := (stirlingSecond_three_and_four_mod_four (d := d)).1
    split_ifs at hmod ⊢ with hev
    · exact padicValNat_two_eq_one_of_mod_four_eq_two hmod
    · exact padicValNat_two_eq_zero_of_not_dvd (by omega)

/-- Closed-form $2$-adic valuation of $S(n, 4)$ for all $n \ge 4$: $\nu_2(S(n, 4)) = 1$ when $n$
is odd and $0$ when $n$ is even (`main.tex:111-118`). -/
theorem padicValNat_stirlingSecond_four {n : ℕ} (hn : 4 ≤ n) :
    padicValNat 2 (Nat.stirlingSecond n 4) = if Odd n then 1 else 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hmod := (stirlingSecond_three_and_four_mod_four (d := d)).2
  split_ifs at hmod ⊢ with hodd
  · exact padicValNat_two_eq_one_of_mod_four_eq_two hmod
  · exact padicValNat_two_eq_zero_of_not_dvd (by omega)

/-- A shifted $2$-adic residue class
$C_{m, j}^{(k)} = \{2^m i + j : i \in \mathbb{N},\ 2^m i + j \ge k\}$ is *terminal* for the
$2$-adic valuation of Stirling numbers of the second kind $S(n, k)$ if $\nu_2(S(n, k))$ is
constant on $C_{m, j}^{(k)}$ (`main.tex:119-124`). -/
def IsTerminalStirlingTwoAdic (k m j : ℕ) : Prop :=
  ∀ i₁ i₂ : ℕ, k ≤ 2 ^ m * i₁ + j → k ≤ 2 ^ m * i₂ + j →
    padicValNat 2 (Nat.stirlingSecond (2 ^ m * i₁ + j) k) =
      padicValNat 2 (Nat.stirlingSecond (2 ^ m * i₂ + j) k)

theorem isTerminalStirlingTwoAdic_def (k m j : ℕ) :
    IsTerminalStirlingTwoAdic k m j ↔
      ∀ i₁ i₂ : ℕ, k ≤ 2 ^ m * i₁ + j → k ≤ 2 ^ m * i₂ + j →
        padicValNat 2 (Nat.stirlingSecond (2 ^ m * i₁ + j) k) =
          padicValNat 2 (Nat.stirlingSecond (2 ^ m * i₂ + j) k) :=
  Iff.rfl

/-- **Conjecture 2.1** (`main.tex:120-125`, Amdeberhan--Manna--Moll 2008): for each fixed
$k \ge 1$, there exist a level $m_0(k)$ and a count $\mu(k)$ such that for every $m \ge m_0(k)$,
there are exactly $\mu(k)$ non-terminal shifted residue classes $C_{m, j}^{(k)}$ ($j < 2^m$)
for $\nu_2(S(n, k))$, and each such non-terminal class splits at level $m + 1$ into one terminal
and one non-terminal subclass. -/
def StirlingTwoAdicTreeConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ m₀ μ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (∃ S : Finset ℕ,
        (∀ j : ℕ, j ∈ S ↔ j < 2 ^ m ∧ ¬ IsTerminalStirlingTwoAdic k m j) ∧
        S.card = μ) ∧
      ∀ j : ℕ, j < 2 ^ m → ¬ IsTerminalStirlingTwoAdic k m j →
        (IsTerminalStirlingTwoAdic k (m + 1) j ∧
          ¬ IsTerminalStirlingTwoAdic k (m + 1) (j + 2 ^ m)) ∨
        (¬ IsTerminalStirlingTwoAdic k (m + 1) j ∧
          IsTerminalStirlingTwoAdic k (m + 1) (j + 2 ^ m))

theorem stirlingTwoAdicTreeConjecture_def :
    StirlingTwoAdicTreeConjecture ↔
      ∀ k : ℕ, 1 ≤ k →
        ∃ m₀ μ : ℕ, ∀ m : ℕ, m₀ ≤ m →
          (∃ S : Finset ℕ,
            (∀ j : ℕ, j ∈ S ↔ j < 2 ^ m ∧ ¬ IsTerminalStirlingTwoAdic k m j) ∧
            S.card = μ) ∧
          ∀ j : ℕ, j < 2 ^ m → ¬ IsTerminalStirlingTwoAdic k m j →
            (IsTerminalStirlingTwoAdic k (m + 1) j ∧
              ¬ IsTerminalStirlingTwoAdic k (m + 1) (j + 2 ^ m)) ∨
            (¬ IsTerminalStirlingTwoAdic k (m + 1) j ∧
              IsTerminalStirlingTwoAdic k (m + 1) (j + 2 ^ m)) :=
  Iff.rfl

/-! ### Example 2.2: The $2$-adic Valuation Tree of $x^2 + y^2 + xy + x + y + 1$ -/

/-- The bivariate polynomial $g(x, y) = x^2 + y^2 + xy + x + y + 1 \in \mathbb{Z}[X_0, X_1]$
(Example 2.2, `main.tex:140`). -/
@[expose] noncomputable def exampleTwoTwoPoly : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.X 0 + MvPolynomial.X 1 + 1

theorem exampleTwoTwoPoly_def :
    exampleTwoTwoPoly =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 0 + MvPolynomial.X 1 + 1 :=
  rfl

@[simp]
theorem evalBivar_exampleTwoTwoPoly (x y : ℤ) :
    evalBivar exampleTwoTwoPoly x y = x ^ 2 + y ^ 2 + x * y + x + y + 1 := by
  simp [exampleTwoTwoPoly, evalBivar_def]

private theorem exampleTwoTwo_eval_pos (x y : ℤ) :
    0 < evalBivar exampleTwoTwoPoly x y := by
  rw [evalBivar_exampleTwoTwoPoly]
  have h2 : 2 * (x ^ 2 + y ^ 2 + x * y + x + y + 1) =
      (x + y + 1) ^ 2 + x ^ 2 + y ^ 2 + 1 := by ring
  nlinarith [sq_nonneg (x + y + 1), sq_nonneg x, sq_nonneg y]

/-- Level-$1$ vertex `(0, 0)` in the $2$-adic valuation tree of $x^2 + y^2 + xy + x + y + 1$
terminates with valuation $0$ (`main.tex:145`). -/
theorem exampleTwoTwo_levelOne_zero_zero :
    nodeLabel exampleTwoTwoPoly (ValuationNode.levelOne exampleTwoTwoPoly 2 0 0) = .terminal 0 := by
  rw [nodeLabel_eq_terminal_iff (le_refl 1)]
  simp

/-- Level-$1$ vertex `(0, 1)` in the $2$-adic valuation tree of $x^2 + y^2 + xy + x + y + 1$
terminates with valuation $0$ (`main.tex:146`). -/
theorem exampleTwoTwo_levelOne_zero_one :
    nodeLabel exampleTwoTwoPoly (ValuationNode.levelOne exampleTwoTwoPoly 2 0 1) = .terminal 0 := by
  rw [nodeLabel_eq_terminal_iff (le_refl 1)]
  simp

/-- Level-$1$ vertex `(1, 0)` in the $2$-adic valuation tree of $x^2 + y^2 + xy + x + y + 1$
terminates with valuation $0$ (`main.tex:147`). -/
theorem exampleTwoTwo_levelOne_one_zero :
    nodeLabel exampleTwoTwoPoly (ValuationNode.levelOne exampleTwoTwoPoly 2 1 0) = .terminal 0 := by
  rw [nodeLabel_eq_terminal_iff (le_refl 1)]
  simp

/-- Level-$1$ vertex `(1, 1)` in the $2$-adic valuation tree of $x^2 + y^2 + xy + x + y + 1$
is non-terminating (`*`, `main.tex:148`). -/
theorem exampleTwoTwo_levelOne_one_one :
    nodeLabel exampleTwoTwoPoly (ValuationNode.levelOne exampleTwoTwoPoly 2 1 1) = .star := by
  rw [nodeLabel_eq_star_iff (le_refl 1)]
  simp

/-- All four level-$2$ children of the non-terminating vertex `(1, 1)` terminate with valuation
$1$ (`main.tex:148-151`). -/
theorem exampleTwoTwo_levelTwo_children (ij : Fin 2 × Fin 2) :
    nodeLabel exampleTwoTwoPoly
      (childNode (ValuationNode.levelOne exampleTwoTwoPoly 2 1 1)
        exampleTwoTwo_levelOne_one_one ij) = .terminal 1 := by
  rw [nodeLabel_eq_terminal_iff (by omega : 1 ≤ 2)]
  simp only [childNode_fst_val, childNode_snd_val, ValuationNode.levelOne_fst_val,
    ValuationNode.levelOne_snd_val, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_one,
    evalBivar_exampleTwoTwoPoly]
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> norm_num

/-- Closed-form $2$-adic valuation formula for $x^2 + y^2 + xy + x + y + 1$
(Example 2.2, `main.tex:160-166`). -/
theorem exampleTwoTwo_padicValInt (x y : ℤ) :
    padicValInt 2 (evalBivar exampleTwoTwoPoly x y) =
      if ¬ (2 : ℤ) ∣ x ∧ ¬ (2 : ℤ) ∣ y then 1 else 0 := by
  rw [evalBivar_exampleTwoTwoPoly]
  by_cases hodd : ¬ (2 : ℤ) ∣ x ∧ ¬ (2 : ℤ) ∣ y
  · rw [ite_eq_left_iff.mpr (fun h => absurd hodd h)]
    rcases two_dvd_or_odd x with hxev | ⟨a, rfl⟩
    · exact absurd hxev hodd.1
    rcases two_dvd_or_odd y with hyev | ⟨b, rfl⟩
    · exact absurd hyev hodd.2
    have hrew :
        (2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 + (2 * a + 1) * (2 * b + 1) +
          (2 * a + 1) + (2 * b + 1) + 1 =
        2 * (2 * (a ^ 2 + b ^ 2 + a * b + 2 * a + 2 * b + 1) + 1) := by
      ring
    rw [hrew]
    exact padicValInt_two_eq_one_of_two_mul_odd (not_two_dvd_two_mul_add_one _)
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hodd)]
    have heven : (2 : ℤ) ∣ x ∨ (2 : ℤ) ∣ y := by
      by_cases hx : (2 : ℤ) ∣ x
      · exact Or.inl hx
      · right
        by_contra hy
        exact hodd ⟨hx, hy⟩
    have hxy : (2 : ℤ) ∣ x * y := by
      rcases heven with hx | hy
      · exact dvd_mul_of_dvd_left hx y
      · exact dvd_mul_of_dvd_right hy x
    obtain ⟨m, hm⟩ := dvd_add (dvd_add (two_dvd_mul_add_one_int x) (two_dvd_mul_add_one_int y)) hxy
    have hrew :
        x ^ 2 + y ^ 2 + x * y + x + y + 1 =
          (x * (x + 1) + y * (y + 1) + x * y) + 1 := by
      ring
    rw [hrew, hm]
    exact padicValInt_two_eq_zero_of_not_dvd (not_two_dvd_two_mul_add_one m)

/-- The $2$-adic valuation tree of $x^2 + y^2 + xy + x + y + 1$ has no infinite branch, so
its $2$-adic valuation admits a closed form (Example 2.2, `main.tex:160-166`). -/
theorem exampleTwoTwo_hasClosedForm :
    HasClosedForm exampleTwoTwoPoly 2 := by
  rintro ⟨x, y, hbranch⟩
  have h2 := hbranch 2 (by omega)
  set X : ℤ := ((∑ r ∈ Finset.range 2, (x r : ℕ) * 2 ^ r : ℕ) : ℤ)
  set Y : ℤ := ((∑ r ∈ Finset.range 2, (y r : ℕ) * 2 ^ r : ℕ) : ℤ)
  have hpos : (0 : ℤ) < evalBivar exampleTwoTwoPoly X Y := exampleTwoTwo_eval_pos X Y
  have hge : 2 ≤ padicValInt 2 (evalBivar exampleTwoTwoPoly X Y) :=
    le_padicValInt_two_of_pow_dvd hpos.ne' h2
  have hval := exampleTwoTwo_padicValInt X Y
  split_ifs at hval <;> omega

end Papers.arxiv_2407_07103
