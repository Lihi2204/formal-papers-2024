module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Błażej Żmija, "High order congruences for
   $M$-ary partitions", arXiv:2403.04495, https://arxiv.org/abs/2403.04495. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04495.BinomialOperators
public import Mathlib.Data.List.Intervals

/-!
# Auxiliary Generating Series, Recursive Expansions, and Coefficient Divisibilities

This module formalizes the auxiliary power series $H_{(m_1,\dots,m_r)}(X)$ and their recursive
expansions and arithmetic divisibility properties from Section 2 of Błażej Żmija,
*High order congruences for $M$-ary partitions* (`arXiv:2403.04495v1`), in namespace
`Papers.arxiv_2403_04495` under standard Lean axioms.

## Main declarations

- `auxHSeries`: the iterated auxiliary series
  $H_{(m_1,\dots,m_r)} = U_{m_r}((1 - X)^{-1} H_{(m_1,\dots,m_{r-1})})$ starting from
  $H_{\emptyset} = h_0 = X (1 - X)^{-1}$, together with concatenation and ring-homomorphism maps.
- `auxHSeries_singleton_eq`, `auxHSeries_pair_eq`, `auxHSeries_triple_eq`: explicit expansions
  for lengths $1, 2, 3$.
- `prefProd`, `betaCoeff`, `auxHSeries_eq_binomialPoleSeries_sub_sum_betaCoeff`: the repaired
  recursive definition of the integer coefficients $\beta_J(m_1, \dots, m_r)$ and the general
  expansion
  $$H_{(m_1,\dots,m_r)} = \left(\prod_{j=1}^r m_j^j\right) h_r -
    \sum_{\substack{J \subseteq \{1,\dots,r\} \\ 1 \le |J| \le r - 1}}
      \beta_J(m_1,\dots,m_r) H_{(m_j)_{j \in J}}.$$
- `not_exists_beta_printed_rec_two`: refutation of the sign printed in the source recurrence for
  $\beta_{(1)}(2, 2)$.
- `prod_gcdQuot_dvd_betaCoeff`, `pow_div_gcd_two_dvd_betaCoeff_const`: divisibility of
  $\beta_J(m_1,\dots,m_r)$ by $\prod_{t \notin J} \mu(m_t, t)$ in general and by
  $m^{r - |J|} / \gcd(m, 2)$ in the constant-base case.
- `prod_lcmGcdQuot_dvd_coeff_auxHSeries`, `prod_lcmGcdQuot_dvd_coeff_auxHSeries_list`,
  `pow_div_gcd_two_pow_dvd_coeff_auxHSeries_replicate`: divisibility of all coefficients of
  $H_{(m_1,\dots,m_r)}$ by $\prod_{t=1}^r \mathcal{M}(m_t, t)$ and by
  $m^r / \gcd(m, 2)^{r - 1}$ when $m_1 = \dots = m_r = m$.

## Source correspondence

- Auxiliary series definition (Section 2, lines 359–367): `auxHSeries`, `auxHSeries_nil`,
  `auxHSeries_singleton`, `auxHSeries_concat`, `map_auxHSeries`.
- `HCongExample1` (Section 2, lines 370–378): `auxHSeries_singleton_eq`, `auxHSeries_pair_eq`,
  `auxHSeries_triple_eq`.
- `HCongLem3` (Section 2, lines 381–462): `prefProd`, `betaCoeff`,
  `auxHSeries_eq_binomialPoleSeries_sub_sum_betaCoeff`, `not_exists_beta_printed_rec_two`.
- `HCongLemDivBeta` (Section 2, lines 546–602): `prod_gcdQuot_dvd_betaCoeff`,
  `pow_div_gcd_two_dvd_betaCoeff_const`.
- `HCongMainDivLem` (Section 2, lines 609–614): `prod_lcmGcdQuot_dvd_coeff_auxHSeries`,
  `prod_lcmGcdQuot_dvd_coeff_auxHSeries_list`,
  `pow_div_gcd_two_pow_dvd_coeff_auxHSeries_replicate`.

## Formalization Notes

- In `HCongLem3` (Section 2, lines 396–404), the printed recurrences omit the overall minus sign
  arising when moving $+\sum \dots$ to the $-\sum \beta_J H$ side of the expansion (lines 384,
  434, 448). At $r = 2$ and $m_1 = m_2 = 2$, the printed formula gives
  $\beta_{(1)}(2, 2) = \alpha_{2, 2}(1) = -1$ and $\beta_{(2)}(2, 2) = 0$, which fails at the
  coefficient of $X^1$ (`not_exists_beta_printed_rec_two`). Both `betaCoeff` and
  `auxHSeries_eq_binomialPoleSeries_sub_sum_betaCoeff` use the corrected minus sign.
-/

public section

namespace Papers.arxiv_2403_04495

open Finset PowerSeries

/-! ### Auxiliary power series $H_{(m_1, \dots, m_r)}$ -/

/-- Auxiliary formal power series $H_{(m_1, \dots, m_r)} \in R\llbracket X \rrbracket$,
defined iteratively by $H_{\emptyset} = h_0 = X (1 - X)^{-1}$ and
$H_{(m_1, \dots, m_{r-1}, m_r)} = U_{m_r}((1 - X)^{-1} H_{(m_1, \dots, m_{r-1})})$. -/
noncomputable def auxHSeries (R : Type*) [CommRing R] (ms : List ℕ) : R⟦X⟧ :=
  ms.foldl (fun S m ↦ atkinU R m ((invOneSubPow R 1).val * S)) (binomialPoleSeries R 0)

/-- Unfolded definition of `auxHSeries`. -/
theorem auxHSeries_def (R : Type*) [CommRing R] (ms : List ℕ) :
    auxHSeries R ms =
      ms.foldl (fun S m ↦ atkinU R m ((invOneSubPow R 1).val * S)) (binomialPoleSeries R 0) := by
  rfl

/-- Base case $H_{\emptyset} = h_0$. -/
@[simp, grind =]
theorem auxHSeries_nil (R : Type*) [CommRing R] :
    auxHSeries R [] = binomialPoleSeries R 0 := by
  rfl

/-- Append recurrence $H_{(m_1,\dots,m_r,m)} = U_m((1 - X)^{-1} H_{(m_1,\dots,m_r)})$. -/
theorem auxHSeries_concat (R : Type*) [CommRing R] (ms : List ℕ) (m : ℕ) :
    auxHSeries R (ms ++ [m]) = atkinU R m ((invOneSubPow R 1).val * auxHSeries R ms) := by
  simp [auxHSeries_def, List.foldl_append]

/-- Single-step formula $H_{(m)} = U_m(h_1)$. -/
theorem auxHSeries_singleton (R : Type*) [CommRing R] (m : ℕ) :
    auxHSeries R [m] = atkinU R m (binomialPoleSeries R 1) := by
  have h : ([m] : List ℕ) = [] ++ [m] := rfl
  rw [h, auxHSeries_concat, auxHSeries_nil, invOneSubPow_one_mul_binomialPoleSeries]

private lemma map_invOneSubPow_one {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (invOneSubPow R 1).val = (invOneSubPow S 1).val := by
  have h1 : (invOneSubPow R 1).val * (1 - X : R⟦X⟧) = 1 := by
    rw [← pow_one (1 - X : R⟦X⟧), ← invOneSubPow_inv_eq_one_sub_pow (S := R) 1, Units.val_inv]
  have h2 := congrArg (map φ) h1
  simp only [map_mul, map_sub, map_one, map_X] at h2
  calc
    map φ (invOneSubPow R 1).val =
        map φ (invOneSubPow R 1).val * ((1 - X : S⟦X⟧) * (invOneSubPow S 1).val) := by
      rw [← pow_one (1 - X : S⟦X⟧), ← invOneSubPow_inv_eq_one_sub_pow (S := S) 1,
        Units.inv_val, mul_one]
    _ = (map φ (invOneSubPow R 1).val * (1 - X : S⟦X⟧)) * (invOneSubPow S 1).val := by
      rw [mul_assoc]
    _ = (invOneSubPow S 1).val := by rw [h2, one_mul]

/-- Compatibility of `auxHSeries` with `PowerSeries.map` along a ring homomorphism. -/
theorem map_auxHSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ms : List ℕ) :
    map φ (auxHSeries R ms) = auxHSeries S ms := by
  induction ms using List.reverseRecOn with
  | nil => simp [map_binomialPoleSeries]
  | append_singleton ms m ih =>
    rw [auxHSeries_concat, auxHSeries_concat, map_atkinU, map_mul, map_invOneSubPow_one, ih]

/-- The constant coefficient of `auxHSeries R ms` vanishes. -/
theorem constantCoeff_auxHSeries (R : Type*) [CommRing R] (ms : List ℕ) :
    constantCoeff (auxHSeries R ms) = 0 := by
  induction ms using List.reverseRecOn with
  | nil => simp
  | append_singleton ms m ih =>
    rw [auxHSeries_concat, constantCoeff_atkinU, map_mul, ih, mul_zero]

/-- The degree-$0$ coefficient of `auxHSeries R ms` vanishes. -/
theorem coeff_zero_auxHSeries (R : Type*) [CommRing R] (ms : List ℕ) :
    coeff 0 (auxHSeries R ms) = 0 := by
  rw [coeff_zero_eq_constantCoeff, constantCoeff_auxHSeries]

/-! ### Low-length explicit expansions -/

/-- Explicit length-$1$ formula $H_{(m_1)} = m_1 h_1$ for $m_1 \ge 1$. -/
theorem auxHSeries_singleton_eq {R : Type*} [CommRing R] {m₁ : ℕ} (hm₁ : 1 ≤ m₁) :
    auxHSeries R [m₁] = (m₁ : ℤ) • binomialPoleSeries R 1 := by
  rw [auxHSeries_singleton, atkinU_binomialPoleSeries hm₁ le_rfl]
  simp [Finset.Icc_self, rodsethAlpha_one_one hm₁]

/-- Explicit length-$2$ formula
$H_{(m_1, m_2)} = m_1 m_2^2 h_2 - \binom{m_2}{2} H_{(m_1)}$ for $m_1, m_2 \ge 1$. -/
theorem auxHSeries_pair_eq {R : Type*} [CommRing R] {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    auxHSeries R [m₁, m₂] =
      ((m₁ * m₂ ^ 2 : ℕ) : ℤ) • binomialPoleSeries R 2 -
        (m₂.choose 2 : ℤ) • auxHSeries R [m₁] := by
  have hcat : ([m₁, m₂] : List ℕ) = [m₁] ++ [m₂] := rfl
  rw [hcat, auxHSeries_concat, auxHSeries_singleton_eq hm₁]
  rw [mul_smul_comm, invOneSubPow_one_mul_binomialPoleSeries, LinearMap.map_smul_of_tower]
  rw [atkinU_binomialPoleSeries hm₂ (by decide : 1 ≤ 2)]
  have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  rw [rodsethAlpha_two_one hm₂, rodsethAlpha_two_two hm₂, smul_add]
  simp only [smul_smul]
  push_cast
  module

/-- Explicit length-$3$ formula for $H_{(m_1, m_2, m_3)}$ when $m_1, m_2, m_3 \ge 1$. -/
theorem auxHSeries_triple_eq {R : Type*} [CommRing R] {m₁ m₂ m₃ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hm₃ : 1 ≤ m₃) :
    auxHSeries R [m₁, m₂, m₃] =
      ((m₁ * m₂ ^ 2 * m₃ ^ 3 : ℕ) : ℤ) • binomialPoleSeries R 3 -
        ((m₃ ^ 2 * (m₃ - 1) : ℕ) : ℤ) • auxHSeries R [m₁, m₂] -
        (m₂.choose 2 : ℤ) • auxHSeries R [m₁, m₃] -
        ((m₃ : ℤ) ^ 2 * ((m₃ : ℤ) - 1) * (m₂.choose 2 : ℤ) -
          (m₂ : ℤ) ^ 2 * (m₃.choose 3 : ℤ)) • auxHSeries R [m₁] := by
  have hcat : ([m₁, m₂, m₃] : List ℕ) = [m₁, m₂] ++ [m₃] := rfl
  have hcat13 : ([m₁, m₃] : List ℕ) = [m₁] ++ [m₃] := rfl
  rw [hcat, auxHSeries_concat, auxHSeries_pair_eq hm₁ hm₂]
  rw [mul_sub, mul_smul_comm, mul_smul_comm, invOneSubPow_one_mul_binomialPoleSeries]
  rw [LinearMap.map_sub, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
  rw [← auxHSeries_concat R [m₁] m₃, ← hcat13]
  rw [atkinU_binomialPoleSeries hm₃ (by decide : 1 ≤ 3)]
  have hIcc : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  rw [rodsethAlpha_three_one hm₃, rodsethAlpha_three_two hm₃, rodsethAlpha_three_three hm₃]
  have hs1 := auxHSeries_singleton_eq (R := R) hm₁
  have hm3sub : ((m₃ ^ 2 * (m₃ - 1) : ℕ) : ℤ) = (m₃ : ℤ) ^ 2 * ((m₃ : ℤ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hm₃, Nat.cast_one]
  have hm123 :
      ((m₁ * m₂ ^ 2 * m₃ ^ 3 : ℕ) : ℤ) = ((m₁ * m₂ ^ 2 : ℕ) : ℤ) * (m₃ : ℤ) ^ 3 := by
    push_cast; ring
  have h2z : ((m₁ * m₂ ^ 2 : ℕ) : ℤ) = (m₁ : ℤ) * (m₂ : ℤ) ^ 2 := by push_cast; ring
  rw [hm3sub, hm123, hs1, h2z]
  simp only [smul_add, smul_sub, smul_smul]
  module

/-! ### Repaired recursive coefficients $\beta_J(m_1, \dots, m_r)$ and general expansion -/

/-- Prefix multiplier product
$\prod_{j=1}^{r - i - 1} m_j^j \prod_{j=r - i}^{r - 1} m_j^{r - i - 1}$
appearing in the recursive formula for $\beta_J(m_1, \dots, m_r)$. -/
def prefProd (m : ℕ → ℕ) (r i : ℕ) : ℤ :=
  (∏ j ∈ Icc 1 (r - i - 1), (m j : ℤ) ^ j) *
    (∏ j ∈ Icc (r - i) (r - 1), (m j : ℤ) ^ (r - i - 1))

/-- Unfolded definition of `prefProd`. -/
theorem prefProd_def (m : ℕ → ℕ) (r i : ℕ) :
    prefProd m r i =
      (∏ j ∈ Icc 1 (r - i - 1), (m j : ℤ) ^ j) *
        (∏ j ∈ Icc (r - i) (r - 1), (m j : ℤ) ^ (r - i - 1)) := by
  rfl

/-- Repaired integer coefficients $\beta_J(m_1, \dots, m_r)$ for $J \subseteq \{1, \dots, r\}$
with $1 \le |J| \le r - 1$, extended by $0$ outside that range. -/
noncomputable def betaCoeff (m : ℕ → ℕ) : ℕ → Finset ℕ → ℤ
  | 0, _ => 0
  | r + 1, J =>
    if ¬ (J ⊆ Icc 1 (r + 1) ∧ 1 ≤ J.card ∧ J.card ≤ r) then 0
    else if r + 1 ∈ J then
      if J.card = 1 then 0 else betaCoeff m r (J.erase (r + 1))
    else
      let s := J.card
      if J = Icc (r + 1 - s) r then
        -(prefProd m (r + 1) s * rodsethAlpha (m (r + 1)) (r + 1) s +
          ∑ i ∈ Icc (s + 1) r,
            if _hi : i ≤ r then
              prefProd m (r + 1) i * rodsethAlpha (m (r + 1)) (r + 1) i *
                betaCoeff (fun k ↦ m (r + 1 - i + k - 1)) i (Icc (i - s + 1) i)
            else 0)
      else
        -∑ i ∈ Icc (s + 1) r,
          if _hi : i ≤ r then
            if J ⊆ Icc (r + 1 - i) r then
              prefProd m (r + 1) i * rodsethAlpha (m (r + 1)) (r + 1) i *
                betaCoeff (fun k ↦ m (r + 1 - i + k - 1)) i (J.image (fun j ↦ j + i - r))
            else 0
          else 0
termination_by r _ => r
decreasing_by
  · exact Nat.lt_succ_self r
  · exact Nat.lt_succ_of_le _hi
  · exact Nat.lt_succ_of_le _hi

/-- Base case `betaCoeff m 0 J = 0`. -/
@[simp, grind =]
theorem betaCoeff_zero (m : ℕ → ℕ) (J : Finset ℕ) : betaCoeff m 0 J = 0 := by
  simp [betaCoeff]

/-- Step expansion of `betaCoeff m (r + 1) J`. -/
theorem betaCoeff_succ (m : ℕ → ℕ) (r : ℕ) (J : Finset ℕ) :
    betaCoeff m (r + 1) J =
      if ¬ (J ⊆ Icc 1 (r + 1) ∧ 1 ≤ J.card ∧ J.card ≤ r) then 0
      else if r + 1 ∈ J then
        if J.card = 1 then 0 else betaCoeff m r (J.erase (r + 1))
      else
        let s := J.card
        if J = Icc (r + 1 - s) r then
          -(prefProd m (r + 1) s * rodsethAlpha (m (r + 1)) (r + 1) s +
            ∑ i ∈ Icc (s + 1) r,
              prefProd m (r + 1) i * rodsethAlpha (m (r + 1)) (r + 1) i *
                betaCoeff (fun k ↦ m (r + 1 - i + k - 1)) i (Icc (i - s + 1) i))
        else
          -∑ i ∈ Icc (s + 1) r,
            if J ⊆ Icc (r + 1 - i) r then
              prefProd m (r + 1) i * rodsethAlpha (m (r + 1)) (r + 1) i *
                betaCoeff (fun k ↦ m (r + 1 - i + k - 1)) i (J.image (fun j ↦ j + i - r))
            else 0 := by
  rw [betaCoeff]
  by_cases hvalid : J ⊆ Icc 1 (r + 1) ∧ 1 ≤ J.card ∧ J.card ≤ r
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd hvalid h,
      ite_eq_right_iff.mpr fun h ↦ absurd hvalid h]
    by_cases htop : r + 1 ∈ J
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd htop h,
        ite_eq_left_iff.mpr fun h ↦ absurd htop h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htop,
        ite_eq_right_iff.mpr fun h ↦ absurd h htop]
      dsimp only
      by_cases htail : J = Icc (r + 1 - J.card) r
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd htail h,
          ite_eq_left_iff.mpr fun h ↦ absurd htail h]
        congr 2
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        split_ifs <;> first | rfl | exact absurd (Finset.mem_Icc.mp hi).2 ‹_›
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htail,
          ite_eq_right_iff.mpr fun h ↦ absurd h htail]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        split_ifs <;> first | rfl | exact absurd (Finset.mem_Icc.mp hi).2 ‹_›
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hvalid h,
      ite_eq_left_iff.mpr fun h ↦ absurd hvalid h]

/-- Unfolded definition of `betaCoeff`. -/
theorem betaCoeff_def (m : ℕ → ℕ) (r : ℕ) (J : Finset ℕ) :
    betaCoeff m r J =
      match r with
      | 0 => 0
      | r' + 1 =>
        if ¬ (J ⊆ Icc 1 (r' + 1) ∧ 1 ≤ J.card ∧ J.card ≤ r') then 0
        else if r' + 1 ∈ J then
          if J.card = 1 then 0 else betaCoeff m r' (J.erase (r' + 1))
        else
          let s := J.card
          if J = Icc (r' + 1 - s) r' then
            -(prefProd m (r' + 1) s * rodsethAlpha (m (r' + 1)) (r' + 1) s +
              ∑ i ∈ Icc (s + 1) r',
                prefProd m (r' + 1) i * rodsethAlpha (m (r' + 1)) (r' + 1) i *
                  betaCoeff (fun k ↦ m (r' + 1 - i + k - 1)) i (Icc (i - s + 1) i))
          else
            -∑ i ∈ Icc (s + 1) r',
              if J ⊆ Icc (r' + 1 - i) r' then
                prefProd m (r' + 1) i * rodsethAlpha (m (r' + 1)) (r' + 1) i *
                  betaCoeff (fun k ↦ m (r' + 1 - i + k - 1)) i (J.image (fun j ↦ j + i - r'))
              else 0 := by
  cases r with
  | zero => exact betaCoeff_zero m J
  | succ r' => exact betaCoeff_succ m r' J

/-- Vanishing of `betaCoeff m r J` outside $J \subseteq \{1, \dots, r\}$ with
$1 \le |J| \le r - 1$. -/
theorem betaCoeff_eq_zero_of_not_valid (m : ℕ → ℕ) {r : ℕ} {J : Finset ℕ}
    (h : ¬ (J ⊆ Icc 1 r ∧ 1 ≤ J.card ∧ J.card ≤ r - 1)) :
    betaCoeff m r J = 0 := by
  cases r with
  | zero => exact betaCoeff_zero m J
  | succ r =>
    rw [betaCoeff_succ]
    rw [Nat.add_sub_cancel] at h
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h)

/-- If $r + 1 \in J$ and $|J| = 1$, then $\beta_J(m_1, \dots, m_{r+1}) = 0$. -/
theorem betaCoeff_mem_top_eq_zero (m : ℕ → ℕ) (r : ℕ) {J : Finset ℕ}
    (htop : r + 1 ∈ J) (hcard : J.card = 1) :
    betaCoeff m (r + 1) J = 0 := by
  rw [betaCoeff_succ]
  split_ifs <;> simp_all

/-- If $r + 1 \in J$ and $|J| \ge 2$, then
$\beta_J(m_1, \dots, m_{r+1}) = \beta_{J \setminus \{r+1\}}(m_1, \dots, m_r)$. -/
theorem betaCoeff_mem_top_of_two_le (m : ℕ → ℕ) (r : ℕ) {J : Finset ℕ}
    (htop : r + 1 ∈ J) (hcard : 2 ≤ J.card) :
    betaCoeff m (r + 1) J = betaCoeff m r (J.erase (r + 1)) := by
  rw [betaCoeff_succ]
  have hne1 : J.card ≠ 1 := by omega
  by_cases hvalid : J ⊆ Icc 1 (r + 1) ∧ 1 ≤ J.card ∧ J.card ≤ r
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd hvalid h,
      ite_eq_left_iff.mpr fun h ↦ absurd htop h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hvalid h]
    symm
    apply betaCoeff_eq_zero_of_not_valid
    intro ⟨hsub', _, hcr'⟩
    apply hvalid
    refine ⟨fun x hx ↦ ?_, by omega, ?_⟩
    · rcases eq_or_ne x (r + 1) with rfl | hne
      · simp
      · have hx' := Finset.mem_Icc.mp (hsub' (Finset.mem_erase.mpr ⟨hne, hx⟩))
        exact Finset.mem_Icc.mpr ⟨hx'.1, by omega⟩
    · have hce := Finset.card_erase_of_mem htop
      omega

/-- Tail-interval recurrence for $\beta_{\{r + 1 - s, \dots, r\}}(m_1, \dots, m_{r+1})$ when
$1 \le s \le r$. -/
theorem betaCoeff_tail_interval (m : ℕ → ℕ) {r s : ℕ} (hs1 : 1 ≤ s) (hsr : s ≤ r) :
    betaCoeff m (r + 1) (Icc (r + 1 - s) r) =
      -(prefProd m (r + 1) s * rodsethAlpha (m (r + 1)) (r + 1) s +
        ∑ i ∈ Icc (s + 1) r,
          prefProd m (r + 1) i * rodsethAlpha (m (r + 1)) (r + 1) i *
            betaCoeff (fun k ↦ m (r + 1 - i + k - 1)) i (Icc (i - s + 1) i)) := by
  have hcard : (Icc (r + 1 - s) r).card = s := by rw [Nat.card_Icc]; omega
  have hsub : Icc (r + 1 - s) r ⊆ Icc 1 (r + 1) := fun x hx ↦ by
    have := Finset.mem_Icc.mp hx; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hnot : r + 1 ∉ Icc (r + 1 - s) r := by rw [Finset.mem_Icc]; omega
  have hvalid : Icc (r + 1 - s) r ⊆ Icc 1 (r + 1) ∧
      1 ≤ (Icc (r + 1 - s) r).card ∧ (Icc (r + 1 - s) r).card ≤ r := by
    rw [hcard]; exact ⟨hsub, hs1, hsr⟩
  rw [betaCoeff_succ, ite_eq_right_iff.mpr fun h ↦ absurd hvalid h,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  simp [hcard]

/-- General off-tail recurrence for $\beta_J(m_1, \dots, m_{r+1})$ when
$J \subseteq \{1, \dots, r\}$, $1 \le |J| \le r$, and $J \ne \{r + 1 - |J|, \dots, r\}$. -/
theorem betaCoeff_other (m : ℕ → ℕ) {r : ℕ} {J : Finset ℕ}
    (hJsub : J ⊆ Icc 1 r) (hs1 : 1 ≤ J.card) (hsr : J.card ≤ r)
    (hne : J ≠ Icc (r + 1 - J.card) r) :
    betaCoeff m (r + 1) J =
      -∑ i ∈ Icc (J.card + 1) r,
        if J ⊆ Icc (r + 1 - i) r then
          prefProd m (r + 1) i * rodsethAlpha (m (r + 1)) (r + 1) i *
            betaCoeff (fun k ↦ m (r + 1 - i + k - 1)) i (J.image (fun j ↦ j + i - r))
        else 0 := by
  have hsub : J ⊆ Icc 1 (r + 1) := hJsub.trans (Finset.Icc_subset_Icc_right (Nat.le_succ r))
  have hnot : r + 1 ∉ J := fun h ↦ by have := Finset.mem_Icc.mp (hJsub h); omega
  have hvalid : J ⊆ Icc 1 (r + 1) ∧ 1 ≤ J.card ∧ J.card ≤ r := ⟨hsub, hs1, hsr⟩
  rw [betaCoeff_succ, ite_eq_right_iff.mpr fun h ↦ absurd hvalid h,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

/-- Congruence of `betaCoeff m r J` under sequences agreeing on $\{1, \dots, r\}$. -/
theorem betaCoeff_congr {r : ℕ} {m₁ m₂ : ℕ → ℕ} (hm : ∀ j ∈ Icc 1 r, m₁ j = m₂ j)
    (J : Finset ℕ) :
    betaCoeff m₁ r J = betaCoeff m₂ r J := by
  induction r using Nat.strongRecOn generalizing m₁ m₂ J with
  | ind r ih =>
    cases r with
    | zero => simp
    | succ r =>
      have hm_sub : ∀ j ∈ Icc 1 r, m₁ j = m₂ j :=
        fun j hj ↦ hm j (Finset.Icc_subset_Icc_right (Nat.le_succ r) hj)
      have hm_top : m₁ (r + 1) = m₂ (r + 1) :=
        hm (r + 1) (Finset.mem_Icc.mpr ⟨Nat.add_one_pos r, le_rfl⟩)
      have hpref : ∀ i : ℕ, 1 ≤ i → i ≤ r → prefProd m₁ (r + 1) i = prefProd m₂ (r + 1) i := by
        intro i hi1 hir
        rw [prefProd_def, prefProd_def]
        congr 1 <;> refine Finset.prod_congr rfl fun j hj ↦ ?_ <;>
          rw [Finset.mem_Icc] at hj <;>
          rw [hm j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      by_cases hvalid : ¬ (J ⊆ Icc 1 (r + 1) ∧ 1 ≤ J.card ∧ J.card ≤ r)
      · rw [betaCoeff_eq_zero_of_not_valid m₁ (by simpa [Nat.add_sub_cancel] using hvalid),
          betaCoeff_eq_zero_of_not_valid m₂ (by simpa [Nat.add_sub_cancel] using hvalid)]
      push Not at hvalid
      obtain ⟨hJsub, hJ1, hJr⟩ := hvalid
      by_cases htop : r + 1 ∈ J
      · by_cases hcard : J.card = 1
        · rw [betaCoeff_mem_top_eq_zero m₁ r htop hcard,
            betaCoeff_mem_top_eq_zero m₂ r htop hcard]
        · have hcard2 : 2 ≤ J.card := by omega
          rw [betaCoeff_mem_top_of_two_le m₁ r htop hcard2,
            betaCoeff_mem_top_of_two_le m₂ r htop hcard2]
          exact ih r (Nat.lt_succ_self r) hm_sub (J.erase (r + 1))
      · have hJsub' : J ⊆ Icc 1 r := fun x hx ↦ by
          have hx1 := Finset.mem_Icc.mp (hJsub hx)
          exact Finset.mem_Icc.mpr ⟨hx1.1, by have : x ≠ r + 1 := fun h ↦ htop (h ▸ hx); omega⟩
        by_cases htail : J = Icc (r + 1 - J.card) r
        · rw [htail, betaCoeff_tail_interval m₁ hJ1 hJr, betaCoeff_tail_interval m₂ hJ1 hJr]
          congr 2
          · rw [hpref J.card hJ1 hJr, hm_top]
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_Icc] at hi
            rw [hpref i (by omega) hi.2, hm_top]
            congr 1
            refine ih i (by omega) (fun k hk ↦ ?_) _
            rw [Finset.mem_Icc] at hk
            exact hm (r + 1 - i + k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        · rw [betaCoeff_other m₁ hJsub' hJ1 hJr htail, betaCoeff_other m₂ hJsub' hJ1 hJr htail]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          split_ifs
          · rw [hpref i (by omega) hi.2, hm_top]
            congr 1
            refine ih i (by omega) (fun k hk ↦ ?_) _
            rw [Finset.mem_Icc] at hk
            exact hm (r + 1 - i + k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          · rfl

/-! ### Sorting and interval-shift helpers for $H_{m|_J}$ -/

private lemma subset_Icc_of_notMem_top {J : Finset ℕ} {r : ℕ}
    (hJsub : J ⊆ Icc 1 (r + 1)) (hnot : r + 1 ∉ J) : J ⊆ Icc 1 r := fun x hx ↦ by
  have hx1 := Finset.mem_Icc.mp (hJsub hx)
  exact Finset.mem_Icc.mpr ⟨hx1.1, by have : x ≠ r + 1 := fun h ↦ hnot (h ▸ hx); omega⟩

private lemma erase_top_subset_Icc {J : Finset ℕ} {r : ℕ}
    (hJsub : J ⊆ Icc 1 (r + 1)) : J.erase (r + 1) ⊆ Icc 1 r := fun x hx ↦ by
  rw [Finset.mem_erase] at hx
  have hx1 := Finset.mem_Icc.mp (hJsub hx.2)
  exact Finset.mem_Icc.mpr ⟨hx1.1, by omega⟩

private lemma sort_Icc_eq_Ico (a b : ℕ) : (Icc a b).sort (· ≤ ·) = List.Ico a (b + 1) := by
  have hto : (List.Ico a (b + 1)).toFinset = Icc a b := by
    ext x; simp [List.Ico.mem, Finset.mem_Icc]
  rw [← hto]
  exact (List.toFinset_sort (· ≤ ·) (List.Ico.nodup a (b + 1))).mpr
    ((List.Ico.pairwise_lt a (b + 1)).imp (fun h ↦ le_of_lt h))

private lemma sort_insert_of_lt {s : Finset ℕ} {a : ℕ} (ha : ∀ x ∈ s, x < a) :
    (insert a s).sort (· ≤ ·) = s.sort (· ≤ ·) ++ [a] := by
  have hnodup : (s.sort (· ≤ ·) ++ [a]).Nodup := by
    rw [List.nodup_append]
    refine ⟨s.sort_nodup _, List.nodup_singleton a, fun x hx1 y hy2 ↦ ?_⟩
    rw [Finset.mem_sort] at hx1
    rw [List.mem_singleton] at hy2
    subst hy2
    exact ne_of_lt (ha x hx1)
  have hto : (s.sort (· ≤ ·) ++ [a]).toFinset = insert a s := by ext x; simp
  rw [← hto]
  refine (List.toFinset_sort (· ≤ ·) hnodup).mpr ?_
  rw [List.pairwise_append]
  refine ⟨s.pairwise_sort _, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
  rw [Finset.mem_sort] at hx
  rw [List.mem_singleton] at hy
  subst hy
  exact le_of_lt (ha x hx)

private lemma sort_image_shift_down {J : Finset ℕ} {i r : ℕ}
    (hJ : J ⊆ Icc (r + 1 - i) r) (hir : i ≤ r) :
    (J.image (fun j ↦ j + i - r)).sort (· ≤ ·) =
      (J.sort (· ≤ ·)).map (fun j ↦ j + i - r) := by
  have hnodup : ((J.sort (· ≤ ·)).map (fun j ↦ j + i - r)).Nodup := by
    refine (J.sort_nodup (· ≤ ·)).map_on fun a ha b hb hab ↦ ?_
    rw [Finset.mem_sort] at ha hb
    have ha' := Finset.mem_Icc.mp (hJ ha)
    have hb' := Finset.mem_Icc.mp (hJ hb)
    omega
  have hto : ((J.sort (· ≤ ·)).map (fun j ↦ j + i - r)).toFinset =
      J.image (fun j ↦ j + i - r) := by ext x; simp
  rw [← hto]
  refine (List.toFinset_sort (· ≤ ·) hnodup).mpr ?_
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab ↦ ?_) (J.pairwise_sort (· ≤ ·))
  rw [Finset.mem_sort] at ha hb
  have ha' := Finset.mem_Icc.mp (hJ ha)
  have hb' := Finset.mem_Icc.mp (hJ hb)
  omega

private lemma map_sort_image_shift_down (m : ℕ → ℕ) {J : Finset ℕ} {i r : ℕ}
    (hJ : J ⊆ Icc (r + 1 - i) r) (hir : i ≤ r) :
    ((J.image (fun j ↦ j + i - r)).sort (· ≤ ·)).map (fun k ↦ m (r + 1 - i + k - 1)) =
      (J.sort (· ≤ ·)).map m := by
  rw [sort_image_shift_down hJ hir, List.map_map]
  refine List.map_congr_left fun j hj ↦ ?_
  rw [Finset.mem_sort] at hj
  have hj' := Finset.mem_Icc.mp (hJ hj)
  dsimp only [Function.comp_apply]
  congr 1
  omega

private lemma image_shift_down_Icc {r i s : ℕ} (hs : s ≤ i) (hir : i ≤ r) :
    (Icc (r + 1 - s) r).image (fun j ↦ j + i - r) = Icc (i - s + 1) i := by
  ext x; simp only [Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨j, ⟨hj1, hj2⟩, hj⟩ ↦ ⟨by omega, by omega⟩,
    fun ⟨hx1, hx2⟩ ↦ ⟨x + r - i, ⟨by omega, by omega⟩, by omega⟩⟩

private lemma image_shift_up_Icc {i r : ℕ} (hir : i ≤ r) :
    (Icc 1 i).image (fun k ↦ k + r - i) = Icc (r + 1 - i) r := by
  ext x; simp only [Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨k, ⟨hk1, hk2⟩, hk⟩ ↦ ⟨by omega, by omega⟩,
    fun ⟨hx1, hx2⟩ ↦ ⟨x + i - r, ⟨by omega, by omega⟩, by omega⟩⟩

private lemma shift_down_up_image_eq {K : Finset ℕ} {i r : ℕ} (hK : K ⊆ Icc 1 i) (hir : i ≤ r) :
    (K.image (fun k ↦ k + r - i)).image (fun j ↦ j + i - r) = K := by
  ext k; simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, ⟨k', hk', rfl⟩, rfl⟩
    have := Finset.mem_Icc.mp (hK hk')
    rwa [show k' + r - i + i - r = k' by omega]
  · intro hk
    have := Finset.mem_Icc.mp (hK hk)
    exact ⟨k + r - i, ⟨k, hk, rfl⟩, by omega⟩

private lemma prod_Icc_eq_prefProd_mul (m : ℕ → ℕ) {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    ∏ j ∈ Icc 1 r, (m j : ℤ) ^ j =
      prefProd m (r + 1) i * ∏ k ∈ Icc 1 i, (m (r + 1 - i + k - 1) : ℤ) ^ k := by
  have hunion : Icc 1 r = Icc 1 (r - i) ∪ Icc (r + 1 - i) r := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Icc 1 (r - i)) (Icc (r + 1 - i) r) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2; omega
  have hprod_split :
      ∏ j ∈ Icc 1 r, (m j : ℤ) ^ j =
        (∏ j ∈ Icc 1 (r - i), (m j : ℤ) ^ j) * (∏ j ∈ Icc (r + 1 - i) r, (m j : ℤ) ^ j) := by
    rw [hunion, Finset.prod_union hdisj]
  have hreindex :
      ∏ k ∈ Icc 1 i, (m (r + 1 - i + k - 1) : ℤ) ^ k =
        ∏ j ∈ Icc (r + 1 - i) r, (m j : ℤ) ^ (j - (r - i)) := by
    refine Finset.prod_nbij' (fun k ↦ k + r - i) (fun j ↦ j + i - r)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
      (fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    rw [show r + 1 - i + k - 1 = k + r - i by omega, show k + r - i - (r - i) = k by omega]
  have hsub : r + 1 - i - 1 = r - i := by omega
  rw [hprod_split, prefProd_def, Nat.add_sub_cancel, hsub, hreindex, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [← pow_add, show (r - i) + (j - (r - i)) = j by omega]

private lemma validSubsets_image_shift {i r : ℕ} (hir : i ≤ r) :
    ((Icc 1 i).powerset.filter (fun K ↦ 1 ≤ K.card ∧ K.card ≤ i - 1)).image
        (fun K ↦ K.image (fun k ↦ k + r - i)) =
      ((Icc 1 (r + 1)).powerset.filter
        (fun J ↦ 1 ≤ J.card ∧ J.card ≤ r)).filter
        (fun J ↦ r + 1 ∉ J ∧ J ⊆ Icc (r + 1 - i) r ∧ J.card < i) := by
  ext J; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨K, ⟨hKsub, hK1, hKi⟩, rfl⟩
    have hinj : Set.InjOn (fun k ↦ k + r - i) K := fun a ha b hb hab ↦ by
      have ha' := Finset.mem_Icc.mp (hKsub ha); have hb' := Finset.mem_Icc.mp (hKsub hb)
      dsimp only at hab; omega
    have hcard : (K.image (fun k ↦ k + r - i)).card = K.card := Finset.card_image_of_injOn hinj
    have hsub_tail : K.image (fun k ↦ k + r - i) ⊆ Icc (r + 1 - i) r := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      have := Finset.mem_Icc.mp (hKsub hk); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsub_r1 : K.image (fun k ↦ k + r - i) ⊆ Icc 1 (r + 1) := fun x hx ↦ by
      have := Finset.mem_Icc.mp (hsub_tail hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hnot : r + 1 ∉ K.image (fun k ↦ k + r - i) := fun h ↦ by
      have := Finset.mem_Icc.mp (hsub_tail h); omega
    exact ⟨⟨hsub_r1, by omega, by omega⟩, hnot, hsub_tail, by omega⟩
  · rintro ⟨⟨_, hJ1, _⟩, _, hJtail, hJi⟩
    refine ⟨J.image (fun j ↦ j + i - r), ?_, ?_⟩
    · have hinj : Set.InjOn (fun j ↦ j + i - r) J := fun a ha b hb hab ↦ by
        have ha' := Finset.mem_Icc.mp (hJtail ha); have hb' := Finset.mem_Icc.mp (hJtail hb)
        dsimp only at hab; omega
      have hcard : (J.image (fun j ↦ j + i - r)).card = J.card := Finset.card_image_of_injOn hinj
      have hKsub : J.image (fun j ↦ j + i - r) ⊆ Icc 1 i := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        have := Finset.mem_Icc.mp (hJtail hj); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact ⟨hKsub, by omega, by omega⟩
    · ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨k, ⟨j, hj, hk⟩, hkx⟩
        have := Finset.mem_Icc.mp (hJtail hj)
        rwa [show x = j by omega]
      · intro hx
        have := Finset.mem_Icc.mp (hJtail hx)
        exact ⟨x + i - r, ⟨x, hx, rfl⟩, by omega⟩

private lemma auxHSeries_eq_binomialPoleSeries_sub_sum_betaCoeff_int :
    ∀ (r : ℕ), 1 ≤ r → ∀ (m : ℕ → ℕ), (∀ j ∈ Icc 1 r, 1 ≤ m j) →
      auxHSeries ℤ (((Icc 1 r).sort (· ≤ ·)).map m) =
        (∏ j ∈ Icc 1 r, (m j : ℤ) ^ j) • binomialPoleSeries ℤ r -
          ∑ J ∈ (Icc 1 r).powerset.filter (fun J ↦ 1 ≤ J.card ∧ J.card ≤ r - 1),
            betaCoeff m r J • auxHSeries ℤ ((J.sort (· ≤ ·)).map m) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr m hm
    cases r with
    | zero => omega
    | succ r =>
      rcases r.eq_zero_or_pos with rfl | hrpos
      · have hsort : ((Icc 1 1).sort (· ≤ ·)).map m = [m 1] := by
          rw [sort_Icc_eq_Ico]; simp [List.Ico.succ_singleton]
        have hempty :
            (Icc 1 1).powerset.filter (fun J ↦ 1 ≤ J.card ∧ J.card ≤ 0) = ∅ := by
          ext J; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty,
            iff_false, not_and]; intro _ h1 h0; omega
        rw [hsort, auxHSeries_singleton_eq (hm 1 (by simp)), Nat.add_sub_cancel, hempty,
          Finset.sum_empty, sub_zero, show (Icc 1 1 : Finset ℕ) = {1} by decide,
          Finset.prod_singleton, pow_one]
      · have hm_sub : ∀ j ∈ Icc 1 r, 1 ≤ m j :=
          fun j hj ↦ hm j (Finset.Icc_subset_Icc_right (Nat.le_succ r) hj)
        have hm_top : 1 ≤ m (r + 1) :=
          hm (r + 1) (Finset.mem_Icc.mpr ⟨Nat.add_one_pos r, le_rfl⟩)
        have hIcc_lt : ∀ x ∈ Icc 1 r, x < r + 1 := fun x hx ↦ by
          have := (Finset.mem_Icc.mp hx).2; omega
        have hIcc_ins : insert (r + 1) (Icc 1 r) = Icc 1 (r + 1) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hsort_r1 :
            ((Icc 1 (r + 1)).sort (· ≤ ·)).map m =
              ((Icc 1 r).sort (· ≤ ·)).map m ++ [m (r + 1)] := by
          rw [← hIcc_ins, sort_insert_of_lt hIcc_lt, List.map_append, List.map_singleton]
        rw [hsort_r1, auxHSeries_concat, ih r (Nat.lt_succ_self r) hrpos m hm_sub,
          mul_sub, mul_smul_comm, Finset.mul_sum, invOneSubPow_one_mul_binomialPoleSeries,
          LinearMap.map_sub, LinearMap.map_smul_of_tower, map_sum]
        have htop_sum :
            (∑ J ∈ (Icc 1 r).powerset.filter (fun J ↦ 1 ≤ J.card ∧ J.card ≤ r - 1),
                (atkinU ℤ (m (r + 1))) ((invOneSubPow ℤ 1).val *
                    (betaCoeff m r J • auxHSeries ℤ ((J.sort (· ≤ ·)).map m)))) =
              ∑ J ∈ ((Icc 1 (r + 1)).powerset.filter
                  (fun J ↦ 1 ≤ J.card ∧ J.card ≤ r)).filter (fun J ↦ r + 1 ∈ J),
                betaCoeff m (r + 1) J • auxHSeries ℤ ((J.sort (· ≤ ·)).map m) := by
          have hterm :
              ∀ J ∈ (Icc 1 r).powerset.filter (fun J ↦ 1 ≤ J.card ∧ J.card ≤ r - 1),
                (atkinU ℤ (m (r + 1))) ((invOneSubPow ℤ 1).val *
                    (betaCoeff m r J • auxHSeries ℤ ((J.sort (· ≤ ·)).map m))) =
                betaCoeff m r J • auxHSeries ℤ (((insert (r + 1) J).sort (· ≤ ·)).map m) := by
            intro J hJ
            rw [Finset.mem_filter, Finset.mem_powerset] at hJ
            rw [mul_smul_comm, LinearMap.map_smul_of_tower,
              sort_insert_of_lt (fun x hx ↦ hIcc_lt x (hJ.1 hx)),
              List.map_append, List.map_singleton, auxHSeries_concat]
          rw [Finset.sum_congr rfl hterm]
          let T2 := (((Icc 1 (r + 1)).powerset.filter
              (fun J ↦ 1 ≤ J.card ∧ J.card ≤ r)).filter (fun J ↦ r + 1 ∈ J)).filter
              (fun J ↦ 2 ≤ J.card)
          have hsplit_T2 :
              ∑ J ∈ ((Icc 1 (r + 1)).powerset.filter
                  (fun J ↦ 1 ≤ J.card ∧ J.card ≤ r)).filter (fun J ↦ r + 1 ∈ J),
                betaCoeff m (r + 1) J • auxHSeries ℤ ((J.sort (· ≤ ·)).map m) =
              ∑ J ∈ T2, betaCoeff m (r + 1) J • auxHSeries ℤ ((J.sort (· ≤ ·)).map m) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun J hJ hJn ↦ ?_
            simp only [T2, Finset.mem_filter, Finset.mem_powerset, not_and] at hJ hJn
            rw [betaCoeff_mem_top_eq_zero m r hJ.2 (by have := hJn hJ; omega), zero_smul]
          rw [hsplit_T2]
          refine Finset.sum_nbij' (fun J ↦ insert (r + 1) J) (fun J ↦ J.erase (r + 1))
            ?_ ?_ ?_ ?_ ?_
          · intro J hJ
            simp only [T2, Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
            have hnot : r + 1 ∉ J := fun h ↦ by have := (Finset.mem_Icc.mp (hJ.1 h)).2; omega
            have hsub' : insert (r + 1) J ⊆ Icc 1 (r + 1) := fun x hx ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact Finset.mem_Icc.mpr ⟨Nat.add_one_pos r, le_rfl⟩
              · exact Finset.Icc_subset_Icc_right (Nat.le_succ r) (hJ.1 hx)
            have hcard := Finset.card_insert_of_notMem hnot
            exact ⟨⟨⟨hsub', by omega, by omega⟩, Finset.mem_insert_self _ _⟩, by omega⟩
          · intro J hJ
            simp only [T2, Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
            have hcard' := Finset.card_erase_of_mem hJ.1.2
            exact ⟨erase_top_subset_Icc hJ.1.1.1, by omega, by omega⟩
          · intro J hJ
            simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
            exact Finset.erase_insert (fun h ↦ by have := (Finset.mem_Icc.mp (hJ.1 h)).2; omega)
          · intro J hJ; simp only [T2, Finset.mem_filter] at hJ; exact Finset.insert_erase hJ.1.2
          · intro J hJ
            simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
            have hnot : r + 1 ∉ J := fun h ↦ by have := (Finset.mem_Icc.mp (hJ.1 h)).2; omega
            have hcard2 : 2 ≤ (insert (r + 1) J).card := by
              rw [Finset.card_insert_of_notMem hnot]; omega
            rw [betaCoeff_mem_top_of_two_le m r (Finset.mem_insert_self _ _) hcard2,
              Finset.erase_insert hnot]
        rw [htop_sum, atkinU_binomialPoleSeries hm_top (Nat.add_one_pos r)]
        have hIcc_split : Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) := hIcc_ins.symm
        have hsum_split :
            ∑ i ∈ Icc 1 (r + 1), rodsethAlpha (m (r + 1)) (r + 1) i • binomialPoleSeries ℤ i =
              rodsethAlpha (m (r + 1)) (r + 1) (r + 1) • binomialPoleSeries ℤ (r + 1) +
                ∑ i ∈ Icc 1 r, rodsethAlpha (m (r + 1)) (r + 1) i • binomialPoleSeries ℤ i := by
          rw [hIcc_split, Finset.sum_insert (by simp)]
        have hlead :
            (∏ j ∈ Icc 1 r, (m j : ℤ) ^ j) * (m (r + 1) : ℤ) ^ (r + 1) =
              ∏ j ∈ Icc 1 (r + 1), (m j : ℤ) ^ j := by
          rw [hIcc_split, Finset.prod_insert (by simp), mul_comm]
        rw [hsum_split, smul_add, smul_smul, rodsethAlpha_self hm_top (r + 1), hlead]
        let botSubsets := ((Icc 1 (r + 1)).powerset.filter
          (fun J ↦ 1 ≤ J.card ∧ J.card ≤ r)).filter (fun J ↦ r + 1 ∉ J)
        have hvalid_split :
            ∑ J ∈ (Icc 1 (r + 1)).powerset.filter (fun J ↦ 1 ≤ J.card ∧ J.card ≤ r),
                betaCoeff m (r + 1) J • auxHSeries ℤ ((J.sort (· ≤ ·)).map m) =
              (∑ J ∈ ((Icc 1 (r + 1)).powerset.filter
                  (fun J ↦ 1 ≤ J.card ∧ J.card ≤ r)).filter (fun J ↦ r + 1 ∈ J),
                betaCoeff m (r + 1) J • auxHSeries ℤ ((J.sort (· ≤ ·)).map m)) +
              (∑ J ∈ botSubsets,
                betaCoeff m (r + 1) J • auxHSeries ℤ ((J.sort (· ≤ ·)).map m)) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        have htail_sum :
            ((∏ j ∈ Icc 1 r, (m j : ℤ) ^ j) •
                ∑ i ∈ Icc 1 r, rodsethAlpha (m (r + 1)) (r + 1) i • binomialPoleSeries ℤ i) =
              - ∑ J ∈ botSubsets,
                betaCoeff m (r + 1) J • auxHSeries ℤ ((J.sort (· ≤ ·)).map m) := by
          rw [Finset.smul_sum]
          have hi_expand :
              ∀ i ∈ Icc 1 r,
                (∏ j ∈ Icc 1 r, (m j : ℤ) ^ j) •
                    (rodsethAlpha (m (r + 1)) (r + 1) i • binomialPoleSeries ℤ i) =
                  (prefProd m (r + 1) i * rodsethAlpha (m (r + 1)) (r + 1) i) •
                    auxHSeries ℤ (((Icc (r + 1 - i) r).sort (· ≤ ·)).map m) +
                  ∑ J ∈ botSubsets,
                    if J.card < i ∧ J ⊆ Icc (r + 1 - i) r then
                      (prefProd m (r + 1) i * rodsethAlpha (m (r + 1)) (r + 1) i *
                        betaCoeff (fun k ↦ m (r + 1 - i + k - 1)) i
                          (J.image (fun j ↦ j + i - r))) •
                        auxHSeries ℤ ((J.sort (· ≤ ·)).map m)
                    else 0 := by
            intro i hi
            obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi
            let m' : ℕ → ℕ := fun k ↦ m (r + 1 - i + k - 1)
            have hm' : ∀ k ∈ Icc 1 i, 1 ≤ m' k := fun k hk ↦ by
              have := Finset.mem_Icc.mp hk
              exact hm_sub (r + 1 - i + k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            have hpole_i :
                (∏ k ∈ Icc 1 i, (m' k : ℤ) ^ k) • binomialPoleSeries ℤ i =
                  auxHSeries ℤ (((Icc 1 i).sort (· ≤ ·)).map m') +
                    ∑ K ∈ (Icc 1 i).powerset.filter (fun K ↦ 1 ≤ K.card ∧ K.card ≤ i - 1),
                      betaCoeff m' i K • auxHSeries ℤ ((K.sort (· ≤ ·)).map m') := by
              rw [ih i (by omega) hi1 m' hm', sub_add_cancel]
            have hsort_tail :
                ((Icc 1 i).sort (· ≤ ·)).map m' = ((Icc (r + 1 - i) r).sort (· ≤ ·)).map m := by
              have himg_down : (Icc (r + 1 - i) r).image (fun j ↦ j + i - r) = Icc 1 i := by
                simpa [Nat.sub_self] using
                  image_shift_down_Icc (r := r) (i := i) (s := i) le_rfl hir
              rw [← himg_down]
              exact map_sort_image_shift_down m Subset.rfl hir
            rw [smul_smul, prod_Icc_eq_prefProd_mul m hi1 hir,
              show prefProd m (r + 1) i * (∏ k ∈ Icc 1 i, (m' k : ℤ) ^ k) *
                  rodsethAlpha (m (r + 1)) (r + 1) i =
                (prefProd m (r + 1) i * rodsethAlpha (m (r + 1)) (r + 1) i) *
                  (∏ k ∈ Icc 1 i, (m' k : ℤ) ^ k) by ring,
              ← smul_smul, hpole_i, hsort_tail, smul_add]
            congr 1
            have hbot_eq :
                botSubsets.filter (fun J ↦ J.card < i ∧ J ⊆ Icc (r + 1 - i) r) =
                  ((Icc 1 (r + 1)).powerset.filter (fun J ↦ 1 ≤ J.card ∧ J.card ≤ r)).filter
                    (fun J ↦ r + 1 ∉ J ∧ J ⊆ Icc (r + 1 - i) r ∧ J.card < i) := by
              ext J; simp only [botSubsets, Finset.mem_filter]; tauto
            rw [Finset.smul_sum, ← Finset.sum_filter, hbot_eq, ← validSubsets_image_shift hir,
              Finset.sum_image]
            · refine Finset.sum_congr rfl fun K hK ↦ ?_
              rw [Finset.mem_filter, Finset.mem_powerset] at hK
              have hJtail : K.image (fun k ↦ k + r - i) ⊆ Icc (r + 1 - i) r := fun x hx ↦ by
                rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
                have := Finset.mem_Icc.mp (hK.1 hk); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              have himg_back := shift_down_up_image_eq hK.1 hir
              have hsort_back :
                  ((K.image (fun k ↦ k + r - i)).sort (· ≤ ·)).map m =
                    (K.sort (· ≤ ·)).map m' := by
                rw [← map_sort_image_shift_down m hJtail hir, himg_back]
              rw [himg_back, hsort_back, smul_smul]
            · intro K₁ hK₁ K₂ hK₂ heq
              rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hK₁ hK₂
              have h1 := shift_down_up_image_eq hK₁.1 hir
              have h2 := shift_down_up_image_eq hK₂.1 hir
              dsimp only at heq
              rw [← h1, ← h2, heq]
          rw [Finset.sum_congr rfl hi_expand, Finset.sum_add_distrib]
          have hfirst :
              (∑ i ∈ Icc 1 r,
                  (prefProd m (r + 1) i * rodsethAlpha (m (r + 1)) (r + 1) i) •
                    auxHSeries ℤ (((Icc (r + 1 - i) r).sort (· ≤ ·)).map m)) =
                ∑ J ∈ botSubsets,
                  if J = Icc (r + 1 - J.card) r then
                    (prefProd m (r + 1) J.card * rodsethAlpha (m (r + 1)) (r + 1) J.card) •
                      auxHSeries ℤ ((J.sort (· ≤ ·)).map m)
                  else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_nbij' (fun i ↦ Icc (r + 1 - i) r) Finset.card ?_ ?_ ?_ ?_ ?_
            · intro i hi
              obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi
              have hcard : (Icc (r + 1 - i) r).card = i := by rw [Nat.card_Icc]; omega
              have hsub : Icc (r + 1 - i) r ⊆ Icc 1 (r + 1) := fun x hx ↦ by
                have := Finset.mem_Icc.mp hx; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              have hnot : r + 1 ∉ Icc (r + 1 - i) r := by rw [Finset.mem_Icc]; omega
              simp only [botSubsets, Finset.mem_filter, Finset.mem_powerset]
              exact ⟨⟨⟨hsub, by omega, by omega⟩, hnot⟩, by rw [hcard]⟩
            · intro J hJ
              simp only [botSubsets, Finset.mem_filter, Finset.mem_powerset] at hJ
              exact Finset.mem_Icc.mpr ⟨hJ.1.1.2.1, hJ.1.1.2.2⟩
            · intro i hi; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi; rw [Nat.card_Icc]; omega
            · intro J hJ; simp only [Finset.mem_filter] at hJ; exact hJ.2.symm
            · intro i hi; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi
              have hcard : (Icc (r + 1 - i) r).card = i := by rw [Nat.card_Icc]; omega
              rw [hcard]
          rw [hfirst, Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun J hJ ↦ ?_
          simp only [botSubsets, Finset.mem_filter, Finset.mem_powerset] at hJ
          obtain ⟨⟨hJsub1, hJ1, hJr⟩, hnot⟩ := hJ
          have hJsub := subset_Icc_of_notMem_top hJsub1 hnot
          have hsplit_inner :
              (∑ i ∈ Icc 1 r,
                  if J.card < i ∧ J ⊆ Icc (r + 1 - i) r then
                    (prefProd m (r + 1) i * rodsethAlpha (m (r + 1)) (r + 1) i *
                      betaCoeff (fun k ↦ m (r + 1 - i + k - 1)) i
                        (J.image (fun j ↦ j + i - r))) •
                      auxHSeries ℤ ((J.sort (· ≤ ·)).map m)
                  else 0) =
                ∑ i ∈ Icc (J.card + 1) r,
                  if J ⊆ Icc (r + 1 - i) r then
                    (prefProd m (r + 1) i * rodsethAlpha (m (r + 1)) (r + 1) i *
                      betaCoeff (fun k ↦ m (r + 1 - i + k - 1)) i
                        (J.image (fun j ↦ j + i - r))) •
                      auxHSeries ℤ ((J.sort (· ≤ ·)).map m)
                  else 0 := by
            rw [← Finset.sum_filter]; symm; rw [← Finset.sum_filter]; congr 1
            ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨fun ⟨⟨hi1, hi2⟩, hsub⟩ ↦ ⟨⟨by omega, hi2⟩, by omega, hsub⟩,
              fun ⟨⟨_, hi2⟩, hlt, hsub⟩ ↦ ⟨⟨by omega, hi2⟩, hsub⟩⟩
          rw [hsplit_inner]
          set s := J.card
          by_cases htail : J = Icc (r + 1 - s) r
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd htail h]
            have hsum_tail :
                (∑ i ∈ Icc (s + 1) r,
                    if J ⊆ Icc (r + 1 - i) r then
                      (prefProd m (r + 1) i * rodsethAlpha (m (r + 1)) (r + 1) i *
                        betaCoeff (fun k ↦ m (r + 1 - i + k - 1)) i
                          (J.image (fun j ↦ j + i - r))) •
                        auxHSeries ℤ ((J.sort (· ≤ ·)).map m)
                    else 0) =
                  ∑ i ∈ Icc (s + 1) r,
                    (prefProd m (r + 1) i * rodsethAlpha (m (r + 1)) (r + 1) i *
                      betaCoeff (fun k ↦ m (r + 1 - i + k - 1)) i
                        (Icc (i - s + 1) i)) •
                      auxHSeries ℤ ((J.sort (· ≤ ·)).map m) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              obtain ⟨_, hir⟩ := Finset.mem_Icc.mp hi
              have hsub_i : J ⊆ Icc (r + 1 - i) r := by
                rw [htail]; intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hsub_i h, htail,
                image_shift_down_Icc (s := s) (by omega) hir]
            rw [hsum_tail, ← Finset.sum_smul, ← add_smul]
            conv_rhs => rw [htail, betaCoeff_tail_interval m hJ1 hJr, neg_smul, neg_neg, ← htail]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htail, zero_add]
            have hsum_other :
                (∑ i ∈ Icc (s + 1) r,
                    if J ⊆ Icc (r + 1 - i) r then
                      (prefProd m (r + 1) i * rodsethAlpha (m (r + 1)) (r + 1) i *
                        betaCoeff (fun k ↦ m (r + 1 - i + k - 1)) i
                          (J.image (fun j ↦ j + i - r))) •
                        auxHSeries ℤ ((J.sort (· ≤ ·)).map m)
                    else 0) =
                  (∑ i ∈ Icc (s + 1) r,
                    if J ⊆ Icc (r + 1 - i) r then
                      prefProd m (r + 1) i * rodsethAlpha (m (r + 1)) (r + 1) i *
                        betaCoeff (fun k ↦ m (r + 1 - i + k - 1)) i
                          (J.image (fun j ↦ j + i - r))
                    else 0) • auxHSeries ℤ ((J.sort (· ≤ ·)).map m) := by
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs <;> simp
            rw [hsum_other, betaCoeff_other m hJsub hJ1 hJr htail, neg_smul, neg_neg]
        rw [Nat.add_sub_cancel, hvalid_split, htail_sum]
        abel

/-- General recursive expansion of $H_{(m_1,\dots,m_r)}$ over $h_r$ and lower auxiliary series
$H_{(m_j)_{j \in J}}$ with $1 \le |J| \le r - 1$, using the repaired sign in `betaCoeff`. -/
theorem auxHSeries_eq_binomialPoleSeries_sub_sum_betaCoeff {R : Type*} [CommRing R]
    {r : ℕ} (hr : 1 ≤ r) {m : ℕ → ℕ} (hm : ∀ j ∈ Icc 1 r, 1 ≤ m j) :
    auxHSeries R (((Icc 1 r).sort (· ≤ ·)).map m) =
      (∏ j ∈ Icc 1 r, (m j : ℤ) ^ j) • binomialPoleSeries R r -
        ∑ J ∈ (Icc 1 r).powerset.filter (fun J ↦ 1 ≤ J.card ∧ J.card ≤ r - 1),
          betaCoeff m r J • auxHSeries R ((J.sort (· ≤ ·)).map m) := by
  have hint := congrArg (map (Int.castRingHom R))
    (auxHSeries_eq_binomialPoleSeries_sub_sum_betaCoeff_int r hr m hm)
  simpa [map_auxHSeries, map_sub, map_zsmul, map_sum, map_binomialPoleSeries] using hint

/-- Counterexample refuting the printed sign in the `HCongLem3` recurrence at $r = 2$,
$m_1 = m_2 = 2$: the printed rule yields $\beta_{(1)}(2, 2) = \alpha_{2, 2}(1) = -1$ and
$\beta_{(2)}(2, 2) = 0$, which contradicts the $X^1$-coefficient of $H_{(2, 2)}$. -/
theorem not_exists_beta_printed_rec_two :
    ¬ ∃ β₁ β₂ : ℤ,
      β₁ = rodsethAlpha 2 2 1 ∧ β₂ = 0 ∧
        auxHSeries ℤ [2, 2] =
          (2 * 2 ^ 2 : ℤ) • binomialPoleSeries ℤ 2 -
            β₁ • auxHSeries ℤ [2] - β₂ • auxHSeries ℤ [2] := by
  rintro ⟨β₁, β₂, rfl, rfl, h⟩
  have hc := congrArg (PowerSeries.coeff 1) h
  rw [auxHSeries_pair_eq (R := ℤ) (by decide : 1 ≤ 2) (by decide : 1 ≤ 2),
    auxHSeries_singleton_eq (R := ℤ) (by decide : 1 ≤ 2),
    rodsethAlpha_two_one (by decide : 1 ≤ 2)] at hc
  simp only [map_sub, map_zsmul, coeff_succ_binomialPoleSeries, zero_add, smul_eq_mul,
    zero_smul, sub_zero] at hc
  norm_num at hc

/-! ### Divisibility properties of $\beta_J(m_1, \dots, m_r)$ -/

private lemma dvd_prefProd_of_Icc {m : ℕ → ℕ} {r i : ℕ} (hir : i ≤ r) :
    (∏ t ∈ Icc 1 (r - i), (gcdQuot (m t) t : ℤ)) ∣ prefProd m (r + 1) i := by
  have hsub : r + 1 - i - 1 = r - i := by omega
  rw [prefProd_def, Nat.add_sub_cancel, hsub]
  refine dvd_mul_of_dvd_left (Finset.prod_dvd_prod_of_dvd _ _ fun t ht ↦ ?_) _
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  exact (natCast_gcdQuot_dvd_self (m t) t).trans (dvd_pow_self _ (by omega))

private lemma prod_natCast_dvd_prefProd {m : ℕ → ℕ} {r i : ℕ} (hir : i < r) :
    (∏ t ∈ Icc 1 r, (m t : ℤ)) ∣ prefProd m (r + 1) i := by
  have hunion : Icc 1 r = Icc 1 (r - i) ∪ Icc (r + 1 - i) r := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Icc 1 (r - i)) (Icc (r + 1 - i) r) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
  have hsub : r + 1 - i - 1 = r - i := by omega
  rw [hunion, Finset.prod_union hdisj, prefProd_def, Nat.add_sub_cancel, hsub]
  refine mul_dvd_mul
    (Finset.prod_dvd_prod_of_dvd _ _ fun t ht ↦
      dvd_pow_self _ (by have := (Finset.mem_Icc.mp ht).1; omega))
    (Finset.prod_dvd_prod_of_dvd _ _ fun t _ ↦ dvd_pow_self _ (by omega))

/-- General divisibility of $\beta_J(m_1, \dots, m_r)$ by
$\prod_{t \in \{1,\dots,r\} \setminus J} \mu(m_t, t)$ for $r \ge 1$, $m_j \ge 1$, and
$J \subseteq \{1, \dots, r\}$ with $1 \le |J| \le r - 1$. -/
theorem prod_gcdQuot_dvd_betaCoeff {r : ℕ} (hr : 1 ≤ r) {m : ℕ → ℕ}
    (hm : ∀ j ∈ Icc 1 r, 1 ≤ m j) {J : Finset ℕ} (hJsub : J ⊆ Icc 1 r)
    (hJ1 : 1 ≤ J.card) (hJr : J.card ≤ r - 1) :
    (∏ t ∈ Icc 1 r \ J, (gcdQuot (m t) t : ℤ)) ∣ betaCoeff m r J := by
  induction r using Nat.strongRecOn generalizing m J with
  | ind r ih =>
    cases r with
    | zero => omega
    | succ r =>
      rcases r.eq_zero_or_pos with rfl | hrpos
      · omega
      · rw [Nat.add_sub_cancel] at hJr
        have hm_sub : ∀ j ∈ Icc 1 r, 1 ≤ m j :=
          fun j hj ↦ hm j (Finset.Icc_subset_Icc_right (Nat.le_succ r) hj)
        have hm_top : 1 ≤ m (r + 1) :=
          hm (r + 1) (Finset.mem_Icc.mpr ⟨Nat.add_one_pos r, le_rfl⟩)
        by_cases htop : r + 1 ∈ J
        · by_cases hcard1 : J.card = 1
          · rw [betaCoeff_mem_top_eq_zero m r htop hcard1]; exact dvd_zero _
          · have hcard2 : 2 ≤ J.card := by omega
            rw [betaCoeff_mem_top_of_two_le m r htop hcard2]
            have hJsub' := erase_top_subset_Icc hJsub
            have hcard' := Finset.card_erase_of_mem htop
            have hsdiff : Icc 1 (r + 1) \ J = Icc 1 r \ J.erase (r + 1) := by
              ext t; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_erase]
              refine ⟨fun ⟨⟨ht1, ht2⟩, hnt⟩ ↦ ⟨⟨ht1, by
                have hne : t ≠ r + 1 := fun h ↦ hnt (h ▸ htop)
                omega⟩, fun h ↦ hnt h.2⟩,
                fun ⟨⟨ht1, ht2⟩, hnt⟩ ↦ ⟨⟨ht1, by omega⟩, fun h ↦ hnt ⟨by omega, h⟩⟩⟩
            rw [hsdiff]
            exact ih r (Nat.lt_succ_self r) hrpos hm_sub hJsub' (by omega) (by omega)
        · have hJsub' := subset_Icc_of_notMem_top hJsub htop
          have hsdiff : Icc 1 (r + 1) \ J = insert (r + 1) (Icc 1 r \ J) := by
            ext t; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert]
            constructor
            · rintro ⟨⟨ht1, ht2⟩, hnt⟩
              rcases eq_or_lt_of_le ht2 with rfl | hlt
              · exact Or.inl rfl
              · exact Or.inr ⟨⟨ht1, by omega⟩, hnt⟩
            · rintro (rfl | ⟨⟨ht1, ht2⟩, hnt⟩)
              · exact ⟨⟨Nat.add_one_pos r, le_rfl⟩, htop⟩
              · exact ⟨⟨ht1, by omega⟩, hnt⟩
          have hnot_sdiff : r + 1 ∉ Icc 1 r \ J := by
            simp only [Finset.mem_sdiff, Finset.mem_Icc, not_and]; intro; omega
          rw [hsdiff, Finset.prod_insert hnot_sdiff]
          set s := J.card
          have h_term_dvd :
              ∀ i ∈ Icc (s + 1) r,
                (gcdQuot (m (r + 1)) (r + 1) : ℤ) *
                    (∏ t ∈ Icc 1 r \ J, (gcdQuot (m t) t : ℤ)) ∣
                  if J ⊆ Icc (r + 1 - i) r then
                    prefProd m (r + 1) i * rodsethAlpha (m (r + 1)) (r + 1) i *
                      betaCoeff (fun k ↦ m (r + 1 - i + k - 1)) i
                        (J.image (fun j ↦ j + i - r))
                  else 0 := by
            intro i hi
            obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi
            split_ifs with hsub_i
            · have halpha := gcdQuot_dvd_rodsethAlpha hm_top (Nat.add_one_pos r) i
              rcases eq_or_lt_of_le hir with hir_eq | hilt
              · subst hir_eq
                have himg : J.image (fun j ↦ j + i - i) = J := by ext j; simp
                have hcongr :
                    betaCoeff (fun k ↦ m (i + 1 - i + k - 1)) i (J.image (fun j ↦ j + i - i)) =
                      betaCoeff m i J := by
                  rw [himg]
                  refine betaCoeff_congr (fun k hk ↦ ?_) J
                  have := Finset.mem_Icc.mp hk
                  congr 1; omega
                rw [hcongr]
                have hbeta := ih i (Nat.lt_succ_self i) hrpos hm_sub hJsub' hJ1 (by omega)
                rw [mul_assoc]
                exact dvd_mul_of_dvd_right (mul_dvd_mul halpha hbeta) _
              · have hnat_prod :
                    (∏ t ∈ Icc 1 r \ J, (gcdQuot (m t) t : ℤ)) ∣ ∏ t ∈ Icc 1 r, (m t : ℤ) :=
                  (Finset.prod_dvd_prod_of_subset (Icc 1 r \ J) (Icc 1 r)
                      (fun t ↦ (gcdQuot (m t) t : ℤ)) Finset.sdiff_subset).trans
                    (Finset.prod_dvd_prod_of_dvd _ _ fun t _ ↦ natCast_gcdQuot_dvd_self (m t) t)
                have hpref := hnat_prod.trans (prod_natCast_dvd_prefProd hilt)
                rw [mul_comm (gcdQuot (m (r + 1)) (r + 1) : ℤ)]
                exact dvd_mul_of_dvd_left (mul_dvd_mul hpref halpha) _
            · exact dvd_zero _
          by_cases htail : J = Icc (r + 1 - s) r
          · conv_rhs => rw [htail, betaCoeff_tail_interval m hJ1 hJr]
            refine dvd_neg.mpr (dvd_add ?_ (Finset.dvd_sum fun i hi ↦ ?_))
            · have hsdiff_tail : Icc 1 r \ J = Icc 1 (r - s) := by
                rw [htail]; ext t; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
              rw [hsdiff_tail]
              rw [mul_comm (prefProd m (r + 1) s)]
              exact mul_dvd_mul
                (gcdQuot_dvd_rodsethAlpha hm_top (Nat.add_one_pos r) s)
                (dvd_prefProd_of_Icc hJr)
            · have hi' := Finset.mem_Icc.mp hi
              have hsub_i : J ⊆ Icc (r + 1 - i) r := by
                rw [htail]; intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
              have himg_i : J.image (fun j ↦ j + i - r) = Icc (i - s + 1) i := by
                rw [htail]; exact image_shift_down_Icc (s := s) (by omega) hi'.2
              have hdvd := h_term_dvd i hi
              rwa [ite_eq_left_iff.mpr fun h ↦ absurd hsub_i h, himg_i] at hdvd
          · rw [betaCoeff_other m hJsub' hJ1 hJr htail]
            exact dvd_neg.mpr (Finset.dvd_sum fun i hi ↦ h_term_dvd i hi)

private lemma pow_div_gcd_two_dvd_pow_div_gcd_two {m a b : ℕ} (hm : 1 ≤ m)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    m ^ a / Nat.gcd m 2 ∣ m ^ b / Nat.gcd m 2 := by
  have hd_pos : 0 < Nat.gcd m 2 := Nat.gcd_pos_of_pos_left 2 hm
  have hda : Nat.gcd m 2 ∣ m ^ a := (Nat.gcd_dvd_left m 2).trans (dvd_pow_self m (by omega))
  have hdb : Nat.gcd m 2 ∣ m ^ b := (Nat.gcd_dvd_left m 2).trans (dvd_pow_self m (by omega))
  refine ⟨m ^ (b - a), Nat.eq_of_mul_eq_mul_right hd_pos ?_⟩
  calc
    m ^ b / Nat.gcd m 2 * Nat.gcd m 2 = m ^ b := Nat.div_mul_cancel hdb
    _ = m ^ a * m ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab]
    _ = m ^ a / Nat.gcd m 2 * m ^ (b - a) * Nat.gcd m 2 := by
      rw [mul_right_comm, Nat.div_mul_cancel hda]

private lemma pow_div_gcd_two_dvd_prefProd {m r i : ℕ} (hi1 : 1 ≤ i) (hir : i < r) :
    ((m ^ r / Nat.gcd m 2 : ℕ) : ℤ) ∣ prefProd (fun _ ↦ m) (r + 1) i := by
  have hsub : r + 1 - i - 1 = r - i := by omega
  rw [prefProd_def, Nat.add_sub_cancel, hsub]
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const, Nat.card_Icc, ← pow_mul, ← pow_add,
    ← Nat.cast_pow]
  refine Int.ofNat_dvd.mpr ((Nat.div_dvd_of_dvd ?_).trans (Nat.pow_dvd_pow m ?_))
  · exact (Nat.gcd_dvd_left m 2).trans (dvd_pow_self m (by omega))
  · have h1 : r - i ≤ ∑ x ∈ Icc 1 (r - i), x := by
      calc r - i = ∑ _x ∈ Icc 1 (r - i), 1 := by simp [Nat.card_Icc]
        _ ≤ ∑ x ∈ Icc 1 (r - i), x := Finset.sum_le_sum fun x hx ↦ (Finset.mem_Icc.mp hx).1
    have h2 : i ≤ (r - i) * (r + 1 - (r + 1 - i)) := by
      rw [show r + 1 - (r + 1 - i) = i by omega]
      exact Nat.le_mul_of_pos_left i (by omega)
    omega

/-- Constant-base divisibility: when $m_1 = \dots = m_r = m \ge 1$,
$(m^{r - |J|} / \gcd(m, 2)) \mid \beta_J(m, \dots, m)$ for $J \subseteq \{1, \dots, r\}$
with $1 \le |J| \le r - 1$. -/
theorem pow_div_gcd_two_dvd_betaCoeff_const {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    {J : Finset ℕ} (hJsub : J ⊆ Icc 1 r) (hJ1 : 1 ≤ J.card) (hJr : J.card ≤ r - 1) :
    ((m ^ (r - J.card) / Nat.gcd m 2 : ℕ) : ℤ) ∣ betaCoeff (fun _ ↦ m) r J := by
  induction r using Nat.strongRecOn generalizing J with
  | ind r ih =>
    cases r with
    | zero => omega
    | succ r =>
      rcases r.eq_zero_or_pos with rfl | hrpos
      · omega
      · rw [Nat.add_sub_cancel] at hJr
        by_cases htop : r + 1 ∈ J
        · by_cases hcard1 : J.card = 1
          · rw [betaCoeff_mem_top_eq_zero _ r htop hcard1]; exact dvd_zero _
          · have hcard2 : 2 ≤ J.card := by omega
            rw [betaCoeff_mem_top_of_two_le _ r htop hcard2]
            have hJsub' := erase_top_subset_Icc hJsub
            have hcard' := Finset.card_erase_of_mem htop
            rw [show r + 1 - J.card = r - (J.erase (r + 1)).card by omega]
            exact ih r (Nat.lt_succ_self r) hrpos hJsub' (by omega) (by omega)
        · have hJsub' := subset_Icc_of_notMem_top hJsub htop
          set s := J.card
          have hd_mono_r :
              ((m ^ (r + 1 - s) / Nat.gcd m 2 : ℕ) : ℤ) ∣
                ((m ^ r / Nat.gcd m 2 : ℕ) : ℤ) :=
            Int.ofNat_dvd.mpr (pow_div_gcd_two_dvd_pow_div_gcd_two hm (by omega) (by omega))
          have halpha_r :
              ((m ^ (r + 1 - s) / Nat.gcd m 2 : ℕ) : ℤ) ∣ rodsethAlpha m (r + 1) r :=
            hd_mono_r.trans (by
              simpa [Nat.add_sub_cancel] using
                pow_div_gcd_two_dvd_rodsethAlpha_pred hm (by omega : 2 ≤ r + 1))
          have h_term_dvd :
              ∀ i ∈ Icc (s + 1) r,
                ((m ^ (r + 1 - s) / Nat.gcd m 2 : ℕ) : ℤ) ∣
                  if J ⊆ Icc (r + 1 - i) r then
                    prefProd (fun _ ↦ m) (r + 1) i * rodsethAlpha m (r + 1) i *
                      betaCoeff (fun _ ↦ m) i (J.image (fun j ↦ j + i - r))
                  else 0 := by
            intro i hi
            obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi
            split_ifs
            · rcases eq_or_lt_of_le hir with rfl | hilt
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right halpha_r _) _
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                  (hd_mono_r.trans (pow_div_gcd_two_dvd_prefProd (m := m) (by omega) hilt)) _) _
            · exact dvd_zero _
          by_cases htail : J = Icc (r + 1 - s) r
          · conv_rhs => rw [htail, betaCoeff_tail_interval (fun _ ↦ m) hJ1 hJr]
            refine dvd_neg.mpr (dvd_add ?_ (Finset.dvd_sum fun i hi ↦ ?_))
            · rcases eq_or_lt_of_le hJr with hsr | hslt
              · rw [hsr]; exact dvd_mul_of_dvd_right (by simpa [hsr] using halpha_r) _
              · exact dvd_mul_of_dvd_left
                  (hd_mono_r.trans (pow_div_gcd_two_dvd_prefProd hJ1 hslt)) _
            · have hi' := Finset.mem_Icc.mp hi
              have hsub_i : J ⊆ Icc (r + 1 - i) r := by
                rw [htail]; intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
              have himg_i : J.image (fun j ↦ j + i - r) = Icc (i - s + 1) i := by
                rw [htail]; exact image_shift_down_Icc (s := s) (by omega) hi'.2
              have hdvd := h_term_dvd i hi
              rwa [ite_eq_left_iff.mpr fun h ↦ absurd hsub_i h, himg_i] at hdvd
          · rw [betaCoeff_other (fun _ ↦ m) hJsub' hJ1 hJr htail]
            exact dvd_neg.mpr (Finset.dvd_sum fun i hi ↦ h_term_dvd i hi)

/-! ### Coefficient divisibilities for $H_{(m_1, \dots, m_r)}$ -/

private lemma le_getElem_of_pairwise_nodup {l : List ℕ} (hp : l.Pairwise (· ≤ ·))
    (hn : l.Nodup) (hpos : ∀ x ∈ l, 1 ≤ x) {k : ℕ} (hk : k < l.length) : k + 1 ≤ l[k] := by
  have hle := List.pairwise_iff_getElem.mp hp
  induction k with
  | zero => exact hpos l[0] (List.getElem_mem hk)
  | succ k ih =>
    have h1 := hle k (k + 1) (by omega) hk (Nat.lt_succ_self k)
    have hne : l[k] ≠ l[k + 1] := fun h ↦ by
      have := hn.getElem_inj_iff.mp h
      omega
    have ihk := ih (by omega)
    omega

private lemma list_Ico_one_getElem {s k : ℕ} (hk : k < (List.Ico 1 (s + 1)).length) :
    (List.Ico 1 (s + 1))[k] = k + 1 := by
  have h0 : List.Ico 1 (s + 1) = (List.Ico 0 s).map (1 + ·) := by
    rw [List.Ico.map_add, zero_add]
  have hks : k < s := by simpa [List.Ico.length] using hk
  simp only [h0, List.getElem_map, List.Ico.zero_bot, List.getElem_range]
  omega

/-- Coefficient divisibility for $H_{(m_1, \dots, m_r)}$: for every $r \ge 1$, sequence
$m$ with $m_j \ge 1$ ($1 \le j \le r$), and $n \in \mathbb{N}$,
$\prod_{t=1}^r \mathcal{M}(m_t, t) \mid [X^n] H_{(m_1, \dots, m_r)}$. -/
theorem prod_lcmGcdQuot_dvd_coeff_auxHSeries {r : ℕ} (hr : 1 ≤ r) {m : ℕ → ℕ}
    (hm : ∀ j ∈ Icc 1 r, 1 ≤ m j) (n : ℕ) :
    (∏ t ∈ Icc 1 r, (lcmGcdQuot (m t) t : ℤ)) ∣
      (auxHSeries ℤ ((List.Ico 1 (r + 1)).map m)).coeff n := by
  induction r using Nat.strongRecOn generalizing m with
  | ind r ih =>
    rw [← sort_Icc_eq_Ico 1 r, auxHSeries_eq_binomialPoleSeries_sub_sum_betaCoeff hr hm]
    simp only [map_sub, map_zsmul, map_sum, smul_eq_mul]
    refine dvd_sub ?_ (Finset.dvd_sum fun J hJ ↦ ?_)
    · refine dvd_mul_of_dvd_left (Finset.prod_dvd_prod_of_dvd _ _ fun t ht ↦ ?_) _
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      exact (natCast_lcmGcdQuot_dvd_self (m t) t).trans (dvd_pow_self _ (by omega))
    · rw [Finset.mem_filter, Finset.mem_powerset] at hJ
      obtain ⟨hJsub, hJ1, hJr⟩ := hJ
      have hM_split :
          ∏ t ∈ Icc 1 r, (lcmGcdQuot (m t) t : ℤ) =
            (∏ t ∈ Icc 1 r \ J, (lcmGcdQuot (m t) t : ℤ)) *
              (∏ t ∈ J, (lcmGcdQuot (m t) t : ℤ)) := by
        rw [← Finset.prod_sdiff hJsub, mul_comm]
      rw [hM_split]
      refine mul_dvd_mul ?_ ?_
      · refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ fun t ht ↦ ?_)
          (prod_gcdQuot_dvd_betaCoeff hr hm hJsub hJ1 hJr)
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp ht).1).1
        exact Int.ofNat_dvd.mpr (lcmGcdQuot_dvd_gcdQuot_self ht1)
      · let s := J.card
        let l := J.sort (· ≤ ·)
        have hlen : l.length = s := J.length_sort (· ≤ ·)
        let nseq : ℕ → ℕ := fun u ↦ m (l.getD (u - 1) 1)
        have hget : ∀ {u : ℕ} (hu1 : 1 ≤ u) (hus : u ≤ s),
            l.getD (u - 1) 1 = l[u - 1]'(by rw [hlen]; omega) := fun _ _ ↦ by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hlen]; omega), Option.getD_some]
        have hnseq : ∀ u ∈ Icc 1 s, 1 ≤ nseq u := fun u hu ↦ by
          have hu' := Finset.mem_Icc.mp hu
          dsimp only [nseq]
          rw [hget hu'.1 hu'.2]
          exact hm _ (hJsub ((J.mem_sort (· ≤ ·)).mp (List.getElem_mem _)))
        have hmap_eq : (List.Ico 1 (s + 1)).map nseq = l.map m := by
          refine List.ext_getElem (by simp [List.Ico.length, hlen]) fun k hk1 hk2 ↦ ?_
          simp only [List.getElem_map]
          have hko : k < s := by simpa [hlen] using hk2
          have hkl : k < (List.Ico 1 (s + 1)).length := by simpa [List.Ico.length] using hko
          rw [list_Ico_one_getElem hkl]
          dsimp only [nseq]
          rw [hget (Nat.add_one_pos k) (by omega)]
          simp only [Nat.add_sub_cancel]
        have ih_s := ih s (by omega) hJ1 hnseq
        rw [hmap_eq] at ih_s
        refine dvd_trans ?_ ih_s
        have hprod_bij :
            ∏ t ∈ J, (lcmGcdQuot (m t) t : ℤ) =
              ∏ u ∈ Icc 1 s, (lcmGcdQuot (nseq u) (l.getD (u - 1) 1) : ℤ) := by
          symm
          refine Finset.prod_bij (fun u _ ↦ l.getD (u - 1) 1)
            (fun u hu ↦ by
              have hu' := Finset.mem_Icc.mp hu
              rw [hget hu'.1 hu'.2]
              exact (J.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
            (fun u₁ hu₁ u₂ hu₂ heq ↦ by
              have h1 := Finset.mem_Icc.mp hu₁
              have h2 := Finset.mem_Icc.mp hu₂
              rw [hget h1.1 h1.2, hget h2.1 h2.2] at heq
              have hinj := (J.sort_nodup (· ≤ ·)).getElem_inj_iff.mp heq
              omega)
            (fun t ht ↦ by
              obtain ⟨k, hk, hkt⟩ := List.getElem_of_mem ((J.mem_sort (· ≤ ·)).mpr ht)
              refine ⟨k + 1, Finset.mem_Icc.mpr ⟨Nat.add_one_pos k, by rw [hlen] at hk; omega⟩,
                ?_⟩
              rw [hget (Nat.add_one_pos k) (by rw [hlen] at hk; omega)]
              simpa [Nat.add_sub_cancel] using hkt)
            (fun u _ ↦ rfl)
        rw [hprod_bij]
        refine Finset.prod_dvd_prod_of_dvd _ _ fun u hu ↦ ?_
        have hu' := Finset.mem_Icc.mp hu
        rw [hget hu'.1 hu'.2]
        have hle : u ≤ l[u - 1]'(by rw [hlen]; omega) := by
          have hpos : ∀ x ∈ l, 1 ≤ x := fun x hx ↦
            (Finset.mem_Icc.mp (hJsub ((J.mem_sort (· ≤ ·)).mp hx))).1
          have hget' := le_getElem_of_pairwise_nodup
            (J.pairwise_sort (· ≤ ·)) (J.sort_nodup (· ≤ ·)) hpos
            (k := u - 1) (by rw [hlen]; omega)
          change u - 1 + 1 ≤ l[u - 1]'(by rw [hlen]; omega) at hget'
          omega
        exact natCast_lcmGcdQuot_anti_dvd hle

/-- Interval-list version of coefficient divisibility for $H_{(m_a, \dots, m_b)}$:
$\prod_{t=a}^b \mathcal{M}(m_t, t + 1 - a) \mid [X^n] H_{(m_a, \dots, m_b)}$. -/
theorem prod_lcmGcdQuot_dvd_coeff_auxHSeries_Ico {a b : ℕ} {m : ℕ → ℕ}
    (hm : ∀ j ∈ Icc a b, 1 ≤ m j) (n : ℕ) :
    (∏ t ∈ Icc a b, (lcmGcdQuot (m t) (t + 1 - a) : ℤ)) ∣
      (auxHSeries ℤ ((List.Ico a (b + 1)).map m)).coeff n := by
  by_cases hab : a ≤ b
  · let r := b + 1 - a
    let m' : ℕ → ℕ := fun k ↦ m (k + a - 1)
    have hm' : ∀ j ∈ Icc 1 r, 1 ≤ m' j := fun j hj ↦ by
      have hj' := Finset.mem_Icc.mp hj
      exact hm (j + a - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hIco : (List.Ico 1 (r + 1)).map m' = (List.Ico a (b + 1)).map m := by
      have hshift : List.Ico a (b + 1) = (List.Ico 1 (r + 1)).map (fun k ↦ k + a - 1) := by
        have h2 : List.Ico 1 (r + 1) = (List.Ico 0 r).map (1 + ·) := by
          rw [List.Ico.map_add, zero_add]
        have ha_add : List.Ico a (b + 1) = (List.Ico 0 r).map (a + ·) := by
          rw [List.Ico.map_add, zero_add, show r + a = b + 1 by omega]
        rw [ha_add, h2, List.map_map]
        refine List.map_congr_left fun k _ ↦ ?_
        dsimp only [Function.comp_apply]; omega
      rw [hshift, List.map_map]; rfl
    have hprod :
        ∏ t ∈ Icc a b, (lcmGcdQuot (m t) (t + 1 - a) : ℤ) =
          ∏ j ∈ Icc 1 r, (lcmGcdQuot (m' j) j : ℤ) := by
      refine Finset.prod_nbij' (fun t ↦ t + 1 - a) (fun j ↦ j + a - 1)
        (fun t ht ↦ by rw [Finset.mem_Icc] at ht ⊢; omega)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
        (fun t ht ↦ by rw [Finset.mem_Icc] at ht; omega)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
        (fun t ht ↦ ?_)
      rw [Finset.mem_Icc] at ht
      dsimp only [m']
      rw [show t + 1 - a + a - 1 = t by omega]
    rw [hprod, ← hIco]
    exact prod_lcmGcdQuot_dvd_coeff_auxHSeries (by omega) hm' n
  · have hIcc : Icc a b = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hIcc, List.Ico.eq_nil_of_le (by omega), Finset.prod_empty]
    exact one_dvd _

/-- List-indexed version of coefficient divisibility for $H_{\mathrm{ms}}$:
for any list `ms` of positive integers and every $n \in \mathbb{N}$,
$\prod_{i=0}^{|\mathrm{ms}|-1} \mathcal{M}(\mathrm{ms}[i], i + 1) \mid [X^n] H_{\mathrm{ms}}$. -/
theorem prod_lcmGcdQuot_dvd_coeff_auxHSeries_list {ms : List ℕ} (hm : ∀ x ∈ ms, 1 ≤ x)
    (n : ℕ) :
    (∏ i : Fin ms.length, (lcmGcdQuot ms[i] (i.1 + 1) : ℤ)) ∣
      (auxHSeries ℤ ms).coeff n := by
  cases ms with
  | nil => simp
  | cons a tl =>
    let ms' := a :: tl
    let m : ℕ → ℕ := fun t ↦ ms'.getD (t - 1) 1
    have hm' : ∀ j ∈ Icc 1 ms'.length, 1 ≤ m j := fun j hj ↦ by
      have hj' := Finset.mem_Icc.mp hj
      dsimp only [m]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hm _ (List.getElem_mem _)
    have hlist : (List.Ico 1 (ms'.length + 1)).map m = ms' := by
      refine List.ext_getElem (by simp [List.Ico.length]) fun k hk1 hk2 ↦ ?_
      have hk_ico : k < (List.Ico 1 (ms'.length + 1)).length := by
        simpa [List.Ico.length] using hk2
      rw [List.getElem_map, list_Ico_one_getElem hk_ico]
      dsimp only [m]
      rw [List.getD_eq_getElem?_getD, Nat.add_sub_cancel, List.getElem?_eq_getElem hk2,
        Option.getD_some]
    have hprod :
        ∏ i : Fin ms'.length, (lcmGcdQuot ms'[i] (i.1 + 1) : ℤ) =
          ∏ t ∈ Icc 1 ms'.length, (lcmGcdQuot (m t) t : ℤ) := by
      refine Finset.prod_bij (fun i _ ↦ i.1 + 1)
        (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.add_one_pos i.1, i.2⟩)
        (fun i₁ _ i₂ _ heq ↦ Fin.ext (by omega))
        (fun t ht ↦ by
          have := Finset.mem_Icc.mp ht
          exact ⟨⟨t - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
        (fun i _ ↦ by
          dsimp only [m]
          rw [List.getD_eq_getElem?_getD, Nat.add_sub_cancel, List.getElem?_eq_getElem i.2,
            Option.getD_some]
          rfl)
    have hms' : ms'.length = tl.length + 1 := rfl
    rw [hprod, hms']
    have hdiv := prod_lcmGcdQuot_dvd_coeff_auxHSeries (Nat.add_one_pos tl.length) hm' n
    dsimp only [ms'] at hlist
    rw [hms'] at hlist
    rw [hlist] at hdiv
    exact hdiv

private lemma pow_div_gcd_dvd_mul_pow_div_gcd {m d r s : ℕ} (hd_pos : 0 < d) (hdm : d ∣ m)
    (hs1 : 1 ≤ s) (hsr : s ≤ r - 1) :
    m ^ r / d ^ (r - 1) ∣ (m ^ (r - s) / d) * (m ^ s / d ^ (s - 1)) := by
  have hpow_dvd : d ^ (r - 1) ∣ m ^ r :=
    (pow_dvd_pow_of_dvd hdm _).trans (Nat.pow_dvd_pow m (Nat.sub_le r 1))
  have hd1 : d ∣ m ^ (r - s) := hdm.trans (dvd_pow_self m (by omega))
  have hd2 : d ^ (s - 1) ∣ m ^ s :=
    (pow_dvd_pow_of_dvd hdm _).trans (Nat.pow_dvd_pow m (Nat.sub_le s 1))
  refine ⟨d ^ (r - 1 - s), Nat.eq_of_mul_eq_mul_right (pow_pos hd_pos s) ?_⟩
  have hs_split : d ^ s = d * d ^ (s - 1) := by
    conv_lhs => rw [show s = 1 + (s - 1) by omega, pow_add, pow_one]
  have hr_split : d ^ (r - 1) = d ^ (r - 1 - s) * d ^ s := by
    conv_lhs => rw [show r - 1 = (r - 1 - s) + s by omega, pow_add]
  calc
    (m ^ (r - s) / d) * (m ^ s / d ^ (s - 1)) * d ^ s =
        ((m ^ (r - s) / d) * d) * ((m ^ s / d ^ (s - 1)) * d ^ (s - 1)) := by
      rw [hs_split]; ring
    _ = m ^ (r - s) * m ^ s := by rw [Nat.div_mul_cancel hd1, Nat.div_mul_cancel hd2]
    _ = m ^ r := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    _ = (m ^ r / d ^ (r - 1)) * d ^ (r - 1) := (Nat.div_mul_cancel hpow_dvd).symm
    _ = (m ^ r / d ^ (r - 1)) * d ^ (r - 1 - s) * d ^ s := by rw [hr_split, mul_assoc]

/-- Constant-base coefficient divisibility: for $r \ge 1$, $m \ge 1$, and $n \in \mathbb{N}$,
$(m^r / \gcd(m, 2)^{r - 1}) \mid [X^n] H_{(m, \dots, m)}$ ($r$ copies of $m$). -/
theorem pow_div_gcd_two_pow_dvd_coeff_auxHSeries_replicate {r m : ℕ} (hr : 1 ≤ r)
    (hm : 1 ≤ m) (n : ℕ) :
    ((m ^ r / (Nat.gcd m 2) ^ (r - 1) : ℕ) : ℤ) ∣
      (auxHSeries ℤ (List.replicate r m)).coeff n := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    have hrep : List.replicate r m = ((Icc 1 r).sort (· ≤ ·)).map (fun _ ↦ m) := by
      rw [List.map_const', Finset.length_sort, Nat.card_Icc]; simp
    rw [hrep, auxHSeries_eq_binomialPoleSeries_sub_sum_betaCoeff hr (fun _ _ ↦ hm)]
    simp only [map_sub, map_zsmul, map_sum, smul_eq_mul]
    have hd_pos : 0 < Nat.gcd m 2 := Nat.gcd_pos_of_pos_left 2 hm
    have hdm : Nat.gcd m 2 ∣ m := Nat.gcd_dvd_left m 2
    have hpow_dvd : (Nat.gcd m 2) ^ (r - 1) ∣ m ^ r :=
      (pow_dvd_pow_of_dvd hdm _).trans (Nat.pow_dvd_pow m (Nat.sub_le r 1))
    refine dvd_sub ?_ (Finset.dvd_sum fun J hJ ↦ ?_)
    · refine dvd_mul_of_dvd_left ?_ _
      rw [Finset.prod_pow_eq_pow_sum, ← Nat.cast_pow]
      have hsum_ge : r ≤ ∑ x ∈ Icc 1 r, x := by
        calc r = ∑ _x ∈ Icc 1 r, 1 := by simp [Nat.card_Icc]
          _ ≤ ∑ x ∈ Icc 1 r, x := Finset.sum_le_sum fun x hx ↦ (Finset.mem_Icc.mp hx).1
      exact Int.ofNat_dvd.mpr ((Nat.div_dvd_of_dvd hpow_dvd).trans (Nat.pow_dvd_pow m hsum_ge))
    · rw [Finset.mem_filter, Finset.mem_powerset] at hJ
      obtain ⟨hJsub, hJ1, hJr⟩ := hJ
      have hrep_J : (J.sort (· ≤ ·)).map (fun _ ↦ m) = List.replicate J.card m := by
        rw [List.map_const', Finset.length_sort]
      rw [hrep_J]
      have hbeta := pow_div_gcd_two_dvd_betaCoeff_const hr hm hJsub hJ1 hJr
      have hih_J := ih J.card (by omega) hJ1
      have hmul_dvd :
          ((m ^ r / (Nat.gcd m 2) ^ (r - 1) : ℕ) : ℤ) ∣
            ((m ^ (r - J.card) / Nat.gcd m 2 : ℕ) : ℤ) *
              ((m ^ J.card / (Nat.gcd m 2) ^ (J.card - 1) : ℕ) : ℤ) := by
        rw [← Nat.cast_mul]
        exact Int.ofNat_dvd.mpr (pow_div_gcd_dvd_mul_pow_div_gcd hd_pos hdm hJ1 hJr)
      exact hmul_dvd.trans (mul_dvd_mul hbeta hih_J)

end Papers.arxiv_2403_04495
