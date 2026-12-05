module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira M. Gessel, "Counting up-up-or-down-down
   permutations", arXiv:2411.16113, https://arxiv.org/abs/2411.16113. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Papers.arxiv_2411_16113.Basic
public import Papers.arxiv_2411_16113.Recurrence
public import Papers.arxiv_2411_16113.SeidelArrays

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.MvPowerSeries.Rescale
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Bivariate Exponential Generating Function for Up-Up-or-Down-Down Permutations

This module formalizes the main bivariate exponential generating function theorem `\eqref{e-2var}`
and its complete proof from Ira M. Gessel, "Counting up-up-or-down-down permutations"
(`arXiv:2411.16113`, Section 2, `L217-L293`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Over any commutative $\mathbb{Q}$-algebra $R$:

1. Define the unscaled bivariate EGF $P_0(x, y) = \sum_{n=0}^\infty \sum_{k=-n}^n p_n(k)
   \frac{x^{n+k}}{(n+k)!} \frac{y^{n-k}}{(n-k)!}$ (`pEGF R`) and the $2^n$-rescaled series
   $P(x, y) = \sum_{n=0}^\infty \sum_{k=-n}^n 2^n p_n(k) \frac{x^{n+k}}{(n+k)!}
   \frac{y^{n-k}}{(n-k)!}$ (`pScaledEGF R`), together with $Q = \frac{1}{2}\mathscr{L}(P)$
   (`qScaledEGF R`) and $R = P + Q$ (`rScaledEGF R`), where
   $\mathscr{L} = \partial_x - \partial_y$.
2. Establish symmetry $P(y, x) = P(x, y)$ (`rename_swap_pScaledEGF`), even total degree
   (`isEvenTotalDeg_pScaledEGF`), the second-order PDE $\mathscr{L}^2(P) = 4P$
   (`diffOp_diffOp_pScaledEGF`), and $\mathscr{L}(R) = 2R$ (`diffOp_rScaledEGF`).
3. Apply the Seidel-array symmetry factorization (`seidel_symm`) to obtain
   $R(x, y) = e^{x - y} B(x + y)$ (`rScaledEGF_eq_formalExp_mul_subst`) with even $B(x)$
   (`seidelEvenSeries_rArray_even`), whence $P(x, y) = \cosh(x - y) B(x + y)$,
   $Q(x, y) = \sinh(x - y) B(x + y)$, $P(x, 0) = \cosh x \cdot B(x)$, and
   $Q(x, 0) = \sinh x \cdot B(x)$.
4. Prove the boundary identity $P(x, 0) = 1 + x Q(x, 0)$
   (`subst_X_zero_pScaledEGF_eq_one_add_X_mul_q`) from `p_succ_boundary_rel` and `p_zero_zero`,
   solve $(\cosh x - x \sinh x) B(x) = 1$ (`seidelEvenSeries_rArray_mul_denom`), and deduce the
   closed form for $P(x, y)$ (`pScaledEGF_mul_denom`, `pScaledEGF_eq_mul_inv`).
5. Rescale $(x, y) \mapsto (s x, s y)$ for any $s \in R$ satisfying $2 s^2 = 1$
   (`rescale_pScaledEGF_eq_pEGF`) to prove `\eqref{e-2var}` (`pEGF_mul_denom`, `pEGF_eq_mul_inv`,
   `pEGF_eq_div`, and `pEGF_real_eq_div` for $s = 1 / \sqrt{2}$ over $\mathbb{R}$).

## Main declarations

* `pArray`, `pEGF`, `coeff_pEGF_eq`, `coeff_pEGF_add_sub`, `coeff_pEGF_of_odd`,
  `pEGF_monomial_sum`: unscaled array and bivariate exponential generating function.
* `pScaled`, `pScaledEGF`, `qScaledEGF`, `rArray`, `rScaledEGF`: $2^n$-scaled generating series
  and Seidel array.
* `pScaled_symm`, `isEvenTotalDeg_pScaledEGF`, `rename_swap_pScaledEGF`,
  `diffOp_diffOp_pScaledEGF`, `diffOp_rScaledEGF`: symmetry and formal PDEs.
* `rScaledEGF_eq_formalExp_mul_subst`, `pScaledEGF_eq_cosh_mul_subst`,
  `qScaledEGF_eq_sinh_mul_subst`, `subst_X_zero_pScaledEGF_eq_one_add_X_mul_q`,
  `seidelEvenSeries_rArray_mul_denom`: Seidel factorization and boundary evaluation.
* `rescale_pScaledEGF_eq_pEGF`, `pEGF_mul_denom`, `isUnit_pEGF_denom`, `pEGF_eq_mul_inv`,
  `pEGF_eq_div`, `pEGF_real_eq_div`: main bivariate generating function theorem `\eqref{e-2var}`.

## Source correspondence

* `up-up-or-down-down.tex`:
  * Section 2, Theorem `\eqref{e-2var}` (`L217-L223`): `pEGF`, `pEGF_monomial_sum`,
    `pEGF_mul_denom`, `pEGF_eq_mul_inv`, `pEGF_eq_div`, `pEGF_real_eq_div`.
  * Section 2, Proof (`L224-L293`): `pScaled`, `pScaledEGF`, `qScaledEGF`, `rScaledEGF`,
    `rename_swap_pScaledEGF`, `diffOp_diffOp_pScaledEGF`, `diffOp_rScaledEGF`,
    `rScaledEGF_eq_formalExp_mul_subst`, `subst_X_zero_pScaledEGF_eq_cosh_mul`,
    `subst_X_zero_qScaledEGF_eq_sinh_mul`, `subst_X_zero_pScaledEGF_eq_one_add_X_mul_q`,
    `seidelEvenSeries_rArray_mul_denom`, `pScaledEGF_mul_denom`, `rescale_pScaledEGF_eq_pEGF`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_16113

open scoped Nat

private lemma hasSubst_X_zero {R : Type*} [CommRing R] :
    MvPowerSeries.HasSubst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) :=
  MvPowerSeries.HasSubst.X_zero (i := ())

private lemma hasSubst_X_add_X {R : Type*} [CommRing R] :
    PowerSeries.HasSubst
      (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (by simp)

private lemma half_mul_two_eq_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    algebraMap ℚ R (1 / 2) * (2 : R) = 1 := by
  rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
  norm_num

private lemma even_add_sub_toNat {n : ℕ} {k : ℤ} (hk : -(n : ℤ) ≤ k ∧ k ≤ n) :
    Even (((n : ℤ) + k).toNat + ((n : ℤ) - k).toNat) :=
  ⟨n, by omega⟩

private lemma add_sub_toNat_div_two {n : ℕ} {k : ℤ} (hk : -(n : ℤ) ≤ k ∧ k ≤ n) :
    (((n : ℤ) + k).toNat + ((n : ℤ) - k).toNat) / 2 = n := by
  omega

private lemma sub_sub_toNat_div_two {n : ℕ} {k : ℤ} (hk : -(n : ℤ) ≤ k ∧ k ≤ n) :
    ((((((n : ℤ) + k).toNat : ℕ) : ℤ) - ((n : ℤ) - k).toNat) / 2) = k := by
  omega

private lemma bounds_of_even_add {i j : ℕ} (h : Even (i + j)) :
    -(((i + j) / 2 : ℕ) : ℤ) ≤ ((i : ℤ) - j) / 2 ∧
      ((i : ℤ) - j) / 2 ≤ ((i + j) / 2 : ℕ) := by
  obtain ⟨m, hm⟩ := h; omega

private lemma neg_sub_div_two_of_even_add {i j : ℕ} (h : Even (i + j)) :
    ((j : ℤ) - i) / 2 = -(((i : ℤ) - j) / 2) := by
  obtain ⟨m, hm⟩ := h; omega

private lemma constantCoeff_denom (R : Type*) [CommRing R] [Algebra ℚ R] (s : R) :
    MvPowerSeries.constantCoeff
        (((PowerSeries.cosh R).subst (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1)) -
          (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1)) *
            (PowerSeries.sinh R).subst (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1))) :
          MvPowerSeries (Fin 2) R) = 1 := by
  have hcc : MvPowerSeries.constantCoeff
      (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)) = 0 := by simp
  rw [map_sub, map_mul, hcc, zero_mul, sub_zero,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero hcc,
    PowerSeries.constantCoeff_cosh R, map_one]

/-! ### Unscaled and Scaled Bivariate Generating Arrays and Series -/

section GeneratingArrays

/-- Unscaled coefficient array $a_{i,j}$ of `\eqref{e-2var}`: $p_{(i+j)/2}((i - j)/2)$ for
$i + j$ even, and $0$ for $i + j$ odd. -/
def pArray (R : Type*) [CommRing R] (i j : ℕ) : R :=
  if Even (i + j) then (p ((i + j) / 2) (((i : ℤ) - j) / 2) : R) else 0

/-- Definitional formula for `pArray`. -/
theorem pArray_def (R : Type*) [CommRing R] :
    pArray R = fun i j ↦
      if Even (i + j) then (p ((i + j) / 2) (((i : ℤ) - j) / 2) : R) else 0 :=
  (rfl)

/-- Pointwise evaluation of `pArray`. -/
@[simp, grind =]
theorem pArray_apply (R : Type*) [CommRing R] (i j : ℕ) :
    pArray R i j =
      if Even (i + j) then (p ((i + j) / 2) (((i : ℤ) - j) / 2) : R) else 0 :=
  (rfl)

/-- On indices `(n + k, n - k)` with `-n ≤ k ≤ n`, `pArray R` evaluates to `(p n k : R)`. -/
theorem pArray_add_sub (R : Type*) [CommRing R] {n : ℕ} {k : ℤ}
    (hk : -(n : ℤ) ≤ k ∧ k ≤ n) :
    pArray R ((n : ℤ) + k).toNat ((n : ℤ) - k).toNat = (p n k : R) := by
  rw [pArray_apply, ite_eq_left (even_add_sub_toNat hk), add_sub_toNat_div_two hk,
    sub_sub_toNat_div_two hk]

/-- When `i + j` is odd, `pArray R i j = 0`. -/
theorem pArray_of_odd (R : Type*) [CommRing R] {i j : ℕ} (h : Odd (i + j)) :
    pArray R i j = 0 := by
  rw [pArray_apply, ite_eq_right (Nat.not_even_iff_odd.mpr h)]

/-- The unscaled bivariate exponential generating function
$P_0(x, y) = \sum_{n=0}^\infty \sum_{k=-n}^n p_n(k) \frac{x^{n+k}}{(n+k)!}
\frac{y^{n-k}}{(n-k)!}$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def pEGF (R : Type*) [CommRing R] [Algebra ℚ R] : MvPowerSeries (Fin 2) R :=
  egf2D (pArray R)

/-- Definitional formula for `pEGF`. -/
theorem pEGF_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    pEGF R = egf2D (pArray R) :=
  (rfl)

/-- Coefficient extraction for `pEGF R` at an arbitrary exponent `d : Fin 2 →₀ ℕ`. -/
@[simp, grind =]
theorem coeff_pEGF_eq (R : Type*) [CommRing R] [Algebra ℚ R] (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (pEGF R) =
      if Even (d 0 + d 1) then
        algebraMap ℚ R (1 / ((d 0)! * (d 1)! : ℚ)) *
          (p ((d 0 + d 1) / 2) (((d 0 : ℤ) - d 1) / 2) : R)
      else 0 := by
  rw [pEGF_def, coeff_egf2D, pArray_apply]
  split_ifs <;> simp

/-- Coefficient of $x^i y^j$ in `pEGF R`. -/
theorem coeff_pEGF_nat (R : Type*) [CommRing R] [Algebra ℚ R] (i j : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) (pEGF R) =
      if Even (i + j) then
        algebraMap ℚ R (1 / ((i ! * j ! : ℚ))) * (p ((i + j) / 2) (((i : ℤ) - j) / 2) : R)
      else 0 := by
  rw [coeff_pEGF_eq]
  simp

/-- Coefficient of $x^{n+k} y^{n-k}$ in `pEGF R` for $n \in \mathbb{N}$ and $-n \le k \le n$. -/
theorem coeff_pEGF_add_sub (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} {k : ℤ}
    (hk : -(n : ℤ) ≤ k ∧ k ≤ n) :
    MvPowerSeries.coeff
        (Finsupp.single 0 ((n : ℤ) + k).toNat + Finsupp.single 1 ((n : ℤ) - k).toNat)
        (pEGF R) =
      (p n k : R) *
        algebraMap ℚ R (1 / ((((n : ℤ) + k).toNat ! * ((n : ℤ) - k).toNat ! : ℚ))) := by
  rw [coeff_pEGF_nat, ite_eq_left (even_add_sub_toNat hk), add_sub_toNat_div_two hk,
    sub_sub_toNat_div_two hk, mul_comm]

/-- Odd total-degree coefficients of `pEGF R` vanish. -/
theorem coeff_pEGF_of_odd (R : Type*) [CommRing R] [Algebra ℚ R] {d : Fin 2 →₀ ℕ}
    (hd : Odd (d 0 + d 1)) : MvPowerSeries.coeff d (pEGF R) = 0 := by
  rw [coeff_pEGF_eq, ite_eq_right (Nat.not_even_iff_odd.mpr hd)]

/-- Constant coefficient of `pEGF R` is `1`. -/
theorem constantCoeff_pEGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries.constantCoeff (pEGF R) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_pEGF_eq]
  simp [p_zero_zero]

section MonomialHasSum

open scoped MvPowerSeries.WithPiTopology

/-- Infinite series expansion of `pEGF R` in the coefficientwise topology:
$\sum_{n=0}^\infty \sum_{k=-n}^n p_n(k) \frac{x^{n+k}}{(n+k)!} \frac{y^{n-k}}{(n-k)!}$. -/
theorem pEGF_monomial_sum (R : Type*) [CommRing R] [Algebra ℚ R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      MvPowerSeries.monomial
        (Finsupp.single 0 ((n : ℤ) + k).toNat + Finsupp.single 1 ((n : ℤ) - k).toNat)
        ((p n k : R) * algebraMap ℚ R
          (1 / ((((n : ℤ) + k).toNat ! * ((n : ℤ) - k).toNat ! : ℚ)))))
      (pEGF R) := by
  classical
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  have hsum_coeff : ∀ n : ℕ,
      MvPowerSeries.coeff d (∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        MvPowerSeries.monomial
          (Finsupp.single 0 ((n : ℤ) + k).toNat + Finsupp.single 1 ((n : ℤ) - k).toNat)
          ((p n k : R) * algebraMap ℚ R
            (1 / ((((n : ℤ) + k).toNat ! * ((n : ℤ) - k).toNat ! : ℚ))))) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        if Finsupp.single 0 ((n : ℤ) + k).toNat + Finsupp.single 1 ((n : ℤ) - k).toNat = d then
          (p n k : R) * algebraMap ℚ R
            (1 / ((((n : ℤ) + k).toNat ! * ((n : ℤ) - k).toNat ! : ℚ)))
        else 0 := fun n ↦ by
    rw [map_sum]; simp only [MvPowerSeries.coeff_monomial, eq_comm]
  simp_rw [hsum_coeff]
  have hne_deg : ∀ (n : ℕ), 2 * n ≠ d 0 + d 1 → ∀ k ∈ Finset.Icc (-(n : ℤ)) n,
      Finsupp.single (0 : Fin 2) ((n : ℤ) + k).toNat +
        Finsupp.single 1 ((n : ℤ) - k).toNat ≠ d := by
    intro n hn k hk heq
    have h0 := DFunLike.congr_fun heq 0
    have h1 := DFunLike.congr_fun heq 1
    have hkm := Finset.mem_Icc.mp hk
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
    omega
  rcases Nat.even_or_odd (d 0 + d 1) with ⟨m, hm⟩ | ho
  · set k0 : ℤ := ((d 0 : ℤ) - d 1) / 2
    have hk0 : k0 ∈ Finset.Icc (-(m : ℤ)) m := Finset.mem_Icc.mpr (by omega)
    have hd_eq : Finsupp.single (0 : Fin 2) ((m : ℤ) + k0).toNat +
        Finsupp.single 1 ((m : ℤ) - k0).toNat = d := by
      ext s; fin_cases s <;> simp [k0] <;> omega
    have hm_val : (∑ k ∈ Finset.Icc (-(m : ℤ)) m,
        if Finsupp.single 0 ((m : ℤ) + k).toNat + Finsupp.single 1 ((m : ℤ) - k).toNat = d then
          (p m k : R) * algebraMap ℚ R
            (1 / ((((m : ℤ) + k).toNat ! * ((m : ℤ) - k).toNat ! : ℚ)))
        else 0) = MvPowerSeries.coeff d (pEGF R) := by
      rw [Finset.sum_eq_single k0]
      · rw [ite_eq_left hd_eq, ← hd_eq, coeff_pEGF_add_sub R (Finset.mem_Icc.mp hk0)]
      · intro k hk hne
        rw [ite_eq_right]
        intro heq
        apply hne
        have h0 := DFunLike.congr_fun heq 0
        have h1 := DFunLike.congr_fun heq 1
        have hkm := Finset.mem_Icc.mp hk
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
        omega
      · intro hnot; exact absurd hk0 hnot
    rw [← hm_val]
    refine hasSum_single m fun n hn ↦ Finset.sum_eq_zero fun k hk ↦ ?_
    rw [ite_eq_right (hne_deg n (by omega) k hk)]
  · have hzero : ∀ n : ℕ, (∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        if Finsupp.single 0 ((n : ℤ) + k).toNat + Finsupp.single 1 ((n : ℤ) - k).toNat = d then
          (p n k : R) * algebraMap ℚ R
            (1 / ((((n : ℤ) + k).toNat ! * ((n : ℤ) - k).toNat ! : ℚ)))
        else 0) = 0 := fun n ↦ Finset.sum_eq_zero fun k hk ↦ by
      obtain ⟨m, hm⟩ := ho
      rw [ite_eq_right (hne_deg n (by omega) k hk)]
    simp_rw [hzero, coeff_pEGF_of_odd R ho]
    exact hasSum_zero

end MonomialHasSum

/-- Scaled coefficient array $2^{(i+j)/2} p_{(i+j)/2}((i-j)/2)$ for $i + j$ even, and $0$ for
$i + j$ odd. -/
def pScaled (R : Type*) [CommRing R] (i j : ℕ) : R :=
  if Even (i + j) then
    (2 : R) ^ ((i + j) / 2) * (p ((i + j) / 2) (((i : ℤ) - j) / 2) : R)
  else 0

/-- Definitional formula for `pScaled`. -/
theorem pScaled_def (R : Type*) [CommRing R] :
    pScaled R = fun i j ↦
      if Even (i + j) then
        (2 : R) ^ ((i + j) / 2) * (p ((i + j) / 2) (((i : ℤ) - j) / 2) : R)
      else 0 :=
  (rfl)

/-- Pointwise evaluation of `pScaled`. -/
@[simp, grind =]
theorem pScaled_apply (R : Type*) [CommRing R] (i j : ℕ) :
    pScaled R i j =
      if Even (i + j) then
        (2 : R) ^ ((i + j) / 2) * (p ((i + j) / 2) (((i : ℤ) - j) / 2) : R)
      else 0 :=
  (rfl)

/-- On indices `(n + k, n - k)` with `-n ≤ k ≤ n`, `pScaled R` evaluates to
`(2 : R)^n * p n k`. -/
theorem pScaled_add_sub (R : Type*) [CommRing R] {n : ℕ} {k : ℤ}
    (hk : -(n : ℤ) ≤ k ∧ k ≤ n) :
    pScaled R ((n : ℤ) + k).toNat ((n : ℤ) - k).toNat = (2 : R) ^ n * (p n k : R) := by
  rw [pScaled_apply, ite_eq_left (even_add_sub_toNat hk), add_sub_toNat_div_two hk,
    sub_sub_toNat_div_two hk]

/-- When `i + j` is odd, `pScaled R i j = 0`. -/
theorem pScaled_of_odd (R : Type*) [CommRing R] {i j : ℕ} (h : Odd (i + j)) :
    pScaled R i j = 0 := by
  rw [pScaled_apply, ite_eq_right (Nat.not_even_iff_odd.mpr h)]

/-- The scaled bivariate exponential generating function
$P(x, y) = \sum_{n=0}^\infty \sum_{k=-n}^n 2^n p_n(k) \frac{x^{n+k}}{(n+k)!}
\frac{y^{n-k}}{(n-k)!}$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def pScaledEGF (R : Type*) [CommRing R] [Algebra ℚ R] : MvPowerSeries (Fin 2) R :=
  egf2D (pScaled R)

/-- Definitional formula for `pScaledEGF`. -/
theorem pScaledEGF_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    pScaledEGF R = egf2D (pScaled R) :=
  (rfl)

/-- Coefficient extraction for `pScaledEGF R`. -/
@[simp, grind =]
theorem coeff_pScaledEGF (R : Type*) [CommRing R] [Algebra ℚ R] (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (pScaledEGF R) =
      if Even (d 0 + d 1) then
        algebraMap ℚ R (1 / ((d 0)! * (d 1)! : ℚ)) *
          ((2 : R) ^ ((d 0 + d 1) / 2) *
            (p ((d 0 + d 1) / 2) (((d 0 : ℤ) - d 1) / 2) : R))
      else 0 := by
  rw [pScaledEGF_def, coeff_egf2D, pScaled_apply]
  split_ifs <;> simp

/-- Coefficient of $x^{n+k} y^{n-k}$ in `pScaledEGF R` for `-n ≤ k ≤ n`. -/
theorem coeff_pScaledEGF_add_sub (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} {k : ℤ}
    (hk : -(n : ℤ) ≤ k ∧ k ≤ n) :
    MvPowerSeries.coeff
        (Finsupp.single 0 ((n : ℤ) + k).toNat + Finsupp.single 1 ((n : ℤ) - k).toNat)
        (pScaledEGF R) =
      ((2 : R) ^ n * (p n k : R)) *
        algebraMap ℚ R (1 / ((((n : ℤ) + k).toNat ! * ((n : ℤ) - k).toNat ! : ℚ))) := by
  rw [coeff_pScaledEGF]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
  rw [ite_eq_left (even_add_sub_toNat hk), add_sub_toNat_div_two hk, sub_sub_toNat_div_two hk,
    mul_comm]

/-- Odd total-degree coefficients of `pScaledEGF R` vanish. -/
theorem coeff_pScaledEGF_of_odd (R : Type*) [CommRing R] [Algebra ℚ R] {d : Fin 2 →₀ ℕ}
    (hd : Odd (d 0 + d 1)) : MvPowerSeries.coeff d (pScaledEGF R) = 0 := by
  rw [coeff_pScaledEGF, ite_eq_right (Nat.not_even_iff_odd.mpr hd)]

private def qScaled (R : Type*) [CommRing R] (i j : ℕ) : R :=
  if Odd (i + j) then
    (2 : R) ^ ((i + j) / 2) *
      ((p ((i + j + 1) / 2) (((i : ℤ) - j + 1) / 2) : R) -
       (p ((i + j + 1) / 2) (((i : ℤ) - j - 1) / 2) : R))
  else 0

private lemma qScaled_eq_half_diff (R : Type*) [CommRing R] [Algebra ℚ R] (i j : ℕ) :
    qScaled R i j = algebraMap ℚ R (1 / 2) * (pScaled R (i + 1) j - pScaled R i (j + 1)) := by
  rcases Nat.even_or_odd (i + j) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have ho1 : Odd ((i + 1) + j) := ⟨m, by omega⟩
    have ho2 : Odd (i + (j + 1)) := ⟨m, by omega⟩
    rw [qScaled, ite_eq_right (Nat.not_odd_iff_even.mpr ⟨m, hm⟩),
      pScaled_of_odd R ho1, pScaled_of_odd R ho2, sub_zero, mul_zero]
  · have he1 : Even ((i + 1) + j) := ⟨m + 1, by omega⟩
    have he2 : Even (i + (j + 1)) := ⟨m + 1, by omega⟩
    rw [qScaled, ite_eq_left ⟨m, hm⟩, pScaled_apply, ite_eq_left he1,
      pScaled_apply, ite_eq_left he2, show (i + j) / 2 = m by omega,
      show (i + j + 1) / 2 = m + 1 by omega, show (i + 1 + j) / 2 = m + 1 by omega,
      show (i + (j + 1)) / 2 = m + 1 by omega,
      show (((i + 1 : ℕ) : ℤ) - j) / 2 = ((i : ℤ) - j + 1) / 2 by push_cast; ring_nf,
      show ((i : ℤ) - ((j + 1 : ℕ) : ℤ)) / 2 = ((i : ℤ) - j - 1) / 2 by push_cast; ring_nf,
      pow_succ']
    calc
      (2 : R) ^ m * _ = (algebraMap ℚ R (1 / 2) * (2 : R)) * ((2 : R) ^ m * _) := by
        rw [half_mul_two_eq_one, one_mul]
      _ = _ := by ring

/-- The auxiliary odd-total-degree series $Q(x, y) = \frac{1}{2} \mathscr{L}(P)(x, y)$. -/
noncomputable def qScaledEGF (R : Type*) [CommRing R] [Algebra ℚ R] : MvPowerSeries (Fin 2) R :=
  algebraMap ℚ R (1 / 2) • diffOp (pScaledEGF R)

/-- Definitional formula for `qScaledEGF`. -/
theorem qScaledEGF_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    qScaledEGF R = algebraMap ℚ R (1 / 2) • diffOp (pScaledEGF R) :=
  (rfl)

private lemma qScaledEGF_eq_egf2D (R : Type*) [CommRing R] [Algebra ℚ R] :
    qScaledEGF R = egf2D (qScaled R) := by
  rw [qScaledEGF_def, pScaledEGF_def, diffOp_egf2D, ← egf2D_smul]
  congr 1; funext i j; exact (qScaled_eq_half_diff R i j).symm

/-- Coefficient extraction for `qScaledEGF R`. -/
@[simp, grind =]
theorem coeff_qScaledEGF (R : Type*) [CommRing R] [Algebra ℚ R] (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (qScaledEGF R) =
      if Odd (d 0 + d 1) then
        algebraMap ℚ R (1 / ((d 0)! * (d 1)! : ℚ)) *
          ((2 : R) ^ ((d 0 + d 1) / 2) *
            ((p ((d 0 + d 1 + 1) / 2) (((d 0 : ℤ) - d 1 + 1) / 2) : R) -
             (p ((d 0 + d 1 + 1) / 2) (((d 0 : ℤ) - d 1 - 1) / 2) : R)))
      else 0 := by
  rw [qScaledEGF_eq_egf2D, coeff_egf2D, qScaled]
  split_ifs <;> simp

/-- Even total-degree coefficients of `qScaledEGF R` vanish. -/
theorem coeff_qScaledEGF_of_even (R : Type*) [CommRing R] [Algebra ℚ R] {d : Fin 2 →₀ ℕ}
    (hd : Even (d 0 + d 1)) : MvPowerSeries.coeff d (qScaledEGF R) = 0 := by
  rw [coeff_qScaledEGF, ite_eq_right (Nat.not_odd_iff_even.mpr hd)]

/-- Coefficient array $r_{i,j}$ of $R = P + Q$: $r_{i,j} = p^{\mathrm{scaled}}_{i,j}$ for $i + j$
even, and $2^{(i+j)/2}(p_{(i+j+1)/2}((i-j+1)/2) - p_{(i+j+1)/2}((i-j-1)/2))$ for $i + j$ odd. -/
def rArray (R : Type*) [CommRing R] (i j : ℕ) : R :=
  if Even (i + j) then
    (2 : R) ^ ((i + j) / 2) * (p ((i + j) / 2) (((i : ℤ) - j) / 2) : R)
  else
    (2 : R) ^ ((i + j) / 2) *
      ((p ((i + j + 1) / 2) (((i : ℤ) - j + 1) / 2) : R) -
       (p ((i + j + 1) / 2) (((i : ℤ) - j - 1) / 2) : R))

/-- Definitional formula for `rArray`. -/
theorem rArray_def (R : Type*) [CommRing R] :
    rArray R = fun i j ↦
      if Even (i + j) then
        (2 : R) ^ ((i + j) / 2) * (p ((i + j) / 2) (((i : ℤ) - j) / 2) : R)
      else
        (2 : R) ^ ((i + j) / 2) *
          ((p ((i + j + 1) / 2) (((i : ℤ) - j + 1) / 2) : R) -
           (p ((i + j + 1) / 2) (((i : ℤ) - j - 1) / 2) : R)) :=
  (rfl)

/-- Pointwise evaluation of `rArray`. -/
@[simp, grind =]
theorem rArray_apply (R : Type*) [CommRing R] (i j : ℕ) :
    rArray R i j =
      if Even (i + j) then
        (2 : R) ^ ((i + j) / 2) * (p ((i + j) / 2) (((i : ℤ) - j) / 2) : R)
      else
        (2 : R) ^ ((i + j) / 2) *
          ((p ((i + j + 1) / 2) (((i : ℤ) - j + 1) / 2) : R) -
           (p ((i + j + 1) / 2) (((i : ℤ) - j - 1) / 2) : R)) :=
  (rfl)

private lemma rArray_eq_add (R : Type*) [CommRing R] (i j : ℕ) :
    rArray R i j = pScaled R i j + qScaled R i j := by
  rw [rArray_apply, pScaled_apply, qScaled]
  rcases Nat.even_or_odd (i + j) with he | ho
  · rw [ite_eq_left he, ite_eq_left he, ite_eq_right (Nat.not_odd_iff_even.mpr he), add_zero]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), ite_eq_right (Nat.not_even_iff_odd.mpr ho),
      ite_eq_left ho, zero_add]

/-- The Seidel-array generating series $R(x, y) = P(x, y) + Q(x, y)$. -/
noncomputable def rScaledEGF (R : Type*) [CommRing R] [Algebra ℚ R] : MvPowerSeries (Fin 2) R :=
  pScaledEGF R + qScaledEGF R

/-- Definitional formula for `rScaledEGF`. -/
theorem rScaledEGF_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    rScaledEGF R = pScaledEGF R + qScaledEGF R :=
  (rfl)

/-- `rScaledEGF R` is the bivariate exponential generating series of `rArray R`. -/
theorem rScaledEGF_eq_egf2D (R : Type*) [CommRing R] [Algebra ℚ R] :
    rScaledEGF R = egf2D (rArray R) := by
  rw [rScaledEGF_def, pScaledEGF_def, qScaledEGF_eq_egf2D, ← egf2D_add]
  congr 1; funext i j; exact (rArray_eq_add R i j).symm

/-- Coefficient extraction for `rScaledEGF R`. -/
@[simp, grind =]
theorem coeff_rScaledEGF (R : Type*) [CommRing R] [Algebra ℚ R] (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (rScaledEGF R) =
      algebraMap ℚ R (1 / ((d 0)! * (d 1)! : ℚ)) * rArray R (d 0) (d 1) := by
  rw [rScaledEGF_eq_egf2D, coeff_egf2D]

end GeneratingArrays

/-! ### Symmetry and Formal Partial Differential Equations -/

section SymmetryAndPDE

/-- Reflection symmetry `pScaled R j i = pScaled R i j` (`L230`). -/
theorem pScaled_symm (R : Type*) [CommRing R] (i j : ℕ) :
    pScaled R j i = pScaled R i j := by
  rw [pScaled_apply, pScaled_apply, Nat.add_comm j i]
  split_ifs with he
  · rw [neg_sub_div_two_of_even_add he, p_neg_all]
  · rfl

/-- Every nonzero term of `pScaledEGF R` has even total degree (`L230`). -/
theorem isEvenTotalDeg_pScaledEGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    IsEvenTotalDeg (pScaledEGF R) := by
  rw [isEvenTotalDeg_iff]
  exact fun _ hd ↦ coeff_pScaledEGF_of_odd R hd

/-- Symmetry $P(y, x) = P(x, y)$ of the scaled generating function (`L230`). -/
theorem rename_swap_pScaledEGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (pScaledEGF R) = pScaledEGF R := by
  refine MvPowerSeries.ext fun d ↦ ?_
  have hd : (d.equivMapDomain (Equiv.swap (0 : Fin 2) 1)).equivMapDomain
      (Equiv.swap (0 : Fin 2) 1) = d := by ext s; fin_cases s <;> simp
  nth_rw 1 [← hd]
  rw [MvPowerSeries.coeff_equivMapDomain_rename, pScaledEGF_def, coeff_egf2D, coeff_egf2D]
  simp only [Finsupp.equivMapDomain_apply, Equiv.symm_swap, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  rw [pScaled_symm, mul_comm ((d 1)! : ℚ) ((d 0)! : ℚ)]

/-- Substitution form of symmetry $P(y, x) = P(x, y)$ (`L230`). -/
theorem subst_swap_pScaledEGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    (pScaledEGF R).subst ![MvPowerSeries.X 1, MvPowerSeries.X 0] = pScaledEGF R := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [MvPowerSeries.coeff_subst_X_one_X_zero, pScaledEGF_def, coeff_egf2D, coeff_egf2D]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
  rw [pScaled_symm, mul_comm ((d 1)! : ℚ) ((d 0)! : ℚ)]

/-- Parity symmetry $P(-x, -y) = P(x, y)$ (`L230`). -/
theorem rescale_neg_pScaledEGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries.rescale (fun _ : Fin 2 ↦ (-1 : R)) (pScaledEGF R) = pScaledEGF R := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [MvPowerSeries.coeff_rescale]
  have hprod : (d.prod fun _ m ↦ (-1 : R) ^ m) = (-1 : R) ^ (d 0 + d 1) := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, pow_add]
  rw [hprod]
  rcases Nat.even_or_odd (d 0 + d 1) with he | ho
  · rw [he.neg_one_pow, one_mul]
  · rw [coeff_pScaledEGF_of_odd R ho, mul_zero]

private lemma qScaled_symm (R : Type*) [CommRing R] (i j : ℕ) :
    qScaled R j i = -qScaled R i j := by
  rw [qScaled, qScaled, Nat.add_comm j i]
  split_ifs with ho
  · obtain ⟨m, hm⟩ := ho
    rw [show ((j : ℤ) - i + 1) / 2 = -(((i : ℤ) - j - 1) / 2) by omega,
      show ((j : ℤ) - i - 1) / 2 = -(((i : ℤ) - j + 1) / 2) by omega, p_neg_all, p_neg_all]
    ring
  · rw [neg_zero]

/-- Array symmetry $r_{j, i} = (-1)^{i+j} r_{i, j}$ required by Lemma `\ref{l-3}` (b). -/
theorem rArray_symm (R : Type*) [CommRing R] (i j : ℕ) :
    rArray R j i = (-1 : R) ^ (i + j) * rArray R i j := by
  rw [rArray_eq_add, rArray_eq_add, pScaled_symm, qScaled_symm]
  rcases Nat.even_or_odd (i + j) with he | ho
  · have hq : qScaled R i j = 0 := by
      rw [qScaled, ite_eq_right (Nat.not_odd_iff_even.mpr he)]
    rw [he.neg_one_pow, one_mul, hq, neg_zero, add_zero]
  · rw [ho.neg_one_pow, neg_one_mul, pScaled_of_odd R ho, zero_add, zero_add]

private lemma qScaled_second_diff (R : Type*) [CommRing R] (i j : ℕ) :
    qScaled R (i + 1) j - qScaled R i (j + 1) = (2 : R) * pScaled R i j := by
  rcases Nat.even_or_odd (i + j) with ⟨n, hn⟩ | ⟨m, hm⟩
  · have ho1 : Odd ((i + 1) + j) := ⟨n, by omega⟩
    have ho2 : Odd (i + (j + 1)) := ⟨n, by omega⟩
    rw [qScaled, ite_eq_left ho1, qScaled, ite_eq_left ho2, pScaled_apply, ite_eq_left ⟨n, hn⟩]
    set k : ℤ := ((i : ℤ) - j) / 2
    have hdiv0 : (i + j) / 2 = n := by omega
    have hk : -(n : ℤ) ≤ k ∧ k ≤ n := by simpa [hdiv0] using bounds_of_even_add ⟨n, hn⟩
    rw [hdiv0, show (i + 1 + j) / 2 = n by omega, show (i + (j + 1)) / 2 = n by omega,
      show (i + 1 + j + 1) / 2 = n + 1 by omega, show (i + (j + 1) + 1) / 2 = n + 1 by omega,
      show (((i + 1 : ℕ) : ℤ) - j + 1) / 2 = k + 1 by omega,
      show (((i + 1 : ℕ) : ℤ) - j - 1) / 2 = k by omega,
      show ((i : ℤ) - ((j + 1 : ℕ) : ℤ) + 1) / 2 = k by omega,
      show ((i : ℤ) - ((j + 1 : ℕ) : ℤ) - 1) / 2 = k - 1 by omega]
    have hsd := congrArg (Int.cast (R := R)) (p_second_diff n hk)
    push_cast at hsd
    linear_combination (2 : R) ^ n * hsd
  · have he1 : Even ((i + 1) + j) := ⟨m + 1, by omega⟩
    have he2 : Even (i + (j + 1)) := ⟨m + 1, by omega⟩
    rw [qScaled, ite_eq_right (Nat.not_odd_iff_even.mpr he1),
      qScaled, ite_eq_right (Nat.not_odd_iff_even.mpr he2),
      pScaled_of_odd R ⟨m, hm⟩, sub_zero, mul_zero]

/-- Seidel recurrence $r_{i+1,j} - r_{i,j+1} = 2 r_{i,j}$ for `rArray R`. -/
theorem rArray_recurrence (R : Type*) [CommRing R] (i j : ℕ) :
    rArray R (i + 1) j - rArray R i (j + 1) = 2 * rArray R i j := by
  rcases Nat.even_or_odd (i + j) with ⟨n, hn⟩ | ⟨m, hm⟩
  · have ho1 : Odd ((i + 1) + j) := ⟨n, by omega⟩
    have ho2 : Odd (i + (j + 1)) := ⟨n, by omega⟩
    have hq0 : qScaled R i j = 0 := by
      rw [qScaled, ite_eq_right (Nat.not_odd_iff_even.mpr ⟨n, hn⟩)]
    rw [rArray_eq_add, rArray_eq_add, rArray_eq_add, pScaled_of_odd R ho1, pScaled_of_odd R ho2,
      zero_add, zero_add, hq0, add_zero]
    exact qScaled_second_diff R i j
  · have he1 : Even ((i + 1) + j) := ⟨m + 1, by omega⟩
    have he2 : Even (i + (j + 1)) := ⟨m + 1, by omega⟩
    have hq1 : qScaled R (i + 1) j = 0 := by
      rw [qScaled, ite_eq_right (Nat.not_odd_iff_even.mpr he1)]
    have hq2 : qScaled R i (j + 1) = 0 := by
      rw [qScaled, ite_eq_right (Nat.not_odd_iff_even.mpr he2)]
    rw [rArray_eq_add, rArray_eq_add, rArray_eq_add, hq1, hq2, add_zero, add_zero,
      pScaled_of_odd R ⟨m, hm⟩, zero_add, pScaled_apply, ite_eq_left he1,
      pScaled_apply, ite_eq_left he2, qScaled, ite_eq_left ⟨m, hm⟩,
      show (i + 1 + j) / 2 = m + 1 by omega, show (i + (j + 1)) / 2 = m + 1 by omega,
      show (i + j) / 2 = m by omega, show (i + j + 1) / 2 = m + 1 by omega,
      show (((i + 1 : ℕ) : ℤ) - j) / 2 = ((i : ℤ) - j + 1) / 2 by push_cast; ring_nf,
      show ((i : ℤ) - ((j + 1 : ℕ) : ℤ)) / 2 = ((i : ℤ) - j - 1) / 2 by
        push_cast; ring_nf,
      pow_succ']
    ring

/-- First-order operator relation $\mathscr{L}(P) = 2 Q$ (`L242`). -/
theorem diffOp_pScaledEGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    diffOp (pScaledEGF R) = (2 : R) • qScaledEGF R := by
  rw [qScaledEGF_def, smul_smul, mul_comm (2 : R), half_mul_two_eq_one, one_smul]

/-- Conjugate first-order relation $\mathscr{L}(Q) = 2 P$ (`L238-L243`). -/
theorem diffOp_qScaledEGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    diffOp (qScaledEGF R) = (2 : R) • pScaledEGF R := by
  rw [qScaledEGF_eq_egf2D, diffOp_egf2D, pScaledEGF_def, ← egf2D_smul]
  congr 1; funext i j; exact qScaled_second_diff R i j

/-- Second-order PDE $\mathscr{L}^2(P) = 4 P$ (`L238-L241`). -/
theorem diffOp_diffOp_pScaledEGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    diffOp (diffOp (pScaledEGF R)) = (4 : R) • pScaledEGF R := by
  rw [diffOp_pScaledEGF, Derivation.map_smul, diffOp_qScaledEGF, smul_smul]
  norm_num

/-- First-order PDE $\mathscr{L}(R) = 2 R$ (`L243`). -/
theorem diffOp_rScaledEGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    diffOp (rScaledEGF R) = 2 • rScaledEGF R := by
  rw [rScaledEGF_def, map_add, diffOp_pScaledEGF, diffOp_qScaledEGF, two_smul, two_smul,
    two_smul]
  abel

end SymmetryAndPDE

/-! ### Seidel Factorization and Boundary Evaluation -/

section SeidelAndBoundary

/-- Evenness of $B(x) = \mathrm{seidelEvenSeries}(\mathrm{rArray}\,R)$ (`L246-L251`). -/
theorem seidelEvenSeries_rArray_even (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.evalNegHom (seidelEvenSeries (rArray R)) = seidelEvenSeries (rArray R) ∧
      ∀ k : ℕ, PowerSeries.coeff (2 * k + 1) (seidelEvenSeries (rArray R)) = 0 :=
  (seidel_symm (rArray_recurrence R) (rArray_symm R)).1

/-- Parity splitting of `rScaledEGF R`: even total-degree part equals `pScaledEGF R`. -/
theorem evenPart_rScaledEGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    evenPart (rScaledEGF R) = pScaledEGF R := by
  rw [rScaledEGF_def, evenPart_add,
    evenPart_eq_self_of_isEvenTotalDeg (isEvenTotalDeg_pScaledEGF R)]
  have hq : evenPart (qScaledEGF R) = 0 := MvPowerSeries.ext fun d ↦ by
    rw [coeff_evenPart, (MvPowerSeries.coeff d).map_zero]
    split_ifs with he
    · exact coeff_qScaledEGF_of_even R he
    · rfl
  rw [hq, add_zero]

/-- Parity splitting of `rScaledEGF R`: odd total-degree part equals `qScaledEGF R`. -/
theorem oddPart_rScaledEGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    oddPart (rScaledEGF R) = qScaledEGF R := by
  rw [rScaledEGF_def, oddPart_add,
    oddPart_eq_zero_of_isEvenTotalDeg (isEvenTotalDeg_pScaledEGF R), zero_add]
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_oddPart]
  rcases Nat.even_or_odd (d 0 + d 1) with he | ho
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr he), coeff_qScaledEGF_of_even R he]
  · rw [ite_eq_left ho]

/-- Seidel factorization `\eqref{e-RB}` (`L248-L250`):
$R(x, y) = e^{x - y} B(x + y)$ where $B = \mathrm{seidelEvenSeries}(\mathrm{rArray}\,R)$. -/
theorem rScaledEGF_eq_formalExp_mul_subst (R : Type*) [CommRing R] [Algebra ℚ R] :
    rScaledEGF R =
      MvPowerSeries.formalExp (MvPowerSeries.X 0 - MvPowerSeries.X 1) *
        (seidelEvenSeries (rArray R)).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) := by
  rw [rScaledEGF_eq_egf2D]
  exact (seidel_symm (rArray_recurrence R) (rArray_symm R)).2.1

/-- Hyperbolic factorization $P(x, y) = \cosh(x - y) B(x + y)$ (`L251`, Lemma `\ref{l-3}`). -/
theorem pScaledEGF_eq_cosh_mul_subst (R : Type*) [CommRing R] [Algebra ℚ R] :
    pScaledEGF R =
      (PowerSeries.cosh R).subst (MvPowerSeries.X 0 - MvPowerSeries.X 1) *
        (seidelEvenSeries (rArray R)).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) := by
  rw [← evenPart_rScaledEGF, rScaledEGF_eq_egf2D]
  exact (seidel_symm (rArray_recurrence R) (rArray_symm R)).2.2.1

/-- Hyperbolic factorization $Q(x, y) = \sinh(x - y) B(x + y)$ (`L251`, Lemma `\ref{l-3}`). -/
theorem qScaledEGF_eq_sinh_mul_subst (R : Type*) [CommRing R] [Algebra ℚ R] :
    qScaledEGF R =
      (PowerSeries.sinh R).subst (MvPowerSeries.X 0 - MvPowerSeries.X 1) *
        (seidelEvenSeries (rArray R)).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) := by
  rw [← oddPart_rScaledEGF, rScaledEGF_eq_egf2D]
  exact (seidel_symm (rArray_recurrence R) (rArray_symm R)).2.2.2

/-- Specialization `\eqref{e-PQB}` at $y = 0$: $P(x, 0) = \cosh(x) B(x)$ (`L256`). -/
theorem subst_X_zero_pScaledEGF_eq_cosh_mul (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) (pScaledEGF R) =
      PowerSeries.cosh R * seidelEvenSeries (rArray R) := by
  rw [pScaledEGF_eq_cosh_mul_subst, MvPowerSeries.subst_mul hasSubst_X_zero,
    subst_X_zero_cosh, subst_X_zero_subst_add]

/-- Specialization `\eqref{e-PQB}` at $y = 0$: $Q(x, 0) = \sinh(x) B(x)$ (`L257`). -/
theorem subst_X_zero_qScaledEGF_eq_sinh_mul (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) (qScaledEGF R) =
      PowerSeries.sinh R * seidelEvenSeries (rArray R) := by
  rw [qScaledEGF_eq_sinh_mul_subst, MvPowerSeries.subst_mul hasSubst_X_zero,
    subst_X_zero_sinh, subst_X_zero_subst_add]

/-- Boundary identity $P(x, 0) = 1 + x Q(x, 0)$ (`L261-L273`). -/
theorem subst_X_zero_pScaledEGF_eq_one_add_X_mul_q (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) (pScaledEGF R) =
      1 + PowerSeries.X *
        MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) (qScaledEGF R) := by
  rw [pScaledEGF_def, qScaledEGF_eq_egf2D, subst_X_zero_egf2D, subst_X_zero_egf2D]
  ext m
  cases m with
  | zero =>
    rw [PowerSeries.coeff_egf, map_add, PowerSeries.coeff_one, ite_eq_left rfl,
      PowerSeries.coeff_zero_X_mul, add_zero, pScaled_apply, ite_eq_left ⟨0, rfl⟩]
    simp [p_zero_zero]
  | succ i =>
    rw [PowerSeries.coeff_egf, map_add, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero i), zero_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_egf]
    rcases Nat.even_or_odd (i + 1) with ⟨k, hk⟩ | ho
    · rcases k with _ | n
      · omega
      · have hi1 : i + 1 = 2 * (n + 1) := by omega
        rw [pScaled_apply, ite_eq_left ⟨n + 1, hk⟩, qScaled, ite_eq_left ⟨n, by omega⟩]
        simp only [Nat.cast_zero, add_zero, sub_zero]
        rw [show (i + 1) / 2 = n + 1 by omega, show i / 2 = n by omega,
          show ((i + 1 : ℕ) : ℤ) / 2 = (n + 1 : ℤ) by omega,
          show ((i : ℤ) + 1) / 2 = (n + 1 : ℤ) by omega,
          show ((i : ℤ) - 1) / 2 = (n : ℤ) by omega]
        have hfac : ((i + 1)! : ℚ) = ((i + 1 : ℕ) : ℚ) * (i ! : ℚ) := by
          exact_mod_cast Nat.factorial_succ i
        have hq : (1 / (i ! : ℚ)) = (1 / ((i + 1)! : ℚ)) * ((2 : ℚ) * ((n : ℚ) + 1)) := by
          rw [hfac, hi1]
          push_cast
          have h1 : (i ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
          have h2 : (n : ℚ) + 1 ≠ 0 := by positivity
          field_simp
        have hqR := congrArg (algebraMap ℚ R) hq
        rw [map_mul, map_mul, map_add, map_ofNat, map_natCast, map_one] at hqR
        have hbound := congrArg (Nat.cast (R := R)) (p_succ_boundary_rel n)
        push_cast at hbound
        rw [hqR, pow_succ']
        linear_combination
          -algebraMap ℚ R (1 / ((i + 1)! : ℚ)) * (2 : R) ^ (n + 1) * hbound
    · have hei : Even (i + 0) := by
        obtain ⟨k, hk⟩ := ho
        exact ⟨k, by omega⟩
      rw [pScaled_of_odd R (by simpa using ho), qScaled,
        ite_eq_right (Nat.not_odd_iff_even.mpr hei), mul_zero, mul_zero]

/-- Denominator equation $(\cosh x - x \sinh x) B(x) = 1$ (`\eqref{e-PQ1}`, `L275-L284`). -/
theorem seidelEvenSeries_rArray_mul_denom (R : Type*) [CommRing R] [Algebra ℚ R] :
    (PowerSeries.cosh R - PowerSeries.X * PowerSeries.sinh R) *
      seidelEvenSeries (rArray R) = 1 := by
  have h1 := subst_X_zero_pScaledEGF_eq_cosh_mul R
  have h2 := subst_X_zero_qScaledEGF_eq_sinh_mul R
  have h3 := subst_X_zero_pScaledEGF_eq_one_add_X_mul_q R
  rw [h1, h2] at h3
  linear_combination h3

/-- Multiplicative form of the scaled bivariate generating function (`L288-L290`):
$(\cosh(x+y) - (x+y)\sinh(x+y)) P(x, y) = \cosh(x - y)$. -/
theorem pScaledEGF_mul_denom (R : Type*) [CommRing R] [Algebra ℚ R] :
    ((PowerSeries.cosh R).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) -
      (MvPowerSeries.X 0 + MvPowerSeries.X 1) *
        (PowerSeries.sinh R).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1)) *
      pScaledEGF R =
    (PowerSeries.cosh R).subst (MvPowerSeries.X 0 - MvPowerSeries.X 1) := by
  have hB := congrArg
    (PowerSeries.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R))
    (seidelEvenSeries_rArray_mul_denom R)
  have h1 : (1 : PowerSeries R).subst
      (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) = 1 := by
    rw [← PowerSeries.coe_substAlgHom hasSubst_X_add_X, map_one]
  rw [PowerSeries.subst_mul hasSubst_X_add_X, PowerSeries.subst_sub hasSubst_X_add_X,
    PowerSeries.subst_mul hasSubst_X_add_X, PowerSeries.subst_X hasSubst_X_add_X, h1] at hB
  rw [pScaledEGF_eq_cosh_mul_subst]
  linear_combination (PowerSeries.cosh R).subst (MvPowerSeries.X 0 - MvPowerSeries.X 1) * hB

/-- The scaled denominator $\cosh(x + y) - (x + y)\sinh(x + y)$ is a unit in
`MvPowerSeries (Fin 2) R`. -/
theorem isUnit_pScaledEGF_denom (R : Type*) [CommRing R] [Algebra ℚ R] :
    IsUnit
      (((PowerSeries.cosh R).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) -
        (MvPowerSeries.X 0 + MvPowerSeries.X 1) *
          (PowerSeries.sinh R).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1)) :
        MvPowerSeries (Fin 2) R) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  have h := constantCoeff_denom R 1
  rw [one_smul] at h
  rw [h]
  exact isUnit_one

/-- Unit-inverse form of the scaled bivariate generating function (`L288-L290`). -/
theorem pScaledEGF_eq_mul_inv (R : Type*) [CommRing R] [Algebra ℚ R] :
    pScaledEGF R =
      (PowerSeries.cosh R).subst (MvPowerSeries.X 0 - MvPowerSeries.X 1) *
        Ring.inverse
          ((PowerSeries.cosh R).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) -
            (MvPowerSeries.X 0 + MvPowerSeries.X 1) *
              (PowerSeries.sinh R).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1)) := by
  set denom : MvPowerSeries (Fin 2) R :=
    (PowerSeries.cosh R).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) -
      (MvPowerSeries.X 0 + MvPowerSeries.X 1) *
        (PowerSeries.sinh R).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1)
  rw [← Ring.inverse_mul_cancel_left denom (pScaledEGF R) (isUnit_pScaledEGF_denom R),
    pScaledEGF_mul_denom, mul_comm]

end SeidelAndBoundary

/-! ### Rescaling and Main Theorem `\eqref{e-2var}` -/

section MainTheorem

/-- Rescaling $(x, y) \mapsto (s x, s y)$ with $2 s^2 = 1$ sends `pScaledEGF R` to `pEGF R`
(`L292`). -/
theorem rescale_pScaledEGF_eq_pEGF {R : Type*} [CommRing R] [Algebra ℚ R] {s : R}
    (hs : 2 * s ^ 2 = 1) :
    MvPowerSeries.rescale (fun _ : Fin 2 ↦ s) (pScaledEGF R) = pEGF R := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [MvPowerSeries.coeff_rescale, coeff_pScaledEGF, coeff_pEGF_eq]
  have hprod : (d.prod fun _ m ↦ s ^ m) = s ^ (d 0 + d 1) := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, pow_add]
  rw [hprod]
  rcases Nat.even_or_odd (d 0 + d 1) with ⟨n, hn⟩ | ho
  · rw [ite_eq_left ⟨n, hn⟩, ite_eq_left ⟨n, hn⟩, show (d 0 + d 1) / 2 = n by omega,
      show d 0 + d 1 = 2 * n by omega, pow_mul]
    calc
      (s ^ 2) ^ n *
          (algebraMap ℚ R (1 / ((d 0)! * (d 1)! : ℚ)) *
            ((2 : R) ^ n * (p n (((d 0 : ℤ) - d 1) / 2) : R)))
          = algebraMap ℚ R (1 / ((d 0)! * (d 1)! : ℚ)) *
              ((2 * s ^ 2) ^ n * (p n (((d 0 : ℤ) - d 1) / 2) : R)) := by
            rw [mul_pow]; ring
      _ = _ := by rw [hs, one_pow, one_mul]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), ite_eq_right (Nat.not_even_iff_odd.mpr ho),
      mul_zero]

private lemma rescale_subst_linear {R : Type*} [CommRing R] (s : R) (f : PowerSeries R)
    (u : MvPowerSeries (Fin 2) R) (hu : MvPowerSeries.constantCoeff u = 0) :
    MvPowerSeries.rescale (fun _ : Fin 2 ↦ s) (f.subst u) =
      f.subst (MvPowerSeries.rescale (fun _ : Fin 2 ↦ s) u) := by
  have ha : MvPowerSeries.HasSubst ((fun _ : Fin 2 ↦ s) • MvPowerSeries.X) :=
    MvPowerSeries.HasSubst.smul_X _
  have hu' : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu
  rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_powerSeriesSubst ha hu',
    ← MvPowerSeries.rescale_eq_subst]

private lemma rescale_X_add_X {R : Type*} [CommRing R] (s : R) :
    MvPowerSeries.rescale (fun _ : Fin 2 ↦ s)
        (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) =
      s • (MvPowerSeries.X 0 + MvPowerSeries.X 1) := by
  have ha : MvPowerSeries.HasSubst
      ((fun _ : Fin 2 ↦ s) • (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) R)) :=
    MvPowerSeries.HasSubst.smul_X _
  rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_add ha,
    MvPowerSeries.subst_X ha, MvPowerSeries.subst_X ha, Pi.smul_apply', Pi.smul_apply', smul_add]

private lemma rescale_X_sub_X {R : Type*} [CommRing R] (s : R) :
    MvPowerSeries.rescale (fun _ : Fin 2 ↦ s)
        (MvPowerSeries.X 0 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) =
      s • (MvPowerSeries.X 0 - MvPowerSeries.X 1) := by
  have ha : MvPowerSeries.HasSubst
      ((fun _ : Fin 2 ↦ s) • (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) R)) :=
    MvPowerSeries.HasSubst.smul_X _
  rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_sub ha,
    MvPowerSeries.subst_X ha, MvPowerSeries.subst_X ha, Pi.smul_apply', Pi.smul_apply', smul_sub]

/-- **Main Theorem (`\eqref{e-2var}`, multiplicative form)**: for any commutative
$\mathbb{Q}$-algebra $R$ and any $s \in R$ with $2 s^2 = 1$,
$$(\cosh(s(x+y)) - s(x+y)\sinh(s(x+y))) P_0(x, y) = \cosh(s(x-y)).$$ -/
theorem pEGF_mul_denom (R : Type*) [CommRing R] [Algebra ℚ R] {s : R} (hs : 2 * s ^ 2 = 1) :
    ((PowerSeries.cosh R).subst (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1)) -
      (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1)) *
        (PowerSeries.sinh R).subst (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1))) *
      pEGF R =
    (PowerSeries.cosh R).subst (s • (MvPowerSeries.X 0 - MvPowerSeries.X 1)) := by
  have h := congrArg (MvPowerSeries.rescale (fun _ : Fin 2 ↦ s)) (pScaledEGF_mul_denom R)
  rw [map_mul, map_sub, map_mul, rescale_pScaledEGF_eq_pEGF hs,
    rescale_subst_linear s _ _ (by simp), rescale_subst_linear s _ _ (by simp),
    rescale_subst_linear s _ _ (by simp), rescale_X_add_X, rescale_X_sub_X] at h
  exact h

/-- The denominator $\cosh(s(x+y)) - s(x+y)\sinh(s(x+y))$ has constant term $1$ and is a unit
in `MvPowerSeries (Fin 2) R` for every $s \in R$. -/
theorem isUnit_pEGF_denom (R : Type*) [CommRing R] [Algebra ℚ R] (s : R) :
    IsUnit
      (((PowerSeries.cosh R).subst (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1)) -
        (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1)) *
          (PowerSeries.sinh R).subst (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1))) :
        MvPowerSeries (Fin 2) R) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_denom R s]
  exact isUnit_one

/-- **Main Theorem (`\eqref{e-2var}`, unit-inverse form over any commutative $\mathbb{Q}$-algebra
$R$)** for any $s \in R$ with $2 s^2 = 1$. -/
theorem pEGF_eq_mul_inv (R : Type*) [CommRing R] [Algebra ℚ R] {s : R} (hs : 2 * s ^ 2 = 1) :
    pEGF R =
      (PowerSeries.cosh R).subst (s • (MvPowerSeries.X 0 - MvPowerSeries.X 1)) *
        Ring.inverse
          ((PowerSeries.cosh R).subst (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1)) -
            (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1)) *
              (PowerSeries.sinh R).subst (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1))) := by
  set denom : MvPowerSeries (Fin 2) R :=
    (PowerSeries.cosh R).subst (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1)) -
      (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1)) *
        (PowerSeries.sinh R).subst (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1))
  rw [← Ring.inverse_mul_cancel_left denom (pEGF R) (isUnit_pEGF_denom R s),
    pEGF_mul_denom R hs, mul_comm]

/-- **Main Theorem (`\eqref{e-2var}`, field-inverse form over a field $K$ of characteristic
$0$)** for any $s \in K$ with $2 s^2 = 1$. -/
theorem pEGF_eq_div (K : Type*) [Field K] [Algebra ℚ K] {s : K} (hs : 2 * s ^ 2 = 1) :
    pEGF K =
      (PowerSeries.cosh K).subst (s • (MvPowerSeries.X 0 - MvPowerSeries.X 1)) *
        ((PowerSeries.cosh K).subst (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1)) -
          (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1)) *
            (PowerSeries.sinh K).subst (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1)))⁻¹ := by
  have hden : MvPowerSeries.constantCoeff
      (((PowerSeries.cosh K).subst (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1)) -
        (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1)) *
          (PowerSeries.sinh K).subst (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1))) :
        MvPowerSeries (Fin 2) K) ≠ 0 := by
    rw [constantCoeff_denom K s]
    exact one_ne_zero
  refine (MvPowerSeries.eq_mul_inv_iff_mul_eq hden).mpr ?_
  rw [mul_comm]
  exact pEGF_mul_denom K hs

/-- **Main Theorem (`\eqref{e-2var}`, real specialization)** with $s = (\sqrt{2})^{-1}$ over
$\mathbb{R}$. -/
theorem pEGF_real_eq_div :
    pEGF ℝ =
      (PowerSeries.cosh ℝ).subst
          ((Real.sqrt 2)⁻¹ • (MvPowerSeries.X 0 - MvPowerSeries.X 1)) *
        ((PowerSeries.cosh ℝ).subst
            ((Real.sqrt 2)⁻¹ • (MvPowerSeries.X 0 + MvPowerSeries.X 1)) -
          ((Real.sqrt 2)⁻¹ • (MvPowerSeries.X 0 + MvPowerSeries.X 1)) *
            (PowerSeries.sinh ℝ).subst
              ((Real.sqrt 2)⁻¹ • (MvPowerSeries.X 0 + MvPowerSeries.X 1)))⁻¹ :=
  pEGF_eq_div ℝ (by rw [inv_pow, Real.sq_sqrt (by norm_num), mul_inv_cancel₀ (by norm_num)])

end MainTheorem

end Papers.arxiv_2411_16113
