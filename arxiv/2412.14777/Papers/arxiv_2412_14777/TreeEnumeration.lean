module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Itoh, "Narayana numbers in
   "explicit sufficient invariants for an interacting particle system ( by Itoh, Mallows, and
   Shepp)"", arXiv:2412.14777 (v1), https://arxiv.org/abs/2412.14777v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Papers.arxiv_2412_14777.GraphDiffusion

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Enumeration of Plane Unlabeled Trees, Lagrange Inversion, and Bivariate Generating Function

Formalizes Section 4 of Yoshiaki Itoh, *"Narayana numbers in 'explicit sufficient invariants
for an interacting particle system (by Itoh, Mallows, and Shepp)'"* (`arXiv:2412.14777v1`).

## Main declarations

* `Papers.arxiv_2412_14777.planeTreeNarayana`,
  `Papers.arxiv_2412_14777.planeTreeNarayana_eq_narayanaNumber`: the numbers
  $G_{n,i} = \frac{1}{n} \binom{n}{i} \binom{n-2}{i-1}$ enumerating plane unlabeled trees with
  $n$ nodes and $i$ leaves (`main.tex`, Section 4, p. 4) and their equality with the canonical
  Narayana numbers `Nat.narayanaNumber (n - 1) i`.
* `Papers.arxiv_2412_14777.planeTreeKernel`,
  `Papers.arxiv_2412_14777.planeTreeLagrangeSeries`,
  `Papers.arxiv_2412_14777.planeTreeLagrangeSeries_eq_X_mul_subst`,
  `Papers.arxiv_2412_14777.coeff_planeTreeLagrangeSeries`: the formal tree kernel
  $\phi_s(y) = s + \frac{y}{1 - y} \in R\llbracket y \rrbracket$, the unique formal power series
  solution $Y_s(w)$ to Eq. (11) $Y = w(s + \frac{Y}{1 - Y})$ and Eq. (10)
  $Y = ws + w(Y + Y^2 + \cdots)$, and the Lagrange Inversion Theorem derivation
  $[w^n] Y_s(w) = \frac{1}{n} [y^{n-1}] (s + \frac{y}{1 - y})^n = \sum_{i=1}^{n-1} G_{n,i} s^i$
  and $[s^i][w^n] G(s, w) = G_{n,i} = \frac{1}{n}\binom{n}{i}\binom{n-2}{i-1}$.
* `Papers.arxiv_2412_14777.sum_planeTreeNarayana_mul_pow_eq_sum_catalan`,
  `Papers.arxiv_2412_14777.hasSum_bivariate_planeTreeNarayana`: the Touchard–Catalan expansion
  of $\sum_{i=1}^{n-1} G_{n,i} a^i b^{n-i}$ and the convergent bivariate generating function
  identity for $|a| + |b| < 1/4$.
* `Papers.arxiv_2412_14777.planeTreeGenFunSeries`,
  `Papers.arxiv_2412_14777.planeTreeGenFunQuad`,
  `Papers.arxiv_2412_14777.planeTreeGenFunSeries_eq_quad`,
  `Papers.arxiv_2412_14777.planeTreeGenFunQuad_functional_eq`,
  `Papers.arxiv_2412_14777.planeTreeGenFunQuad_hasSum_geom`,
  `Papers.arxiv_2412_14777.planeTreeGenFun_change_of_variables`: the bivariate generating
  function $G(s, w)$ (`\label{series}`, Eq. (9)), its explicit radical closed form
  (`\label{quad}`, Eq. (12)), the functional equation $G = w(s + \frac{G}{1 - G})$
  (`\label{tree}`, Eq. (11)) and geometric series expansion (`\label{tree0}`, Eq. (10)), and the
  change of variables $w = v(1 - x), s = -x / (1 - x)$ yielding the key identity Eq. (4).
-/

public section

namespace Papers.arxiv_2412_14777

open Finset Polynomial PowerSeries
open scoped Nat PowerSeries
open PaperLib

noncomputable section

/-! ### Plane unlabeled tree numbers $G_{n,i}$ and Narayana number equivalence -/

/-- The number $G_{n,i} = \frac{1}{n} \binom{n}{i} \binom{n-2}{i-1}$ of plane unlabeled trees
with $n$ nodes and $i$ leaves (`main.tex`, Section 4, lines 200–205 and 222–228), guarded to vanish
outside the valid tree range $2 \le n$ and $1 \le i \le n - 1$. -/
def planeTreeNarayana (n i : ℕ) : ℝ :=
  if 2 ≤ n ∧ 1 ≤ i ∧ i ≤ n - 1 then
    (1 / (n : ℝ)) * (n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ)
  else 0

/-- Definitional expansion of `planeTreeNarayana`. -/
theorem planeTreeNarayana_def (n i : ℕ) :
    planeTreeNarayana n i =
      if 2 ≤ n ∧ 1 ≤ i ∧ i ≤ n - 1 then
        (1 / (n : ℝ)) * (n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ)
      else 0 := by
  unfold planeTreeNarayana
  rfl

/-- Evaluation of `planeTreeNarayana n i` on the valid tree domain
$2 \le n$, $1 \le i \le n - 1$. -/
theorem planeTreeNarayana_of_le {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    planeTreeNarayana n i =
      (1 / (n : ℝ)) * (n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) := by
  rw [planeTreeNarayana_def, ite_eq_left ⟨hn, hi1, hin⟩]

/-- `planeTreeNarayana n i` vanishes outside $2 \le n$ and $1 \le i \le n - 1$. -/
theorem planeTreeNarayana_eq_zero_of_not {n i : ℕ} (h : ¬(2 ≤ n ∧ 1 ≤ i ∧ i ≤ n - 1)) :
    planeTreeNarayana n i = 0 := by
  rw [planeTreeNarayana_def, ite_eq_right h]

@[simp]
theorem planeTreeNarayana_zero_left (i : ℕ) : planeTreeNarayana 0 i = 0 := by
  rw [planeTreeNarayana_def, ite_eq_right (by omega)]

@[simp]
theorem planeTreeNarayana_one_left (i : ℕ) : planeTreeNarayana 1 i = 0 := by
  rw [planeTreeNarayana_def, ite_eq_right (by omega)]

@[simp]
theorem planeTreeNarayana_zero_right (n : ℕ) : planeTreeNarayana n 0 = 0 := by
  rw [planeTreeNarayana_def, ite_eq_right (by omega)]

/-- For $n \ge 2$ and $1 \le i$, $G_{n,i}$ coincides with the canonical Narayana number
`Nat.narayanaNumber (n - 1) i` (`main.tex`, lines 156, 220–228, 245–246). -/
theorem planeTreeNarayana_eq_narayanaNumber {n i : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) :
    planeTreeNarayana n i = (Nat.narayanaNumber (n - 1) i : ℝ) := by
  by_cases hin : i ≤ n - 1
  · rw [planeTreeNarayana_of_le hn hi hin]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hid : (n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) =
        (n : ℝ) * (Nat.narayanaNumber (n - 1) i : ℝ) := by
      exact_mod_cast choose_mul_choose_sub_two_eq_mul_narayanaNumber hn hi
    calc (1 / (n : ℝ)) * (n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ)
        = (1 / (n : ℝ)) * ((n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ)) := by ring
      _ = (1 / (n : ℝ)) * ((n : ℝ) * (Nat.narayanaNumber (n - 1) i : ℝ)) := by rw [hid]
      _ = (Nat.narayanaNumber (n - 1) i : ℝ) := by field_simp [hn0]
  · have hlt : n - 1 < i := Nat.lt_of_not_ge hin
    rw [planeTreeNarayana_eq_zero_of_not (by omega), Nat.narayanaNumber_eq_zero_of_lt hlt,
      Nat.cast_zero]

theorem planeTreeNarayana_nonneg (n i : ℕ) : 0 ≤ planeTreeNarayana n i := by
  rw [planeTreeNarayana_def]
  split_ifs <;> positivity

/-- The degree-$n$ homogeneous polynomial $\frac{1}{n} Y_n(x)$ evaluated at a state
$x : \mathrm{Fin}\ 3 \to \mathbb{R}$ equals $\sum_{i=1}^{n-1} G_{n,i} (-x_1)^i x_2^{n-i}$
(`main.tex`, lines 153–156 and 204). -/
theorem inv_mul_eval_narayanaMartingalePoly_eq_sum_planeTreeNarayana (n : ℕ) (x : Fin 3 → ℝ) :
    (1 / (n : ℝ)) * MvPolynomial.eval x (narayanaMartingalePoly n) =
      ∑ i ∈ Icc 1 (n - 1), planeTreeNarayana n i * (-1 : ℝ) ^ i * x 1 ^ i * x 2 ^ (n - i) := by
  rw [eval_narayanaMartingalePoly, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rcases mem_Icc.mp hi with ⟨hi1, hin1⟩
  rw [planeTreeNarayana_of_le (by omega) hi1 hin1]
  ring

/-! ### Formal power series tree equation and Lagrange Inversion Theorem (Section 4) -/

/-- The formal power series kernel $\phi_s(y) = s + \frac{y}{1 - y} = s + \sum_{k \ge 1} y^k \in
R\llbracket y \rrbracket$ governing the plane unlabeled tree equation
$G(s, w) = w\bigl(s + \frac{G(s,w)}{1 - G(s,w)}\bigr)$ (`main.tex`, Eq. (10)–(11),
`\label{tree0}`–`\label{tree}`, lines 208–213 and 222–225). -/
def planeTreeKernel {R : Type*} [CommRing R] (s : R) : R⟦X⟧ :=
  PowerSeries.C s + PowerSeries.X * (PowerSeries.invOneSubPow R 1).val

/-- Definitional expansion of `planeTreeKernel`. -/
theorem planeTreeKernel_def {R : Type*} [CommRing R] (s : R) :
    planeTreeKernel s = PowerSeries.C s + PowerSeries.X * (PowerSeries.invOneSubPow R 1).val := by
  unfold planeTreeKernel
  rfl

@[simp]
theorem constantCoeff_planeTreeKernel {R : Type*} [CommRing R] (s : R) :
    PowerSeries.constantCoeff (planeTreeKernel s) = s := by
  simp [planeTreeKernel_def]

theorem isUnit_constantCoeff_planeTreeKernel {R : Type*} [CommRing R] {s : R} (hs : IsUnit s) :
    IsUnit (PowerSeries.constantCoeff (planeTreeKernel s)) := by
  simpa using hs

/-- Geometric-series coefficient expansion of `planeTreeKernel s`:
$[y^0] \phi_s(y) = s$ and $[y^k] \phi_s(y) = 1$ for all $k \ge 1$, corresponding to
$\phi_s(y) = s + (y + y^2 + y^3 + \cdots)$ (`main.tex`, Eq. (10), line 208). -/
theorem coeff_planeTreeKernel {R : Type*} [CommRing R] (s : R) (k : ℕ) :
    PowerSeries.coeff k (planeTreeKernel s) = if k = 0 then s else 1 := by
  rw [planeTreeKernel_def, map_add, PowerSeries.coeff_C]
  cases k with
  | zero => simp
  | succ j =>
    simp only [Nat.succ_ne_zero j, ↓reduceIte, zero_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos R 1 Nat.one_pos,
      PowerSeries.coeff_mk]
    simp

/-- The unique formal power series solution $Y_s(w) \in R\llbracket w \rrbracket$ with zero
constant term to the implicit plane-tree functional equation $Y = w \phi_s(Y) =
w\bigl(s + \frac{Y}{1 - Y}\bigr)$, constructed via `PowerSeries.lagrangeSeries`
(`main.tex`, Eq. (11) `\label{tree}` and lines 237–242). -/
def planeTreeLagrangeSeries {R : Type*} [CommRing R] (s : R) (hs : IsUnit s) : R⟦X⟧ :=
  PowerSeries.lagrangeSeries (planeTreeKernel s) (isUnit_constantCoeff_planeTreeKernel hs)

/-- Definitional expansion of `planeTreeLagrangeSeries`. -/
theorem planeTreeLagrangeSeries_def {R : Type*} [CommRing R] (s : R) (hs : IsUnit s) :
    planeTreeLagrangeSeries s hs =
      PowerSeries.lagrangeSeries (planeTreeKernel s) (isUnit_constantCoeff_planeTreeKernel hs) := by
  unfold planeTreeLagrangeSeries
  rfl

@[simp]
theorem constantCoeff_planeTreeLagrangeSeries {R : Type*} [CommRing R] (s : R) (hs : IsUnit s) :
    PowerSeries.constantCoeff (planeTreeLagrangeSeries s hs) = 0 := by
  rw [planeTreeLagrangeSeries_def, PowerSeries.constantCoeff_lagrangeSeries]

@[simp]
theorem coeff_one_planeTreeLagrangeSeries {R : Type*} [CommRing R] (s : R) (hs : IsUnit s) :
    PowerSeries.coeff 1 (planeTreeLagrangeSeries s hs) = s := by
  rw [planeTreeLagrangeSeries_def, PowerSeries.coeff_one_lagrangeSeries,
    constantCoeff_planeTreeKernel]

/-- Formal functional equation $Y_s(w) = w \cdot \phi_s(Y_s(w))$ (`main.tex`, Eq. (11)
`\label{tree}` and line 240). -/
theorem planeTreeLagrangeSeries_eq_X_mul_subst {R : Type*} [CommRing R] (s : R) (hs : IsUnit s) :
    planeTreeLagrangeSeries s hs =
      PowerSeries.X * (planeTreeKernel s).subst (planeTreeLagrangeSeries s hs) := by
  rw [planeTreeLagrangeSeries_def]
  exact PowerSeries.lagrangeSeries_eq_X_mul_subst (planeTreeKernel s)
    (isUnit_constantCoeff_planeTreeKernel hs)

/-- Existence and uniqueness of the formal power series solution $Y \in R\llbracket w \rrbracket$
to $Y(0) = 0$ and $Y = w \phi_s(Y)$ (`main.tex`, lines 237–242). -/
theorem existsUnique_planeTreeLagrangeSeries {R : Type*} [CommRing R] (s : R) (hs : IsUnit s) :
    ∃! Y : R⟦X⟧,
      PowerSeries.constantCoeff Y = 0 ∧ Y = PowerSeries.X * (planeTreeKernel s).subst Y :=
  PowerSeries.existsUnique_eq_X_mul_subst (planeTreeKernel s)
    (isUnit_constantCoeff_planeTreeKernel hs)

/-- **Lagrange Inversion Theorem** as stated in `main.tex`, lines 237–242:
for any formal power series $\phi \in R\llbracket u \rrbracket$ over a commutative
$\mathbb{Q}$-algebra $R$ with unit constant coefficient $\phi_0 = \phi(0) \in R^\times$, the unique
formal power series solution $Y(z) = \text{lagrangeSeries } \phi\ h\phi$ of $Y = z \phi(Y)$ with
$Y(0) = 0$ has degree-$n$ coefficient ($n \ge 1$) given by
$$[z^n] Y(z) = \frac{1}{n} [u^{n-1}] (\phi(u))^n.$$ -/
theorem coeff_lagrangeSeries_of_pos {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : R⟦X⟧) (hf : IsUnit (PowerSeries.constantCoeff f)) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (PowerSeries.lagrangeSeries f hf) =
      algebraMap ℚ R (1 / (n : ℚ)) * PowerSeries.coeff (n - 1) (f ^ n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using PowerSeries.coeff_succ_lagrangeSeries f hf m

private lemma invOneSubPow_one_pow (R : Type*) [CommRing R] (d : ℕ) :
    ((PowerSeries.invOneSubPow R 1).val : R⟦X⟧) ^ d = (PowerSeries.invOneSubPow R d).val := by
  induction d with
  | zero => simp [PowerSeries.invOneSubPow_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← Units.val_mul, ← PowerSeries.invOneSubPow_add]

/-- Coefficient extraction identity $[y^{n-1}] \bigl(\frac{y}{1 - y}\bigr)^{n - i} =
\binom{n - 2}{i - 1}$ for $1 \le i \le n - 1$ (`main.tex`, lines 226–232). -/
theorem coeff_sub_one_X_mul_invOneSubPow_pow {R : Type*} [CommRing R] {n i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    PowerSeries.coeff (n - 1)
        ((PowerSeries.X * (PowerSeries.invOneSubPow R 1).val : R⟦X⟧) ^ (n - i)) =
      (((n - 2).choose (i - 1) : ℕ) : R) := by
  rw [mul_pow, invOneSubPow_one_pow, PowerSeries.coeff_X_pow_mul']
  have hle : n - i ≤ n - 1 := by omega
  simp only [hle, ↓reduceIte, show n - 1 - (n - i) = i - 1 by omega]
  have hpos : 0 < n - i := by omega
  rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos R (n - i) hpos,
    PowerSeries.coeff_mk]
  have hch : (n - i - 1 + (i - 1)).choose (n - i - 1) = (n - 2).choose (i - 1) := by
    rw [show n - i - 1 + (i - 1) = n - 2 by omega, ← Nat.choose_symm (by omega : i - 1 ≤ n - 2),
      show n - 2 - (i - 1) = n - i - 1 by omega]
  rw [hch]

/-- Binomial-Lagrange expansion $[y^{n-1}] \bigl(s + \frac{y}{1 - y}\bigr)^n =
\sum_{i=1}^{n-1} \binom{n}{i} \binom{n - 2}{i - 1} s^i$ for $n \ge 2$
(`main.tex`, lines 222–228). -/
theorem coeff_sub_one_planeTreeKernel_pow {R : Type*} [CommRing R] (s : R) {n : ℕ} (hn : 2 ≤ n) :
    PowerSeries.coeff (n - 1) (planeTreeKernel s ^ n) =
      ∑ i ∈ Icc 1 (n - 1), (n.choose i : R) * ((n - 2).choose (i - 1) : R) * s ^ i := by
  rw [planeTreeKernel_def, add_pow, map_sum]
  have h0 : ¬(n ≤ n - 1) := by omega
  have hn1 : n - 1 ≠ 0 := by omega
  rw [show range (n + 1) = insert 0 (insert n (Icc 1 (n - 1))) by
    ext i
    simp only [mem_range, mem_insert, mem_Icc]
    omega]
  rw [sum_insert (by simp only [mem_insert, mem_Icc]; omega),
    sum_insert (by simp only [mem_Icc]; omega)]
  have hterm0 : PowerSeries.coeff (n - 1)
      (PowerSeries.C s ^ 0 * (PowerSeries.X * (PowerSeries.invOneSubPow R 1).val) ^ (n - 0) *
        (n.choose 0 : R⟦X⟧)) = 0 := by
    simp [mul_pow, PowerSeries.coeff_X_pow_mul', h0]
  have htermn : PowerSeries.coeff (n - 1)
      (PowerSeries.C s ^ n * (PowerSeries.X * (PowerSeries.invOneSubPow R 1).val) ^ (n - n) *
        (n.choose n : R⟦X⟧)) = 0 := by
    rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
      ← map_pow PowerSeries.C s n, PowerSeries.coeff_C]
    simp [hn1]
  rw [hterm0, htermn, zero_add, zero_add]
  refine sum_congr rfl fun i hi ↦ ?_
  rcases mem_Icc.mp hi with ⟨hi1, hin1⟩
  have hcast : (n.choose i : R⟦X⟧) = PowerSeries.C (n.choose i : R) := by
    rw [← map_natCast PowerSeries.C]
  rw [← map_pow, hcast, mul_comm _ (PowerSeries.C (n.choose i : R)), ← mul_assoc, ← map_mul,
    PowerSeries.coeff_C_mul, coeff_sub_one_X_mul_invOneSubPow_pow hi1 hin1]
  ring

/-- **Lagrange inversion derivation of the Narayana tree polynomial** (`main.tex`, lines 222–228
and 245–246): for any nonzero $s \in \mathbb{R}$ and $n \ge 2$, the coefficient $[w^n] G(s, w)$ of
the formal solution $Y_s(w) = \text{planeTreeLagrangeSeries } s\ hs$ of Eq. (11)
$G(s, w) = w\bigl(s + \frac{G(s,w)}{1 - G(s,w)}\bigr)$ is
$$[w^n] Y_s(w) = \sum_{i=1}^{n-1} G_{n,i} s^i = \sum_{i=1}^{n-1} \frac{1}{n} \binom{n}{i}
\binom{n - 2}{i - 1} s^i.$$ -/
theorem coeff_planeTreeLagrangeSeries {s : ℝ} (hs : IsUnit s) {n : ℕ} (hn : 2 ≤ n) :
    PowerSeries.coeff n (planeTreeLagrangeSeries s hs) =
      ∑ i ∈ Icc 1 (n - 1), planeTreeNarayana n i * s ^ i := by
  rw [planeTreeLagrangeSeries_def, coeff_lagrangeSeries_of_pos _ _ (by omega : 1 ≤ n),
    coeff_sub_one_planeTreeKernel_pow s hn, Algebra.algebraMap_eq_smul_one,
    Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rcases mem_Icc.mp hi with ⟨hi1, hin1⟩
  rw [planeTreeNarayana_of_le hn hi1 hin1]
  ring

/-- Evaluating the bivariate coefficient $[s^i][w^n] G(s, w)$ at the universal polynomial variable
$s = X \in \mathbb{R}[X]$ extracts $G_{n,i} = \frac{1}{n} \binom{n}{i} \binom{n - 2}{i - 1}$
(`main.tex`, lines 222–228). -/
theorem coeff_poly_coeff_planeTreeKernel_pow {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i)
    (hin1 : i ≤ n - 1) :
    ((1 / (n : ℝ)) •
      (PowerSeries.coeff (n - 1)
        (planeTreeKernel (Polynomial.X : ℝ[X]) ^ n))).coeff i =
      planeTreeNarayana n i := by
  rw [coeff_sub_one_planeTreeKernel_pow (Polynomial.X : ℝ[X]) hn, AddMonoidAlgebra.coeff_smul_apply,
    ← Polynomial.lcoeff_apply i, map_sum, sum_eq_single i]
  · rw [Polynomial.lcoeff_apply, ← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast,
      ← Polynomial.C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
      planeTreeNarayana_of_le hn hi1 hin1, smul_eq_mul]
    ring
  · intro j _ hji
    rw [Polynomial.lcoeff_apply, ← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast,
      ← Polynomial.C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [Ne.symm hji]
  · intro hni
    exact False.elim (hni (mem_Icc.mpr ⟨hi1, hin1⟩))

/-! ### Touchard–Catalan polynomial identity and bivariate series convergence -/

/-- Combinatorial product identity connecting Narayana summands to Catalan numbers:
for all $m, k, d \in \mathbb{N}$ with $d \le k$,
$\binom{m}{k} \binom{k + 1}{d + 1} \binom{m - k}{d} =
(k + 1) C_d \binom{m}{2d} \binom{m - 2d}{k - d}$. -/
private lemma choose_mul_choose_succ_mul_choose_eq_catalan (m k d : ℕ) (hdk : d ≤ k) :
    m.choose k * (k + 1).choose (d + 1) * (m - k).choose d =
      (k + 1) * catalan d * m.choose (2 * d) * (m - 2 * d).choose (k - d) := by
  by_cases hkm : k ≤ m
  · by_cases hdm : d ≤ m - k
    · have h2d : 2 * d ≤ m := by omega
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d)
      have habs := Nat.add_one_mul_choose_eq k d
      have hcm1 : m.choose k * k.choose d = m.choose d * (m - d).choose (k - d) :=
        Nat.choose_mul hdk
      have hcm2 : (m - d).choose (k - d) * (m - k).choose d =
          (m - d).choose d * (m - 2 * d).choose (k - d) := by
        have hs1 : (m - d).choose (k - d) = (m - d).choose (m - k) := by
          rw [← Nat.choose_symm (by omega : k - d ≤ m - d)]
          congr 1; omega
        have hs2 : (m - 2 * d).choose (m - k - d) = (m - 2 * d).choose (k - d) := by
          rw [← Nat.choose_symm (by omega : k - d ≤ m - 2 * d)]
          congr 1; omega
        have hmul : (m - d).choose (m - k) * (m - k).choose d =
            (m - d).choose d * (m - d - d).choose (m - k - d) :=
          Nat.choose_mul hdm
        rw [show m - d - d = m - 2 * d by omega] at hmul
        rw [hs1, hmul, hs2]
      have hcm3 : m.choose d * (m - d).choose d = m.choose (2 * d) * (2 * d).choose d := by
        have hmul : m.choose (2 * d) * (2 * d).choose d =
            m.choose d * (m - d).choose (2 * d - d) :=
          Nat.choose_mul (by omega : d ≤ 2 * d)
        rw [show 2 * d - d = d by omega] at hmul
        exact hmul.symm
      have hcat : (d + 1) * catalan d = (2 * d).choose d := by
        rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
      calc (d + 1) * (m.choose k * (k + 1).choose (d + 1) * (m - k).choose d)
          = m.choose k * ((k + 1).choose (d + 1) * (d + 1)) * (m - k).choose d := by ring
        _ = m.choose k * ((k + 1) * k.choose d) * (m - k).choose d := by rw [← habs]
        _ = (k + 1) * (m.choose k * k.choose d) * (m - k).choose d := by ring
        _ = (k + 1) * (m.choose d * ((m - d).choose (k - d) * (m - k).choose d)) := by
            rw [hcm1]; ring
        _ = (k + 1) * ((m.choose d * (m - d).choose d) * (m - 2 * d).choose (k - d)) := by
            rw [hcm2]; ring
        _ = (k + 1) * (m.choose (2 * d) * (2 * d).choose d * (m - 2 * d).choose (k - d)) := by
            rw [hcm3]
        _ = (k + 1) * (m.choose (2 * d) * ((d + 1) * catalan d) * (m - 2 * d).choose (k - d)) := by
            rw [← hcat]
        _ = (d + 1) * ((k + 1) * catalan d * m.choose (2 * d) * (m - 2 * d).choose (k - d)) := by
            ring
    · have h1 : (m - k).choose d = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h2 : m.choose (2 * d) * (m - 2 * d).choose (k - d) = 0 := by
        rcases lt_or_ge m (2 * d) with hlt | hge
        · rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
        · rw [Nat.choose_eq_zero_of_lt (by omega : m - 2 * d < k - d), mul_zero]
      rw [h1, mul_zero, mul_assoc ((k + 1) * catalan d), h2, mul_zero]
  · have h1 : m.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : m.choose (2 * d) * (m - 2 * d).choose (k - d) = 0 := by
      rcases lt_or_ge m (2 * d) with hlt | hge
      · rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (by omega : m - 2 * d < k - d), mul_zero]
    rw [h1, zero_mul, zero_mul, mul_assoc ((k + 1) * catalan d), h2, mul_zero]

/-- Decomposition of the Narayana number $N(m + 1, k + 1)$ into Catalan numbers:
$N(m + 1, k + 1) = \sum_{d=0}^k C_d \binom{m}{2d} \binom{m - 2d}{k - d}$. -/
theorem narayanaNumber_succ_succ_eq_sum_catalan (m k : ℕ) :
    Nat.narayanaNumber (m + 1) (k + 1) =
      ∑ d ∈ range (k + 1), catalan d * m.choose (2 * d) * (m - 2 * d).choose (k - d) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
  rw [Nat.mul_narayanaNumber_succ, mul_sum]
  rcases le_or_gt k m with hkm | hmk
  · have hvand : (m + 1).choose k =
        ∑ d ∈ range (k + 1), (k + 1).choose (d + 1) * (m - k).choose d := by
      have hadd : m + 1 = (m - k) + (k + 1) := by omega
      rw [hadd, Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine sum_congr rfl fun d hd ↦ ?_
      have hdk : d ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hd)
      simp only
      rw [mul_comm, ← Nat.choose_symm (by omega : d + 1 ≤ k + 1),
        show k + 1 - (d + 1) = k - d by omega]
    rw [hvand, mul_sum]
    refine sum_congr rfl fun d hd ↦ ?_
    have hdk : d ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hd)
    have h := choose_mul_choose_succ_mul_choose_eq_catalan m k d hdk
    linarith
  · rw [Nat.choose_eq_zero_of_lt hmk, zero_mul]
    symm
    refine sum_eq_zero fun d hd ↦ ?_
    have hdk : d ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hd)
    have h2 : m.choose (2 * d) * (m - 2 * d).choose (k - d) = 0 := by
      rcases lt_or_ge m (2 * d) with hlt | hge
      · rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (by omega : m - 2 * d < k - d), mul_zero]
    rw [mul_assoc (catalan d), h2, mul_zero, mul_zero]

/-- **Touchard–Catalan homogeneous polynomial identity for plane tree Narayana numbers**:
for every $m \in \mathbb{N}$ ($n = m + 2$) and $a, b \in \mathbb{R}$,
$$\sum_{i=1}^{m+1} G_{m+2, i} a^i b^{m+2-i} =
\sum_{d=0}^m C_d \binom{m}{2d} (a b)^{d+1} (a + b)^{m - 2d}.$$ -/
theorem sum_planeTreeNarayana_mul_pow_eq_sum_catalan (m : ℕ) (a b : ℝ) :
    ∑ i ∈ Icc 1 (m + 1), planeTreeNarayana (m + 2) i * a ^ i * b ^ (m + 2 - i) =
      ∑ d ∈ range (m + 1),
        (catalan d : ℝ) * (m.choose (2 * d) : ℝ) * (a * b) ^ (d + 1) * (a + b) ^ (m - 2 * d) := by
  have hIcc : Icc 1 (m + 1) = (range (m + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext i
    simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hi1, him⟩; exact ⟨i - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega
  rw [hIcc, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hstep1 : ∑ k ∈ range (m + 1),
      planeTreeNarayana (m + 2) (k + 1) * a ^ (k + 1) * b ^ (m + 2 - (k + 1)) =
      ∑ k ∈ range (m + 1), ∑ d ∈ range (m + 1),
        (if d ≤ k then
          (catalan d : ℝ) * (m.choose (2 * d) : ℝ) * ((m - 2 * d).choose (k - d) : ℝ) *
            a ^ (k + 1) * b ^ (m + 1 - k)
        else 0) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [planeTreeNarayana_eq_narayanaNumber (by omega) (Nat.succ_pos k),
      show m + 2 - 1 = m + 1 by omega, show m + 2 - (k + 1) = m + 1 - k by omega,
      narayanaNumber_succ_succ_eq_sum_catalan m k, Nat.cast_sum, sum_mul, sum_mul]
    rw [← sum_subset (range_mono (by omega : k + 1 ≤ m + 1))]
    · refine sum_congr rfl fun d hd ↦ ?_
      have hdk : d ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hd)
      simp [hdk]
    · intro d _ hdk
      have : ¬(d ≤ k) := by rw [mem_range] at hdk; omega
      simp [this]
  rw [hstep1, sum_comm]
  refine sum_congr rfl fun d hd ↦ ?_
  rcases le_or_gt (2 * d) m with h2d | h2d
  · have hbinom : (a + b) ^ (m - 2 * d) =
        ∑ r ∈ range (m - 2 * d + 1),
          a ^ r * b ^ (m - 2 * d - r) * ((m - 2 * d).choose r : ℝ) := add_pow a b (m - 2 * d)
    rw [hbinom, mul_sum]
    have hbij : ∑ k ∈ range (m + 1),
        (if d ≤ k then
          (catalan d : ℝ) * (m.choose (2 * d) : ℝ) * ((m - 2 * d).choose (k - d) : ℝ) *
            a ^ (k + 1) * b ^ (m + 1 - k)
        else 0) =
        ∑ r ∈ range (m - d + 1),
          (catalan d : ℝ) * (m.choose (2 * d) : ℝ) * ((m - 2 * d).choose r : ℝ) *
            a ^ (d + r + 1) * b ^ (m + 1 - (d + r)) := by
      have hsplit : range (m + 1) = range d ∪ Ico d (m + 1) := by
        ext k
        simp only [mem_range, mem_union, mem_Ico]
        omega
      rw [hsplit, sum_union (by
        rw [disjoint_iff_ne]
        intro x hx y hy
        have := mem_range.mp hx
        have := (mem_Ico.mp hy).1
        omega)]
      have hzero : ∑ k ∈ range d,
          (if d ≤ k then
            (catalan d : ℝ) * (m.choose (2 * d) : ℝ) * ((m - 2 * d).choose (k - d) : ℝ) *
              a ^ (k + 1) * b ^ (m + 1 - k)
          else 0) = 0 := by
        refine sum_eq_zero fun k hk ↦ ?_
        have : ¬(d ≤ k) := by have := mem_range.mp hk; omega
        simp [this]
      rw [hzero, zero_add]
      refine sum_bij (fun k _ ↦ k - d) ?_ ?_ ?_ ?_
      · intro k hk
        rcases mem_Ico.mp hk with ⟨hdk, hkm⟩
        exact mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        have := (mem_Ico.mp hk₁).1
        have := (mem_Ico.mp hk₂).1
        omega
      · intro r hr
        have hrm := mem_range.mp hr
        exact ⟨d + r, mem_Ico.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel_left d r⟩
      · intro k hk
        rcases mem_Ico.mp hk with ⟨hdk, _⟩
        simp [hdk, Nat.add_sub_of_le hdk]
    rw [hbij]
    rw [← sum_subset (range_mono (by omega : m - 2 * d + 1 ≤ m - d + 1))]
    · refine sum_congr rfl fun r hr ↦ ?_
      have hrm : r ≤ m - 2 * d := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have ha : a ^ (d + r + 1) = a ^ (d + 1) * a ^ r := by
        rw [← pow_add, show d + 1 + r = d + r + 1 by omega]
      have hb : b ^ (m + 1 - (d + r)) = b ^ (d + 1) * b ^ (m - 2 * d - r) := by
        rw [← pow_add, show d + 1 + (m - 2 * d - r) = m + 1 - (d + r) by omega]
      rw [ha, hb, mul_pow]
      ring
    · intro r _ hr
      have hgt : m - 2 * d < r := by rw [mem_range] at hr; omega
      simp [Nat.choose_eq_zero_of_lt hgt]
  · simp [Nat.choose_eq_zero_of_lt h2d]

/-- Recurrence $(d + 2) C_{d+1} = 2(2d + 1) C_d$ for Catalan numbers. -/
private lemma succ_succ_mul_catalan_succ (d : ℕ) :
    (d + 2) * catalan (d + 1) = 2 * (2 * d + 1) * catalan d := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d)
  have h1 : (d + 2) * catalan (d + 1) = (2 * d + 2).choose (d + 1) := by
    simpa [Nat.centralBinom_eq_two_mul_choose, Nat.mul_add] using
      succ_mul_catalan_eq_centralBinom (d + 1)
  have h2 : (d + 1) * catalan d = (2 * d).choose d := by
    simpa [Nat.centralBinom_eq_two_mul_choose] using succ_mul_catalan_eq_centralBinom d
  have h3 := Nat.add_one_mul_choose_eq (2 * d + 1) d
  have h4 : (2 * d + 1).choose d = (2 * d + 1).choose (d + 1) := by
    rw [← Nat.choose_symm (by omega : d + 1 ≤ 2 * d + 1)]
    congr 1; omega
  have h5 := Nat.add_one_mul_choose_eq (2 * d) d
  calc (d + 1) * ((d + 2) * catalan (d + 1))
      = (2 * d + 1 + 1).choose (d + 1) * (d + 1) := by rw [h1]; ring
    _ = (2 * d + 1 + 1) * (2 * d + 1).choose d := h3.symm
    _ = 2 * ((2 * d + 1).choose (d + 1) * (d + 1)) := by rw [h4]; ring
    _ = 2 * ((2 * d + 1) * (2 * d).choose d) := by rw [← h5]
    _ = 2 * ((2 * d + 1) * ((d + 1) * catalan d)) := by rw [← h2]
    _ = (d + 1) * (2 * (2 * d + 1) * catalan d) := by ring

/-- Algebraic relation between `Ring.choose (1 / 2 : ℝ) (d + 1)` and `catalan d`:
$- \binom{1/2}{d+1} (-4)^{d+1} = 2 C_d$ for all $d \in \mathbb{N}$. -/
private lemma neg_ring_choose_half_mul_neg_four_pow (d : ℕ) :
    -Ring.choose (1 / 2 : ℝ) (d + 1) * (-4 : ℝ) ^ (d + 1) = 2 * (catalan d : ℝ) := by
  induction d with
  | zero =>
    simp [catalan_zero]
    norm_num
  | succ k ih =>
    have hstep : ((k : ℝ) + 2) * Ring.choose (1 / 2 : ℝ) (k + 2) =
        (1 / 2 - ((k : ℝ) + 1)) * Ring.choose (1 / 2 : ℝ) (k + 1) := by
      have h := Ring.choose_smul_choose (1 / 2 : ℝ) (Nat.le_succ (k + 1))
      rw [Nat.choose_succ_self_right, nsmul_eq_mul, show (k + 1).succ - (k + 1) = 1 by omega,
        Ring.choose_one_right] at h
      push_cast at h ⊢
      linarith
    have hcat : ((k : ℝ) + 2) * (catalan (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (catalan k : ℝ) := by
      exact_mod_cast succ_succ_mul_catalan_succ k
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hk2
    calc ((k : ℝ) + 2) * (-Ring.choose (1 / 2 : ℝ) (k + 2) * (-4 : ℝ) ^ (k + 2))
        = -(((k : ℝ) + 2) * Ring.choose (1 / 2 : ℝ) (k + 2)) * (-4 : ℝ) * (-4 : ℝ) ^ (k + 1) := by
          rw [pow_succ' (-4 : ℝ) (k + 1)]; ring
      _ = 2 * (2 * (k : ℝ) + 1) * (-Ring.choose (1 / 2 : ℝ) (k + 1) * (-4 : ℝ) ^ (k + 1)) := by
          rw [hstep]; ring
      _ = 2 * (2 * (k : ℝ) + 1) * (2 * (catalan k : ℝ)) := by rw [ih]
      _ = ((k : ℝ) + 2) * (2 * (catalan (k + 1) : ℝ)) := by linarith [hcat]

private def halfBinomBound : ℕ → ℝ
  | 0 => 1
  | k + 1 => halfBinomBound k * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2))

private lemma halfBinomBound_zero : halfBinomBound 0 = 1 := rfl

private lemma halfBinomBound_succ (k : ℕ) :
    halfBinomBound (k + 1) = halfBinomBound k * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) := rfl

private lemma halfBinomBound_nonneg (k : ℕ) : 0 ≤ halfBinomBound k := by
  induction k with
  | zero => simp [halfBinomBound_zero]
  | succ k ih =>
    rw [halfBinomBound_succ]
    exact mul_nonneg ih (by positivity)

private lemma halfBinomBound_le_one (k : ℕ) : halfBinomBound k ≤ 1 := by
  induction k with
  | zero => simp [halfBinomBound_zero]
  | succ k ih =>
    rw [halfBinomBound_succ]
    calc halfBinomBound k * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2))
        ≤ 1 * 1 := mul_le_mul ih (by rw [div_le_one (by positivity)]; linarith)
          (by positivity) zero_le_one
      _ = 1 := one_mul 1

private lemma abs_ring_choose_half_succ (k : ℕ) :
    |Ring.choose (1 / 2 : ℝ) (k + 1)| = halfBinomBound k - halfBinomBound (k + 1) := by
  induction k with
  | zero =>
    rw [Ring.choose_one_right, halfBinomBound_succ 0, halfBinomBound_zero]
    norm_num
  | succ k ih =>
    have hstep : ((k : ℝ) + 2) * Ring.choose (1 / 2 : ℝ) (k + 2) =
        (1 / 2 - ((k : ℝ) + 1)) * Ring.choose (1 / 2 : ℝ) (k + 1) := by
      have h := Ring.choose_smul_choose (1 / 2 : ℝ) (Nat.le_succ (k + 1))
      rw [Nat.choose_succ_self_right, nsmul_eq_mul, show (k + 1).succ - (k + 1) = 1 by omega,
        Ring.choose_one_right] at h
      push_cast at h ⊢
      linarith
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hdiff_k : halfBinomBound k - halfBinomBound (k + 1) =
        halfBinomBound k / (2 * (k : ℝ) + 2) := by
      rw [halfBinomBound_succ]
      have h2k2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h2k2]
      ring
    have hdiff_succ : halfBinomBound (k + 1) - halfBinomBound (k + 2) =
        halfBinomBound (k + 1) / (2 * (k : ℝ) + 4) := by
      rw [show k + 2 = (k + 1) + 1 by omega, halfBinomBound_succ (k + 1), Nat.cast_succ]
      have h2k4' : 2 * ((k : ℝ) + 1) + 2 ≠ 0 := by positivity
      field_simp [h2k4']
      ring
    have hrec : |Ring.choose (1 / 2 : ℝ) (k + 2)| =
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 4)) * |Ring.choose (1 / 2 : ℝ) (k + 1)| := by
      have hpos1 : 0 ≤ (k : ℝ) + 2 := by positivity
      have hneg : 1 / 2 - ((k : ℝ) + 1) = -((2 * (k : ℝ) + 1) / 2) := by ring
      have hpos2 : 0 ≤ (2 * (k : ℝ) + 1) / 2 := by positivity
      have habs : ((k : ℝ) + 2) * |Ring.choose (1 / 2 : ℝ) (k + 2)| =
          ((2 * (k : ℝ) + 1) / 2) * |Ring.choose (1 / 2 : ℝ) (k + 1)| := by
        calc ((k : ℝ) + 2) * |Ring.choose (1 / 2 : ℝ) (k + 2)|
            = |((k : ℝ) + 2) * Ring.choose (1 / 2 : ℝ) (k + 2)| := by
                rw [abs_mul, abs_of_nonneg hpos1]
          _ = |(1 / 2 - ((k : ℝ) + 1)) * Ring.choose (1 / 2 : ℝ) (k + 1)| := by rw [hstep]
          _ = ((2 * (k : ℝ) + 1) / 2) * |Ring.choose (1 / 2 : ℝ) (k + 1)| := by
                rw [hneg, abs_mul, abs_neg, abs_of_nonneg hpos2]
      apply mul_left_cancel₀ hk2
      have h2k4 : 2 * (k : ℝ) + 4 ≠ 0 := by positivity
      calc ((k : ℝ) + 2) * |Ring.choose (1 / 2 : ℝ) (k + 2)|
          = ((2 * (k : ℝ) + 1) / 2) * |Ring.choose (1 / 2 : ℝ) (k + 1)| := habs
        _ = ((k : ℝ) + 2) *
              (((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 4)) * |Ring.choose (1 / 2 : ℝ) (k + 1)|) := by
            field_simp [h2k4]
            ring
    rw [hrec, ih, hdiff_k, hdiff_succ, halfBinomBound_succ k]
    have h2k2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
    have h2k4 : 2 * (k : ℝ) + 4 ≠ 0 := by positivity
    field_simp [h2k2, h2k4]

private lemma hasSum_choose_half_mul_pow {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ Ring.choose (1 / 2 : ℝ) n * t ^ n) (Real.sqrt (1 + t)) := by
  let c : ℕ → ℝ := fun n ↦ Ring.choose (1 / 2 : ℝ) n
  let f : ℕ → ℝ := fun n ↦ c n * t ^ n
  have hc_le : ∀ n : ℕ, |c n| ≤ 1 := by
    intro n
    cases n with
    | zero => simp [c]
    | succ k =>
      change |Ring.choose (1 / 2 : ℝ) (k + 1)| ≤ 1
      rw [abs_ring_choose_half_succ]
      linarith [halfBinomBound_nonneg (k + 1), halfBinomBound_le_one k]
  have hnorm : Summable fun n : ℕ ↦ ‖f n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_abs_lt_one (by rwa [abs_abs] : |(|t|)| < 1))
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg t) n) (hc_le n)
  have hf_sum : Summable f := Summable.of_norm hnorm
  let S : ℝ := ∑' n : ℕ, f n
  have hSS : S * S = 1 + t := by
    rw [show S * S = ∑' m : ℕ, ∑ k ∈ range (m + 1), f k * f (m - k) from
      tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hnorm hnorm]
    have hg_term : ∀ m : ℕ, (∑ k ∈ range (m + 1), f k * f (m - k)) =
        ((1 : ℕ).choose m : ℝ) * t ^ m := by
      intro m
      have hsum_c : (∑ k ∈ range (m + 1), c k * c (m - k)) = ((1 : ℕ).choose m : ℝ) := by
        dsimp only [c]
        rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j ↦ Ring.choose (1 / 2 : ℝ) i * Ring.choose (1 / 2 : ℝ) j) m,
          ← Ring.add_choose_eq (r := (1 / 2 : ℝ)) (s := (1 / 2 : ℝ)) m (Commute.all _ _),
          show (1 / 2 : ℝ) + 1 / 2 = ((1 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]
      rw [← hsum_c, sum_mul]
      refine sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      dsimp only [f]
      calc c k * t ^ k * (c (m - k) * t ^ (m - k))
          = c k * c (m - k) * (t ^ k * t ^ (m - k)) := by ring
        _ = c k * c (m - k) * t ^ m := by rw [← pow_add, Nat.add_sub_cancel' hkm]
    simp_rw [hg_term]
    have hg_has : HasSum (fun m : ℕ ↦ ((1 : ℕ).choose m : ℝ) * t ^ m)
        (∑ m ∈ range 2, ((1 : ℕ).choose m : ℝ) * t ^ m) :=
      hasSum_sum_of_ne_finset_zero fun m hm ↦ by
        rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hm; omega : 1 < m),
          Nat.cast_zero, zero_mul]
    rw [hg_has.tsum_eq, show (2 : ℕ) = 1 + 1 from rfl, sum_range_succ, sum_range_one]
    simp
  have hS_split : S = 1 + ∑' k : ℕ, f (k + 1) := by
    dsimp only [S]
    rw [hf_sum.tsum_eq_zero_add]
    simp [f, c]
  have htail_le : ‖∑' k : ℕ, f (k + 1)‖ ≤ |t| := by
    have hnorm_shift : Summable fun k : ℕ ↦ ‖f (k + 1)‖ := (summable_nat_add_iff 1).mpr hnorm
    refine (norm_tsum_le_tsum_norm hnorm_shift).trans ?_
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    have htel : ∑ k ∈ range N, (halfBinomBound k - halfBinomBound (k + 1)) =
        1 - halfBinomBound N := by
      induction N with
      | zero => simp [halfBinomBound_zero]
      | succ N ihN => rw [sum_range_succ, ihN]; ring
    calc ∑ k ∈ range N, ‖f (k + 1)‖
        = ∑ k ∈ range N, |c (k + 1)| * |t| ^ (k + 1) := by
            refine sum_congr rfl fun k _ ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_pow]
      _ ≤ ∑ k ∈ range N, |c (k + 1)| * |t| := by
            refine sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [pow_succ']
            exact mul_le_of_le_one_right (abs_nonneg t) (pow_le_one₀ (abs_nonneg t) ht.le)
      _ = (∑ k ∈ range N, |c (k + 1)|) * |t| := (sum_mul _ _ _).symm
      _ ≤ 1 * |t| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg t)
            have heq : ∑ k ∈ range N, |c (k + 1)| = 1 - halfBinomBound N := by
              rw [← htel]
              exact sum_congr rfl fun k _ ↦ abs_ring_choose_half_succ k
            rw [heq]
            linarith [halfBinomBound_nonneg N]
      _ = |t| := one_mul _
  have hS_nonneg : 0 ≤ S := by
    rw [hS_split]
    have hle : -(∑' k : ℕ, f (k + 1)) ≤ ‖∑' k : ℕ, f (k + 1)‖ := by
      rw [Real.norm_eq_abs]
      exact neg_le_abs _
    linarith [ht, hle, htail_le]
  have hsqrt : S = Real.sqrt (1 + t) :=
    ((Real.sqrt_eq_iff_mul_self_eq (by linarith [(abs_lt.mp ht).1]) hS_nonneg).mpr
      hSS.symm).symm
  rw [← hsqrt]
  exact hf_sum.hasSum

private lemma hasSum_choose_add_mul_pow (d : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ ↦ ((m + d).choose m : ℝ) * x ^ m) ((1 - x)⁻¹ ^ (d + 1)) := by
  induction d generalizing x with
  | zero => simpa using hasSum_geometric_of_abs_lt_one hx
  | succ d ih =>
    have hgeom := hasSum_geometric_of_abs_lt_one hx
    have ihx := ih hx
    have hnorm1 : Summable fun m : ℕ ↦ ‖((m + d).choose m : ℝ) * x ^ m‖ := by
      refine (ih (by rwa [abs_abs] : |(|x|)| < 1)).summable.congr fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
    have hnorm2 : Summable fun m : ℕ ↦ ‖x ^ m‖ := by
      refine (summable_geometric_of_abs_lt_one (by rwa [abs_abs] : |(|x|)| < 1)).congr fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_pow]
    have hprod := hasSum_sum_range_mul_of_summable_norm hnorm1 hnorm2
    rw [ihx.tsum_eq, hgeom.tsum_eq, ← pow_succ] at hprod
    refine hprod.congr_fun fun m ↦ ?_
    have hch : ∀ n : ℕ, (∑ k ∈ range (n + 1), (k + d).choose d) = (n + d + 1).choose (d + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [sum_range_succ, ihn, show n + 1 + d + 1 = (n + d + 1) + 1 by omega,
          show n + 1 + d = n + d + 1 by omega,
          Nat.choose_succ_succ (n + d + 1) d, add_comm]
    symm
    calc ∑ k ∈ range (m + 1), ((k + d).choose k : ℝ) * x ^ k * x ^ (m - k)
        = (∑ k ∈ range (m + 1), ((k + d).choose d : ℝ)) * x ^ m := by
          rw [sum_mul]
          refine sum_congr rfl fun k hk ↦ ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
          rw [Nat.choose_symm_add, mul_assoc, ← pow_add, Nat.add_sub_cancel' hkm]
      _ = ((m + (d + 1)).choose m : ℝ) * x ^ m := by
          congr 1
          exact_mod_cast (by
            rw [hch m, show m + d + 1 = m + (d + 1) by omega, ← Nat.choose_symm_add] :
            (∑ k ∈ range (m + 1), (k + d).choose d) = (m + (d + 1)).choose m)

/-- Catalan power series identity: for $|z| < 1/4$,
$\sum_{d=0}^\infty C_d z^{d+1} = \frac{1 - \sqrt{1 - 4z}}{2}$. -/
theorem hasSum_catalan_mul_pow_succ {z : ℝ} (hz : |z| < 1 / 4) :
    HasSum (fun d : ℕ ↦ (catalan d : ℝ) * z ^ (d + 1)) ((1 - Real.sqrt (1 - 4 * z)) / 2) := by
  have h4z : |-4 * z| < 1 := by
    rw [abs_mul, show |(-4 : ℝ)| = 4 by norm_num]
    linarith
  have hbin := hasSum_choose_half_mul_pow h4z
  rw [show 1 + -4 * z = 1 - 4 * z by ring] at hbin
  have hshift := (hasSum_nat_add_iff' 1).mpr hbin
  simp only [range_one, sum_singleton, Ring.choose_zero_right, pow_zero, mul_one] at hshift
  have hmul := hshift.mul_left (-1 / 2 : ℝ)
  rw [show (-1 / 2 : ℝ) * (Real.sqrt (1 - 4 * z) - 1) = (1 - Real.sqrt (1 - 4 * z)) / 2 by
    ring] at hmul
  refine HasSum.congr_fun hmul fun d ↦ ?_
  have hcat := neg_ring_choose_half_mul_neg_four_pow d
  calc (catalan d : ℝ) * z ^ (d + 1)
      = (1 / 2 : ℝ) * (2 * (catalan d : ℝ)) * z ^ (d + 1) := by ring
    _ = (1 / 2 : ℝ) * (-Ring.choose (1 / 2 : ℝ) (d + 1) * (-4 : ℝ) ^ (d + 1)) * z ^ (d + 1) := by
        rw [← hcat]
    _ = (-1 / 2 : ℝ) * (Ring.choose (1 / 2 : ℝ) (d + 1) * (-4 * z) ^ (d + 1)) := by
        rw [mul_pow]; ring

/-- Fixed-$d$ negative binomial series: for $|u| < 1$ and $d \in \mathbb{N}$,
$\sum_{m=0}^\infty \binom{m}{2d} u^{m - 2d} = (1 - u)^{-(2d + 1)}$. -/
private lemma hasSum_choose_two_mul_pow {u : ℝ} (hu : |u| < 1) (d : ℕ) :
    HasSum (fun m : ℕ ↦ (m.choose (2 * d) : ℝ) * u ^ (m - 2 * d))
      ((1 - u)⁻¹ ^ (2 * d + 1)) := by
  rw [← hasSum_nat_add_iff' (2 * d)]
  have h0 : ∑ i ∈ range (2 * d), (i.choose (2 * d) : ℝ) * u ^ (i - 2 * d) = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    have hlt : i < 2 * d := mem_range.mp hi
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [h0, sub_zero]
  have h := hasSum_choose_add_mul_pow (2 * d) hu
  refine HasSum.congr_fun h fun k ↦ ?_
  rw [Nat.add_sub_cancel, ← Nat.choose_symm (by omega : k ≤ k + 2 * d), Nat.add_sub_cancel_left]

/-- **Convergent bivariate series identity for plane tree Narayana numbers**:
for any $a, b \in \mathbb{R}$ with $|a| + |b| < 1/4$,
$$\sum_{m=0}^\infty \sum_{i=1}^{m+1} G_{m+2, i} a^i b^{m+2-i} =
\frac{1}{2}\left(1 + a - b - \sqrt{1 - 2(a + b) + (a - b)^2}\right) - a.$$ -/
theorem hasSum_bivariate_planeTreeNarayana {a b : ℝ} (hab : |a| + |b| < 1 / 4) :
    HasSum (fun m : ℕ ↦ ∑ i ∈ Icc 1 (m + 1), planeTreeNarayana (m + 2) i * a ^ i * b ^ (m + 2 - i))
      ((1 + a - b - Real.sqrt (1 - 2 * (a + b) + (a - b) ^ 2)) / 2 - a) := by
  let f : ℕ → ℕ → ℝ := fun m d ↦
    (catalan d : ℝ) * (m.choose (2 * d) : ℝ) * (a * b) ^ (d + 1) * (a + b) ^ (m - 2 * d)
  let F : ℕ → ℕ → ℝ := fun m d ↦
    (catalan d : ℝ) * (m.choose (2 * d) : ℝ) * |a * b| ^ (d + 1) * |a + b| ^ (m - 2 * d)
  have hab_abs : |a + b| < 1 := by
    have := abs_add_le a b
    linarith [abs_nonneg a, abs_nonneg b]
  have h1sub_pos : 0 < 1 - (a + b) := by
    have := (abs_lt.mp hab_abs).2
    linarith
  have h1sub_abs_pos : 0 < 1 - |a + b| := by linarith
  have hz_abs : |(|a * b| / (1 - |a + b|) ^ 2)| < 1 / 4 := by
    rw [abs_div, abs_abs, abs_of_pos (sq_pos_of_pos h1sub_abs_pos)]
    have h4ab : 4 * |a * b| ≤ (|a| + |b|) ^ 2 := by
      rw [abs_mul]
      have : 0 ≤ (|a| - |b|) ^ 2 := sq_nonneg _
      linarith
    have hlt1 : (|a| + |b|) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      nlinarith [abs_nonneg a, abs_nonneg b]
    have hgt2 : (3 / 4 : ℝ) ^ 2 < (1 - |a + b|) ^ 2 := by
      have : 3 / 4 < 1 - |a + b| := by linarith [abs_add_le a b]
      nlinarith
    rw [div_lt_iff₀ (sq_pos_of_pos h1sub_abs_pos)]
    linarith
  have hz : |(a * b / (1 - (a + b)) ^ 2)| < 1 / 4 := by
    have hle : (1 - |a + b|) ^ 2 ≤ (1 - (a + b)) ^ 2 := by
      have h1 : 1 - |a + b| ≤ 1 - (a + b) := by linarith [le_abs_self (a + b)]
      nlinarith
    have hlt : |a * b| < 1 / 4 * (1 - |a + b|) ^ 2 := by
      have h := hz_abs
      rw [abs_div, abs_abs, abs_of_pos (sq_pos_of_pos h1sub_abs_pos),
        div_lt_iff₀ (sq_pos_of_pos h1sub_abs_pos)] at h
      exact h
    rw [abs_div, abs_of_pos (sq_pos_of_pos h1sub_pos), div_lt_iff₀ (sq_pos_of_pos h1sub_pos)]
    linarith
  have hcol_F : ∀ d : ℕ, HasSum (fun m : ℕ ↦ F m d)
      ((1 - |a + b|) * ((catalan d : ℝ) * (|a * b| / (1 - |a + b|) ^ 2) ^ (d + 1))) := by
    intro d
    have h := (hasSum_choose_two_mul_pow (u := |a + b|) (by rwa [abs_abs]) d).mul_left
      ((catalan d : ℝ) * |a * b| ^ (d + 1))
    have hval : (catalan d : ℝ) * |a * b| ^ (d + 1) * (1 - |a + b|)⁻¹ ^ (2 * d + 1) =
        (1 - |a + b|) * ((catalan d : ℝ) * (|a * b| / (1 - |a + b|) ^ 2) ^ (d + 1)) := by
      have hne : 1 - |a + b| ≠ 0 := h1sub_abs_pos.ne'
      rw [div_pow, ← pow_mul, show 2 * (d + 1) = 2 * d + 1 + 1 by omega,
        div_eq_mul_inv, ← inv_pow, pow_succ ((1 - |a + b|)⁻¹)]
      calc (catalan d : ℝ) * |a * b| ^ (d + 1) * (1 - |a + b|)⁻¹ ^ (2 * d + 1)
          = ((1 - |a + b|) * (1 - |a + b|)⁻¹) *
              ((catalan d : ℝ) * |a * b| ^ (d + 1) * (1 - |a + b|)⁻¹ ^ (2 * d + 1)) := by
            rw [mul_inv_cancel₀ hne, one_mul]
        _ = (1 - |a + b|) * ((catalan d : ℝ) *
              (|a * b| ^ (d + 1) * ((1 - |a + b|)⁻¹ ^ (2 * d + 1) * (1 - |a + b|)⁻¹))) := by
            ring
    rw [hval] at h
    refine HasSum.congr_fun h fun m ↦ by simp only [F]; ring
  have hcol_f : ∀ d : ℕ, HasSum (fun m : ℕ ↦ f m d)
      ((1 - (a + b)) * ((catalan d : ℝ) * (a * b / (1 - (a + b)) ^ 2) ^ (d + 1))) := by
    intro d
    have h := (hasSum_choose_two_mul_pow hab_abs d).mul_left
      ((catalan d : ℝ) * (a * b) ^ (d + 1))
    have hval : (catalan d : ℝ) * (a * b) ^ (d + 1) * (1 - (a + b))⁻¹ ^ (2 * d + 1) =
        (1 - (a + b)) * ((catalan d : ℝ) * (a * b / (1 - (a + b)) ^ 2) ^ (d + 1)) := by
      have hne : 1 - (a + b) ≠ 0 := h1sub_pos.ne'
      rw [div_pow, ← pow_mul, show 2 * (d + 1) = 2 * d + 1 + 1 by omega,
        div_eq_mul_inv, ← inv_pow, pow_succ ((1 - (a + b))⁻¹)]
      calc (catalan d : ℝ) * (a * b) ^ (d + 1) * (1 - (a + b))⁻¹ ^ (2 * d + 1)
          = ((1 - (a + b)) * (1 - (a + b))⁻¹) *
              ((catalan d : ℝ) * (a * b) ^ (d + 1) * (1 - (a + b))⁻¹ ^ (2 * d + 1)) := by
            rw [mul_inv_cancel₀ hne, one_mul]
        _ = (1 - (a + b)) * ((catalan d : ℝ) *
              ((a * b) ^ (d + 1) * ((1 - (a + b))⁻¹ ^ (2 * d + 1) * (1 - (a + b))⁻¹))) := by
            ring
    rw [hval] at h
    refine HasSum.congr_fun h fun m ↦ by simp only [f]; ring
  have hrow_f : ∀ m : ℕ, HasSum (f m)
      (∑ i ∈ Icc 1 (m + 1), planeTreeNarayana (m + 2) i * a ^ i * b ^ (m + 2 - i)) := by
    intro m
    rw [sum_planeTreeNarayana_mul_pow_eq_sum_catalan m a b]
    refine hasSum_sum_of_ne_finset_zero fun d hd ↦ ?_
    have hgt : m < 2 * d := by rw [mem_range] at hd; omega
    simp [f, Nat.choose_eq_zero_of_lt hgt]
  have hF_abs : ∀ m d : ℕ, |f m d| = F m d := fun m d ↦ by
    simp only [f, F, abs_mul, abs_pow, Nat.abs_cast]
  have hF_nonneg : ∀ m d : ℕ, 0 ≤ F m d := fun m d ↦ by
    rw [← hF_abs m d]; exact abs_nonneg _
  have hsum_F_d : Summable (fun d : ℕ ↦ ∑' m : ℕ, F m d) := by
    have h := (hasSum_catalan_mul_pow_succ hz_abs).mul_left (1 - |a + b|)
    refine h.summable.congr fun d ↦ ((hcol_F d).tsum_eq).symm
  have hprod_abs : Summable (fun p : ℕ × ℕ ↦ |f p.1 p.2|) := by
    have hswap : Summable (fun p : ℕ × ℕ ↦ F p.2 p.1) :=
      (summable_prod_of_nonneg fun p ↦ hF_nonneg p.2 p.1).mpr
        ⟨fun d ↦ (hcol_F d).summable, hsum_F_d⟩
    exact (hswap.prod_symm).congr fun p ↦ (hF_abs p.1 p.2).symm
  have hprod : Summable (Function.uncurry f) :=
    Summable.of_norm (hprod_abs.congr fun p ↦ (Real.norm_eq_abs (f p.1 p.2)).symm)
  have hcomm : (∑' m : ℕ, ∑' d : ℕ, f m d) = ∑' d : ℕ, ∑' m : ℕ, f m d :=
    hprod.tsum_comm.symm
  have hsum_row : Summable
      (fun m : ℕ ↦ ∑ i ∈ Icc 1 (m + 1), planeTreeNarayana (m + 2) i * a ^ i * b ^ (m + 2 - i)) := by
    have hprod_split := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ |f p.1 p.2|)
      (fun p ↦ abs_nonneg _)).mp hprod_abs
    have hsum_tsum : Summable (fun m : ℕ ↦ ∑' d : ℕ, f m d) := by
      refine Summable.of_norm_bounded hprod_split.2 fun m ↦ ?_
      refine (norm_tsum_le_tsum_norm
        ((hprod_split.1 m).congr fun d ↦ (Real.norm_eq_abs _).symm)).trans_eq ?_
      exact tsum_congr fun d ↦ Real.norm_eq_abs _
    exact hsum_tsum.congr fun m ↦ (hrow_f m).tsum_eq
  rw [hsum_row.hasSum_iff]
  have htsum_row : (∑' m : ℕ,
      ∑ i ∈ Icc 1 (m + 1), planeTreeNarayana (m + 2) i * a ^ i * b ^ (m + 2 - i)) =
      ∑' m : ℕ, ∑' d : ℕ, f m d :=
    tsum_congr fun m ↦ ((hrow_f m).tsum_eq).symm
  rw [htsum_row, hcomm]
  have htsum_col : (∑' d : ℕ, ∑' m : ℕ, f m d) =
      (1 - (a + b)) * ((1 - Real.sqrt (1 - 4 * (a * b / (1 - (a + b)) ^ 2))) / 2) := by
    have h := ((hasSum_catalan_mul_pow_succ hz).mul_left (1 - (a + b))).tsum_eq
    rw [← h]
    exact tsum_congr fun d ↦ (hcol_f d).tsum_eq
  rw [htsum_col]
  have hdisc : 1 - 4 * (a * b / (1 - (a + b)) ^ 2) =
      (1 - 2 * (a + b) + (a - b) ^ 2) / (1 - (a + b)) ^ 2 := by
    have hne : (1 - (a + b)) ^ 2 ≠ 0 := (sq_pos_of_pos h1sub_pos).ne'
    field_simp [hne]
    ring
  rw [hdisc, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq h1sub_pos.le]
  have hne : 1 - (a + b) ≠ 0 := h1sub_pos.ne'
  field_simp [hne]
  ring

/-! ### Bivariate tree generating function $G(s, w)$ and functional equations (Eq. 9–12) -/

/-- The bivariate generating function $G(s, w) = w s + \sum_{n \ge 2} w^n \sum_{i=1}^{n-1} G_{n,i}
s^i$ for plane unlabeled trees (`main.tex`, Eq. (9), line 204). -/
def planeTreeGenFunSeries (s w : ℝ) : ℝ :=
  w * s + ∑' m : ℕ, w ^ (m + 2) * ∑ i ∈ Icc 1 (m + 1), planeTreeNarayana (m + 2) i * s ^ i

/-- Definitional expansion of `planeTreeGenFunSeries`. -/
theorem planeTreeGenFunSeries_def (s w : ℝ) :
    planeTreeGenFunSeries s w =
      w * s + ∑' m : ℕ, w ^ (m + 2) * ∑ i ∈ Icc 1 (m + 1), planeTreeNarayana (m + 2) i * s ^ i := by
  unfold planeTreeGenFunSeries
  rfl

/-- The explicit radical solution $G(s, w) = \frac{1}{2}\bigl(1 + (s - 1)w -
\sqrt{1 - 2(s + 1)w + (s - 1)^2 w^2}\bigr)$ of the plane-tree quadratic equation
(`main.tex`, Eq. (12), lines 216–217). -/
def planeTreeGenFunQuad (s w : ℝ) : ℝ :=
  (1 + (s - 1) * w - Real.sqrt (1 - 2 * (s + 1) * w + (s - 1) ^ 2 * w ^ 2)) / 2

/-- Definitional expansion of `planeTreeGenFunQuad`. -/
theorem planeTreeGenFunQuad_def (s w : ℝ) :
    planeTreeGenFunQuad s w =
      (1 + (s - 1) * w - Real.sqrt (1 - 2 * (s + 1) * w + (s - 1) ^ 2 * w ^ 2)) / 2 := by
  unfold planeTreeGenFunQuad
  rfl

/-- **Equivalence of the series definition Eq. (9) and the radical closed form
Eq. (12)** (`main.tex`, lines 204–218):
for $|w s| + |w| < 1/4$,
$$w s + \sum_{n \ge 2} w^n \sum_{i=1}^{n-1} G_{n,i} s^i =
\frac{1}{2}\left(1 + (s - 1)w - \sqrt{1 - 2(s + 1)w + (s - 1)^2 w^2}\right).$$ -/
theorem planeTreeGenFunSeries_eq_quad {s w : ℝ} (hsw : |w * s| + |w| < 1 / 4) :
    planeTreeGenFunSeries s w = planeTreeGenFunQuad s w := by
  rw [planeTreeGenFunSeries_def, planeTreeGenFunQuad_def]
  have h := hasSum_bivariate_planeTreeNarayana hsw
  have hcongr : HasSum
      (fun m : ℕ ↦ w ^ (m + 2) * ∑ i ∈ Icc 1 (m + 1), planeTreeNarayana (m + 2) i * s ^ i)
      ((1 + w * s - w - Real.sqrt (1 - 2 * (w * s + w) + (w * s - w) ^ 2)) / 2 - w * s) := by
    refine HasSum.congr_fun h fun m ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m + 2 := by have := (mem_Icc.mp hi).2; omega
    calc w ^ (m + 2) * (planeTreeNarayana (m + 2) i * s ^ i)
        = (w ^ i * w ^ (m + 2 - i)) * (planeTreeNarayana (m + 2) i * s ^ i) := by
          rw [← pow_add, Nat.add_sub_of_le him]
      _ = planeTreeNarayana (m + 2) i * (w * s) ^ i * w ^ (m + 2 - i) := by
          rw [mul_pow]; ring
  rw [hcongr.tsum_eq]
  have hdisc : 1 - 2 * (w * s + w) + (w * s - w) ^ 2 =
      1 - 2 * (s + 1) * w + (s - 1) ^ 2 * w ^ 2 := by ring
  rw [hdisc]
  ring

/-- Quadratic equation satisfied by `planeTreeGenFunQuad s w`:
whenever $0 \le 1 - 2(s + 1)w + (s - 1)^2 w^2$, $G = \text{planeTreeGenFunQuad } s\ w$ satisfies
$G^2 - (1 + (s - 1)w) G + w s = 0$. -/
theorem planeTreeGenFunQuad_quadratic_eq {s w : ℝ}
    (hdisc : 0 ≤ 1 - 2 * (s + 1) * w + (s - 1) ^ 2 * w ^ 2) :
    planeTreeGenFunQuad s w ^ 2 - (1 + (s - 1) * w) * planeTreeGenFunQuad s w + w * s = 0 := by
  rw [planeTreeGenFunQuad_def]
  set D := 1 - 2 * (s + 1) * w + (s - 1) ^ 2 * w ^ 2
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hdisc
  calc ((1 + (s - 1) * w - Real.sqrt D) / 2) ^ 2 -
        (1 + (s - 1) * w) * ((1 + (s - 1) * w - Real.sqrt D) / 2) + w * s
      = (Real.sqrt D ^ 2 - ((1 + (s - 1) * w) ^ 2 - 4 * w * s)) / 4 := by ring
    _ = 0 := by rw [hsq]; simp only [D]; ring

theorem planeTreeGenFunQuad_discriminant_pos {s w : ℝ} (hsw : |w * s| + |w| < 1 / 4) :
    0 < 1 - 2 * (s + 1) * w + (s - 1) ^ 2 * w ^ 2 := by
  have heq : 1 - 2 * (s + 1) * w + (s - 1) ^ 2 * w ^ 2 =
      (1 - (w * s + w)) ^ 2 - 4 * (w * s) * w := by ring
  rw [heq]
  have h1 : 3 / 4 < 1 - (w * s + w) := by
    have := le_abs_self (w * s)
    have := le_abs_self w
    linarith
  have h2 : 4 * (w * s) * w ≤ (|w * s| + |w|) ^ 2 := by
    have hle : w * s * w ≤ |w * s| * |w| := by
      rw [← abs_mul]
      exact le_abs_self _
    have hsq : 0 ≤ (|w * s| - |w|) ^ 2 := sq_nonneg _
    linarith
  have h3 : (|w * s| + |w|) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
    nlinarith [abs_nonneg (w * s), abs_nonneg w]
  nlinarith

theorem abs_planeTreeGenFunQuad_lt_one {s w : ℝ} (hsw : |w * s| + |w| < 1 / 4) :
    |planeTreeGenFunQuad s w| < 1 := by
  rw [planeTreeGenFunQuad_def]
  set D := 1 - 2 * (s + 1) * w + (s - 1) ^ 2 * w ^ 2
  have hD_le : D ≤ (1 + |w * s| + |w|) ^ 2 := by
    have h1 : -(s + 1) * w ≤ |w * s| + |w| := by
      have := neg_le_abs (w * s)
      have := neg_le_abs w
      linarith
    have h2 : ((s - 1) * w) ^ 2 ≤ (|w * s| + |w|) ^ 2 := by
      have habs1 : |(s - 1) * w| ≤ |w * s| + |w| := by
        rw [show (s - 1) * w = w * s - w by ring]
        exact abs_sub (w * s) w
      have habs2 : |(|w * s| + |w|)| = |w * s| + |w| :=
        abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      exact sq_le_sq.mpr (by rwa [habs2])
    calc D = 1 + 2 * (-(s + 1) * w) + ((s - 1) * w) ^ 2 := by simp only [D]; ring
      _ ≤ 1 + 2 * (|w * s| + |w|) + (|w * s| + |w|) ^ 2 := by linarith
      _ = (1 + |w * s| + |w|) ^ 2 := by ring
  have hsqrt_le : Real.sqrt D ≤ 1 + |w * s| + |w| := by
    have hpos : 0 ≤ 1 + |w * s| + |w| := by linarith [abs_nonneg (w * s), abs_nonneg w]
    exact Real.sqrt_le_iff.mpr ⟨hpos, hD_le⟩
  have hsqrt_nonneg : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
  have habs_diff : |(s - 1) * w| ≤ |w * s| + |w| := by
    rw [show (s - 1) * w = w * s - w by ring]
    exact abs_sub (w * s) w
  rcases abs_le.mp habs_diff with ⟨hdiff_ge, hdiff_le⟩
  rw [abs_lt]
  constructor <;> linarith

/-- **Rational functional equation Eq. (11)** (`main.tex`, line 212):
for $|w s| + |w| < 1/4$, $G(s, w)$ satisfies
$$G(s, w) = w\left(s + \frac{G(s, w)}{1 - G(s, w)}\right).$$ -/
theorem planeTreeGenFunQuad_functional_eq {s w : ℝ} (hsw : |w * s| + |w| < 1 / 4) :
    planeTreeGenFunQuad s w =
       w * (s + planeTreeGenFunQuad s w / (1 - planeTreeGenFunQuad s w)) := by
  have hquad := planeTreeGenFunQuad_quadratic_eq (planeTreeGenFunQuad_discriminant_pos hsw).le
  have hlt := (abs_lt.mp (abs_planeTreeGenFunQuad_lt_one hsw)).2
  have hne : 1 - planeTreeGenFunQuad s w ≠ 0 := by linarith
  apply sub_eq_zero.mp
  field_simp [hne]
  linarith

/-- **Geometric series expansion Eq. (10)** (`main.tex`, line 208):
for $|w s| + |w| < 1/4$, $G(s, w)$ satisfies
$$G(s, w) = w s + w \sum_{k=0}^\infty G(s, w)^{k+1}.$$ -/
theorem planeTreeGenFunQuad_hasSum_geom {s w : ℝ} (hsw : |w * s| + |w| < 1 / 4) :
    HasSum (fun k : ℕ ↦ w * planeTreeGenFunQuad s w ^ (k + 1))
      (planeTreeGenFunQuad s w - w * s) := by
  have hlt := abs_planeTreeGenFunQuad_lt_one hsw
  have hgeom :=
    ((hasSum_geometric_of_abs_lt_one hlt).mul_left (planeTreeGenFunQuad s w)).mul_left w
  have hval : w * (planeTreeGenFunQuad s w * (1 - planeTreeGenFunQuad s w)⁻¹) =
      planeTreeGenFunQuad s w - w * s := by
    have hfunc := planeTreeGenFunQuad_functional_eq hsw
    rw [div_eq_mul_inv] at hfunc
    linarith
  rw [hval] at hgeom
  refine HasSum.congr_fun hgeom fun k ↦ ?_
  rw [pow_succ']

/-- **Change of variables $w = v(1 - x), s = -x / (1 - x)$** (`main.tex`, lines 200–203 and
246–249): for $0 \le x < 1$ and $|v| < 1/4$, substituting $w = v(1 - x)$ and
$s = \frac{-x}{1 - x}$ into Eq. (9) and Eq. (12) transforms
$G(s, w) - w s$ into the key identity Eq. (4). -/
theorem planeTreeGenFun_change_of_variables {v x : ℝ} (hv : |v| < 1 / 4)
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    let w := v * (1 - x)
    let s := -x / (1 - x)
    |w * s| + |w| < 1 / 4 ∧
      planeTreeGenFunSeries s w - w * s =
        ∑' m : ℕ, (v ^ (m + 2) / ((m + 2 : ℕ) : ℝ)) *
          ∑ i ∈ Icc 1 (m + 1),
            ((m + 2).choose i : ℝ) * (m.choose (i - 1) : ℝ) * (-1 : ℝ) ^ i *
              x ^ i * (1 - x) ^ (m + 2 - i) ∧
      planeTreeGenFunQuad s w - w * s =
        x * v + (1 - v) / 2 * (1 - Real.sqrt (1 + 4 * x * v / (1 - v) ^ 2)) := by
  intro w s
  have hx_pos : 0 < 1 - x := by linarith
  have hx_ne : 1 - x ≠ 0 := hx_pos.ne'
  have hws : w * s = -x * v := by
    simp only [w, s]
    field_simp [hx_ne]
  have habs : |w * s| + |w| < 1 / 4 := by
    rw [hws, show w = v * (1 - x) by rfl, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg hx0, abs_of_pos hx_pos]
    calc x * |v| + |v| * (1 - x) = |v| := by ring
      _ < 1 / 4 := hv
  refine ⟨habs, ?_, ?_⟩
  · rw [planeTreeGenFunSeries_def, add_sub_cancel_left]
    refine tsum_congr fun m ↦ ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rcases mem_Icc.mp hi with ⟨hi1, him1⟩
    have him : i ≤ m + 2 := by omega
    have hpow : w ^ (m + 2) * s ^ i =
        v ^ (m + 2) * (-1 : ℝ) ^ i * x ^ i * (1 - x) ^ (m + 2 - i) := by
      have hw : w ^ (m + 2) = v ^ (m + 2) * ((1 - x) ^ i * (1 - x) ^ (m + 2 - i)) := by
        simp only [w, mul_pow, ← pow_add, Nat.add_sub_of_le him]
      have hs : (1 - x) ^ i * s ^ i = (-1 : ℝ) ^ i * x ^ i := by
        rw [← mul_pow]
        have : (1 - x) * s = -1 * x := by simp only [s]; field_simp [hx_ne]
        rw [this, mul_pow]
      calc w ^ (m + 2) * s ^ i
          = v ^ (m + 2) * ((1 - x) ^ i * s ^ i) * (1 - x) ^ (m + 2 - i) := by rw [hw]; ring
        _ = v ^ (m + 2) * (-1 : ℝ) ^ i * x ^ i * (1 - x) ^ (m + 2 - i) := by rw [hs]; ring
    calc w ^ (m + 2) * (planeTreeNarayana (m + 2) i * s ^ i)
        = planeTreeNarayana (m + 2) i * (w ^ (m + 2) * s ^ i) := by ring
      _ = _ := by
          rw [hpow, planeTreeNarayana_of_le (by omega) hi1 (by omega),
            show m + 2 - 2 = m by omega]
          ring
  · rw [planeTreeGenFunQuad_def, hws]
    have hsm1 : (s - 1) * w = -v := by
      calc (s - 1) * w = w * s - w := by ring
        _ = -x * v - v * (1 - x) := by rw [hws]
        _ = -v := by ring
    have hsp1 : (s + 1) * w = (1 - 2 * x) * v := by
      calc (s + 1) * w = w * s + w := by ring
        _ = -x * v + v * (1 - x) := by rw [hws]
        _ = (1 - 2 * x) * v := by ring
    have h1v_pos : 0 < 1 - v := by
      have := (abs_lt.mp hv).2
      linarith
    have h1v_ne : 1 - v ≠ 0 := h1v_pos.ne'
    have hdisc : 1 - 2 * (s + 1) * w + (s - 1) ^ 2 * w ^ 2 =
        (1 - v) ^ 2 * (1 + 4 * x * v / (1 - v) ^ 2) := by
      rw [show (s - 1) ^ 2 * w ^ 2 = ((s - 1) * w) ^ 2 by ring,
        show 2 * (s + 1) * w = 2 * ((s + 1) * w) by ring, hsm1, hsp1]
      field_simp [h1v_ne]
      ring
    rw [hdisc, hsm1, Real.sqrt_mul (sq_nonneg (1 - v)), Real.sqrt_sq h1v_pos.le]
    ring

end

end Papers.arxiv_2412_14777
