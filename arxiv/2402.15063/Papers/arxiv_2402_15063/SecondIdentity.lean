module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Shalosh B. Ekhad and Doron Zeilberger, "Efficient Evaluations of Weighted Sums over the Boolean
   Lattice inspired by conjectures of Berti, Corsi, Maspero, and Ventura", arXiv:2402.15063v2,
   https://arxiv.org/abs/2402.15063v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2402_15063.FirstIdentity
public import Papers.arxiv_2402_15063.HolonomicClosedForm

/-!
# Second Berti–Corsi–Maspero–Ventura Identity via Holonomic Closed Forms

This module formalizes the dynamic-programming recurrence, Mark van Hoeij's closed-form harmonic
evaluations, and the homogeneous second-order linear recurrences for the decoupled Boolean-lattice
product-sums $D_p(x)$ and $C_p(x)$, culminating in the proof of the second identity of Berti,
Corsi, Maspero, and Ventura (`arXiv:2402.15063v2`).

## Main declarations

* `Papers.arxiv_2402_15063.bcmvSumC`, `Papers.arxiv_2402_15063.bcmvSumD`: decoupled weighted
  Boolean-lattice product-sums $C_p(x)$ and $D_p(x)$, their subset-sum reformulations
  `Papers.arxiv_2402_15063.bcmvSumC_eq_sum_nonemptySubsetsIoo` and
  `Papers.arxiv_2402_15063.bcmvSumD_eq_sum_subsetsWithMax`, the unconditional max-element
  decomposition `Papers.arxiv_2402_15063.bcmvSumC_eq_sum_bcmvSumD`, and the Markovian
  identifications `Papers.arxiv_2402_15063.bcmvSumD_eq_generalSumD` and
  `Papers.arxiv_2402_15063.bcmvSumC_eq_generalSumC`.
* `Papers.arxiv_2402_15063.bcmvSumD_rec`: quadratic-time dynamic-programming recurrence expressing
  $D_p(x)$ in terms of $\{D_{p'}(x) : 1 \le p' \le p - 1\}$ and $B_{p'}(x)$.
* `Papers.arxiv_2402_15063.bcmvSumD_eq_closedFormD`, `Papers.arxiv_2402_15063.bcmvSumD_ratFuncX`,
  `Papers.arxiv_2402_15063.bcmvSumC_eq_closedFormC`,
  `Papers.arxiv_2402_15063.bcmvSumC_eq_closedFormC_of_two_le`,
  `Papers.arxiv_2402_15063.bcmvSumC_ratFuncX`: identification of $D_p(x)$ and $C_p(x)$ with Mark van
  Hoeij's closed-form rational-plus-harmonic expressions over characteristic-zero fields and over
  `RatFunc ℚ`.
* `Papers.arxiv_2402_15063.bcmvSumD_second_order_recurrence`,
  `Papers.arxiv_2402_15063.bcmvSumC_second_order_recurrence`: explicit homogeneous second-order
  linear recurrences for $D_p(\mathrm{X})$ and $C_p(\mathrm{X})$ over `RatFunc ℚ` with non-vanishing
  leading and trailing coefficients.
* `Papers.arxiv_2402_15063.bcmvSumC_natCast`, `Papers.arxiv_2402_15063.bcmv_second_identity`,
  `Papers.arxiv_2402_15063.bcmv_second_identity_subsets`: diagonal evaluation
  $C_p(p) = p(p + 1)^2$ for $p \ge 2$ and the resulting tuple and subset forms of the second
  Berti–Corsi–Maspero–Ventura identity.
* `Papers.arxiv_2402_15063.erratum_generalSumD_bcmv_one`: concrete witness at $x = 2, p = 1$ (the
  sole summand of $C_2(2)$) illustrating the typographical substitution of $V(f_1, f_2)$ for
  $V(g_1, g_2)$ in the general display for $d_p$.

## Source correspondence

In `main.tex` (`arXiv:2402.15063v2`):
* Display `(4')` (`main.tex`, line 133) defining $C_p(x)$: `Papers.arxiv_2402_15063.bcmvSumC`,
  `Papers.arxiv_2402_15063.bcmvSumC_eq_sum_nonemptySubsetsIoo`.
* Display `(4'')` (`main.tex`, line 148) defining $D_p(x)$: `Papers.arxiv_2402_15063.bcmvSumD`,
  `Papers.arxiv_2402_15063.bcmvSumD_eq_sum_subsetsWithMax`.
* Unnumbered display $C_p(x) = \sum_{p'=1}^{p-1} D_{p'}(x)$ (`main.tex`, line 157):
  `Papers.arxiv_2402_15063.bcmvSumC_eq_sum_bcmvSumD`.
* General framework specialization to $d_p$ and $c_p$ (`main.tex`, lines 206–221 and 247–249):
  `Papers.arxiv_2402_15063.bcmvSumD_eq_generalSumD`,
  `Papers.arxiv_2402_15063.bcmvSumC_eq_generalSumC`.
* Quadratic-time dynamic-programming recurrence for $D_p(x)$ (`main.tex`, line 281):
  `Papers.arxiv_2402_15063.bcmvSumD_rec`.
* Homogeneous second-order linear recurrences for $D_p(x)$ and $C_p(x)$ (`main.tex`,
  lines 283–292): `Papers.arxiv_2402_15063.bcmvSumD_second_order_recurrence`,
  `Papers.arxiv_2402_15063.bcmvSumC_second_order_recurrence`.
* Mark van Hoeij's closed-form solution, diagonal specialization $C_p(p) = p(p + 1)^2$, and display
  `(4)` (`main.tex`, lines 86–88, 295–297, and 313–324):
  `Papers.arxiv_2402_15063.bcmvSumD_eq_closedFormD`, `Papers.arxiv_2402_15063.bcmvSumD_ratFuncX`,
  `Papers.arxiv_2402_15063.bcmvSumC_eq_closedFormC`,
  `Papers.arxiv_2402_15063.bcmvSumC_eq_closedFormC_of_two_le`,
  `Papers.arxiv_2402_15063.bcmvSumC_ratFuncX`, `Papers.arxiv_2402_15063.bcmvSumC_natCast`,
  `Papers.arxiv_2402_15063.bcmv_second_identity`,
  `Papers.arxiv_2402_15063.bcmv_second_identity_subsets`.
-/

public section

namespace Papers.arxiv_2402_15063

/-! ### Decoupled Boolean-lattice sums $C_p(x)$ and $D_p(x)$ -/

/-- Decoupled Boolean-lattice product-sum $C_p(x)$ over all strictly increasing tuples
$0 < j_1 < \dots < j_q < p$ of length $1 \le q \le p - 1$. -/
def bcmvSumC {K : Type*} [Field K] (x : K) (p : ℕ) : K :=
  ∑ q ∈ Finset.Icc 1 (p - 1), ∑ j ∈ strictTuplesIoo p q,
    decoupledWeightNTuple x j * decoupledWeightGTuple x j

/-- Decoupled Boolean-lattice product-sum $D_p(x)$ over all strictly increasing tuples
$0 < j_1 < \dots < j_q = p$ of length $1 \le q \le p$ with maximum entry $p$. -/
def bcmvSumD {K : Type*} [Field K] (x : K) (p : ℕ) : K :=
  ∑ q ∈ Finset.Icc 1 p, ∑ j ∈ strictTuplesMaxEq p q,
    decoupledWeightNTuple x j * decoupledWeightGTuple x j

/-- Unfolding equation for `bcmvSumC`. -/
theorem bcmvSumC_def {K : Type*} [Field K] (x : K) (p : ℕ) :
    bcmvSumC x p =
      ∑ q ∈ Finset.Icc 1 (p - 1), ∑ j ∈ strictTuplesIoo p q,
        decoupledWeightNTuple x j * decoupledWeightGTuple x j := by
  rfl

/-- Unfolding equation for `bcmvSumD`. -/
theorem bcmvSumD_def {K : Type*} [Field K] (x : K) (p : ℕ) :
    bcmvSumD x p =
      ∑ q ∈ Finset.Icc 1 p, ∑ j ∈ strictTuplesMaxEq p q,
        decoupledWeightNTuple x j * decoupledWeightGTuple x j := by
  rfl

/-- At `p = 0`, `bcmvSumD x 0` vanishes. -/
@[simp, grind =]
theorem bcmvSumD_zero {K : Type*} [Field K] (x : K) : bcmvSumD x 0 = 0 := by
  simp only [bcmvSumD_def, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]

/-- At `p = 0`, `bcmvSumC x 0` vanishes. -/
@[simp, grind =]
theorem bcmvSumC_zero {K : Type*} [Field K] (x : K) : bcmvSumC x 0 = 0 := by
  simp only [bcmvSumC_def, Nat.zero_sub, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
    Finset.sum_empty]

/-- At `p = 1`, `bcmvSumC x 1` vanishes. -/
@[simp, grind =]
theorem bcmvSumC_one {K : Type*} [Field K] (x : K) : bcmvSumC x 1 = 0 := by
  simp only [bcmvSumC_def, Nat.sub_self, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
    Finset.sum_empty]

/-- Subset-sum representation of $C_p(x)$ over all nonempty subsets of $\{1, \dots, p - 1\}$. -/
theorem bcmvSumC_eq_sum_nonemptySubsetsIoo {K : Type*} [Field K] (x : K) (p : ℕ) :
    bcmvSumC x p =
      ∑ S ∈ nonemptySubsetsIoo p,
        decoupledWeightN x (S.sort (· ≤ ·)) * decoupledWeightG x (S.sort (· ≤ ·)) := by
  rw [sum_nonemptySubsetsIoo_eq_sum_strictTuplesIoo p
    (fun l ↦ decoupledWeightN x l * decoupledWeightG x l), bcmvSumC_def]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [decoupledWeightN_ofFn, decoupledWeightG_ofFn]

/-- Subset-sum representation of $D_p(x)$ over all subsets of $\{1, \dots, p\}$ with maximum
element $p$. -/
theorem bcmvSumD_eq_sum_subsetsWithMax {K : Type*} [Field K] (x : K) (p : ℕ) :
    bcmvSumD x p =
      ∑ S ∈ subsetsWithMax p,
        decoupledWeightN x (S.sort (· ≤ ·)) * decoupledWeightG x (S.sort (· ≤ ·)) := by
  rw [sum_subsetsWithMax_eq_sum_strictTuplesMaxEq p
    (fun l ↦ decoupledWeightN x l * decoupledWeightG x l), bcmvSumD_def]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [decoupledWeightN_ofFn, decoupledWeightG_ofFn]

/-- Unconditional decomposition of $C_p(x)$ by maximum subset element:
$C_p(x) = \sum_{p'=1}^{p-1} D_{p'}(x)$. -/
theorem bcmvSumC_eq_sum_bcmvSumD {K : Type*} [Field K] (x : K) (p : ℕ) :
    bcmvSumC x p = ∑ p' ∈ Finset.Icc 1 (p - 1), bcmvSumD x p' := by
  rw [bcmvSumC_eq_sum_nonemptySubsetsIoo]
  simp_rw [bcmvSumD_eq_sum_subsetsWithMax]
  let maxVal : Finset ℕ → ℕ := fun S ↦ if hS : S.Nonempty then S.max' hS else 0
  rw [← Finset.sum_fiberwise_of_maps_to (g := maxVal)]
  · refine Finset.sum_congr rfl fun p' hp' ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    rw [Finset.mem_Icc] at hp'
    ext S
    simp only [Finset.mem_filter, mem_nonemptySubsetsIoo, mem_subsetsWithMax, maxVal]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hsub, hne⟩, hmax⟩
      simp only [hne, ↓reduceDIte] at hmax
      subst hmax
      refine ⟨fun a ha ↦ ?_, S.max'_mem hne⟩
      rw [Finset.mem_Icc]
      exact ⟨(Finset.mem_Icc.mp (hsub ha)).1, S.le_max' a ha⟩
    · rintro ⟨hsub, hp'S⟩
      have hne : S.Nonempty := ⟨p', hp'S⟩
      refine ⟨⟨fun a ha ↦ ?_, hne⟩, ?_⟩
      · have ha' := Finset.mem_Icc.mp (hsub ha)
        rw [Finset.mem_Icc]
        omega
      · simp only [hne, ↓reduceDIte]
        exact le_antisymm (Finset.max'_le S _ _ fun a ha ↦ (Finset.mem_Icc.mp (hsub ha)).2)
          (S.le_max' p' hp'S)
  · intro S hS
    obtain ⟨hsub, hne⟩ := mem_nonemptySubsetsIoo.mp hS
    simp only [maxVal, hne, ↓reduceDIte]
    exact hsub (S.max'_mem hne)

/-- Over a characteristic-zero field, whenever $x - k \neq 0$ for all $1 \le k \le p - 1$,
`bcmvSumD x p` agrees with the general Markovian product-sum
`generalSumD (bcmvF1 x) (bcmvF2 x) (bcmvG1 x) (bcmvG2 x) p`. -/
theorem bcmvSumD_eq_generalSumD {K : Type*} [Field K] [CharZero K] {x : K} {p : ℕ}
    (hx : ∀ k ∈ Finset.Icc 1 (p - 1), x - (k : K) ≠ 0) :
    bcmvSumD x p = generalSumD (bcmvF1 x) (bcmvF2 x) (bcmvG1 x) (bcmvG2 x) p := by
  rw [bcmvSumD_eq_sum_subsetsWithMax, generalSumD_def]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  obtain ⟨hsub, hpS⟩ := mem_subsetsWithMax.mp hS
  have hS_ne : S.Nonempty := ⟨p, hpS⟩
  have hmax : S.max' hS_ne = p :=
    le_antisymm (Finset.max'_le S _ _ fun a ha ↦ (Finset.mem_Icc.mp (hsub ha)).2)
      (S.le_max' p hpS)
  have hN : decoupledWeightN x (S.sort (· ≤ ·)) = markovMulSet (bcmvF1 x) (bcmvF2 x) S := by
    refine decoupledWeightN_sort_eq_markovMulSet hS_ne fun a ha ha_lt ↦ hx a ?_
    have ha_Icc := Finset.mem_Icc.mp (hsub ha)
    rw [hmax] at ha_lt
    rw [Finset.mem_Icc]
    omega
  rw [hN, decoupledWeightG_sort_eq_markovAddSet x hS_ne]

/-- Over a characteristic-zero field, whenever $x - k \neq 0$ for all $1 \le k \le p - 1$,
`bcmvSumC x p` agrees with the general Markovian product-sum
`generalSumC (bcmvF1 x) (bcmvF2 x) (bcmvG1 x) (bcmvG2 x) p`. -/
theorem bcmvSumC_eq_generalSumC {K : Type*} [Field K] [CharZero K] {x : K} {p : ℕ}
    (hx : ∀ k ∈ Finset.Icc 1 (p - 1), x - (k : K) ≠ 0) :
    bcmvSumC x p = generalSumC (bcmvF1 x) (bcmvF2 x) (bcmvG1 x) (bcmvG2 x) p := by
  rw [bcmvSumC_eq_sum_bcmvSumD, generalSumC_eq_sum_generalSumD]
  refine Finset.sum_congr rfl fun p' hp' ↦ bcmvSumD_eq_generalSumD fun k hk ↦ hx k ?_
  rw [Finset.mem_Icc] at hp' hk ⊢
  omega

/-! ### Quadratic-time dynamic-programming recurrence for $D_p(x)$ -/

/-- Quadratic-time dynamic-programming recurrence for $D_p(x)$ ($p \ge 1$) over any
characteristic-zero field when $x - k \neq 0$ for all $1 \le k \le p - 1$. -/
theorem bcmvSumD_rec {K : Type*} [Field K] [CharZero K] {x : K} {p : ℕ} (hp : 1 ≤ p)
    (hx : ∀ k ∈ Finset.Icc 1 (p - 1), x - (k : K) ≠ 0) :
    bcmvSumD x p =
      bcmvF1 x p * bcmvG1 x p +
        ∑ p' ∈ Finset.Icc 1 (p - 1),
          bcmvF2 x p' p * (bcmvSumD x p' + bcmvSumB x p' * bcmvG2 x p' p) := by
  rw [bcmvSumD_eq_generalSumD hx,
    generalSumD_rec (bcmvF1 x) (bcmvF2 x) (bcmvG1 x) (bcmvG2 x) hp]
  congr 1
  refine Finset.sum_congr rfl fun p' hp' ↦ ?_
  have hx_p' : ∀ k ∈ Finset.Icc 1 (p' - 1), x - (k : K) ≠ 0 := by
    intro k hk
    refine hx k ?_
    rw [Finset.mem_Icc] at hp' hk ⊢
    omega
  rw [← bcmvSumD_eq_generalSumD hx_p', ← bcmvSumB_eq_generalSumB hx_p']

/-! ### Closed-form evaluations of $D_p(x)$ and $C_p(x)$ -/

/-- Over any characteristic-zero field, `bcmvSumD x p` equals the rational-plus-harmonic expression
`closedFormD x p` whenever `cubicDenom x k ≠ 0` for all $1 \le k \le p$. -/
theorem bcmvSumD_eq_closedFormD {K : Type*} [Field K] [CharZero K] {x : K} {p : ℕ}
    (hx : ∀ k ∈ Finset.Icc 1 p, cubicDenom x k ≠ 0) :
    bcmvSumD x p = closedFormD x p := by
  revert hx
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hx
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [bcmvSumD_zero, closedFormD_zero]
    · have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
      have hx_sub : ∀ k ∈ Finset.Icc 1 (p - 1), x - (k : K) ≠ 0 := by
        intro k hk
        refine sub_ne_zero_of_cubicDenom_ne_zero (hx k ?_)
        rw [Finset.mem_Icc] at hk ⊢
        omega
      rw [bcmvSumD_rec hp hx_sub, ← closedFormD_step hp hx]
      congr 1
      refine Finset.sum_congr rfl fun p' hp' ↦ ?_
      have hp'Icc := Finset.mem_Icc.mp hp'
      have hp'_lt : p' < p := by omega
      have hx_p' : ∀ k ∈ Finset.Icc 1 p', cubicDenom x k ≠ 0 := by
        intro k hk
        refine hx k ?_
        rw [Finset.mem_Icc] at hk ⊢
        omega
      rw [ih p' hp'_lt hx_p', bcmvSumB_eq hx_p', ← closedFormB_def]

/-- Closed-form evaluation of $D_p(\mathrm{X})$ in the rational function field `RatFunc ℚ`. -/
theorem bcmvSumD_ratFuncX (p : ℕ) :
    bcmvSumD (RatFunc.X : RatFunc ℚ) p = closedFormD RatFunc.X p :=
  bcmvSumD_eq_closedFormD fun k _ ↦ cubicDenom_ratFuncX_ne_zero k

/-- Over any characteristic-zero field, `bcmvSumC x p` equals `closedFormC x p` for $p \ge 1$
whenever $x^3 - x \neq 0$ and `cubicDenom x k ≠ 0` for all $1 \le k \le p - 1$. -/
theorem bcmvSumC_eq_closedFormC {K : Type*} [Field K] [CharZero K] {x : K} {p : ℕ}
    (hp : 1 ≤ p) (hx1 : x ^ 3 - x ≠ 0)
    (hx : ∀ k ∈ Finset.Icc 1 (p - 1), cubicDenom x k ≠ 0) :
    bcmvSumC x p = closedFormC x p := by
  rw [bcmvSumC_eq_sum_bcmvSumD, ← sum_closedFormD_eq_closedFormC hp hx1 hx]
  refine Finset.sum_congr rfl fun p' hp' ↦ bcmvSumD_eq_closedFormD fun k hk ↦ hx k ?_
  rw [Finset.mem_Icc] at hp' hk ⊢
  omega

/-- Over any characteristic-zero field, `bcmvSumC x p` equals `closedFormC x p` for $p \ge 2$
whenever `cubicDenom x k ≠ 0` for all $1 \le k \le p - 1$. -/
theorem bcmvSumC_eq_closedFormC_of_two_le {K : Type*} [Field K] [CharZero K] {x : K} {p : ℕ}
    (hp : 2 ≤ p) (hx : ∀ k ∈ Finset.Icc 1 (p - 1), cubicDenom x k ≠ 0) :
    bcmvSumC x p = closedFormC x p := by
  have h1 : cubicDenom x 1 ≠ 0 := hx 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  exact bcmvSumC_eq_closedFormC (by omega)
    (cubic_sub_id_ne_zero_of_cubicDenom_one_ne_zero h1) hx

/-- Closed-form evaluation of $C_p(\mathrm{X})$ in the rational function field `RatFunc ℚ` for all
$p \ge 1$. -/
theorem bcmvSumC_ratFuncX {p : ℕ} (hp : 1 ≤ p) :
    bcmvSumC (RatFunc.X : RatFunc ℚ) p = closedFormC RatFunc.X p :=
  bcmvSumC_eq_closedFormC hp
    (cubic_sub_id_ne_zero_of_cubicDenom_one_ne_zero (cubicDenom_ratFuncX_ne_zero 1))
    (fun k _ ↦ cubicDenom_ratFuncX_ne_zero k)

/-! ### Homogeneous second-order linear recurrences over `RatFunc ℚ` -/

/-- Over `RatFunc ℚ`, the decoupled sequence `bcmvSumD RatFunc.X` satisfies an explicit homogeneous
second-order linear recurrence for all $p \ge 1$ with non-vanishing leading and trailing
coefficients. -/
theorem bcmvSumD_second_order_recurrence {p : ℕ} (hp : 1 ≤ p) :
    holonomicCoeffD2 p ≠ 0 ∧ holonomicCoeffD0 p ≠ 0 ∧
      holonomicCoeffD2 p * bcmvSumD RatFunc.X (p + 2) +
        holonomicCoeffD1 p * bcmvSumD RatFunc.X (p + 1) +
        holonomicCoeffD0 p * bcmvSumD RatFunc.X p = 0 := by
  rw [bcmvSumD_ratFuncX (p + 2), bcmvSumD_ratFuncX (p + 1), bcmvSumD_ratFuncX p]
  exact closedFormD_second_order_recurrence hp

/-- Over `RatFunc ℚ`, the decoupled sequence `bcmvSumC RatFunc.X` satisfies an explicit homogeneous
second-order linear recurrence for all $p \ge 1$ with non-vanishing leading and trailing
coefficients. -/
theorem bcmvSumC_second_order_recurrence {p : ℕ} (hp : 1 ≤ p) :
    holonomicCoeffC2 p ≠ 0 ∧ holonomicCoeffC0 p ≠ 0 ∧
      holonomicCoeffC2 p * bcmvSumC RatFunc.X (p + 2) +
        holonomicCoeffC1 p * bcmvSumC RatFunc.X (p + 1) +
        holonomicCoeffC0 p * bcmvSumC RatFunc.X p = 0 := by
  rw [bcmvSumC_ratFuncX (by omega), bcmvSumC_ratFuncX (by omega), bcmvSumC_ratFuncX hp]
  exact closedFormC_second_order_recurrence hp

/-! ### Diagonal evaluation $C_p(p) = p(p + 1)^2$ and the second BCMV identity -/

/-- Specializing $C_p(x)$ to $x = p$ over any characteristic-zero field gives
$C_p(p) = p(p + 1)^2$ for all $p \ge 2$. -/
theorem bcmvSumC_natCast {K : Type*} [Field K] [CharZero K] {p : ℕ} (hp : 2 ≤ p) :
    bcmvSumC (p : K) p = (p : K) * ((p : K) + 1) ^ 2 := by
  have hx : ∀ k ∈ Finset.Icc 1 (p - 1), cubicDenom (p : K) k ≠ 0 := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
    exact cubicDenom_natCast_ne_zero hk1 (by omega)
  rw [bcmvSumC_eq_closedFormC_of_two_le hp hx, closedFormC_natCast]

/-- Second Berti–Corsi–Maspero–Ventura Boolean-lattice identity in strictly increasing tuple form:
for every $p \ge 2$ over a characteristic-zero field,
$\sum_{q=1}^{p-1} \sum_{0 < j_1 < \dots < j_q < p} n_q^{(p)}(j_1, \dots, j_q) \,
g_q^{(p)}(j_1, \dots, j_q) = p(p + 1)^2$. -/
theorem bcmv_second_identity {K : Type*} [Field K] [CharZero K] {p : ℕ} (hp : 2 ≤ p) :
    (∑ q ∈ Finset.Icc 1 (p - 1), ∑ j ∈ strictTuplesIoo p q,
        bcmvWeightN (K := K) p j * bcmvWeightG (K := K) p j) =
      (p : K) * ((p : K) + 1) ^ 2 := by
  simpa only [bcmvSumC_def, decoupledWeightNTuple_natCast, decoupledWeightGTuple_natCast] using
    bcmvSumC_natCast (K := K) hp

/-- Second Berti–Corsi–Maspero–Ventura Boolean-lattice identity in subset form: for every $p \ge 2$
over a characteristic-zero field, summing the product of `decoupledWeightN (p : K)` and
`decoupledWeightG (p : K)` over all nonempty subsets of $\{1, \dots, p - 1\}$ yields
$p(p + 1)^2$. -/
theorem bcmv_second_identity_subsets {K : Type*} [Field K] [CharZero K] {p : ℕ} (hp : 2 ≤ p) :
    (∑ S ∈ nonemptySubsetsIoo p,
        decoupledWeightN (p : K) (S.sort (· ≤ ·)) *
          decoupledWeightG (p : K) (S.sort (· ≤ ·))) =
      (p : K) * ((p : K) + 1) ^ 2 := by
  rw [← bcmvSumC_eq_sum_nonemptySubsetsIoo]
  exact bcmvSumC_natCast hp

/-! ### Concrete witness for the additive-weight step-function slip in $d_p$ -/

/-- At $x = 2$ and $p = 1$, both `bcmvSumD (2 : ℚ) 1` and
`generalSumD (bcmvF1 2) (bcmvF2 2) (bcmvG1 2) (bcmvG2 2) 1` equal $18$, whereas substituting
`bcmvF1 2` and `bcmvF2 2` into `markovAddSet` in place of `bcmvG1 2` and `bcmvG2 2` yields
$4 \neq 18$. -/
theorem erratum_generalSumD_bcmv_one :
    bcmvSumD (2 : ℚ) 1 = 18 ∧
      generalSumD (bcmvF1 (2 : ℚ)) (bcmvF2 (2 : ℚ)) (bcmvG1 (2 : ℚ)) (bcmvG2 (2 : ℚ)) 1 = 18 ∧
      (∑ S ∈ subsetsWithMax 1,
          markovMulSet (bcmvF1 (2 : ℚ)) (bcmvF2 (2 : ℚ)) S *
            markovAddSet (bcmvF1 (2 : ℚ)) (bcmvF2 (2 : ℚ)) S) = 4 ∧
      bcmvSumD (2 : ℚ) 1 ≠
        ∑ S ∈ subsetsWithMax 1,
          markovMulSet (bcmvF1 (2 : ℚ)) (bcmvF2 (2 : ℚ)) S *
            markovAddSet (bcmvF1 (2 : ℚ)) (bcmvF2 (2 : ℚ)) S := by
  have hgen :
      generalSumD (bcmvF1 (2 : ℚ)) (bcmvF2 (2 : ℚ)) (bcmvG1 (2 : ℚ)) (bcmvG2 (2 : ℚ)) 1 =
        18 := by
    rw [generalSumD_one, bcmvF1_def, bcmvG1_def]
    norm_num
  have hd1 : bcmvSumD (2 : ℚ) 1 = 18 := by
    rw [bcmvSumD_eq_generalSumD (fun k hk ↦ False.elim (by rw [Finset.mem_Icc] at hk; omega)),
      hgen]
  have htypo :
      (∑ S ∈ subsetsWithMax 1,
          markovMulSet (bcmvF1 (2 : ℚ)) (bcmvF2 (2 : ℚ)) S *
            markovAddSet (bcmvF1 (2 : ℚ)) (bcmvF2 (2 : ℚ)) S) = 4 := by
    rw [subsetsWithMax_one, Finset.sum_singleton, markovMulSet_singleton, markovAddSet_singleton,
      bcmvF1_def]
    norm_num
  refine ⟨hd1, hgen, htypo, ?_⟩
  rw [hd1, htypo]
  norm_num

end Papers.arxiv_2402_15063
