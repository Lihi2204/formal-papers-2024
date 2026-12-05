module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Shalosh B. Ekhad and Doron Zeilberger, "Efficient Evaluations of Weighted Sums over the Boolean
   Lattice inspired by conjectures of Berti, Corsi, Maspero, and Ventura", arXiv:2402.15063v2,
   https://arxiv.org/abs/2402.15063v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2402_15063.MarkovianBooleanSum
public import Papers.arxiv_2402_15063.Weights

import Mathlib.Algebra.BigOperators.Field

/-!
# First Berti–Corsi–Maspero–Ventura Identity via Decoupled Markovian Sums

This module formalizes Ekhad and Zeilberger's dynamic-programming evaluation of the decoupled
multiplicative Boolean-lattice sums $B_p(x)$ and $A_p(x)$ and deduces the first identity of Berti,
Corsi, Maspero, and Ventura (`arXiv:2402.15063v2`), together with the Markovian subset-weight
identification lemmas for both the multiplicative weight $N$ and the additive weight $G$.

## Main declarations

* `Papers.arxiv_2402_15063.decoupledWeightN_eq_markovMulList`,
  `Papers.arxiv_2402_15063.decoupledWeightN_sort_eq_markovMulSet`,
  `Papers.arxiv_2402_15063.decoupledWeightG_eq_markovAddList`,
  `Papers.arxiv_2402_15063.decoupledWeightG_sort_eq_markovAddSet`: identification of the decoupled
  list and sorted-subset weights $N$ and $G$ with the general Markovian functionals `markovMulList`,
  `markovMulSet`, `markovAddList`, and `markovAddSet` specialized to `bcmvF1`, `bcmvF2`, `bcmvG1`,
  and `bcmvG2`.
* `Papers.arxiv_2402_15063.bcmvSumA`, `Papers.arxiv_2402_15063.bcmvSumB`: decoupled weighted
  Boolean-lattice sums $A_p(x)$ and $B_p(x)$, their subset-sum reformulations
  `Papers.arxiv_2402_15063.bcmvSumA_eq_sum_nonemptySubsetsIoo` and
  `Papers.arxiv_2402_15063.bcmvSumB_eq_sum_subsetsWithMax`, the unconditional decomposition
  `Papers.arxiv_2402_15063.bcmvSumA_eq_sum_bcmvSumB`, and the Markovian identifications
  `Papers.arxiv_2402_15063.bcmvSumB_eq_generalSumB` and
  `Papers.arxiv_2402_15063.bcmvSumA_eq_generalSumA`.
* `Papers.arxiv_2402_15063.bcmvSumB_rec`, `Papers.arxiv_2402_15063.bcmvSumB_eq`,
  `Papers.arxiv_2402_15063.bcmvSumB_ratFuncX`: quadratic-time recurrence and closed rational
  evaluation $B_p(x) = \frac{12 p^2 (p - x)}{x (x + 1) (x - 1)}$.
* `Papers.arxiv_2402_15063.bcmvSumA_eq_sum_closed`, `Papers.arxiv_2402_15063.bcmvSumA_eq`,
  `Papers.arxiv_2402_15063.bcmvSumA_ratFuncX`: closed rational evaluation
  $A_p(x) = \frac{p (p - 1) (3 p^2 - 4 x p - 3 p + 2 x)}{x (x - 1) (x + 1)}$.
* `Papers.arxiv_2402_15063.bcmvSumA_natCast`, `Papers.arxiv_2402_15063.bcmv_first_identity`,
  `Papers.arxiv_2402_15063.bcmv_first_identity_subsets`: diagonal evaluation $A_p(p) = -p$ for
  $p \ge 2$ and the resulting tuple and subset forms of the first Berti–Corsi–Maspero–Ventura
  identity.
* `Papers.arxiv_2402_15063.erratum_generalSumB_bcmv_two`: concrete witness at $x = 3, p = 2$
  illustrating the omitted singleton base summand $f_1(p)$ in the general recurrence display for
  $b_p$.

## Source correspondence

In `main.tex` (`arXiv:2402.15063v2`):
* Display `(3')` (`main.tex`, line 127) defining $A_p(x)$: `Papers.arxiv_2402_15063.bcmvSumA`,
  `Papers.arxiv_2402_15063.bcmvSumA_eq_sum_nonemptySubsetsIoo`.
* Display `(3'')` (`main.tex`, line 141) defining $B_p(x)$: `Papers.arxiv_2402_15063.bcmvSumB`,
  `Papers.arxiv_2402_15063.bcmvSumB_eq_sum_subsetsWithMax`.
* Unnumbered display $A_p(x) = \sum_{p'=1}^{p-1} B_{p'}(x)$ (`main.tex`, line 154):
  `Papers.arxiv_2402_15063.bcmvSumA_eq_sum_bcmvSumB`.
* Markovian factorizations of $N$ and $G$ (`main.tex`, lines 162–204):
  `Papers.arxiv_2402_15063.decoupledWeightN_eq_markovMulList`,
  `Papers.arxiv_2402_15063.decoupledWeightN_sort_eq_markovMulSet`,
  `Papers.arxiv_2402_15063.decoupledWeightG_eq_markovAddList`,
  `Papers.arxiv_2402_15063.decoupledWeightG_sort_eq_markovAddSet`,
  `Papers.arxiv_2402_15063.bcmvSumB_eq_generalSumB`,
  `Papers.arxiv_2402_15063.bcmvSumA_eq_generalSumA`.
* Display `(5)` (`main.tex`, lines 257–260), recurrence for $B_p(x)$ with $B_0(x) = 0$:
  `Papers.arxiv_2402_15063.bcmvSumB_rec`, `Papers.arxiv_2402_15063.bcmvSumB_zero`.
* Unnumbered closed-form displays for $B_p(x)$ and $A_p(x)$ (`main.tex`, lines 264, 269, 273):
  `Papers.arxiv_2402_15063.bcmvSumB_eq`, `Papers.arxiv_2402_15063.bcmvSumB_ratFuncX`,
  `Papers.arxiv_2402_15063.bcmvSumA_eq_sum_closed`, `Papers.arxiv_2402_15063.bcmvSumA_eq`,
  `Papers.arxiv_2402_15063.bcmvSumA_ratFuncX`.
* Unnumbered evaluation $A_p(p) = -p$ (`main.tex`, line 277) and display `(3)` (`main.tex`,
  line 82): `Papers.arxiv_2402_15063.bcmvSumA_natCast`,
  `Papers.arxiv_2402_15063.bcmv_first_identity`,
  `Papers.arxiv_2402_15063.bcmv_first_identity_subsets`.
-/

public section

namespace Papers.arxiv_2402_15063

/-! ### Markovian identification for multiplicative and additive decoupled weights -/

/-- On any nonempty list `l` whose non-final entries avoid `x`, `decoupledWeightN x l` agrees with
the Markovian multiplicative list weight `markovMulList (bcmvF1 x) (bcmvF2 x) l`. -/
theorem decoupledWeightN_eq_markovMulList {K : Type*} [Field K] {x : K} {l : List ℕ}
    (hl : l ≠ []) (hx : ∀ a ∈ l.dropLast, x - (a : K) ≠ 0) :
    decoupledWeightN x l = markovMulList (bcmvF1 x) (bcmvF2 x) l := by
  induction l using List.reverseRecOn with
  | nil => exact False.elim (hl rfl)
  | append_singleton xs b ih =>
    rcases eq_or_ne xs [] with rfl | hxs
    · rw [List.nil_append, decoupledWeightN_singleton, markovMulList_singleton]
    · rw [List.dropLast_concat] at hx
      have hx_last : x - (xs.getLast hxs : K) ≠ 0 := hx _ (List.getLast_mem hxs)
      have hx_ih : ∀ a ∈ xs.dropLast, x - (a : K) ≠ 0 :=
        fun a ha ↦ hx a (List.mem_of_mem_dropLast ha)
      rw [decoupledWeightN_concat hxs b hx_last,
        markovMulList_concat (bcmvF1 x) (bcmvF2 x) hxs b, ih hxs hx_ih]

/-- On any nonempty finite set `S` whose non-maximal elements avoid `x`, evaluating
`decoupledWeightN x` along `S.sort (· ≤ ·)` agrees with `markovMulSet (bcmvF1 x) (bcmvF2 x) S`. -/
theorem decoupledWeightN_sort_eq_markovMulSet {K : Type*} [Field K] {x : K} {S : Finset ℕ}
    (hS : S.Nonempty) (hx : ∀ a ∈ S, a < S.max' hS → x - (a : K) ≠ 0) :
    decoupledWeightN x (S.sort (· ≤ ·)) = markovMulSet (bcmvF1 x) (bcmvF2 x) S := by
  have hl : S.sort (· ≤ ·) ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, Finset.length_sort]
    exact hS.card_pos
  rw [markovMulSet_def]
  refine decoupledWeightN_eq_markovMulList hl fun a ha ↦ ?_
  have ha_mem : a ∈ S := (S.mem_sort (· ≤ ·)).mp (List.mem_of_mem_dropLast ha)
  have hpair := S.sortedLT_sort.pairwise
  rw [← List.dropLast_append_getLast hl, List.pairwise_append] at hpair
  have ha_lt : a < S.max' hS := by
    rw [← getLast_sort hS hl]
    exact hpair.2.2 a ha _ (List.mem_singleton_self _)
  exact hx a ha_mem ha_lt

/-- Over a characteristic-zero field, `decoupledWeightG x l` on any nonempty list `l` agrees with
the Markovian additive list weight `markovAddList (bcmvG1 x) (bcmvG2 x) l`. -/
theorem decoupledWeightG_eq_markovAddList {K : Type*} [Field K] [CharZero K] (x : K)
    {l : List ℕ} (hl : l ≠ []) :
    decoupledWeightG x l = markovAddList (bcmvG1 x) (bcmvG2 x) l := by
  induction l using List.reverseRecOn with
  | nil => exact False.elim (hl rfl)
  | append_singleton xs b ih =>
    rcases eq_or_ne xs [] with rfl | hxs
    · rw [List.nil_append, decoupledWeightG_singleton, markovAddList_singleton]
    · rw [decoupledWeightG_concat x hxs b,
        markovAddList_concat (bcmvG1 x) (bcmvG2 x) hxs b, ih hxs]

/-- Over a characteristic-zero field, evaluating `decoupledWeightG x` along `S.sort (· ≤ ·)` for any
nonempty finite set `S` agrees with `markovAddSet (bcmvG1 x) (bcmvG2 x) S`. -/
theorem decoupledWeightG_sort_eq_markovAddSet {K : Type*} [Field K] [CharZero K] (x : K)
    {S : Finset ℕ} (hS : S.Nonempty) :
    decoupledWeightG x (S.sort (· ≤ ·)) = markovAddSet (bcmvG1 x) (bcmvG2 x) S := by
  have hl : S.sort (· ≤ ·) ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, Finset.length_sort]
    exact hS.card_pos
  rw [markovAddSet_def, decoupledWeightG_eq_markovAddList x hl]

/-! ### Decoupled Boolean-lattice sums $A_p(x)$ and $B_p(x)$ -/

/-- Decoupled multiplicative Boolean-lattice sum $A_p(x)$ over all strictly increasing tuples
$0 < j_1 < \dots < j_q < p$ of length $1 \le q \le p - 1$. -/
def bcmvSumA {K : Type*} [Field K] (x : K) (p : ℕ) : K :=
  ∑ q ∈ Finset.Icc 1 (p - 1), ∑ j ∈ strictTuplesIoo p q, decoupledWeightNTuple x j

/-- Decoupled multiplicative Boolean-lattice sum $B_p(x)$ over all strictly increasing tuples
$0 < j_1 < \dots < j_q = p$ of length $1 \le q \le p$ with maximum entry $p$. -/
def bcmvSumB {K : Type*} [Field K] (x : K) (p : ℕ) : K :=
  ∑ q ∈ Finset.Icc 1 p, ∑ j ∈ strictTuplesMaxEq p q, decoupledWeightNTuple x j

/-- Unfolding equation for `bcmvSumA`. -/
theorem bcmvSumA_def {K : Type*} [Field K] (x : K) (p : ℕ) :
    bcmvSumA x p =
      ∑ q ∈ Finset.Icc 1 (p - 1), ∑ j ∈ strictTuplesIoo p q, decoupledWeightNTuple x j := by
  rfl

/-- Unfolding equation for `bcmvSumB`. -/
theorem bcmvSumB_def {K : Type*} [Field K] (x : K) (p : ℕ) :
    bcmvSumB x p =
      ∑ q ∈ Finset.Icc 1 p, ∑ j ∈ strictTuplesMaxEq p q, decoupledWeightNTuple x j := by
  rfl

/-- At `p = 0`, `bcmvSumB x 0` vanishes. -/
@[simp, grind =]
theorem bcmvSumB_zero {K : Type*} [Field K] (x : K) : bcmvSumB x 0 = 0 := by
  simp only [bcmvSumB_def, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]

/-- At `p = 0`, `bcmvSumA x 0` vanishes. -/
@[simp, grind =]
theorem bcmvSumA_zero {K : Type*} [Field K] (x : K) : bcmvSumA x 0 = 0 := by
  simp only [bcmvSumA_def, Nat.zero_sub, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
    Finset.sum_empty]

/-- At `p = 1`, `bcmvSumA x 1` vanishes. -/
@[simp, grind =]
theorem bcmvSumA_one {K : Type*} [Field K] (x : K) : bcmvSumA x 1 = 0 := by
  simp only [bcmvSumA_def, Nat.sub_self, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
    Finset.sum_empty]

/-- Subset-sum representation of $A_p(x)$ over all nonempty subsets of $\{1, \dots, p - 1\}$. -/
theorem bcmvSumA_eq_sum_nonemptySubsetsIoo {K : Type*} [Field K] (x : K) (p : ℕ) :
    bcmvSumA x p = ∑ S ∈ nonemptySubsetsIoo p, decoupledWeightN x (S.sort (· ≤ ·)) := by
  rw [sum_nonemptySubsetsIoo_eq_sum_strictTuplesIoo, bcmvSumA_def]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [decoupledWeightN_ofFn]

/-- Subset-sum representation of $B_p(x)$ over all subsets of $\{1, \dots, p\}$ with maximum
element $p$. -/
theorem bcmvSumB_eq_sum_subsetsWithMax {K : Type*} [Field K] (x : K) (p : ℕ) :
    bcmvSumB x p = ∑ S ∈ subsetsWithMax p, decoupledWeightN x (S.sort (· ≤ ·)) := by
  rw [sum_subsetsWithMax_eq_sum_strictTuplesMaxEq, bcmvSumB_def]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [decoupledWeightN_ofFn]

/-- Unconditional decomposition of $A_p(x)$ by maximum subset element:
$A_p(x) = \sum_{p'=1}^{p-1} B_{p'}(x)$. -/
theorem bcmvSumA_eq_sum_bcmvSumB {K : Type*} [Field K] (x : K) (p : ℕ) :
    bcmvSumA x p = ∑ p' ∈ Finset.Icc 1 (p - 1), bcmvSumB x p' := by
  rw [bcmvSumA_eq_sum_nonemptySubsetsIoo]
  simp_rw [bcmvSumB_eq_sum_subsetsWithMax]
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

/-- Whenever $x - k \neq 0$ for all $1 \le k \le p - 1$, `bcmvSumB x p` agrees with the general
Markovian sum `generalSumB (bcmvF1 x) (bcmvF2 x) p`. -/
theorem bcmvSumB_eq_generalSumB {K : Type*} [Field K] {x : K} {p : ℕ}
    (hx : ∀ k ∈ Finset.Icc 1 (p - 1), x - (k : K) ≠ 0) :
    bcmvSumB x p = generalSumB (bcmvF1 x) (bcmvF2 x) p := by
  rw [bcmvSumB_eq_sum_subsetsWithMax, generalSumB_def]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  obtain ⟨hsub, hpS⟩ := mem_subsetsWithMax.mp hS
  have hS_ne : S.Nonempty := ⟨p, hpS⟩
  have hmax : S.max' hS_ne = p :=
    le_antisymm (Finset.max'_le S _ _ fun a ha ↦ (Finset.mem_Icc.mp (hsub ha)).2)
      (S.le_max' p hpS)
  refine decoupledWeightN_sort_eq_markovMulSet hS_ne fun a ha ha_lt ↦ hx a ?_
  have ha_Icc := Finset.mem_Icc.mp (hsub ha)
  rw [hmax] at ha_lt
  rw [Finset.mem_Icc]
  omega

/-- Whenever $x - k \neq 0$ for all $1 \le k \le p - 1$, `bcmvSumA x p` agrees with the general
Markovian sum `generalSumA (bcmvF1 x) (bcmvF2 x) p`. -/
theorem bcmvSumA_eq_generalSumA {K : Type*} [Field K] {x : K} {p : ℕ}
    (hx : ∀ k ∈ Finset.Icc 1 (p - 1), x - (k : K) ≠ 0) :
    bcmvSumA x p = generalSumA (bcmvF1 x) (bcmvF2 x) p := by
  rw [bcmvSumA_eq_sum_bcmvSumB, generalSumA_eq_sum_generalSumB]
  refine Finset.sum_congr rfl fun p' hp' ↦ bcmvSumB_eq_generalSumB fun k hk ↦ hx k ?_
  rw [Finset.mem_Icc] at hp' hk ⊢
  omega

/-! ### Dynamic-programming recurrence and closed forms for $B_p(x)$ and $A_p(x)$ -/

/-- Dynamic-programming recurrence for $B_p(x)$ over any field when $x - k \neq 0$ for all
$1 \le k \le p - 1$. -/
theorem bcmvSumB_rec {K : Type*} [Field K] {x : K} {p : ℕ}
    (hx : ∀ k ∈ Finset.Icc 1 (p - 1), x - (k : K) ≠ 0) :
    bcmvSumB x p =
      -12 * (((p : K) * (x - (p : K))) / (x ^ 3 - x + (p : K) - (p : K) ^ 3)) *
        ((p : K) +
          ∑ p' ∈ Finset.Icc 1 (p - 1),
            (((p : K) - (p' : K)) / (x - (p' : K))) * bcmvSumB x p') := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [bcmvSumB_zero, Nat.cast_zero, zero_mul, zero_div, mul_zero]
  · have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
    rw [bcmvSumB_eq_generalSumB hx, generalSumB_rec (bcmvF1 x) (bcmvF2 x) hp]
    set D : K := x ^ 3 - x + (p : K) - (p : K) ^ 3
    have hD : -(p : K) ^ 3 + x ^ 3 + (p : K) - x = D := by ring
    have hf1 : bcmvF1 x p = -12 * (((p : K) * (x - (p : K))) / D) * (p : K) := by
      rw [bcmvF1_def, hD, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [mul_add, ← hf1]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' hp' ↦ ?_
    have hp'_eq : bcmvSumB x p' = generalSumB (bcmvF1 x) (bcmvF2 x) p' := by
      refine bcmvSumB_eq_generalSumB fun k hk ↦ hx k ?_
      rw [Finset.mem_Icc] at hp' hk ⊢
      omega
    rw [← hp'_eq, ← mul_assoc]
    congr 1
    rw [bcmvF2_def, hD, div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    ring

/-- Closed-form rational evaluation $B_p(x) = \frac{12 p^2 (p - x)}{x (x + 1) (x - 1)}$ over any
characteristic-zero field whenever `cubicDenom x k ≠ 0` for $1 \le k \le p$. -/
theorem bcmvSumB_eq {K : Type*} [Field K] [CharZero K] {x : K} {p : ℕ}
    (hx : ∀ k ∈ Finset.Icc 1 p, cubicDenom x k ≠ 0) :
    bcmvSumB x p = 12 * (p : K) ^ 2 * ((p : K) - x) / (x * (x + 1) * (x - 1)) := by
  revert hx
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hx
    rcases eq_or_ne p 0 with rfl | hp0
    · simp only [bcmvSumB_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, zero_mul, zero_div]
    · have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
      have h1 : cubicDenom x 1 ≠ 0 := hx 1 (Finset.mem_Icc.mpr ⟨le_rfl, hp⟩)
      have hfac : x * (x + 1) * (x - 1) ≠ 0 := mul_factors_ne_zero_of_cubicDenom_one_ne_zero h1
      have hp_cd : cubicDenom x p ≠ 0 := hx p (Finset.mem_Icc.mpr ⟨hp, le_rfl⟩)
      have hp_den : x ^ 3 - x + (p : K) - (p : K) ^ 3 ≠ 0 := by rwa [← cubicDenom_def]
      have hx_sub : ∀ k ∈ Finset.Icc 1 (p - 1), x - (k : K) ≠ 0 := by
        intro k hk
        refine sub_ne_zero_of_cubicDenom_ne_zero (hx k ?_)
        rw [Finset.mem_Icc] at hk ⊢
        omega
      rw [bcmvSumB_rec hx_sub]
      set F : K := x * (x + 1) * (x - 1)
      have hsum_step :
          (∑ p' ∈ Finset.Icc 1 (p - 1),
              (((p : K) - (p' : K)) / (x - (p' : K))) * bcmvSumB x p') =
            ∑ p' ∈ Finset.Icc 1 (p - 1),
              ((-12 * (p : K)) * (p' : K) ^ 2 + 12 * (p' : K) ^ 3) / F := by
        refine Finset.sum_congr rfl fun p' hp' ↦ ?_
        have hp'Icc := Finset.mem_Icc.mp hp'
        have hp'_lt : p' < p := by omega
        have hx_p' : ∀ k ∈ Finset.Icc 1 p', cubicDenom x k ≠ 0 := by
          intro k hk
          refine hx k ?_
          rw [Finset.mem_Icc] at hk ⊢
          omega
        rw [ih p' hp'_lt hx_p', div_mul_div_comm]
        have hnum_p' :
            ((p : K) - (p' : K)) * (12 * (p' : K) ^ 2 * ((p' : K) - x)) =
              (x - (p' : K)) * ((-12 * (p : K)) * (p' : K) ^ 2 + 12 * (p' : K) ^ 3) := by
          ring
        rw [hnum_p', mul_div_mul_left _ _ (hx_sub p' hp')]
      rw [hsum_step, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, sum_Icc_pow_two hp, sum_Icc_pow_three hp]
      have hfaul :
          (-12 * (p : K)) * ((p : K) * ((p : K) - 1) * (2 * (p : K) - 1) / 6) +
              12 * ((p : K) ^ 2 * ((p : K) - 1) ^ 2 / 4) =
            (p : K) ^ 2 - (p : K) ^ 4 := by
        ring
      rw [hfaul, add_div' _ _ _ hfac]
      have hcomb :
          (p : K) * F + ((p : K) ^ 2 - (p : K) ^ 4) =
            (p : K) * (x ^ 3 - x + (p : K) - (p : K) ^ 3) := by
        dsimp only [F]
        ring
      rw [hcomb, ← mul_div_assoc]
      congr 1
      have hcancel :
          -12 * ((p : K) * (x - (p : K)) / (x ^ 3 - x + (p : K) - (p : K) ^ 3)) *
              ((p : K) * (x ^ 3 - x + (p : K) - (p : K) ^ 3)) =
            (-12 * (p : K)) *
              ((p : K) * (x - (p : K)) / (x ^ 3 - x + (p : K) - (p : K) ^ 3) *
                (x ^ 3 - x + (p : K) - (p : K) ^ 3)) := by
        ring
      rw [hcancel, div_mul_cancel₀ _ hp_den]
      ring

/-- Closed-form evaluation of $B_p(\mathrm{X})$ in the rational function field `RatFunc ℚ`. -/
theorem bcmvSumB_ratFuncX (p : ℕ) :
    bcmvSumB (RatFunc.X : RatFunc ℚ) p =
      12 * (p : RatFunc ℚ) ^ 2 * ((p : RatFunc ℚ) - RatFunc.X) /
        (RatFunc.X * (RatFunc.X + 1) * (RatFunc.X - 1)) :=
  bcmvSumB_eq fun k _ ↦ cubicDenom_ratFuncX_ne_zero k

/-- Decomposition of $A_p(x)$ as the sum of the closed-form expressions for $B_{p'}(x)$ over
$1 \le p' \le p - 1$, whenever `cubicDenom x k ≠ 0` for $1 \le k \le p - 1$. -/
theorem bcmvSumA_eq_sum_closed {K : Type*} [Field K] [CharZero K] {x : K} {p : ℕ}
    (hx : ∀ k ∈ Finset.Icc 1 (p - 1), cubicDenom x k ≠ 0) :
    bcmvSumA x p =
      ∑ p' ∈ Finset.Icc 1 (p - 1),
        12 * (p' : K) ^ 2 * ((p' : K) - x) / (x * (x + 1) * (x - 1)) := by
  rw [bcmvSumA_eq_sum_bcmvSumB]
  refine Finset.sum_congr rfl fun p' hp' ↦ bcmvSumB_eq fun k hk ↦ hx k ?_
  rw [Finset.mem_Icc] at hp' hk ⊢
  omega

/-- Closed-form rational evaluation
$A_p(x) = \frac{p (p - 1) (3 p^2 - 4 x p - 3 p + 2 x)}{x (x - 1) (x + 1)}$ over any
characteristic-zero field whenever `cubicDenom x k ≠ 0` for $1 \le k \le p - 1$. -/
theorem bcmvSumA_eq {K : Type*} [Field K] [CharZero K] {x : K} {p : ℕ}
    (hx : ∀ k ∈ Finset.Icc 1 (p - 1), cubicDenom x k ≠ 0) :
    bcmvSumA x p =
      (p : K) * ((p : K) - 1) * (3 * (p : K) ^ 2 - 4 * x * (p : K) - 3 * (p : K) + 2 * x) /
        (x * (x - 1) * (x + 1)) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [bcmvSumA_zero, Nat.cast_zero, zero_mul, zero_div]
  · have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
    rw [bcmvSumA_eq_sum_closed hx, mul_right_comm x (x + 1) (x - 1)]
    have hsum_num :
        (∑ p' ∈ Finset.Icc 1 (p - 1),
            12 * (p' : K) ^ 2 * ((p' : K) - x) / (x * (x - 1) * (x + 1))) =
          (∑ p' ∈ Finset.Icc 1 (p - 1),
              (12 * (p' : K) ^ 3 - (12 * x) * (p' : K) ^ 2)) /
            (x * (x - 1) * (x + 1)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p' _ ↦ ?_
      congr 1
      ring
    rw [hsum_num, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_Icc_pow_three hp, sum_Icc_pow_two hp]
    congr 1
    ring

/-- Closed-form evaluation of $A_p(\mathrm{X})$ in the rational function field `RatFunc ℚ`. -/
theorem bcmvSumA_ratFuncX (p : ℕ) :
    bcmvSumA (RatFunc.X : RatFunc ℚ) p =
      (p : RatFunc ℚ) * ((p : RatFunc ℚ) - 1) *
          (3 * (p : RatFunc ℚ) ^ 2 - 4 * RatFunc.X * (p : RatFunc ℚ) -
            3 * (p : RatFunc ℚ) + 2 * RatFunc.X) /
        (RatFunc.X * (RatFunc.X - 1) * (RatFunc.X + 1)) :=
  bcmvSumA_eq fun k _ ↦ cubicDenom_ratFuncX_ne_zero k

/-! ### Diagonal evaluation $A_p(p) = -p$ and the first Berti–Corsi–Maspero–Ventura identity -/

/-- Specializing $A_p(x)$ to $x = p$ over any characteristic-zero field gives $A_p(p) = -p$ for
all $p \ge 2$. -/
theorem bcmvSumA_natCast {K : Type*} [Field K] [CharZero K] {p : ℕ} (hp : 2 ≤ p) :
    bcmvSumA (p : K) p = -(p : K) := by
  have hx : ∀ k ∈ Finset.Icc 1 (p - 1), cubicDenom (p : K) k ≠ 0 := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
    exact cubicDenom_natCast_ne_zero hk1 (by omega)
  have h1 : cubicDenom (p : K) 1 ≠ 0 := cubicDenom_natCast_ne_zero le_rfl (by omega)
  have hden : (p : K) * ((p : K) - 1) * ((p : K) + 1) ≠ 0 :=
    mul_factors_ne_zero_of_cubicDenom_one_ne_zero' h1
  rw [bcmvSumA_eq hx]
  have hnum :
      (p : K) * ((p : K) - 1) *
          (3 * (p : K) ^ 2 - 4 * (p : K) * (p : K) - 3 * (p : K) + 2 * (p : K)) =
        -(p : K) * ((p : K) * ((p : K) - 1) * ((p : K) + 1)) := by
    ring
  rw [hnum, mul_div_cancel_right₀ _ hden]

/-- First Berti–Corsi–Maspero–Ventura Boolean-lattice identity in strictly increasing tuple form:
for every $p \ge 2$ over a characteristic-zero field,
$\sum_{q=1}^{p-1} \sum_{0 < j_1 < \dots < j_q < p} n_q^{(p)}(j_1, \dots, j_q) = -p$. -/
theorem bcmv_first_identity {K : Type*} [Field K] [CharZero K] {p : ℕ} (hp : 2 ≤ p) :
    (∑ q ∈ Finset.Icc 1 (p - 1), ∑ j ∈ strictTuplesIoo p q, bcmvWeightN (K := K) p j) =
      -(p : K) := by
  simpa only [bcmvSumA_def, decoupledWeightNTuple_natCast] using bcmvSumA_natCast (K := K) hp

/-- First Berti–Corsi–Maspero–Ventura Boolean-lattice identity in subset form: for every $p \ge 2$
over a characteristic-zero field, summing `decoupledWeightN (p : K)` over all nonempty subsets of
$\{1, \dots, p - 1\}$ yields $-p$. -/
theorem bcmv_first_identity_subsets {K : Type*} [Field K] [CharZero K] {p : ℕ} (hp : 2 ≤ p) :
    (∑ S ∈ nonemptySubsetsIoo p, decoupledWeightN (p : K) (S.sort (· ≤ ·))) = -(p : K) := by
  rw [← bcmvSumA_eq_sum_nonemptySubsetsIoo]
  exact bcmvSumA_natCast hp

/-! ### Concrete counterexample to the unamended general recurrence without base summand -/

/-- At $x = 3$ and $p = 2$, the Markovian sum `generalSumB (bcmvF1 3) (bcmvF2 3) 2` equals $-2$,
whereas omitting the singleton summand `bcmvF1 3 2` yields $2 / 3 \neq -2$. -/
theorem erratum_generalSumB_bcmv_two :
    generalSumB (bcmvF1 (3 : ℚ)) (bcmvF2 (3 : ℚ)) 2 = -2 ∧
      (∑ p' ∈ Finset.Icc 1 (2 - 1),
          bcmvF2 (3 : ℚ) p' 2 * generalSumB (bcmvF1 (3 : ℚ)) (bcmvF2 (3 : ℚ)) p') = 2 / 3 ∧
      generalSumB (bcmvF1 (3 : ℚ)) (bcmvF2 (3 : ℚ)) 2 ≠
        ∑ p' ∈ Finset.Icc 1 (2 - 1),
          bcmvF2 (3 : ℚ) p' 2 * generalSumB (bcmvF1 (3 : ℚ)) (bcmvF2 (3 : ℚ)) p' := by
  have hsum :
      (∑ p' ∈ Finset.Icc 1 (2 - 1),
          bcmvF2 (3 : ℚ) p' 2 * generalSumB (bcmvF1 (3 : ℚ)) (bcmvF2 (3 : ℚ)) p') = 2 / 3 := by
    have hIcc : Finset.Icc 1 (2 - 1) = {1} := rfl
    rw [hIcc, Finset.sum_singleton, generalSumB_one, bcmvF2_def, bcmvF1_def]
    norm_num
  have hb2 : generalSumB (bcmvF1 (3 : ℚ)) (bcmvF2 (3 : ℚ)) 2 = -2 := by
    rw [generalSumB_rec (bcmvF1 (3 : ℚ)) (bcmvF2 (3 : ℚ)) (by omega), hsum, bcmvF1_def]
    norm_num
  refine ⟨hb2, hsum, ?_⟩
  rw [hb2, hsum]
  norm_num

end Papers.arxiv_2402_15063
