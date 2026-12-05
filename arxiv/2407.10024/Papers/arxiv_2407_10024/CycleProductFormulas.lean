module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Miklós Bóna and Boris Pittel,
"Counting pairs of cycles whose product is a permutation with restricted cycle lengths",
arXiv:2407.10024 (v1), https://arxiv.org/abs/2407.10024. Original paper copyright (c) 2024
Miklós Bóna, Boris Pittel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2407_10024/README.md.
-/

public import Papers.arxiv_2407_10024.HookCharacters
public import Papers.arxiv_2407_10024.RestrictedPermutations

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Exact Formulas for Cycle-Restricted Products of Maximal Cycles

This module formalizes exact enumerative and generating-function formulas for the probability
$q_N(A)$ (`Papers.arxiv_2407_10024.cycleProdProb`) that the product of two independent
uniformly random maximal $N$-cycles in $\mathfrak{S}_N$ has all cycle lengths in
$A \subseteq \mathbb{N}$: pair counting, first-cycle invariance, the convolution polynomial
$Q_{N, A}(X)$ (`cycleConvPoly`), the Beta-integral representation, the general alternating sum in
$p_k(A)$ and $p_\ell(A^c) - p_{\ell-1}(A^c)$, and closed forms for $d$-divisible, even, and odd
cycle lengths.

## Main declarations

* `Papers.arxiv_2407_10024.cycleProdProb`,
  `Papers.arxiv_2407_10024.cycleProdProb_eq_card_pairs`,
  `Papers.arxiv_2407_10024.cycleProdProb_eq_fixed_first_cycle`,
  `Papers.arxiv_2407_10024.factorial_pred_mul_cycleProdProb_eq_card_finRotate`,
  `Papers.arxiv_2407_10024.cycleProdProb_odd_of_subset_even`,
  `Papers.arxiv_2407_10024.cycleProdProb_evenPos_of_odd`.
* `Papers.arxiv_2407_10024.cycleConvPoly`,
  `Papers.arxiv_2407_10024.sum_aPermFinset_permCycleTypePoly_eq`,
  `Papers.arxiv_2407_10024.cycleProdProb_eq_sum_arm_cycleConvPoly`,
  `Papers.arxiv_2407_10024.cycleProdProb_eq_sum_arm_range_cycleConvPoly`,
  `Papers.arxiv_2407_10024.cycleProdProb_eq_neg_mul_integral`.
* `Papers.arxiv_2407_10024.cycleProdProb_eq_alternating_sum`,
  `Papers.arxiv_2407_10024.cycleProdProb_eq_antidiagonal_sum`,
  `Papers.arxiv_2407_10024.cycleProdProb_ne_line174_boundary_convention`.
* `Papers.arxiv_2407_10024.cycleProdProb_divPos`,
  `Papers.arxiv_2407_10024.cycleProdProb_divPos_of_dvd`,
  `Papers.arxiv_2407_10024.cycleProdProb_divPos_of_not_dvd`,
  `Papers.arxiv_2407_10024.cycleProdProb_divPos_two_formula_eq_evenPos_formula`,
  `Papers.arxiv_2407_10024.cycleProdProb_evenPos_of_even`,
  `Papers.arxiv_2407_10024.cycleProdProb_evenPos_of_even_antidiagonal`,
  `Papers.arxiv_2407_10024.cycleProdProb_oddPos_of_even`,
  `Papers.arxiv_2407_10024.cycleProdProb_oddPos_of_odd`.

## Source correspondence

* `main.tex` (Section 1.2, Section 2, Appendix 1):
  - Section 1.2 & Section 2 Remark (1): `Papers.arxiv_2407_10024.cycleProdProb`,
    `Papers.arxiv_2407_10024.cycleProdProb_eq_card_pairs`,
    `Papers.arxiv_2407_10024.cycleProdProb_eq_fixed_first_cycle`,
    `Papers.arxiv_2407_10024.factorial_pred_mul_cycleProdProb_eq_card_finRotate`.
  - `\label{7}`, `\label{8}`: `Papers.arxiv_2407_10024.cycleConvPoly`,
    `Papers.arxiv_2407_10024.sum_aPermFinset_permCycleTypePoly_eq`,
    `Papers.arxiv_2407_10024.cycleProdProb_eq_sum_arm_cycleConvPoly`,
    `Papers.arxiv_2407_10024.cycleProdProb_eq_neg_mul_integral`.
  - `\label{thm1*}`:
    `Papers.arxiv_2407_10024.cycleProdProb_eq_alternating_sum`,
    `Papers.arxiv_2407_10024.cycleProdProb_eq_antidiagonal_sum`,
    `Papers.arxiv_2407_10024.cycleProdProb_ne_line174_boundary_convention`,
    `Papers.arxiv_2407_10024.cycleProdProb_evenPos_of_even`,
    `Papers.arxiv_2407_10024.cycleProdProb_evenPos_of_even_antidiagonal`,
    `Papers.arxiv_2407_10024.cycleProdProb_oddPos_of_even`,
    `Papers.arxiv_2407_10024.cycleProdProb_oddPos_of_odd`.
  - `\label{7*}` & Appendix 1: `Papers.arxiv_2407_10024.cycleProdProb_divPos`,
    `Papers.arxiv_2407_10024.cycleProdProb_divPos_of_dvd`,
    `Papers.arxiv_2407_10024.cycleProdProb_divPos_two_formula_eq_evenPos_formula`.

## Formalization Notes

* In `arXiv:2407.10024v1` (`main.tex`, line 174), the summary of `\eqref{4*}` prints
  `$p_1(A^c) := 0$` in place of the proof's boundary convention `$p_{-1}(A^c) := 0$` (`main.tex`,
  line 393). With `$p_{-1}(A^c) = 0$` via `permProbShift`, `cycleProdProb_eq_antidiagonal_sum` holds
  for all $N \ge 1$ and $A \subseteq \mathbb{N}$, whereas overriding `$p_1(A^c) = 0$` disagrees at
  $A = \mathcal{E}$ for $N = 1$ and $N = 2$ (`cycleProdProb_ne_line174_boundary_convention`).
-/

public section

namespace Papers.arxiv_2407_10024

open Finset
open scoped BigOperators

/-! ### 1. Definition of $q_N(A)$, pair counting, first-cycle invariance, and odd-degree parity -/

/-- Computable decidability of `Papers.arxiv_2407_10024.IsAPerm` whenever membership in $A$ is
decidable. -/
instance instDecidablePredIsAPerm {N : ℕ} (A : Set ℕ) [DecidablePred (· ∈ A)] :
    DecidablePred (IsAPerm (N := N) A) :=
  fun σ ↦ decidable_of_iff (∀ r ∈ σ.partition.parts, r ∈ A) isAPerm_iff.symm

/-- The probability $q_N(A) \in \mathbb{Q}$ that the product of two independent uniformly random
maximal cycles in `fullCycles N` has all cycle lengths in $A$. -/
noncomputable def cycleProdProb (N : ℕ) (A : Set ℕ) : ℚ :=
  ∑ s ∈ aPermFinset N A, twoCycleProductProb N s

/-- Definitional unfolding of `Papers.arxiv_2407_10024.cycleProdProb`. -/
theorem cycleProdProb_def (N : ℕ) (A : Set ℕ) :
    cycleProdProb N A = ∑ s ∈ aPermFinset N A, twoCycleProductProb N s := (rfl)

/-- Every probability $q_N(A)$ is nonnegative. -/
theorem zero_le_cycleProdProb (N : ℕ) (A : Set ℕ) : 0 ≤ cycleProdProb N A := by
  rw [cycleProdProb_def]; refine Finset.sum_nonneg fun s _ ↦ ?_
  rw [twoCycleProductProb_def]; positivity

/-- Pair-counting representation of $q_N(A)$ over `fullCycles N ×ˢ fullCycles N`. -/
theorem cycleProdProb_eq_card_pairs (N : ℕ) (A : Set ℕ) :
    cycleProdProb N A =
      (({p ∈ fullCycles N ×ˢ fullCycles N | p.1 * p.2 ∈ aPermFinset N A}).card : ℚ) /
        (((fullCycles N).card : ℚ) ^ 2) := by
  simp_rw [cycleProdProb_def, twoCycleProductProb_def, ← Finset.sum_div]
  congr 1; rw [← Nat.cast_sum]; congr 1
  let S := {p ∈ fullCycles N ×ˢ fullCycles N | p.1 * p.2 ∈ aPermFinset N A}
  rw [Finset.card_eq_sum_card_fiberwise (s := S)
    (f := fun p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) ↦ p.1 * p.2) (t := aPermFinset N A)
    (fun p hp ↦ (Finset.mem_filter.mp hp).2)]
  refine Finset.sum_congr rfl fun s hs ↦ congrArg Finset.card ?_
  ext p; simp only [S, Finset.mem_filter]
  exact ⟨fun ⟨hm, heq⟩ ↦ ⟨⟨hm, heq.symm ▸ hs⟩, heq⟩, fun ⟨⟨hm, _⟩, heq⟩ ↦ ⟨hm, heq⟩⟩

/-- For $1 \le N$, $q_N(A)$ equals the number of ordered pairs in `fullCycles N ×ˢ fullCycles N`
multiplying to an $A$-permutation divided by $((N - 1)!)^2$. -/
theorem cycleProdProb_eq_card_pairs_div_factorial_sq {N : ℕ} (hN : 1 ≤ N) (A : Set ℕ) :
    cycleProdProb N A =
      (({p ∈ fullCycles N ×ˢ fullCycles N | p.1 * p.2 ∈ aPermFinset N A}).card : ℚ) /
        (((N - 1).factorial : ℚ) ^ 2) := by
  rw [cycleProdProb_eq_card_pairs, card_fullCycles hN]

/-- Every probability $q_N(A)$ is at most $1$. -/
theorem cycleProdProb_le_one (N : ℕ) (A : Set ℕ) : cycleProdProb N A ≤ 1 := by
  rw [cycleProdProb_eq_card_pairs]
  by_cases hc : (fullCycles N).card = 0
  · simp [hc]
  · have hpos : (0 : ℚ) < ((fullCycles N).card : ℚ) ^ 2 := by
      have := Nat.pos_of_ne_zero hc; positivity
    rw [div_le_one hpos]
    have hle := Finset.card_filter_le (fullCycles N ×ˢ fullCycles N)
      (fun p ↦ p.1 * p.2 ∈ aPermFinset N A)
    rw [Finset.card_product, ← sq] at hle; exact_mod_cast hle

/-- With unrestricted cycle lengths $A = \mathbb{N}$, $q_N(\mathbb{N}) = 1$ for $1 \le N$. -/
@[simp]
theorem cycleProdProb_univ {N : ℕ} (hN : 1 ≤ N) : cycleProdProb N Set.univ = 1 := by
  rw [cycleProdProb_eq_card_pairs_div_factorial_sq hN]
  have hfilter : {p ∈ fullCycles N ×ˢ fullCycles N | p.1 * p.2 ∈ aPermFinset N Set.univ} =
      fullCycles N ×ˢ fullCycles N := by ext p; simp
  have hne := pow_ne_zero 2 (Nat.cast_ne_zero (R := ℚ).mpr (N - 1).factorial_ne_zero)
  rw [hfilter, Finset.card_product, card_fullCycles hN, ← sq, Nat.cast_pow, div_self hne]

private lemma conj_mem_fullCycles_filter {N : ℕ} (A : Set ℕ) {p₁ p₂ g q : Equiv.Perm (Fin N)}
    (hg : g * p₁ * g⁻¹ = p₂) (hq : q ∈ {r ∈ fullCycles N | p₁ * r ∈ aPermFinset N A}) :
    g * q * g⁻¹ ∈ {r ∈ fullCycles N | p₂ * r ∈ aPermFinset N A} := by
  obtain ⟨hq_mem, hq_A⟩ := Finset.mem_filter.mp hq
  have hcq : IsConj q (g * q * g⁻¹) := isConj_iff.mpr ⟨g, rfl⟩
  have hq'_mem : g * q * g⁻¹ ∈ fullCycles N := by
    rw [mem_fullCycles_iff] at hq_mem ⊢
    exact (congrArg Nat.Partition.parts (Equiv.Perm.partition_eq_of_isConj.mp hcq)).symm.trans
      hq_mem
  have hcp : IsConj (p₁ * q) (p₂ * (g * q * g⁻¹)) := isConj_iff.mpr ⟨g, by rw [← hg]; group⟩
  exact Finset.mem_filter.mpr ⟨hq'_mem,
    mem_aPermFinset_iff.mpr ((isAPerm_iff_of_isConj hcp).mp (mem_aPermFinset_iff.mp hq_A))⟩

/-- First-cycle invariance of $q_N(A)$: for any fixed maximal cycle $s_0 \in \mathcal{C}_N$, the
probability $q_N(A)$ equals the fraction of $q \in \mathcal{C}_N$ such that $s_0 q$ is an
$A$-permutation. -/
theorem cycleProdProb_eq_fixed_first_cycle {N : ℕ} (A : Set ℕ) {s₀ : Equiv.Perm (Fin N)}
    (hs₀ : s₀ ∈ fullCycles N) :
    cycleProdProb N A = (({q ∈ fullCycles N | s₀ * q ∈ aPermFinset N A}).card : ℚ) /
      ((fullCycles N).card : ℚ) := by
  have hcard_p : ∀ p ∈ fullCycles N, ({q ∈ fullCycles N | p * q ∈ aPermFinset N A}).card =
      ({q ∈ fullCycles N | s₀ * q ∈ aPermFinset N A}).card := fun p hp ↦ by
    obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_of_mem_fullCycles hs₀ hp)
    exact Finset.card_bij (fun q _ ↦ g⁻¹ * q * g)
      (fun q hq ↦ conj_mem_fullCycles_filter A (by rw [← hg]; group) hq)
      (fun q₁ _ q₂ _ heq ↦ by
        calc q₁ = g * (g⁻¹ * q₁ * g) * g⁻¹ := by group
          _ = g * (g⁻¹ * q₂ * g) * g⁻¹ := by rw [heq]
          _ = q₂ := by group)
      (fun q' hq' ↦ ⟨g * q' * g⁻¹, conj_mem_fullCycles_filter A hg hq', by group⟩)
  let S := {r ∈ fullCycles N ×ˢ fullCycles N | r.1 * r.2 ∈ aPermFinset N A}
  have hpair_card : S.card =
      (fullCycles N).card * ({q ∈ fullCycles N | s₀ * q ∈ aPermFinset N A}).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := fullCycles N)
      (fun r hr ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hr).1).1)]
    have hfib : ∀ p ∈ fullCycles N,
        ({r ∈ S | r.1 = p}).card = ({q ∈ fullCycles N | s₀ * q ∈ aPermFinset N A}).card := by
      intro p hp; rw [← hcard_p p hp]
      exact Finset.card_bij (fun r _ ↦ r.2)
        (fun r hr ↦ by
          obtain ⟨hrS, rfl⟩ := Finset.mem_filter.mp hr
          obtain ⟨hrp, hrA⟩ := Finset.mem_filter.mp hrS
          exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hrp).2, hrA⟩)
        (fun r₁ hr₁ r₂ hr₂ heq ↦
          Prod.ext ((Finset.mem_filter.mp hr₁).2.trans (Finset.mem_filter.mp hr₂).2.symm) heq)
        (fun q hq ↦ ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hp, (Finset.mem_filter.mp hq).1⟩,
            (Finset.mem_filter.mp hq).2⟩, rfl⟩, rfl⟩)
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hc_ne : ((fullCycles N).card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨s₀, hs₀⟩).ne'
  rw [cycleProdProb_eq_card_pairs, hpair_card, Nat.cast_mul, sq, mul_div_mul_left _ _ hc_ne]

/-- For $1 \le N$, $q_N(A)$ equals the fraction of maximal cycles $q \in \mathcal{C}_N$ whose
product `finRotate N * q` with $(1\, 2\, \dots\, N)$ is an $A$-permutation. -/
theorem cycleProdProb_eq_finRotate_first_cycle {N : ℕ} (hN : 1 ≤ N) (A : Set ℕ) :
    cycleProdProb N A = (({q ∈ fullCycles N | finRotate N * q ∈ aPermFinset N A}).card : ℚ) /
      ((fullCycles N).card : ℚ) :=
  cycleProdProb_eq_fixed_first_cycle A (finRotate_mem_fullCycles hN)

/-- For $1 \le N$, $(N - 1)! \cdot q_N(A)$ equals the number of maximal cycles
$q \in \mathcal{C}_N$ such that `finRotate N * q` is an $A$-permutation. -/
theorem factorial_pred_mul_cycleProdProb_eq_card_finRotate {N : ℕ} (hN : 1 ≤ N) (A : Set ℕ) :
    ((N - 1).factorial : ℚ) * cycleProdProb N A =
      (({q ∈ fullCycles N | finRotate N * q ∈ aPermFinset N A}).card : ℚ) := by
  have hfac : ((N - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (N - 1).factorial_ne_zero
  rw [cycleProdProb_eq_finRotate_first_cycle hN A, card_fullCycles hN, mul_div_cancel₀ _ hfac]

private lemma dvd_multiset_sum {d : ℕ} {M : Multiset ℕ} : (∀ r ∈ M, d ∣ r) → d ∣ M.sum :=
  Multiset.induction_on M (by simp) fun a t ih hM ↦ by
    rw [Multiset.sum_cons]
    exact dvd_add (hM a (Multiset.mem_cons_self a t))
      (ih fun r hr ↦ hM r (Multiset.mem_cons_of_mem hr))

/-- When $N$ is odd and $A \subseteq \mathcal{E}$ consists only of even positive integers, no
permutation of `Fin N` is an $A$-permutation, so $q_N(A) = 0$. -/
theorem cycleProdProb_odd_of_subset_even {N : ℕ} (hN : Odd N) {A : Set ℕ} (hA : A ⊆ evenPos) :
    cycleProdProb N A = 0 := by
  have hempty : aPermFinset N A = ∅ := by
    ext s; simp only [mem_aPermFinset_iff, isAPerm_iff, Finset.notMem_empty, iff_false]; intro hs
    have hdvd : 2 ∣ s.partition.parts.sum :=
      dvd_multiset_sum fun r hr ↦ even_iff_two_dvd.mp (mem_evenPos_iff.mp (hA (hs r hr))).2
    rw [s.partition.parts_sum, Fintype.card_fin, ← even_iff_two_dvd] at hdvd
    exact (Nat.not_even_iff_odd.mpr hN) hdvd
  rw [cycleProdProb_def, hempty, Finset.sum_empty]

/-- For odd $N$, the probability $q_N(\mathcal{E})$ that two random $N$-cycles multiply to a
permutation with all even cycle lengths is zero. -/
@[simp]
theorem cycleProdProb_evenPos_of_odd {N : ℕ} (hN : Odd N) : cycleProdProb N evenPos = 0 :=
  cycleProdProb_odd_of_subset_even hN Set.Subset.rfl

/-! ### 2. Bivariate generating polynomial $Q_{N,A}(X)$, arm sum, and Beta-integral formula -/

/-- The convolution polynomial $Q_{N, A}(X) = [y^N] e^{-F_A(y)} e^{F_A(X y)} \in \mathbb{Q}[X]$
whose $k$-th coefficient ($0 \le k \le N$) is
$([y^{N - k}] e^{-F_A(y)}) \cdot ([y^k] e^{F_A(y)})$. -/
noncomputable def cycleConvPoly (N : ℕ) (A : Set ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (N + 1),
    Polynomial.C (PowerSeries.coeff (N - k) ((PowerSeries.exp ℚ).subst (-cycleGenSeries A)) *
      PowerSeries.coeff k ((PowerSeries.exp ℚ).subst (cycleGenSeries A))) * Polynomial.X ^ k

/-- Definitional unfolding of `Papers.arxiv_2407_10024.cycleConvPoly`. -/
theorem cycleConvPoly_def (N : ℕ) (A : Set ℕ) :
    cycleConvPoly N A = ∑ k ∈ Finset.range (N + 1),
      Polynomial.C (PowerSeries.coeff (N - k) ((PowerSeries.exp ℚ).subst (-cycleGenSeries A)) *
        PowerSeries.coeff k ((PowerSeries.exp ℚ).subst (cycleGenSeries A))) *
      Polynomial.X ^ k := (rfl)

/-- Coefficient formula for `Papers.arxiv_2407_10024.cycleConvPoly`. -/
@[simp, grind =]
theorem coeff_cycleConvPoly (N : ℕ) (A : Set ℕ) (k : ℕ) :
    (cycleConvPoly N A).coeff k = if k ≤ N then
      PowerSeries.coeff (N - k) ((PowerSeries.exp ℚ).subst (-cycleGenSeries A)) *
        PowerSeries.coeff k ((PowerSeries.exp ℚ).subst (cycleGenSeries A)) else 0 := by
  rw [cycleConvPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ N
  · rw [ite_eq_left hk, Finset.sum_eq_single k (fun _ _ hjk ↦ ite_eq_right (Ne.symm hjk))
      (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))))]; simp
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by have := Finset.mem_range.mp hj; omega)

private lemma subst_exp_add_rat {f g : PowerSeries ℚ}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    (PowerSeries.exp ℚ).subst (f + g) =
      (PowerSeries.exp ℚ).subst f * (PowerSeries.exp ℚ).subst g := by
  have hfg : PowerSeries.constantCoeff (f + g) = 0 := by rw [map_add, hf, hg, add_zero]
  have hc1 := PowerSeries.constantCoeff_subst_exp hfg
  have hc2 : PowerSeries.constantCoeff
      ((PowerSeries.exp ℚ).subst f * (PowerSeries.exp ℚ).subst g) = 1 := by
    rw [map_mul, PowerSeries.constantCoeff_subst_exp hf,
      PowerSeries.constantCoeff_subst_exp hg, mul_one]
  rw [← PowerSeries.logOf_inj hc1 hc2, PowerSeries.logOf_subst_exp hfg,
    PowerSeries.logOf_mul (PowerSeries.constantCoeff_subst_exp hf)
      (PowerSeries.constantCoeff_subst_exp hg),
    PowerSeries.logOf_subst_exp hf, PowerSeries.logOf_subst_exp hg]

private lemma subst_exp_sum_finset {ι : Type*} (S : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ S, PowerSeries.constantCoeff (f i) = 0) :
    (PowerSeries.exp ℚ).subst (∑ i ∈ S, f i) = ∏ i ∈ S, (PowerSeries.exp ℚ).subst (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, PowerSeries.subst_zero_eq_C_constantCoeff,
      PowerSeries.constantCoeff_exp]; simp
  | insert a S ha ih =>
    have ha0 := hf a (Finset.mem_insert_self a S)
    have hS0 : PowerSeries.constantCoeff (∑ i ∈ S, f i) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, subst_exp_add_rat ha0 hS0, Finset.prod_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma rescale_subst_rat (x : ℚ) (g : PowerSeries ℚ) {f : PowerSeries ℚ}
    (hf : PowerSeries.constantCoeff f = 0) :
    PowerSeries.rescale x (g.subst f) = g.subst (PowerSeries.rescale x f) := by
  rw [PowerSeries.rescale_eq_subst, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hf)
      (PowerSeries.HasSubst.smul_X' x) g]

private lemma coeff_subst_exp_monomial_rat {a : ℕ} (ha : 1 ≤ a) (c : ℚ) (u : ℕ) :
    PowerSeries.coeff u ((PowerSeries.exp ℚ).subst (PowerSeries.monomial a c)) =
      if a ∣ u then c ^ (u / a) / ((u / a).factorial : ℚ) else 0 := by
  have ha0 : a ≠ 0 := by omega
  have hpow : ∀ d : ℕ, (PowerSeries.monomial a c) ^ d = PowerSeries.monomial (a * d) (c ^ d) := by
    intro d; induction d with
    | zero => simp [PowerSeries.monomial_zero_eq_C_apply]
    | succ d ih => rw [pow_succ, ih, PowerSeries.monomial_mul_monomial, pow_succ, Nat.mul_succ]
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.monomial' ha0 c)]
  split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left m (by omega), finsum_eq_single _ m]
    · rw [hpow m, PowerSeries.coeff_monomial_same, PowerSeries.coeff_exp, smul_eq_mul]
      simp [div_eq_mul_inv, mul_comm]
    · intro d hd; rw [hpow d, PowerSeries.coeff_monomial,
        ite_eq_right (fun heq : a * m = a * d ↦ hd ((Nat.mul_right_inj ha0).mp heq).symm),
        smul_zero]
  · refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    rw [hpow d, PowerSeries.coeff_monomial, ite_eq_right (fun heq : u = a * d ↦ hdvd ⟨d, heq⟩),
      smul_zero]

private lemma coeff_exp_sum_Icc_eq_sum_partition {N : ℕ} (A : Set ℕ) [DecidablePred (· ∈ A)]
    (x : ℚ) :
    PowerSeries.coeff N ((PowerSeries.exp ℚ).subst (∑ r ∈ Finset.Icc 1 N,
        PowerSeries.monomial r (if r ∈ A then (x ^ r - 1) * (r : ℚ)⁻¹ else 0))) =
      ∑ p : N.Partition, if ∀ r ∈ p.parts, r ∈ A then
        (TauCeti.zPart p : ℚ)⁻¹ * ((cycleTypePoly p).map (Int.castRingHom ℚ)).eval x else 0 := by
  classical
  let c : ℕ → ℚ := fun r ↦ if r ∈ A then (x ^ r - 1) * (r : ℚ)⁻¹ else 0
  have hmon0 : ∀ r ∈ Finset.Icc 1 N,
      PowerSeries.constantCoeff (PowerSeries.monomial r (c r)) = 0 := fun r hr ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_monomial,
      ite_eq_right (by have := (Finset.mem_Icc.mp hr).1; omega)]
  change PowerSeries.coeff N ((PowerSeries.exp ℚ).subst
    (∑ r ∈ Finset.Icc 1 N, PowerSeries.monomial r (c r))) = _
  rw [subst_exp_sum_finset _ _ hmon0, PowerSeries.coeff_prod]; symm
  refine Finset.sum_of_injOn Nat.Partition.toFinsuppAntidiag
    (Nat.Partition.toFinsuppAntidiag_injective N).injOn
    (fun p _ ↦ p.toFinsuppAntidiag_mem_finsuppAntidiag) ?_ ?_
  · intro g hg hnot; by_contra hprod_ne
    have hdvd_g : ∀ r : ℕ, r ∣ g r := fun r ↦ by
      by_cases hrIcc : r ∈ Finset.Icc 1 N
      · have hne_r : PowerSeries.coeff (g r)
            ((PowerSeries.exp ℚ).subst (PowerSeries.monomial r (c r))) ≠ 0 :=
          fun h0 ↦ hprod_ne (Finset.prod_eq_zero hrIcc h0)
        rw [coeff_subst_exp_monomial_rat (Finset.mem_Icc.mp hrIcc).1] at hne_r
        by_contra hnd; exact hne_r (ite_eq_right hnd)
      · have hg0 : g r = 0 := by
          by_contra hne0
          exact hrIcc ((Finset.mem_finsuppAntidiag.mp hg).2 (Finsupp.mem_support_iff.mpr hne0))
        simp [hg0]
    let qf : ℕ →₀ ℕ := Finsupp.mk g.support (fun r ↦ g r / r) fun r ↦ by
      rw [Finsupp.mem_support_iff]
      refine ⟨fun hne0 hdiv0 ↦ ?_, fun hdiv hg0 ↦ by simp [hg0] at hdiv⟩
      have hmul := Nat.div_mul_cancel (hdvd_g r)
      rw [hdiv0, zero_mul] at hmul; exact hne0 hmul.symm
    have hq_pos : ∀ {r : ℕ}, r ∈ qf.toMultiset → 0 < r := fun {r} hr ↦ by
      have hrs : r ∈ g.support := by
        change r ∈ qf.support; rwa [← Finsupp.toFinset_toMultiset, Multiset.mem_toFinset]
      exact (Finset.mem_Icc.mp ((Finset.mem_finsuppAntidiag.mp hg).2 hrs)).1
    have hq_sum : qf.toMultiset.sum = N := by
      rw [Finsupp.sum_toMultiset, Finsupp.sum]; simp only [smul_eq_mul]
      rw [show ∑ r ∈ qf.support, qf r * r = ∑ r ∈ g.support, g r from
        Finset.sum_congr rfl fun r _ ↦ Nat.div_mul_cancel (hdvd_g r)]
      obtain ⟨hsum_Icc, hsub_Icc⟩ := Finset.mem_finsuppAntidiag.mp hg; rw [← hsum_Icc]
      exact Finset.sum_subset hsub_Icc fun r _ hrnot ↦ Finsupp.notMem_support_iff.mp hrnot
    apply hnot; rw [Finset.coe_univ, Set.image_univ, Set.mem_range]
    refine ⟨⟨qf.toMultiset, hq_pos, hq_sum⟩, ?_⟩
    ext r; change qf.toMultiset.count r * r = g r
    rw [Finsupp.count_toMultiset]; exact Nat.div_mul_cancel (hdvd_g r)
  · intro p _
    have hterm : ∀ r ∈ Finset.Icc 1 N, PowerSeries.coeff (p.toFinsuppAntidiag r)
        ((PowerSeries.exp ℚ).subst (PowerSeries.monomial r (c r))) =
        (c r) ^ (p.parts.count r) / ((p.parts.count r).factorial : ℚ) := fun r hr ↦ by
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      rw [show p.toFinsuppAntidiag r = r * p.parts.count r from mul_comm _ _,
        coeff_subst_exp_monomial_rat hr1, ite_eq_left (dvd_mul_right r _),
        Nat.mul_div_cancel_left _ (by omega)]
    rw [Finset.prod_congr rfl hterm]
    by_cases hpA : ∀ r ∈ p.parts, r ∈ A
    · rw [ite_eq_left hpA, cycleTypePoly_def, Polynomial.map_prod, Polynomial.eval_prod]
      have hsub : p.parts.toFinset ⊆ Finset.Icc 1 N := fun r hr ↦ by
        have hm := Multiset.mem_toFinset.mp hr
        exact Finset.mem_Icc.mpr ⟨p.parts_pos hm, Nat.Partition.le_of_mem_parts hm⟩
      have hzPart : (TauCeti.zPart p : ℚ) = ∏ r ∈ Finset.Icc 1 N,
          (r : ℚ) ^ (p.parts.count r) * ((p.parts.count r).factorial : ℚ) := by
        rw [TauCeti.zPart_def, Nat.cast_prod]
        refine (Finset.prod_subset hsub fun r _ hrnot ↦ ?_).trans
          (Finset.prod_congr rfl fun r _ ↦ by simp [TauCeti.partMultiplicity_eq_count])
        simp [TauCeti.partMultiplicity_eq_count,
          Multiset.count_eq_zero_of_notMem (by simpa using hrnot)]
      rw [hzPart, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [TauCeti.partMultiplicity_eq_count]
      simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
      by_cases hmem : r ∈ p.parts
      · simp only [c, ite_eq_left (hpA r hmem), mul_pow, inv_pow, mul_inv]; ring
      · simp [Multiset.count_eq_zero_of_notMem hmem]
    · rw [ite_eq_right hpA]; push Not at hpA
      obtain ⟨r₀, hr₀_mem, hr₀_notA⟩ := hpA
      have hr₀_Icc : r₀ ∈ Finset.Icc 1 N :=
        Finset.mem_Icc.mpr ⟨p.parts_pos hr₀_mem, Nat.Partition.le_of_mem_parts hr₀_mem⟩
      have hcnt_ne := Nat.one_le_iff_ne_zero.mp (Multiset.one_le_count_iff_mem.mpr hr₀_mem)
      symm; refine Finset.prod_eq_zero hr₀_Icc ?_; simp [c, hr₀_notA, zero_pow hcnt_ne]

/-- Generating-series identity equating the normalized sum of cycle-type polynomials
$\prod_r (X^r - 1)^{\nu_r(s)}$ over $A$-permutations $s \in \mathfrak{S}_N$ with the convolution
polynomial $Q_{N, A}(X) = [y^N] e^{-F_A(y)} e^{F_A(X y)}$. -/
theorem sum_aPermFinset_permCycleTypePoly_eq {N : ℕ} (A : Set ℕ) :
    (1 / (N.factorial : ℚ)) •
        ∑ s ∈ aPermFinset N A, (permCycleTypePoly s).map (Int.castRingHom ℚ) =
      cycleConvPoly N A := by
  classical
  apply Polynomial.funext; intro x
  rw [Polynomial.eval_smul, smul_eq_mul, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  have hc_f := constantCoeff_cycleGenSeries A
  have hc_rf : PowerSeries.constantCoeff (PowerSeries.rescale x (cycleGenSeries A)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hc_f]
  have hrhs : (cycleConvPoly N A).eval x = PowerSeries.coeff N
      ((PowerSeries.exp ℚ).subst
        (PowerSeries.rescale x (cycleGenSeries A) - cycleGenSeries A)) := by
    have hc_nf : PowerSeries.constantCoeff (-cycleGenSeries A) = 0 := by
      rw [map_neg, hc_f, neg_zero]
    rw [sub_eq_add_neg, add_comm, subst_exp_add_rat hc_nf hc_rf,
      ← rescale_subst_rat x (PowerSeries.exp ℚ) hc_f, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one,
      ← Finset.sum_range_reflect _ (N + 1), cycleConvPoly_def,
      ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Polynomial.coe_evalRingHom, Nat.add_sub_cancel, show N - (N - k) = k by omega,
      PowerSeries.coeff_rescale, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]; ring
  let c : ℕ → ℚ := fun r ↦ if r ∈ A then (x ^ r - 1) * (r : ℚ)⁻¹ else 0
  let G : PowerSeries ℚ := PowerSeries.rescale x (cycleGenSeries A) - cycleGenSeries A
  let G_fin : PowerSeries ℚ := ∑ r ∈ Finset.Icc 1 N, PowerSeries.monomial r (c r)
  have hG0 : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero' (by
    rw [map_sub, hc_rf, hc_f, sub_zero])
  have hGfin0 : PowerSeries.HasSubst G_fin := PowerSeries.HasSubst.of_constantCoeff_zero' (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
    exact Finset.sum_eq_zero fun r hr ↦ by
      rw [PowerSeries.coeff_monomial, ite_eq_right (by have := (Finset.mem_Icc.mp hr).1; omega)])
  have hdvd : PowerSeries.X ^ (N + 1) ∣ G - G_fin := by
    rw [PowerSeries.X_pow_dvd_iff]; intro r hr; rw [map_sub, sub_eq_zero]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [G, G_fin, map_sub, PowerSeries.coeff_rescale, coeff_zero_cycleGenSeries, mul_zero,
        sub_zero, map_sum, PowerSeries.coeff_monomial]
      exact (Finset.sum_eq_zero fun b hb ↦
        ite_eq_right (by have := (Finset.mem_Icc.mp hb).1; omega)).symm
    · have hrIcc : r ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [G, G_fin, map_sub, PowerSeries.coeff_rescale, coeff_cycleGenSeries_ite, map_sum,
        PowerSeries.coeff_monomial]
      rw [Finset.sum_eq_single r (fun b _ hbr ↦ ite_eq_right hbr.symm)
        (fun hnot ↦ False.elim (hnot hrIcc)), ite_eq_left rfl]
      by_cases hA : r ∈ A
      · simp only [show 1 ≤ r by omega, hA, and_self, ite_true, c]; ring
      · simp [hA, c]
  have hcoeff_trunc : PowerSeries.coeff N ((PowerSeries.exp ℚ).subst G) =
      PowerSeries.coeff N ((PowerSeries.exp ℚ).subst G_fin) := by
    rw [PowerSeries.coeff_subst' hG0, PowerSeries.coeff_subst' hGfin0]
    refine finsum_congr fun d ↦ congrArg _ ?_
    have h0 := (PowerSeries.X_pow_dvd_iff.mp (hdvd.trans (sub_dvd_pow_sub_pow G G_fin d)))
      N (Nat.lt_succ_self N)
    rwa [map_sub, sub_eq_zero] at h0
  let P_A : Finset N.Partition := Finset.univ.filter fun p : N.Partition ↦ ∀ r ∈ p.parts, r ∈ A
  let fib : N.Partition → Finset (Equiv.Perm (Fin N)) :=
    fun p ↦ Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ σ.partition.parts = p.parts
  have hdisj : (P_A : Set N.Partition).PairwiseDisjoint fib := fun p₁ _ p₂ _ hpne ↦
    Finset.disjoint_left.mpr fun σ h1 h2 ↦
      hpne (Nat.Partition.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  have hunion : P_A.biUnion fib = aPermFinset N A := by
    ext σ; simp only [Finset.mem_biUnion, mem_aPermFinset_iff, isAPerm_iff]
    refine ⟨fun ⟨p, hp, hσ⟩ r hr ↦
      (Finset.mem_filter.mp hp).2 r ((Finset.mem_filter.mp hσ).2 ▸ hr), fun hσ ↦ ?_⟩
    let p : N.Partition := Equiv.cast (congrArg Nat.Partition (Fintype.card_fin N)) σ.partition
    have hparts : p.parts = σ.partition.parts := TauCeti.parts_equivCast (Fintype.card_fin N) _
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun r hr ↦ hσ r (hparts ▸ hr)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hparts.symm⟩⟩
  rw [hrhs, show PowerSeries.rescale x (cycleGenSeries A) - cycleGenSeries A = G from rfl,
    hcoeff_trunc, coeff_exp_sum_Icc_eq_sum_partition A x, ← Finset.sum_filter, ← hunion,
    Finset.sum_biUnion hdisj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hfib_sum : ∑ s ∈ fib p, ((permCycleTypePoly s).map (Int.castRingHom ℚ)).eval x =
      ((fib p).card : ℚ) * ((cycleTypePoly p).map (Int.castRingHom ℚ)).eval x := by
    have hcongr : ∑ s ∈ fib p, ((permCycleTypePoly s).map (Int.castRingHom ℚ)).eval x =
        ∑ _s ∈ fib p, ((cycleTypePoly p).map (Int.castRingHom ℚ)).eval x :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [permCycleTypePoly_def, show cycleTypePoly s.partition = cycleTypePoly p by
          rw [cycleTypePoly_eq_multiset_prod, cycleTypePoly_eq_multiset_prod,
            (Finset.mem_filter.mp hs).2]]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard_fib : (fib p).card = N.factorial / TauCeti.zPart p := by
    rw [← TauCeti.card_partition_parts_div_zPart_fin N p, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hfac_ne : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hz_ne : (TauCeti.zPart p : ℚ) ≠ 0 := by exact_mod_cast (TauCeti.zPart_pos p).ne'
  have hdvd_z : (TauCeti.zPart p : ℚ) * ((N.factorial / TauCeti.zPart p : ℕ) : ℚ) =
      (N.factorial : ℚ) := by exact_mod_cast Nat.mul_div_cancel' (TauCeti.zPart_dvd_factorial p)
  rw [hfib_sum, hcard_fib, ← mul_assoc]; congr 1; apply mul_left_cancel₀ hz_ne
  rw [show (TauCeti.zPart p : ℚ) * (1 / (N.factorial : ℚ) *
      ((N.factorial / TauCeti.zPart p : ℕ) : ℚ)) = (1 / (N.factorial : ℚ)) *
      ((TauCeti.zPart p : ℚ) * ((N.factorial / TauCeti.zPart p : ℕ) : ℚ)) by ring,
    hdvd_z, one_div_mul_cancel hfac_ne, mul_inv_cancel₀ hz_ne]

private lemma inv_one_sub_C_mul_X {K : Type*} [Field K] (c : K) :
    (1 - PowerSeries.C c * PowerSeries.X : PowerSeries K)⁻¹ = PowerSeries.mk fun n ↦ c ^ n := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]; ext n; rw [mul_sub, mul_one, map_sub]
  rcases n with _ | m
  · simp [mul_comm _ (PowerSeries.X : PowerSeries K)]
  · rw [show PowerSeries.mk (fun n ↦ c ^ n) * (PowerSeries.C c * PowerSeries.X) =
        PowerSeries.X * (PowerSeries.C c * PowerSeries.mk (fun n ↦ c ^ n)) by ring,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, ← pow_succ', sub_self, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero m)]

private lemma inv_one_add_C_one_sub_mul_X (z : ℝ) :
    (1 + PowerSeries.C (1 - z) * PowerSeries.X : PowerSeries ℝ)⁻¹ =
      PowerSeries.mk fun n ↦ (-(1 - z)) ^ n := by
  rw [show (1 + PowerSeries.C (1 - z) * PowerSeries.X : PowerSeries ℝ) =
      1 - PowerSeries.C (-(1 - z)) * PowerSeries.X by rw [map_neg, neg_mul, sub_neg_eq_add],
    inv_one_sub_C_mul_X]

private lemma coeff_X_mul_inv_one_sub_X_mul_poly (arm : ℕ) (P : Polynomial ℚ) :
    PowerSeries.coeff arm (PowerSeries.X * (1 - PowerSeries.X)⁻¹ * (P : PowerSeries ℚ)) =
      ∑ j ∈ Finset.range arm, P.coeff j := by
  have h1 : (1 - (PowerSeries.X : PowerSeries ℚ))⁻¹ = PowerSeries.mk fun _ ↦ (1 : ℚ) := by
    simpa using inv_one_sub_C_mul_X (1 : ℚ)
  rw [h1, mul_assoc]
  rcases arm with _ | m
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Nat.succ_eq_add_one, PowerSeries.coeff_mk, one_mul, Polynomial.coeff_coe]
    rw [← Finset.sum_range_reflect (fun j ↦ P.coeff j) (m + 1)]; rfl

/-- Finite-sum form of the arm-length formula for $q_N(A)$ ($1 \le N$) in terms of the
coefficients of `cycleConvPoly N A`. -/
theorem cycleProdProb_eq_sum_arm_range_cycleConvPoly {N : ℕ} (hN : 1 ≤ N) (A : Set ℕ) :
    cycleProdProb N A = ∑ arm ∈ Finset.Icc 1 N,
      (((N - 1).choose (arm - 1) : ℚ))⁻¹ * (-1 : ℚ) ^ (N + 1 - arm) *
        ∑ j ∈ Finset.range arm, (cycleConvPoly N A).coeff j := by
  have hpoly := congrArg (fun P : Polynomial ℚ ↦ fun j ↦ P.coeff j)
    (sum_aPermFinset_permCycleTypePoly_eq (N := N) A)
  have hcoeff : ∀ j : ℕ, (cycleConvPoly N A).coeff j =
      (1 / (N.factorial : ℚ)) * ∑ s ∈ aPermFinset N A, ((permCycleTypePoly s).coeff j : ℚ) := by
    intro j; have hj := congrFun hpoly j
    simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
      Polynomial.coeff_map, eq_intCast] at hj; exact hj.symm
  rw [cycleProdProb_def]
  conv_lhs => enter [2, s]; rw [twoCycleProductProb_eq_sum_arm_range hN, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun arm _ ↦ ?_
  simp_rw [hcoeff, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Arm-length generating-function formula for $q_N(A)$ ($1 \le N$) via `cycleConvPoly N A`:
$$q_N(A) = \sum_{\lambda_1 = 1}^N \binom{N - 1}{\lambda_1 - 1}^{-1} (-1)^{N + 1 - \lambda_1}
  [X^{\lambda_1}] \frac{X}{1 - X} Q_{N, A}(X).$$ -/
theorem cycleProdProb_eq_sum_arm_cycleConvPoly {N : ℕ} (hN : 1 ≤ N) (A : Set ℕ) :
    cycleProdProb N A = ∑ arm ∈ Finset.Icc 1 N,
      (((N - 1).choose (arm - 1) : ℚ))⁻¹ * (-1 : ℚ) ^ (N + 1 - arm) *
        PowerSeries.coeff arm
          (PowerSeries.X * (1 - PowerSeries.X)⁻¹ * (cycleConvPoly N A : PowerSeries ℚ)) := by
  rw [cycleProdProb_eq_sum_arm_range_cycleConvPoly hN A]
  exact Finset.sum_congr rfl fun arm _ ↦ by rw [coeff_X_mul_inv_one_sub_X_mul_poly]

private lemma integral_pow_mul_one_sub_pow (a b : ℕ) :
    (∫ z in (0 : ℝ)..1, z ^ a * (1 - z) ^ b) =
      1 / (((a + b + 1 : ℕ) : ℝ) * ((a + b).choose a : ℝ)) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero,
      add_zero, Nat.choose_self, Nat.cast_one, Nat.cast_add]
  | succ b ih =>
    let u : ℝ → ℝ := fun z ↦ z ^ (a + 1) / ((a + 1 : ℕ) : ℝ)
    let v : ℝ → ℝ := fun z ↦ (1 - z) ^ (b + 1)
    have ha1_ne : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hu : ∀ z ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (z ^ a) z := fun z _ ↦ by
      simpa only [Nat.add_sub_cancel, mul_div_cancel_left₀ _ ha1_ne] using
        (hasDerivAt_pow (a + 1) z).div_const ((a + 1 : ℕ) : ℝ)
    have hv : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt v (-(((b + 1 : ℕ) : ℝ) * (1 - z) ^ b)) z := fun z _ ↦ by
      simpa only [Function.comp_def, v, Nat.add_sub_cancel, zero_sub, mul_neg, mul_one] using
        (hasDerivAt_pow (b + 1) (1 - z)).comp z ((hasDerivAt_id z).const_sub (1 : ℝ))
    have hibp := intervalIntegral.integral_deriv_mul_eq_sub hu hv
      ((continuous_pow a).intervalIntegrable 0 1)
      ((((continuous_const.sub continuous_id).pow b).const_mul _).neg.intervalIntegrable 0 1)
    have hbd : u 1 * v 1 - u 0 * v 0 = 0 := by
      simp [u, v, zero_pow (Nat.succ_ne_zero a), zero_pow (Nat.succ_ne_zero b)]
    have hcongr : (fun z : ℝ ↦ z ^ a * v z + u z * -(((b + 1 : ℕ) : ℝ) * (1 - z) ^ b)) =
        fun z : ℝ ↦ z ^ a * (1 - z) ^ (b + 1) -
          (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) * (z ^ (a + 1) * (1 - z) ^ b) := by
      ext z; simp only [u, v]; ring
    have hint1 : IntervalIntegrable (fun z : ℝ ↦ z ^ a * (1 - z) ^ (b + 1))
        MeasureTheory.volume 0 1 := ((continuous_pow a).mul
      ((continuous_const.sub continuous_id).pow (b + 1))).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable
        (fun z : ℝ ↦ (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) * (z ^ (a + 1) * (1 - z) ^ b))
        MeasureTheory.volume 0 1 := (((continuous_pow (a + 1)).mul
      ((continuous_const.sub continuous_id).pow b)).const_mul _).intervalIntegrable 0 1
    rw [hbd, hcongr, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, sub_eq_zero] at hibp
    rw [hibp, ih (a + 1)]
    have hchoose : ((a + b + 1).choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) =
        ((a + b + 1).choose a : ℝ) * ((b + 1 : ℕ) : ℝ) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (a + b + 1) a)
      rw [show a + b + 1 - a = b + 1 by omega] at h; simpa using h
    have hb1_ne : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hab_ne : ((a + (b + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hch_ne : ((a + (b + 1)).choose a : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [show a + 1 + b + 1 = a + (b + 1) + 1 by omega, show a + 1 + b = a + b + 1 by omega,
      div_mul_div_comm, mul_one,
      show ((a + 1 : ℕ) : ℝ) * (((a + (b + 1) + 1 : ℕ) : ℝ) * ((a + b + 1).choose (a + 1) : ℝ)) =
        ((a + (b + 1) + 1 : ℕ) : ℝ) * (((a + b + 1).choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ))
        by ring, hchoose, show a + b + 1 = a + (b + 1) by omega]
    field_simp [hb1_ne, hab_ne, hch_ne]

private lemma coeff_comp_C_mul_X {R : Type*} [CommSemiring R] (Q : Polynomial R) (z : R) (k : ℕ) :
    (Q.comp (Polynomial.C z * Polynomial.X)).coeff k = Q.coeff k * z ^ k := by
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ Q.natDegree
  · rw [Finset.sum_eq_single k (fun _ _ hjk ↦ ite_eq_right (Ne.symm hjk))
      (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))))]; simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk), zero_mul]
    exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by have := Finset.mem_range.mp hj; omega)

private lemma coeff_pred_inv_mul_inv_mul_comp_eq_sum_arm {N : ℕ} (hN : 1 ≤ N) (Q : Polynomial ℝ)
    (z : ℝ) :
    PowerSeries.coeff (N - 1) ((1 - PowerSeries.C z * PowerSeries.X)⁻¹ *
      (1 + PowerSeries.C (1 - z) * PowerSeries.X)⁻¹ *
      (Q.comp (Polynomial.C z * Polynomial.X) : PowerSeries ℝ)) =
      ∑ arm ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (N - arm) * (z ^ (arm - 1) * (1 - z) ^ (N - arm)) *
        ∑ k ∈ Finset.range arm, Q.coeff k := by
  rw [mul_right_comm, inv_one_sub_C_mul_X z, inv_one_add_C_one_sub_mul_X z, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only; rw [Nat.succ_eq_add_one, show N - 1 + 1 = N by omega,
    show Finset.Icc 1 N = Finset.Ico 1 (N + 1) by ext; simp,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have haN : a < N := Finset.mem_range.mp ha
  rw [show 1 + a - 1 = a by omega, show N - (1 + a) = N - 1 - a by omega,
    show 1 + a = a + 1 by omega, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only; rw [Nat.succ_eq_add_one, ← Finset.sum_range_reflect _ (a + 1)]
  have hinner : ∑ k ∈ Finset.range (a + 1),
      PowerSeries.coeff (a + 1 - 1 - k) (PowerSeries.mk fun n ↦ z ^ n) *
        PowerSeries.coeff (a - (a + 1 - 1 - k))
          (Q.comp (Polynomial.C z * Polynomial.X) : PowerSeries ℝ) =
      z ^ a * ∑ k ∈ Finset.range (a + 1), Q.coeff k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.add_sub_cancel, show a - (a - k) = k by omega, PowerSeries.coeff_mk,
      Polynomial.coeff_coe, coeff_comp_C_mul_X, mul_left_comm, ← pow_add,
      Nat.sub_add_cancel hk_le]; ring
  rw [hinner, neg_eq_neg_one_mul (1 - z), mul_pow]; ring

/-- Beta-integral generating-function formula for $q_N(A)$ ($1 \le N$) over $[0, 1]$:
$$q_N(A) = -N \int_0^1 [X^{N - 1}] \frac{Q_{N, A}(z X)}{(1 - z X)(1 + (1 - z) X)}\, dz,$$
where $Q_{N, A}(z X) = [y^N] e^{-F_A(y)} e^{F_A(X y z)}$. -/
theorem cycleProdProb_eq_neg_mul_integral {N : ℕ} (hN : 1 ≤ N) (A : Set ℕ) :
    (cycleProdProb N A : ℝ) = -(N : ℝ) * ∫ z in (0 : ℝ)..1,
      PowerSeries.coeff (N - 1) ((1 - PowerSeries.C z * PowerSeries.X)⁻¹ *
        (1 + PowerSeries.C (1 - z) * PowerSeries.X)⁻¹ *
        (((cycleConvPoly N A).map (Rat.castHom ℝ)).comp
          (Polynomial.C z * Polynomial.X) : PowerSeries ℝ)) := by
  set Q : Polynomial ℝ := (cycleConvPoly N A).map (Rat.castHom ℝ)
  have hfun : (fun z : ℝ ↦ PowerSeries.coeff (N - 1)
      ((1 - PowerSeries.C z * PowerSeries.X)⁻¹ * (1 + PowerSeries.C (1 - z) * PowerSeries.X)⁻¹ *
        (Q.comp (Polynomial.C z * Polynomial.X) : PowerSeries ℝ))) =
      fun z : ℝ ↦ ∑ arm ∈ Finset.Icc 1 N,
        ((-1 : ℝ) ^ (N - arm) * ∑ k ∈ Finset.range arm, Q.coeff k) *
          (z ^ (arm - 1) * (1 - z) ^ (N - arm)) := by
    ext z; rw [coeff_pred_inv_mul_inv_mul_comp_eq_sum_arm hN Q z]
    exact Finset.sum_congr rfl fun arm _ ↦ by ring
  rw [hfun, intervalIntegral.integral_finsetSum]
  · rw [cycleProdProb_eq_sum_arm_range_cycleConvPoly hN A, Rat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun arm harm ↦ ?_
    obtain ⟨h1, hN_arm⟩ := Finset.mem_Icc.mp harm
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow,
      show arm - 1 + (N - arm) + 1 = N by omega, show arm - 1 + (N - arm) = N - 1 by omega]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hQcoeff : ∑ k ∈ Finset.range arm, Q.coeff k =
        ((∑ k ∈ Finset.range arm, (cycleConvPoly N A).coeff k : ℚ) : ℝ) := by
      rw [Rat.cast_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [Q]
    rw [hQcoeff, show N + 1 - arm = (N - arm) + 1 by omega, pow_succ]; push_cast; field_simp [hN_ne]
  · intro arm _
    exact (((continuous_pow (arm - 1)).mul
      ((continuous_const.sub continuous_id).pow (N - arm))).const_mul _).intervalIntegrable 0 1

/-! ### 3. General alternating sum for $q_N(A)$ and the boundary-convention counterexample -/

private lemma sum_range_coeff_cycleConvPoly_eq_zero {N : ℕ} (hN : 1 ≤ N) (A : Set ℕ) :
    ∑ k ∈ Finset.range (N + 1), (cycleConvPoly N A).coeff k = 0 := by
  have hc_f := constantCoeff_cycleGenSeries A
  have hc_nf : PowerSeries.constantCoeff (-cycleGenSeries A) = 0 := by rw [map_neg, hc_f, neg_zero]
  have hsum : ∑ k ∈ Finset.range (N + 1), (cycleConvPoly N A).coeff k = PowerSeries.coeff N
      ((PowerSeries.exp ℚ).subst (-cycleGenSeries A) *
        (PowerSeries.exp ℚ).subst (cycleGenSeries A)) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only; rw [Nat.succ_eq_add_one, ← Finset.sum_range_reflect _ (N + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.add_sub_cancel, coeff_cycleConvPoly, ite_eq_left (Nat.sub_le N k),
      show N - (N - k) = k by omega]
  rw [hsum, ← subst_exp_add_rat hc_nf hc_f, neg_add_cancel,
    PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp]
  simp [show N ≠ 0 by omega]

private lemma coeff_inv_mul_inv_real (z : ℝ) (m : ℕ) :
    PowerSeries.coeff m ((1 - PowerSeries.C z * PowerSeries.X : PowerSeries ℝ)⁻¹ *
      (1 + PowerSeries.C (1 - z) * PowerSeries.X : PowerSeries ℝ)⁻¹) =
      z ^ (m + 1) - (-1 : ℝ) ^ (m + 1) * (1 - z) ^ (m + 1) := by
  let u : PowerSeries ℝ := 1 - PowerSeries.C z * PowerSeries.X
  let v : PowerSeries ℝ := 1 + PowerSeries.C (1 - z) * PowerSeries.X
  have hu0 : PowerSeries.constantCoeff u ≠ 0 := by simp [u]
  have hv0 : PowerSeries.constantCoeff v ≠ 0 := by simp [v]
  have hdiff : v - u = PowerSeries.X := by
    simp only [u, v]
    calc (1 + PowerSeries.C (1 - z) * PowerSeries.X) - (1 - PowerSeries.C z * PowerSeries.X)
        = (PowerSeries.C (1 - z) + PowerSeries.C z) * PowerSeries.X := by ring
      _ = PowerSeries.X := by rw [← map_add, sub_add_cancel, map_one, one_mul]
  have hpar : PowerSeries.X * (u⁻¹ * v⁻¹) = u⁻¹ - v⁻¹ := by
    calc PowerSeries.X * (u⁻¹ * v⁻¹) = (v - u) * (u⁻¹ * v⁻¹) := by rw [hdiff]
      _ = u⁻¹ * (v * v⁻¹) - (u * u⁻¹) * v⁻¹ := by ring
      _ = u⁻¹ - v⁻¹ := by
          rw [PowerSeries.mul_inv_cancel v hv0, PowerSeries.mul_inv_cancel u hu0, mul_one, one_mul]
  have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hpar
  rw [PowerSeries.coeff_succ_X_mul] at hcoeff
  conv_rhs at hcoeff =>
    rw [map_sub, show u = 1 - PowerSeries.C z * PowerSeries.X from rfl,
      show v = 1 + PowerSeries.C (1 - z) * PowerSeries.X from rfl,
      inv_one_sub_C_mul_X z, inv_one_add_C_one_sub_mul_X z,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, neg_eq_neg_one_mul (1 - z), mul_pow]
  exact hcoeff

private lemma cycleProdProb_eq_sum_coeff_cycleConvPoly {N : ℕ} (hN : 1 ≤ N) (A : Set ℕ) :
    cycleProdProb N A = ((N : ℚ) / (N + 1 : ℚ)) * ∑ k ∈ Finset.range (N + 1),
      (-1 : ℚ) ^ (N - k) * ((N.choose (N - k) : ℚ))⁻¹ * (cycleConvPoly N A).coeff k := by
  apply Rat.cast_injective (α := ℝ)
  let Q : Polynomial ℝ := (cycleConvPoly N A).map (Rat.castHom ℝ)
  have hpoint : ∀ z : ℝ, PowerSeries.coeff (N - 1)
      ((1 - PowerSeries.C z * PowerSeries.X)⁻¹ * (1 + PowerSeries.C (1 - z) * PowerSeries.X)⁻¹ *
        (Q.comp (Polynomial.C z * Polynomial.X) : PowerSeries ℝ)) =
      ∑ k ∈ Finset.range (N + 1),
        Q.coeff k * (z ^ N - (-1 : ℝ) ^ (N - k) * (z ^ k * (1 - z) ^ (N - k))) := fun z ↦ by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only; rw [Nat.succ_eq_add_one, ← Finset.sum_range_reflect _ (N - 1 + 1),
      show N - 1 + 1 = N by omega, Finset.sum_range_succ]
    rw [show Q.coeff N * (z ^ N - (-1 : ℝ) ^ (N - N) * (z ^ N * (1 - z) ^ (N - N))) = 0 by simp,
      add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    rw [show N - 1 - (N - 1 - k) = k by omega, coeff_inv_mul_inv_real, Polynomial.coeff_coe,
      coeff_comp_C_mul_X, show N - 1 - k + 1 = N - k by omega]
    have hzpow : z ^ (N - k) * z ^ k = z ^ N := by rw [← pow_add, Nat.sub_add_cancel hkN.le]
    calc (z ^ (N - k) - (-1 : ℝ) ^ (N - k) * (1 - z) ^ (N - k)) * (Q.coeff k * z ^ k)
        = Q.coeff k * (z ^ (N - k) * z ^ k - (-1 : ℝ) ^ (N - k) * (z ^ k * (1 - z) ^ (N - k))) :=
          by ring
      _ = Q.coeff k * (z ^ N - (-1 : ℝ) ^ (N - k) * (z ^ k * (1 - z) ^ (N - k))) := by rw [hzpow]
  rw [cycleProdProb_eq_neg_mul_integral hN A]
  simp_rw [show ((cycleConvPoly N A).map (Rat.castHom ℝ)) = Q from rfl, hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · have hsum0 : ∑ k ∈ Finset.range (N + 1), Q.coeff k = 0 := by
      have h0 := congrArg (Rat.cast : ℚ → ℝ) (sum_range_coeff_cycleConvPoly_eq_zero hN A)
      rw [Rat.cast_sum, Rat.cast_zero] at h0
      exact (Finset.sum_congr rfl fun k _ ↦ by simp [Q]).trans h0
    have hterm : ∀ k ∈ Finset.range (N + 1),
        (∫ z in (0 : ℝ)..1,
          Q.coeff k * (z ^ N - (-1 : ℝ) ^ (N - k) * (z ^ k * (1 - z) ^ (N - k)))) =
        Q.coeff k * (1 / ((N + 1 : ℕ) : ℝ)) - Q.coeff k * (-1 : ℝ) ^ (N - k) *
          (1 / (((N + 1 : ℕ) : ℝ) * (N.choose (N - k) : ℝ))) := fun k hk ↦ by
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hi1 := (continuous_pow N).intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) 1
      have hi2 : IntervalIntegrable
          (fun z : ℝ ↦ (-1 : ℝ) ^ (N - k) * (z ^ k * (1 - z) ^ (N - k))) MeasureTheory.volume 0 1 :=
        (((continuous_pow k).mul
          ((continuous_const.sub continuous_id).pow (N - k))).const_mul _).intervalIntegrable 0 1
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2,
        integral_pow, intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow,
        show k + (N - k) + 1 = N + 1 by omega, show k + (N - k) = N by omega,
        ← Nat.choose_symm hkN, one_pow, zero_pow (Nat.succ_ne_zero N), sub_zero]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum0, zero_mul,
      zero_sub, neg_mul_neg]
    push_cast; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
    rw [show Q.coeff k = ((cycleConvPoly N A).coeff k : ℝ) by simp [Q]]; field_simp [hN1_ne]
  · intro k _
    exact ((continuous_pow N).sub
      (((continuous_pow k).mul ((continuous_const.sub continuous_id).pow (N - k))).const_mul
        _)).const_mul (Q.coeff k) |>.intervalIntegrable 0 1

private lemma cycleProdProb_eq_neg_sum_one_sub_coeff_cycleConvPoly {N : ℕ} (hN : 1 ≤ N)
    (A : Set ℕ) :
    cycleProdProb N A = -((N : ℚ) / (N + 1 : ℚ)) * ∑ k ∈ Finset.range (N + 1),
      (1 - (-1 : ℚ) ^ (N - k) * ((N.choose (N - k) : ℚ))⁻¹) * (cycleConvPoly N A).coeff k := by
  have h0 := sum_range_coeff_cycleConvPoly_eq_zero hN A
  rw [cycleProdProb_eq_sum_coeff_cycleConvPoly hN A]
  have hsub : ∑ k ∈ Finset.range (N + 1),
        (1 - (-1 : ℚ) ^ (N - k) * ((N.choose (N - k) : ℚ))⁻¹) * (cycleConvPoly N A).coeff k =
      (∑ k ∈ Finset.range (N + 1), (cycleConvPoly N A).coeff k) -
        ∑ k ∈ Finset.range (N + 1),
          (-1 : ℚ) ^ (N - k) * ((N.choose (N - k) : ℚ))⁻¹ * (cycleConvPoly N A).coeff k := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsub, h0, zero_sub]; ring

/-- Alternating-sum formula for $q_N(A)$ ($1 \le N$) over $k \in \{0, \dots, N\}$ in terms of
$p_k(A)$ and $p_{N - k}(A^c) - p_{N - k - 1}(A^c)$ (with $p_{-1}(A^c) = 0$ via `permProbShift`):
$$q_N(A) = \frac{N}{N + 1} \sum_{k = 0}^N (-1)^{N - k} \binom{N}{N - k}^{-1} p_k(A)
  \bigl(p_{N - k}(A^c) - p_{N - k - 1}(A^c)\bigr).$$ -/
theorem cycleProdProb_eq_alternating_sum {N : ℕ} (hN : 1 ≤ N) (A : Set ℕ) :
    cycleProdProb N A = ((N : ℚ) / (N + 1 : ℚ)) * ∑ k ∈ Finset.range (N + 1),
      (-1 : ℚ) ^ (N - k) * ((N.choose (N - k) : ℚ))⁻¹ * permProb k A *
        (permProb (N - k) (posCompl A) - permProbShift (N - k) (posCompl A)) := by
  rw [cycleProdProb_eq_sum_coeff_cycleConvPoly hN A]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_cycleConvPoly, ite_eq_left hkN, coeff_exp_neg_cycleGenSeries, ← permProb_eq_coeff_exp]
  ring

/-- Symmetric antidiagonal form of the alternating-sum formula for $q_N(A)$ ($1 \le N$):
$$q_N(A) = \frac{N}{N + 1} \sum_{k + \ell = N} (-1)^\ell \binom{N}{\ell}^{-1} p_k(A)
  \bigl(p_\ell(A^c) - p_{\ell - 1}(A^c)\bigr).$$ -/
theorem cycleProdProb_eq_antidiagonal_sum {N : ℕ} (hN : 1 ≤ N) (A : Set ℕ) :
    cycleProdProb N A = ((N : ℚ) / (N + 1 : ℚ)) * ∑ p ∈ Finset.antidiagonal N,
      (-1 : ℚ) ^ p.2 * ((N.choose p.2 : ℚ))⁻¹ * permProb p.1 A *
        (permProb p.2 (posCompl A) - permProbShift p.2 (posCompl A)) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, cycleProdProb_eq_alternating_sum hN A]

/-- Counterexample to the literal boundary value $p_1(A^c) := 0$ printed in `arXiv:2407.10024v1`
(`main.tex`, line 174): for $A = \mathcal{E} = \{2, 4, \dots\}$, replacing $p_1(A^c)$ by $0$ (while
retaining $p_{-1}(A^c) = 0$) in the alternating sum yields $1 / 2 \ne 0 = q_1(\mathcal{E})$ at
$N = 1$ and $2 / 3 \ne 0 = q_2(\mathcal{E})$ at $N = 2$. -/
theorem cycleProdProb_ne_line174_boundary_convention :
    let pAc : ℕ → ℚ := fun ℓ ↦ if ℓ = 1 then 0 else permProb ℓ (posCompl evenPos)
    let pAcShift : ℕ → ℚ := fun ℓ ↦ match ℓ with | 0 => 0 | m + 1 => pAc m
    let rhsLine174 : ℕ → ℚ := fun N ↦ ((N : ℚ) / (N + 1 : ℚ)) * ∑ p ∈ Finset.antidiagonal N,
      (-1 : ℚ) ^ p.2 * ((N.choose p.2 : ℚ))⁻¹ * permProb p.1 evenPos * (pAc p.2 - pAcShift p.2)
    cycleProdProb 1 evenPos = 0 ∧ rhsLine174 1 = 1 / 2 ∧
      rhsLine174 1 ≠ cycleProdProb 1 evenPos ∧
    cycleProdProb 2 evenPos = 0 ∧ rhsLine174 2 = 2 / 3 ∧
      rhsLine174 2 ≠ cycleProdProb 2 evenPos := by
  intro pAc pAcShift rhsLine174
  have hp2e : permProb 2 evenPos = 1 / 2 := by
    rw [permProb_evenPos_of_even even_two]; norm_num [Nat.choose]
  have hp1o : permProb 1 (posCompl evenPos) = 1 := by
    rw [posCompl_evenPos, permProb_oddPos_of_odd odd_one]; norm_num [Nat.choose]
  have hp2o : permProb 2 (posCompl evenPos) = 1 / 2 := by
    rw [posCompl_evenPos, permProb_oddPos_of_even even_two]; norm_num [Nat.choose]
  have hq1 : cycleProdProb 1 evenPos = 0 := cycleProdProb_evenPos_of_odd odd_one
  have hq2 : cycleProdProb 2 evenPos = 0 := by
    rw [cycleProdProb_eq_antidiagonal_sum (by decide) evenPos,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, permProb_zero,
      permProb_evenPos_of_odd odd_one, permProbShift_succ, hp2e, hp1o, hp2o]
    norm_num [Nat.choose, permProbShift_zero]
  have hr1 : rhsLine174 1 = 1 / 2 := by
    dsimp only [rhsLine174, pAc, pAcShift]; rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, permProb_zero,
      permProb_evenPos_of_odd odd_one]; norm_num [Nat.choose]
  have hr2 : rhsLine174 2 = 2 / 3 := by
    dsimp only [rhsLine174, pAc, pAcShift]; rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, permProb_zero,
      permProb_evenPos_of_odd odd_one, hp2e, hp2o]; norm_num [Nat.choose]
  exact ⟨hq1, hr1, by rw [hr1, hq1]; norm_num, hq2, hr2, by rw [hr2, hq2]; norm_num⟩

/-! ### 4. Closed forms for $d$-divisible, even, and odd cycle-length sets -/

/-- When $d \nmid N$, no permutation in $\mathfrak{S}_N$ has all cycle lengths divisible by $d$,
so $q_N(\mathcal{D}) = 0$. -/
theorem cycleProdProb_divPos_of_not_dvd {d N : ℕ} (hndvd : ¬ d ∣ N) :
    cycleProdProb N (divPos d) = 0 := by
  have hempty : aPermFinset N (divPos d) = ∅ := by
    ext s; simp only [mem_aPermFinset_iff, isAPerm_iff, mem_divPos_iff, Finset.notMem_empty,
      iff_false]; intro hs; apply hndvd
    have hdvd_sum := dvd_multiset_sum fun r hr ↦ (hs r hr).2
    rwa [s.partition.parts_sum, Fintype.card_fin] at hdvd_sum
  rw [cycleProdProb_def, hempty, Finset.sum_empty]

private lemma mul_sum_range_eq_mul_sum_antidiagonal (M : ℕ) (c₁ c₂ : ℚ) (f : ℕ → ℚ)
    (g : ℕ × ℕ → ℚ) (h : ∀ k ≤ M, c₁ * f (M - k) = c₂ * g (k, M - k)) :
    c₁ * ∑ ℓ ∈ Finset.range (M + 1), f ℓ = c₂ * ∑ p ∈ Finset.antidiagonal M, g p := by
  rw [← Finset.sum_range_reflect _ (M + 1), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.succ_eq_add_one, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simpa only [Nat.add_sub_cancel] using h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Exact formula for $q_N(\mathcal{D})$ when $1 < d$, $1 \le N$, and $d \mid N$. -/
theorem cycleProdProb_divPos_of_dvd {d N : ℕ} (hd : 1 < d) (hN : 1 ≤ N) (hdvd : d ∣ N) :
    cycleProdProb N (divPos d) = ((N : ℚ) / ((d : ℚ) * (N + 1 : ℚ))) *
      ∑ p ∈ Finset.antidiagonal (N / d), (1 / ((p.1.factorial : ℚ) * (p.2.factorial : ℚ))) *
        (1 - (-1 : ℚ) ^ (d * p.1) * ((N.choose (d * p.2) : ℚ))⁻¹) *
        (∏ r ∈ Finset.Ico 1 p.1, ((r : ℚ) - 1 / (d : ℚ))) *
        (∏ r' ∈ Finset.range p.2, ((r' : ℚ) + 1 / (d : ℚ))) := by
  have hd1 : 1 ≤ d := Nat.le_of_lt hd
  have hd0 : d ≠ 0 := by omega
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  set M := N / d
  have hNM : d * M = N := Nat.mul_div_cancel' hdvd
  rw [cycleProdProb_eq_neg_sum_one_sub_coeff_cycleConvPoly hN (divPos d)]
  let img : Finset ℕ := (Finset.range (M + 1)).image (fun ℓ ↦ d * ℓ)
  have himg_sub : img ⊆ Finset.range (N + 1) := fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨ℓ, hℓ, rfl⟩
    have hℓM : ℓ ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.mul_le_mul_left d hℓM).trans_eq hNM))
  rw [← Finset.sum_subset himg_sub]
  · rw [Finset.sum_image (fun ℓ₁ _ ℓ₂ _ heq ↦ (Nat.mul_right_inj hd0).mp heq)]
    refine mul_sum_range_eq_mul_sum_antidiagonal M _ _ _ _ fun k hkM ↦ ?_
    dsimp only
    have hdℓ_le : d * (M - k) ≤ N := (Nat.mul_le_mul_left d (Nat.sub_le M k)).trans_eq hNM
    have hsub_dk : N - d * (M - k) = d * k := by
      have : d * k + d * (M - k) = N := by rw [← Nat.mul_add, Nat.add_sub_of_le hkM, hNM]
      omega
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [hNM, Nat.choose_self]
    · have hch_eq : N.choose (d * k) = N.choose (d * (M - k)) := by
        rw [← hsub_dk, Nat.choose_symm hdℓ_le]
      rw [hsub_dk, coeff_cycleConvPoly, ite_eq_left hdℓ_le, hsub_dk,
        coeff_exp_neg_cycleGenSeries_divPos hd1, ite_eq_right (mul_ne_zero hd0 hk0),
        ite_eq_left (dvd_mul_right d k), Nat.mul_div_cancel_left k (by omega),
        coeff_exp_cycleGenSeries_divPos hd1, ite_eq_left (dvd_mul_right d (M - k)),
        Nat.mul_div_cancel_left (M - k) (by omega), hch_eq]
      have hN1_ne : (N : ℚ) + 1 ≠ 0 := by positivity
      have hk_fac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hMk_fac : ((M - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (M - k).factorial_ne_zero
      simp only [one_div]; field_simp [hd_ne, hN1_ne, hk_fac, hMk_fac]
  · intro m hm hnot
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hndvd_m : ¬ d ∣ m := by
      rintro ⟨ℓ, rfl⟩; apply hnot
      have hℓM : ℓ ≤ M := Nat.le_of_mul_le_mul_left (hmN.trans_eq hNM.symm) (by omega)
      exact Finset.mem_image.mpr ⟨ℓ, Finset.mem_range.mpr (Nat.lt_succ_of_le hℓM), rfl⟩
    rw [coeff_cycleConvPoly, ite_eq_left hmN, coeff_exp_cycleGenSeries_divPos hd1,
      ite_eq_right hndvd_m, mul_zero, mul_zero]

/-- Unified exact formula for $q_N(\mathcal{D})$ ($1 < d$, $1 \le N$), vanishing automatically
when $d \nmid N$ and coinciding with `cycleProdProb_divPos_of_dvd` when $d \mid N$. -/
theorem cycleProdProb_divPos {d N : ℕ} (hd : 1 < d) (hN : 1 ≤ N) :
    cycleProdProb N (divPos d) = ((N : ℚ) / ((d : ℚ) * (N + 1 : ℚ))) *
      ∑ p ∈ Finset.antidiagonal (N / d) with d ∣ N,
        (1 / ((p.1.factorial : ℚ) * (p.2.factorial : ℚ))) *
          (1 - (-1 : ℚ) ^ (d * p.1) * ((N.choose (d * p.2) : ℚ))⁻¹) *
          (∏ r ∈ Finset.Ico 1 p.1, ((r : ℚ) - 1 / (d : ℚ))) *
          (∏ r' ∈ Finset.range p.2, ((r' : ℚ) + 1 / (d : ℚ))) := by
  by_cases hdvd : d ∣ N
  · rw [Finset.filter_true_of_mem (fun _ _ ↦ hdvd), cycleProdProb_divPos_of_dvd hd hN hdvd]
  · rw [Finset.filter_false_of_mem (fun _ _ ↦ hdvd), Finset.sum_empty, mul_zero,
      cycleProdProb_divPos_of_not_dvd hdvd]

private lemma sum_range_even_odd {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ m ∈ Finset.range n, f m = (∑ ℓ ∈ Finset.range ((n + 1) / 2), f (2 * ℓ)) +
      ∑ ℓ ∈ Finset.range (n / 2), f (2 * ℓ + 1) := by
  let E := (Finset.range ((n + 1) / 2)).image (fun ℓ ↦ 2 * ℓ)
  let O := (Finset.range (n / 2)).image (fun ℓ ↦ 2 * ℓ + 1)
  have hdisj : Disjoint E O := Finset.disjoint_left.mpr fun m hmE hmO ↦ by
    rcases Finset.mem_image.mp hmE with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hmO with ⟨b, _, hb⟩; omega
  have hunion : E ∪ O = Finset.range n := by
    ext m; simp only [E, O, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    refine ⟨by rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> omega, fun hm ↦ ?_⟩
    rcases Nat.even_or_odd m with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl ⟨a, by omega, by omega⟩
    · exact Or.inr ⟨b, by omega, rfl⟩
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ by omega),
    Finset.sum_image (fun _ _ _ _ h ↦ by omega)]

/-- Full-antidiagonal central-binomial formula for $q_N(\mathcal{E})$ ($1 \le N$, $N$ even), where
the $k = 0$ term vanishes because $1 - \binom{N}{N}^{-1} = 0$. -/
theorem cycleProdProb_evenPos_of_even_antidiagonal {N : ℕ} (hN : 1 ≤ N) (heven : Even N) :
    cycleProdProb N evenPos = (2 * (N : ℚ) / (((N + 1 : ℚ)) * (2 : ℚ) ^ N)) *
      ∑ p ∈ Finset.antidiagonal (N / 2),
        (1 / (p.1 : ℚ)) * (((2 * (p.1 - 1)).choose (p.1 - 1) : ℚ)) *
          (((2 * p.2).choose p.2 : ℚ)) * (1 - ((N.choose (2 * p.2) : ℚ))⁻¹) := by
  obtain ⟨M, rfl⟩ := even_iff_two_dvd.mp heven
  have hN1_ne : ((2 * M : ℕ) : ℚ) + 1 ≠ 0 := by positivity
  rw [cycleProdProb_eq_neg_sum_one_sub_coeff_cycleConvPoly hN evenPos,
    Nat.mul_div_cancel_left M (by decide), sum_range_even_odd,
    show (2 * M + 1 + 1) / 2 = M + 1 by omega, show (2 * M + 1) / 2 = M by omega]
  have hodd_zero : ∑ ℓ ∈ Finset.range M,
      (1 - (-1 : ℚ) ^ (2 * M - (2 * ℓ + 1)) * (((2 * M).choose (2 * M - (2 * ℓ + 1)) : ℚ))⁻¹) *
        (cycleConvPoly (2 * M) evenPos).coeff (2 * ℓ + 1) = 0 :=
    Finset.sum_eq_zero fun ℓ hℓ ↦ by
      have hle : 2 * ℓ + 1 ≤ 2 * M := by have := Finset.mem_range.mp hℓ; omega
      rw [coeff_cycleConvPoly, ite_eq_left hle, coeff_exp_cycleGenSeries_evenPos,
        ite_eq_right (Nat.not_even_iff_odd.mpr ⟨ℓ, rfl⟩), mul_zero, mul_zero]
  rw [hodd_zero, add_zero]
  refine mul_sum_range_eq_mul_sum_antidiagonal M _ _ _ _ fun k hkM ↦ ?_
  dsimp only
  set ℓ := M - k
  have hsub : 2 * M - 2 * ℓ = 2 * k := by omega
  have hle : 2 * ℓ ≤ 2 * M := by omega
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [show 2 * ℓ = 2 * M by omega, Nat.choose_self]
  · have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    have hch : (2 * M).choose (2 * k) = (2 * M).choose (2 * ℓ) := by
      rw [← hsub, Nat.choose_symm hle]
    rw [hsub, coeff_cycleConvPoly, ite_eq_left hle, hsub,
      coeff_exp_neg_cycleGenSeries_evenPos, ite_eq_right (by omega : 2 * k ≠ 0),
      ite_eq_left (even_two_mul k), coeff_exp_cycleGenSeries_evenPos,
      ite_eq_left (even_two_mul ℓ), (even_two_mul k).neg_one_pow, one_mul, hch,
      Nat.mul_div_cancel_left k (by decide), Nat.mul_div_cancel_left ℓ (by decide),
      show 2 * k - 2 = 2 * (k - 1) by omega, Nat.mul_div_cancel_left (k - 1) (by decide)]
    have hz1 : (2 : ℚ) ^ (-((2 * k : ℕ) : ℤ) + 1) = 2 / (2 : ℚ) ^ (2 * k) := by
      rw [zpow_add₀ (by norm_num), zpow_one, zpow_neg, zpow_natCast]; ring
    have hz2 : (2 : ℚ) ^ (-((2 * ℓ : ℕ) : ℤ)) = 1 / (2 : ℚ) ^ (2 * ℓ) := by
      rw [zpow_neg, zpow_natCast, one_div]
    change -(((2 * M : ℕ) : ℚ) / (((2 * M : ℕ) : ℚ) + 1)) *
        ((1 - (((2 * M).choose (2 * ℓ) : ℚ))⁻¹) *
          (-((2 : ℚ) ^ (-((2 * k : ℕ) : ℤ) + 1) *
              ((2 * (k - 1)).choose (k - 1) : ℚ) / (k : ℚ)) *
            ((2 : ℚ) ^ (-((2 * ℓ : ℕ) : ℤ)) * ((2 * ℓ).choose ℓ : ℚ)))) = _
    rw [hz1, hz2, show (2 : ℚ) ^ (2 * M) = (2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ (2 * ℓ) by
      rw [← pow_add]; congr 1; omega]
    field_simp [hN1_ne, hk_ne]

/-- Positive-term central-binomial formula for $q_N(\mathcal{E})$ when $1 \le N$ and $N$ is even,
summed over $(k, \ell)$ with $k + \ell = N / 2$ and $1 \le k$:
$$q_N(\mathcal{E}) = \frac{2 N}{(N + 1) 2^N} \sum_{\substack{k + \ell = N / 2 \\ k \ge 1}}
  \frac{1}{k} \binom{2(k - 1)}{k - 1} \binom{2\ell}{\ell}
  \Bigl(1 - \binom{N}{2\ell}^{-1}\Bigr).$$ -/
theorem cycleProdProb_evenPos_of_even {N : ℕ} (hN : 1 ≤ N) (heven : Even N) :
    cycleProdProb N evenPos = (2 * (N : ℚ) / (((N + 1 : ℚ)) * (2 : ℚ) ^ N)) *
      ∑ p ∈ Finset.antidiagonal (N / 2) with 1 ≤ p.1,
        (1 / (p.1 : ℚ)) * (((2 * (p.1 - 1)).choose (p.1 - 1) : ℚ)) *
          (((2 * p.2).choose p.2 : ℚ)) * (1 - ((N.choose (2 * p.2) : ℚ))⁻¹) := by
  have hdvd : 2 ∣ N := even_iff_two_dvd.mp heven
  rw [cycleProdProb_evenPos_of_even_antidiagonal hN heven]; congr 1; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
  have hp0 : p.1 = 0 := by
    have : ¬ 1 ≤ p.1 := fun h1 ↦ hnot (Finset.mem_filter.mpr ⟨hp, h1⟩); omega
  have hp2 : 2 * p.2 = N := by
    have := Finset.mem_antidiagonal.mp hp; have := Nat.mul_div_cancel' hdvd; omega
  simp [hp0, hp2, Nat.choose_self]

private lemma coeff_exp_oddPos_even_rat (r : ℕ) :
    PowerSeries.coeff (2 * r) ((PowerSeries.exp ℚ).subst (cycleGenSeries oddPos)) =
      ((2 * r).choose r : ℚ) / (2 : ℚ) ^ (2 * r) ∧
    PowerSeries.coeff (2 * r) ((PowerSeries.exp ℚ).subst (-cycleGenSeries oddPos)) =
      ((2 * r).choose r : ℚ) / (2 : ℚ) ^ (2 * r) := by
  have hz : (2 : ℚ) ^ (-((2 * r : ℕ) : ℤ)) = 1 / (2 : ℚ) ^ (2 * r) := by
    rw [zpow_neg, zpow_natCast, one_div]
  rw [coeff_exp_cycleGenSeries_oddPos, coeff_exp_neg_cycleGenSeries_oddPos,
    ite_eq_left (even_two_mul r), ite_eq_left (even_two_mul r),
    Nat.mul_div_cancel_left r (by decide)]
  exact ⟨by rw [hz]; ring, by rw [hz]; ring⟩

private lemma coeff_exp_oddPos_odd_rat (r : ℕ) :
    PowerSeries.coeff (2 * r + 1) ((PowerSeries.exp ℚ).subst (cycleGenSeries oddPos)) =
      ((2 * r).choose r : ℚ) / (2 : ℚ) ^ (2 * r) ∧
    PowerSeries.coeff (2 * r + 1) ((PowerSeries.exp ℚ).subst (-cycleGenSeries oddPos)) =
      -(((2 * r).choose r : ℚ) / (2 : ℚ) ^ (2 * r)) := by
  have hz : (2 : ℚ) ^ (-((2 * r + 1 : ℕ) : ℤ) + 1) = 1 / (2 : ℚ) ^ (2 * r) := by
    rw [show -((2 * r + 1 : ℕ) : ℤ) + 1 = -((2 * r : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      one_div]
  rw [coeff_exp_cycleGenSeries_oddPos, coeff_exp_neg_cycleGenSeries_oddPos,
    ite_eq_right (Nat.not_even_iff_odd.mpr ⟨r, rfl⟩),
    ite_eq_right (Nat.not_even_iff_odd.mpr ⟨r, rfl⟩),
    Nat.add_sub_cancel, Nat.mul_div_cancel_left r (by decide)]
  exact ⟨by rw [hz]; ring, by rw [hz]; ring⟩

/-- Positive-term central-binomial formula for $q_N(\mathcal{O})$ when $2 \le N$ and $N$ is even. -/
theorem cycleProdProb_oddPos_of_even {N : ℕ} (hN : 2 ≤ N) (heven : Even N) :
    cycleProdProb N oddPos =
      ((N : ℚ) / ((2 : ℚ) ^ N * (N + 1 : ℚ))) * (∑ p ∈ Finset.antidiagonal (N / 2),
          ((2 * p.1).choose p.1 : ℚ) * ((2 * p.2).choose p.2 : ℚ) *
            ((N.choose (2 * p.2) : ℚ))⁻¹) +
        ((N : ℚ) / ((2 : ℚ) ^ (N - 2) * (N + 1 : ℚ))) * (∑ p ∈ Finset.antidiagonal ((N - 2) / 2),
          ((2 * p.1).choose p.1 : ℚ) * ((2 * p.2).choose p.2 : ℚ) *
            ((N.choose (2 * p.2 + 1) : ℚ))⁻¹) := by
  obtain ⟨M, rfl⟩ := even_iff_two_dvd.mp heven
  have hN1_ne : ((2 * M : ℕ) : ℚ) + 1 ≠ 0 := by positivity
  rw [cycleProdProb_eq_sum_coeff_cycleConvPoly (by omega : 1 ≤ 2 * M) oddPos,
    Nat.mul_div_cancel_left M (by decide), show (2 * M - 2) / 2 = M - 1 by omega,
    sum_range_even_odd, show (2 * M + 1 + 1) / 2 = M + 1 by omega,
    show (2 * M + 1) / 2 = M by omega, mul_add]; congr 1
  · refine mul_sum_range_eq_mul_sum_antidiagonal M _ _ _ _ fun k hkM ↦ ?_
    dsimp only
    have hsub : 2 * M - 2 * (M - k) = 2 * k := by omega
    have h2le : 2 * (M - k) ≤ 2 * M := by omega
    have hch : (2 * M).choose (2 * k) = (2 * M).choose (2 * (M - k)) := by
      rw [← hsub, Nat.choose_symm h2le]
    rw [hsub, coeff_cycleConvPoly, ite_eq_left h2le, hsub, (coeff_exp_oddPos_even_rat k).2,
      (coeff_exp_oddPos_even_rat (M - k)).1, (even_two_mul k).neg_one_pow, hch,
      show (2 : ℚ) ^ (2 * M) = (2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ (2 * (M - k)) by
        rw [← pow_add]; congr 1; omega]
    field_simp [hN1_ne]
  · rw [show Finset.range M = Finset.range (M - 1 + 1) by congr 1; omega]
    refine mul_sum_range_eq_mul_sum_antidiagonal (M - 1) _ _ _ _ fun k hkM ↦ ?_
    dsimp only
    set ℓ := M - 1 - k
    have hsub : 2 * M - (2 * ℓ + 1) = 2 * k + 1 := by omega
    have hle : 2 * ℓ + 1 ≤ 2 * M := by omega
    have hch : (2 * M).choose (2 * k + 1) = (2 * M).choose (2 * ℓ + 1) := by
      rw [← hsub, Nat.choose_symm hle]
    rw [hsub, coeff_cycleConvPoly, ite_eq_left hle, hsub, (coeff_exp_oddPos_odd_rat k).2,
      (coeff_exp_oddPos_odd_rat ℓ).1, Odd.neg_one_pow ⟨k, rfl⟩, hch,
      show (2 : ℚ) ^ (2 * M - 2) = (2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ (2 * ℓ) by
        rw [← pow_add]; congr 1; omega]
    field_simp [hN1_ne]

/-- Positive-term central-binomial formula for $q_N(\mathcal{O})$ when $N$ is odd:
$$q_N(\mathcal{O}) = \frac{N}{(N + 1) 2^{N - 1}} \sum_{\ell + k = (N - 1) / 2}
  \binom{2\ell}{\ell} \binom{2k}{k}
  \Bigl(\binom{N}{2\ell}^{-1} + \binom{N}{2\ell + 1}^{-1}\Bigr).$$ -/
theorem cycleProdProb_oddPos_of_odd {N : ℕ} (hodd : Odd N) :
    cycleProdProb N oddPos = ((N : ℚ) / ((N + 1 : ℚ) * (2 : ℚ) ^ (N - 1))) *
      ∑ p ∈ Finset.antidiagonal ((N - 1) / 2),
        ((2 * p.1).choose p.1 : ℚ) * ((2 * p.2).choose p.2 : ℚ) *
          (((N.choose (2 * p.1) : ℚ))⁻¹ + ((N.choose (2 * p.1 + 1) : ℚ))⁻¹) := by
  obtain ⟨M, rfl⟩ := hodd
  have hN1_ne : ((2 * M + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
  rw [cycleProdProb_eq_sum_coeff_cycleConvPoly (by omega : 1 ≤ 2 * M + 1) oddPos,
    Nat.add_sub_cancel, Nat.mul_div_cancel_left M (by decide),
    sum_range_even_odd, show (2 * M + 1 + 1 + 1) / 2 = M + 1 by omega,
    show (2 * M + 1 + 1) / 2 = M + 1 by omega, ← Finset.sum_add_distrib,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  dsimp only
  have hℓM : ℓ ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
  set k := M - ℓ
  have hsubE : 2 * M + 1 - 2 * ℓ = 2 * k + 1 := by omega
  have hsubO : 2 * M + 1 - (2 * ℓ + 1) = 2 * k := by omega
  have hleE : 2 * ℓ ≤ 2 * M + 1 := by omega
  have hleO : 2 * ℓ + 1 ≤ 2 * M + 1 := by omega
  have hchE : (2 * M + 1).choose (2 * k + 1) = (2 * M + 1).choose (2 * ℓ) := by
    rw [← hsubE, Nat.choose_symm hleE]
  have hchO : (2 * M + 1).choose (2 * k) = (2 * M + 1).choose (2 * ℓ + 1) := by
    rw [← hsubO, Nat.choose_symm hleO]
  rw [coeff_cycleConvPoly, ite_eq_left hleE, coeff_cycleConvPoly, ite_eq_left hleO,
    hsubE, hsubO, (coeff_exp_oddPos_odd_rat k).2, (coeff_exp_oddPos_even_rat ℓ).1,
    (coeff_exp_oddPos_even_rat k).2, (coeff_exp_oddPos_odd_rat ℓ).1,
    Odd.neg_one_pow ⟨k, rfl⟩, (even_two_mul k).neg_one_pow, hchE, hchO,
    show (2 : ℚ) ^ (2 * M) = (2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ (2 * ℓ) by
      rw [← pow_add]; congr 1; omega]
  field_simp [hN1_ne]

/-- Direct algebraic reduction of the $d = 2$ specialization of the `divPos` closed form to the
positive-term central-binomial formula for `evenPos` when $1 \le N$ and $N$ is even. -/
theorem cycleProdProb_divPos_two_formula_eq_evenPos_formula {N : ℕ} (hN : 1 ≤ N) (heven : Even N) :
    ((N : ℚ) / ((2 : ℚ) * (N + 1 : ℚ))) *
        ∑ p ∈ Finset.antidiagonal (N / 2), (1 / ((p.1.factorial : ℚ) * (p.2.factorial : ℚ))) *
          (1 - (-1 : ℚ) ^ (2 * p.1) * ((N.choose (2 * p.2) : ℚ))⁻¹) *
          (∏ r ∈ Finset.Ico 1 p.1, ((r : ℚ) - 1 / (2 : ℚ))) *
          (∏ r' ∈ Finset.range p.2, ((r' : ℚ) + 1 / (2 : ℚ))) =
      (2 * (N : ℚ) / (((N + 1 : ℚ)) * (2 : ℚ) ^ N)) *
        ∑ p ∈ Finset.antidiagonal (N / 2) with 1 ≤ p.1,
          (1 / (p.1 : ℚ)) * (((2 * (p.1 - 1)).choose (p.1 - 1) : ℚ)) *
            (((2 * p.2).choose p.2 : ℚ)) * (1 - ((N.choose (2 * p.2) : ℚ))⁻¹) := by
  have hdvd : 2 ∣ N := even_iff_two_dvd.mp heven
  have hhalf : 2 * (N / 2) = N := Nat.mul_div_cancel' hdvd
  have hsub : ∑ p ∈ Finset.antidiagonal (N / 2),
        (1 / ((p.1.factorial : ℚ) * (p.2.factorial : ℚ))) *
          (1 - (-1 : ℚ) ^ (2 * p.1) * ((N.choose (2 * p.2) : ℚ))⁻¹) *
          (∏ r ∈ Finset.Ico 1 p.1, ((r : ℚ) - 1 / (2 : ℚ))) *
          (∏ r' ∈ Finset.range p.2, ((r' : ℚ) + 1 / (2 : ℚ))) =
      ∑ p ∈ Finset.antidiagonal (N / 2) with 1 ≤ p.1,
        (1 / ((p.1.factorial : ℚ) * (p.2.factorial : ℚ))) *
          (1 - (-1 : ℚ) ^ (2 * p.1) * ((N.choose (2 * p.2) : ℚ))⁻¹) *
          (∏ r ∈ Finset.Ico 1 p.1, ((r : ℚ) - 1 / (2 : ℚ))) *
          (∏ r' ∈ Finset.range p.2, ((r' : ℚ) + 1 / (2 : ℚ))) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
    have hp0 : p.1 = 0 := by
      have : ¬ 1 ≤ p.1 := fun h1 ↦ hnot (Finset.mem_filter.mpr ⟨hp, h1⟩); omega
    have hp2 : 2 * p.2 = N := by have := Finset.mem_antidiagonal.mp hp; omega
    simp [hp0, hp2, Nat.choose_self]
  rw [hsub, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hp_ant, hp1⟩ := Finset.mem_filter.mp hp
  rw [Finset.mem_antidiagonal] at hp_ant
  set k := p.1; set ℓ := p.2
  have hk0 : k ≠ 0 := by omega
  have h2k0 : 2 * k ≠ 0 := by omega
  have hpos_id : (∏ r' ∈ Finset.range ℓ, ((r' : ℚ) + (2 : ℚ)⁻¹)) / (ℓ.factorial : ℚ) =
      (2 : ℚ) ^ (-((2 * ℓ : ℕ) : ℤ)) * ((2 * ℓ).choose ℓ : ℚ) := by
    have h1 := coeff_exp_cycleGenSeries_divPos (by decide : 1 ≤ 2) (2 * ℓ)
    have h2 := coeff_exp_cycleGenSeries_evenPos (2 * ℓ)
    rw [divPos_two, h2, ite_eq_left (even_two_mul ℓ), ite_eq_left (dvd_mul_right 2 ℓ),
      Nat.mul_div_cancel_left ℓ (by decide)] at h1
    push_cast at h1; exact h1.symm
  have hneg_id : -((2 : ℚ)⁻¹ / (k.factorial : ℚ)) *
        ∏ r ∈ Finset.Ico 1 k, ((r : ℚ) - (2 : ℚ)⁻¹) =
      -((2 : ℚ) ^ (-((2 * k : ℕ) : ℤ) + 1) *
          ((2 * (k - 1)).choose (k - 1) : ℚ) / (k : ℚ)) := by
    have h1 := coeff_exp_neg_cycleGenSeries_divPos (by decide : 1 ≤ 2) (2 * k)
    have h2 := coeff_exp_neg_cycleGenSeries_evenPos (2 * k)
    rw [divPos_two, h2, ite_eq_right h2k0, ite_eq_right h2k0, ite_eq_left (even_two_mul k),
      ite_eq_left (dvd_mul_right 2 k), Nat.mul_div_cancel_left k (by decide),
      show 2 * k - 2 = 2 * (k - 1) by omega, Nat.mul_div_cancel_left (k - 1) (by decide)] at h1
    push_cast at h1; exact h1.symm
  have hℓ_fac : (ℓ.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ℓ.factorial_ne_zero
  have hk_fac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hprod_pos : ∏ r' ∈ Finset.range ℓ, ((r' : ℚ) + 1 / (2 : ℚ)) =
      (ℓ.factorial : ℚ) * ((2 : ℚ) ^ (-((2 * ℓ : ℕ) : ℤ)) * ((2 * ℓ).choose ℓ : ℚ)) := by
    simp only [one_div]; rw [← hpos_id, mul_div_cancel₀ _ hℓ_fac]
  have hprod_neg : ∏ r ∈ Finset.Ico 1 k, ((r : ℚ) - 1 / (2 : ℚ)) =
      2 * (k.factorial : ℚ) * ((2 : ℚ) ^ (-((2 * k : ℕ) : ℤ) + 1) *
        ((2 * (k - 1)).choose (k - 1) : ℚ) / (k : ℚ)) := by
    simp only [one_div]; rw [neg_mul, neg_inj] at hneg_id
    have hinv : 2 * (k.factorial : ℚ) * ((2 : ℚ)⁻¹ / (k.factorial : ℚ)) = 1 := by
      field_simp [hk_fac]
    calc ∏ r ∈ Finset.Ico 1 k, ((r : ℚ) - (2 : ℚ)⁻¹)
        = (2 * (k.factorial : ℚ) * ((2 : ℚ)⁻¹ / (k.factorial : ℚ))) *
            ∏ r ∈ Finset.Ico 1 k, ((r : ℚ) - (2 : ℚ)⁻¹) := by rw [hinv, one_mul]
      _ = 2 * (k.factorial : ℚ) *
            ((2 : ℚ) ^ (-((2 * k : ℕ) : ℤ) + 1) *
              ((2 * (k - 1)).choose (k - 1) : ℚ) / (k : ℚ)) := by
          rw [mul_assoc, hneg_id]
  have hz1 : (2 : ℚ) ^ (-((2 * k : ℕ) : ℤ) + 1) = 2 / (2 : ℚ) ^ (2 * k) := by
    rw [zpow_add₀ (by norm_num), zpow_one, zpow_neg, zpow_natCast]; ring
  have hz2 : (2 : ℚ) ^ (-((2 * ℓ : ℕ) : ℤ)) = 1 / (2 : ℚ) ^ (2 * ℓ) := by
    rw [zpow_neg, zpow_natCast, one_div]
  have hpowN : (2 : ℚ) ^ N = (2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ (2 * ℓ) := by
    rw [← pow_add]; congr 1; omega
  have hN1_ne : (N : ℚ) + 1 ≠ 0 := by positivity
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  rw [hprod_pos, hprod_neg, hz1, hz2, hpowN, (even_two_mul k).neg_one_pow, one_mul]
  field_simp [hN1_ne, hk_ne, hk_fac, hℓ_fac]

end Papers.arxiv_2407_10024

end
