module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Knor, Riste Škrekovski, Slobodan
   Filipovski, Darko Dimitrov, "Extremizing antiregular graphs by modifying total
   $\sigma$-irregularity", arXiv:2411.01530, https://arxiv.org/abs/2411.01530. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.PowerIrregularity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic
import Papers.arxiv_2411_01530.GeneralGraphs

/-!
# Extremizing Antiregular Graphs by Modifying Total $\sigma$-Irregularity: Integer Sequences

Formalization under standard Lean axioms of the integer-sequence results and exponent
monotonicity remark from Section 2.1 of:
Martin Knor, Riste Škrekovski, Slobodan Filipovski, Darko Dimitrov,
*"Extremizing antiregular graphs by modifying total $\sigma$-irregularity"*,
`arXiv:2411.01530` (`irreg-revision.tex`, lines 252–301).

## Main declarations

* **Sequence domain predicate**:
  * `HasRangeInOneTo`, `hasRangeInOneTo_def`, `hasRangeInOneTo_iff`: membership of all entries of
    `S : Fin n → ℕ` in $\{1, \dots, n - 1\}$.
* **Binary-gap sequence extremality**:
  * `cor_se_bin_converse_counterexample`: at $n = 4$ and $p = \log_2(5/4)$, `![1, 2, 2, 3]` has
    image $\{1, 2, 3\}$ yet attains strictly smaller pair power deviation ($21/4$) than
    `![1, 2, 3, 3]` ($11/2$).
  * `cor_se_bin_only_if`: necessity of full image $\{1, \dots, n - 1\}$ for maximizers at
    $p = \log_{n-2}\!\left(\frac{\binom{n}{2} - 1}{\binom{n}{2} - 2}\right)$ ($n \ge 4$).
  * `cor_se_bin_iff`: sharp repaired equivalence showing maximality holds if and only if
    `Finset.univ.image S = Finset.Icc 1 (n - 1)` and either $1$ or $n - 1$ occurs twice.
  * `cor_se_bin_witness_fin_four`: concrete `Fin 4` witness verifying that `![1, 1, 2, 3]`
    maximizes `pairPowerDeviation (Real.logb 2 (5 / 4))` among `HasRangeInOneTo 4` sequences.
* **Exponent monotonicity remark**:
  * `strictAntiOn_logb_add_one_div`: for $n \ge 4$,
    $x \mapsto \log_{n-2}\!\left(\frac{x+1}{x}\right)$ is strictly decreasing on $[1, \infty)$.
  * `logb_bin_lt_logb_lin`: for $n \ge 4$,
    $\log_{n-2}\!\left(\frac{\binom{n}{2}-1}{\binom{n}{2}-2}\right) <
      \log_{n-2}\!\left(\frac{n-1}{n-2}\right)$.
* **Linear-gap sequence extremality**:
  * `thm_se_lin_converse_counterexample`: at $n = 4$ and $p = \log_2(3/2)$, `![1, 2, 2, 3]` has
    image $\{1, 2, 3\}$ yet attains strictly smaller pair power deviation ($11/2$) than
    `![1, 1, 2, 3]` ($6$).
  * `thm_se_lin_only_if`: necessity of either full image $\{1, \dots, n - 1\}$ or $n = 4$ with two
    $1$s and two $3$s at $p = \log_{n-2}\!\left(\frac{n-1}{n-2}\right)$ ($n \ge 4$).
  * `thm_se_lin_iff`: sharp repaired equivalence requiring $1$ or $n - 1$ to occur twice in the
    full-image branch, or $n = 4$ with two $1$s and two $3$s.
  * `thm_se_lin_witness_fin_four`: concrete `Fin 4` witness verifying that both `![1, 1, 2, 3]`
    and `![1, 1, 3, 3]` maximize `pairPowerDeviation (Real.logb 2 (3 / 2))` among
    `HasRangeInOneTo 4` sequences.

## Source correspondence

Corresponds to `irreg-revision.tex`, Section 2.1 (lines 252–301):
* Lines 252–255: sequence pair deviation `SimpleGraph.pairPowerDeviation` and `HasRangeInOneTo`.
* Lines 259–263: `cor_se_bin_converse_counterexample`, `cor_se_bin_only_if`,
  `cor_se_bin_iff`, `cor_se_bin_witness_fin_four`.
* Lines 265–267 (exponent monotonicity): `strictAntiOn_logb_add_one_div`, `logb_bin_lt_logb_lin`.
* Lines 269–298: `thm_se_lin_converse_counterexample`, `thm_se_lin_only_if`,
  `thm_se_lin_iff`, `thm_se_lin_witness_fin_four`.

## Formalization Notes

* `\label{cor:se:bin}` (`irreg-revision.tex:259-263`): the corollary asserts that for $n \ge 4$ and
  $f(n) = \log_{n-2}\!\left(\frac{\binom{n}{2}-1}{\binom{n}{2}-2}\right)$, a sequence
  $S = (a_1, \dots, a_n)$ with $1 \le a_i \le n - 1$ maximizes $\sigma_t^{f(n)}(S)$ if and only
  if $\{a_1, \dots, a_n\} = \{1, \dots, n - 1\}$. At $n = 4$, `![1, 2, 2, 3]` achieves the full set
  $\{1, 2, 3\}$ yet has $\sigma_t^{f(4)} = 21/4 < 11/2 = \sigma_t^{f(4)}(1, 2, 3, 3)$
  (`cor_se_bin_converse_counterexample`). The sharp repaired equivalence additionally requires $1$
  or $n - 1$ to occur twice (`cor_se_bin_iff`).
* `\label{thm:se_lin}` (`irreg-revision.tex:269-273`): the theorem likewise asserts that for
  $n \ge 4$ and $f(n) = \log_{n-2}\!\left(\frac{n-1}{n-2}\right)$, achieving
  $\{a_1, \dots, a_n\} = \{1, \dots, n - 1\}$ (or $n = 4$ and $S = (1, 1, 3, 3)$) is both
  necessary and sufficient for maximality. At $n = 4$, `![1, 2, 2, 3]` achieves the full set
  $\{1, 2, 3\}$ yet has $\sigma_t^{f(4)} = 11/2 < 6 = \sigma_t^{f(4)}(1, 1, 2, 3)$
  (`thm_se_lin_converse_counterexample`). The sharp repaired equivalence requires $1$ or $n - 1$ to
  occur twice in the full-image branch, alongside the $n = 4$ balanced two-`1`s, two-`3`s branch
  (`thm_se_lin_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2411_01530

open SimpleGraph
open scoped Finset

/-! ### Domain Predicate and Sequence Decomposition Helpers -/

section SequenceHelpers

/-- Predicate asserting that every entry of `S : Fin n → ℕ` lies in `{1, ..., n - 1}`. -/
def HasRangeInOneTo (n : ℕ) (S : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, 1 ≤ S i ∧ S i ≤ n - 1

/-- Definitional unfolding of `HasRangeInOneTo`. -/
theorem hasRangeInOneTo_def (n : ℕ) (S : Fin n → ℕ) :
    HasRangeInOneTo n S = (∀ i : Fin n, 1 ≤ S i ∧ S i ≤ n - 1) :=
  rfl

/-- Logical characterization of `HasRangeInOneTo`. -/
@[simp, grind =]
theorem hasRangeInOneTo_iff (n : ℕ) (S : Fin n → ℕ) :
    HasRangeInOneTo n S ↔ ∀ i : Fin n, 1 ≤ S i ∧ S i ≤ n - 1 :=
  Iff.rfl

private lemma pairPowerDeviation_fin4 {p : ℝ} (hp : 0 < p) (f : Fin 4 → ℕ) :
    pairPowerDeviation p f =
      |(f 0 : ℝ) - (f 1 : ℝ)| ^ p + |(f 0 : ℝ) - (f 2 : ℝ)| ^ p +
      |(f 0 : ℝ) - (f 3 : ℝ)| ^ p + |(f 1 : ℝ) - (f 2 : ℝ)| ^ p +
      |(f 1 : ℝ) - (f 3 : ℝ)| ^ p + |(f 2 : ℝ) - (f 3 : ℝ)| ^ p := by
  have htwo := two_mul_pairPowerDeviation_eq_sum_pairs hp f
  rw [Fin.sum_univ_four] at htwo
  simp only [Fin.sum_univ_four, sub_self, abs_zero, Real.zero_rpow hp.ne', zero_add, add_zero]
    at htwo
  have h10 : |(f 1 : ℝ) - (f 0 : ℝ)| ^ p = |(f 0 : ℝ) - (f 1 : ℝ)| ^ p := by rw [abs_sub_comm]
  have h20 : |(f 2 : ℝ) - (f 0 : ℝ)| ^ p = |(f 0 : ℝ) - (f 2 : ℝ)| ^ p := by rw [abs_sub_comm]
  have h30 : |(f 3 : ℝ) - (f 0 : ℝ)| ^ p = |(f 0 : ℝ) - (f 3 : ℝ)| ^ p := by rw [abs_sub_comm]
  have h21 : |(f 2 : ℝ) - (f 1 : ℝ)| ^ p = |(f 1 : ℝ) - (f 2 : ℝ)| ^ p := by rw [abs_sub_comm]
  have h31 : |(f 3 : ℝ) - (f 1 : ℝ)| ^ p = |(f 1 : ℝ) - (f 3 : ℝ)| ^ p := by rw [abs_sub_comm]
  have h32 : |(f 3 : ℝ) - (f 2 : ℝ)| ^ p = |(f 2 : ℝ) - (f 3 : ℝ)| ^ p := by rw [abs_sub_comm]
  rw [h10, h20, h30, h21, h31, h32] at htwo
  linarith

private lemma sum_Icc_rpow_add_sum_Icc_rpow_lt {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {p : ℝ} (hp : 0 < p) :
    (∑ k ∈ Finset.Icc 1 a, (k : ℝ) ^ p) + (∑ j ∈ Finset.Icc 1 b, (j : ℝ) ^ p) <
      ∑ k ∈ Finset.Icc 1 (a + b), (k : ℝ) ^ p := by
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) (a + b)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Icc 1 (a + b) = Finset.Icc 1 a ∪ Finset.Icc (a + 1) (a + b) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hshift : ∑ k ∈ Finset.Icc (a + 1) (a + b), (k : ℝ) ^ p =
      ∑ j ∈ Finset.Icc 1 b, ((a + j : ℕ) : ℝ) ^ p := by
    symm
    refine Finset.sum_bij (fun j _ ↦ a + j)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        exact ⟨k - a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  have hlt_tail : ∑ j ∈ Finset.Icc 1 b, (j : ℝ) ^ p <
      ∑ j ∈ Finset.Icc 1 b, ((a + j : ℕ) : ℝ) ^ p := by
    refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hb⟩, ?_⟩
    · rw [Finset.mem_Icc] at hj
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) hp.le
    · have ha_real : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
      push_cast
      exact Real.rpow_lt_rpow zero_le_one (by linarith) hp
  rw [hunion, Finset.sum_union hdisj, hshift]
  linarith

private lemma sum_nat_eq_one_iff_existsUnique {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∑ a ∈ s, f a = 1 ↔ ∃ a ∈ s, f a = 1 ∧ ∀ b ∈ s, b ≠ a → f b = 0 := by
  classical
  constructor
  · intro hsum
    have hne0 : ∃ a ∈ s, f a ≠ 0 := by
      by_contra hno
      push Not at hno
      have hzero : ∑ a ∈ s, f a = 0 := Finset.sum_eq_zero hno
      omega
    rcases hne0 with ⟨a, has, hfa⟩
    have hdecomp := Finset.add_sum_erase s f has
    rw [hsum] at hdecomp
    have hfa1 : f a = 1 := by omega
    have hrest0 : ∑ b ∈ s.erase a, f b = 0 := by omega
    refine ⟨a, has, hfa1, fun b hbs hba ↦ ?_⟩
    exact (Finset.sum_eq_zero_iff.mp hrest0) b (Finset.mem_erase.mpr ⟨hba, hbs⟩)
  · rintro ⟨a, has, hfa1, hother⟩
    rw [← Finset.add_sum_erase s f has, hfa1]
    have hrest0 : ∑ b ∈ s.erase a, f b = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rcases Finset.mem_erase.mp hb with ⟨hba, hbs⟩
      exact hother b hbs hba
    omega

private lemma existsUnique_repeated_of_image_eq_Icc {n : ℕ} (hn : 2 ≤ n) {S : Fin n → ℕ}
    (himg : Finset.univ.image S = Finset.Icc 1 (n - 1)) :
    ∃ r ∈ Finset.Icc 1 (n - 1),
      (Finset.univ.filter fun i : Fin n ↦ S i = r).card = 2 ∧
      ∀ d ∈ Finset.Icc 1 (n - 1), d ≠ r →
        (Finset.univ.filter fun i : Fin n ↦ S i = d).card = 1 := by
  let I := Finset.Icc 1 (n - 1)
  let fib : ℕ → Finset (Fin n) := fun d ↦ Finset.univ.filter fun i ↦ S i = d
  have hsum : ∑ d ∈ I, (fib d).card = n := by
    conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise fun i _ ↦ by
      dsimp only [I]
      rw [← himg]
      exact Finset.mem_image_of_mem S (Finset.mem_univ i)).symm
  have hpos : ∀ d ∈ I, 1 ≤ (fib d).card := by
    intro d hd
    dsimp only [I] at hd
    rw [← himg, Finset.mem_image] at hd
    rcases hd with ⟨i, _, rfl⟩
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  have hI : I.card = ∑ _d ∈ I, 1 := by simp
  have hadd : ∑ d ∈ I, ((fib d).card - 1) + I.card = ∑ d ∈ I, (fib d).card := by
    rw [hI, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have := hpos d hd
    omega
  have hIcard : I.card = n - 1 := by
    dsimp only [I]
    rw [Nat.card_Icc]
    omega
  have hexcess : ∑ d ∈ I, ((fib d).card - 1) = 1 := by omega
  rcases (sum_nat_eq_one_iff_existsUnique I fun d ↦ (fib d).card - 1).mp hexcess with
    ⟨r, hr, hrcard, hother⟩
  refine ⟨r, hr, ?_, fun d hd hne ↦ ?_⟩
  · have := hpos r hr
    dsimp only [fib] at this hrcard ⊢
    omega
  · have := hpos d hd
    have h0 := hother d hd hne
    dsimp only [fib] at this h0 ⊢
    omega

private noncomputable def baseSeqDev (n : ℕ) (p : ℝ) : ℝ :=
  (∑ x ∈ Finset.Icc 1 (n - 1), ∑ y ∈ Finset.Icc 1 (n - 1), |(x : ℝ) - (y : ℝ)| ^ p) / 2

private noncomputable def tailShiftDev (n r : ℕ) (p : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 (r - 1), (k : ℝ) ^ p) +
    (∑ j ∈ Finset.Icc 1 (n - 1 - r), (j : ℝ) ^ p)

private lemma sum_Icc_abs_sub_rpow_eq_tailShiftDev {n r : ℕ} (hr : r ∈ Finset.Icc 1 (n - 1))
    {p : ℝ} (hp : 0 < p) :
    ∑ y ∈ Finset.Icc 1 (n - 1), |(r : ℝ) - (y : ℝ)| ^ p = tailShiftDev n r p := by
  rw [Finset.mem_Icc] at hr
  have hpart : Finset.Icc 1 (n - 1) =
      Finset.Icc 1 (r - 1) ∪ insert r (Finset.Icc (r + 1) (n - 1)) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hdisj1 : Disjoint (Finset.Icc 1 (r - 1)) (insert r (Finset.Icc (r + 1) (n - 1))) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_insert, Finset.mem_Icc] at hy1 hy2
    omega
  have hnot : r ∉ Finset.Icc (r + 1) (n - 1) := by
    rw [Finset.mem_Icc]
    omega
  have hlow : ∑ y ∈ Finset.Icc 1 (r - 1), |(r : ℝ) - (y : ℝ)| ^ p =
      ∑ k ∈ Finset.Icc 1 (r - 1), (k : ℝ) ^ p := by
    refine Finset.sum_bij (fun y _ ↦ r - y)
      (fun y hy ↦ by rw [Finset.mem_Icc] at hy ⊢; omega)
      (fun y₁ hy₁ y₂ hy₂ h ↦ by rw [Finset.mem_Icc] at hy₁ hy₂; omega)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        exact ⟨r - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun y hy ↦ by
        rw [Finset.mem_Icc] at hy
        rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))),
          ← Nat.cast_sub (by omega : y ≤ r)])
  have hhigh : ∑ y ∈ Finset.Icc (r + 1) (n - 1), |(r : ℝ) - (y : ℝ)| ^ p =
      ∑ j ∈ Finset.Icc 1 (n - 1 - r), (j : ℝ) ^ p := by
    refine Finset.sum_bij (fun y _ ↦ y - r)
      (fun y hy ↦ by rw [Finset.mem_Icc] at hy ⊢; omega)
      (fun y₁ hy₁ y₂ hy₂ h ↦ by rw [Finset.mem_Icc] at hy₁ hy₂; omega)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact ⟨r + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun y hy ↦ by
        rw [Finset.mem_Icc] at hy
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))),
          ← Nat.cast_sub (by omega : r ≤ y)])
  rw [hpart, Finset.sum_union hdisj1, Finset.sum_insert hnot, hlow, hhigh,
    sub_self, abs_zero, Real.zero_rpow hp.ne', zero_add, tailShiftDev]

private lemma pairPowerDeviation_of_image_eq_Icc {n : ℕ} {S : Fin n → ℕ}
    (himg : Finset.univ.image S = Finset.Icc 1 (n - 1)) {r : ℕ}
    (hr : r ∈ Finset.Icc 1 (n - 1))
    (hfib_r : (Finset.univ.filter fun i : Fin n ↦ S i = r).card = 2)
    (hfib_other : ∀ d ∈ Finset.Icc 1 (n - 1), d ≠ r →
      (Finset.univ.filter fun i : Fin n ↦ S i = d).card = 1)
    {p : ℝ} (hp : 0 < p) :
    pairPowerDeviation p S = baseSeqDev n p + tailShiftDev n r p := by
  let I := Finset.Icc 1 (n - 1)
  have hS_mem : ∀ k : Fin n, S k ∈ I := fun k ↦ by
    have hk := Finset.mem_image_of_mem S (Finset.mem_univ k)
    rw [himg] at hk
    exact hk
  let m : ℕ → ℝ := fun x ↦ ((Finset.univ.filter fun i : Fin n ↦ S i = x).card : ℝ)
  have hm : ∀ x ∈ I, m x = 1 + if x = r then 1 else 0 := fun x hx ↦ by
    by_cases hxr : x = r
    · simp [m, hxr, hfib_r]
      norm_num
    · simp [m, hfib_other x hx hxr, hxr]
  have htwo := two_mul_pairPowerDeviation_eq_sum_pairs hp S
  have hfib_sum : ∑ i : Fin n, ∑ j : Fin n, |(S i : ℝ) - (S j : ℝ)| ^ p =
      ∑ x ∈ I, ∑ y ∈ I, m x * m y * |(x : ℝ) - (y : ℝ)| ^ p := by
    have hinner : ∀ i : Fin n, ∑ j : Fin n, |(S i : ℝ) - (S j : ℝ)| ^ p =
        ∑ y ∈ I, m y * |(S i : ℝ) - (y : ℝ)| ^ p := fun i ↦ by
      rw [← Finset.sum_fiberwise_of_maps_to (g := S) (t := I) fun j _ ↦ hS_mem j]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
        Finset.sum_const, nsmul_eq_mul]
    simp_rw [hinner]
    rw [← Finset.sum_fiberwise_of_maps_to (g := S) (t := I) fun i _ ↦ hS_mem i]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hconst : ∑ i ∈ Finset.univ.filter (fun i ↦ S i = x),
          ∑ y ∈ I, m y * |(S i : ℝ) - (y : ℝ)| ^ p =
        m x * ∑ y ∈ I, m y * |(x : ℝ) - (y : ℝ)| ^ p := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hconst, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hexpand : ∑ x ∈ I, ∑ y ∈ I, m x * m y * |(x : ℝ) - (y : ℝ)| ^ p =
      (∑ x ∈ I, ∑ y ∈ I, |(x : ℝ) - (y : ℝ)| ^ p) +
        (∑ x ∈ I, ∑ y ∈ I, (if x = r then (1 : ℝ) else 0) * |(x : ℝ) - (y : ℝ)| ^ p) +
        (∑ x ∈ I, ∑ y ∈ I, (if y = r then (1 : ℝ) else 0) * |(x : ℝ) - (y : ℝ)| ^ p) := by
    have hpt : ∀ x ∈ I, ∀ y ∈ I, m x * m y * |(x : ℝ) - (y : ℝ)| ^ p =
        |(x : ℝ) - (y : ℝ)| ^ p +
          (if x = r then (1 : ℝ) else 0) * |(x : ℝ) - (y : ℝ)| ^ p +
          (if y = r then (1 : ℝ) else 0) * |(x : ℝ) - (y : ℝ)| ^ p := fun x hx y hy ↦ by
      rw [hm x hx, hm y hy]
      by_cases hxr : x = r <;> by_cases hyr : y = r
      · rw [hxr, hyr]; simp [sub_self, abs_zero, Real.zero_rpow hp.ne']
      · simp [hxr, hyr]; ring
      · simp [hxr, hyr]; ring
      · simp [hxr, hyr]
    rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hpt x hx y hy]
    simp_rw [Finset.sum_add_distrib]
  have hr_sum1 : ∑ x ∈ I, ∑ y ∈ I, (if x = r then (1 : ℝ) else 0) * |(x : ℝ) - (y : ℝ)| ^ p =
      ∑ y ∈ I, |(r : ℝ) - (y : ℝ)| ^ p := by
    have hrow : ∀ x ∈ I, (∑ y ∈ I, (if x = r then (1 : ℝ) else 0) * |(x : ℝ) - (y : ℝ)| ^ p) =
        if x = r then ∑ y ∈ I, |(r : ℝ) - (y : ℝ)| ^ p else 0 := fun x _ ↦ by
      split_ifs with hxr
      · rw [hxr]; simp
      · simp
    rw [Finset.sum_congr rfl hrow, Finset.sum_ite_eq']
    split_ifs
    · rfl
    · contradiction
  have hr_sum2 : ∑ x ∈ I, ∑ y ∈ I, (if y = r then (1 : ℝ) else 0) * |(x : ℝ) - (y : ℝ)| ^ p =
      ∑ y ∈ I, |(r : ℝ) - (y : ℝ)| ^ p := by
    rw [Finset.sum_comm]
    have hcol : ∀ y ∈ I, (∑ x ∈ I, (if y = r then (1 : ℝ) else 0) * |(x : ℝ) - (y : ℝ)| ^ p) =
        if y = r then ∑ x ∈ I, |(r : ℝ) - (x : ℝ)| ^ p else 0 := fun y _ ↦ by
      split_ifs with hyr
      · rw [hyr]; simp_rw [one_mul, abs_sub_comm _ (r : ℝ)]
      · simp
    rw [Finset.sum_congr rfl hcol, Finset.sum_ite_eq']
    split_ifs
    · rfl
    · contradiction
  rw [hfib_sum, hexpand, hr_sum1, hr_sum2, sum_Icc_abs_sub_rpow_eq_tailShiftDev hr hp] at htwo
  rw [baseSeqDev]
  linarith

private lemma tailShiftDev_le_and_eq_iff {n r : ℕ} (hn : 4 ≤ n) (hr : r ∈ Finset.Icc 1 (n - 1))
    {p : ℝ} (hp : 0 < p) :
    tailShiftDev n r p ≤ ∑ k ∈ Finset.Icc 1 (n - 2), (k : ℝ) ^ p ∧
      (tailShiftDev n r p = ∑ k ∈ Finset.Icc 1 (n - 2), (k : ℝ) ^ p ↔ r = 1 ∨ r = n - 1) := by
  rw [Finset.mem_Icc] at hr
  rcases (show r = 1 ∨ r = n - 1 ∨ (1 < r ∧ r < n - 1) by omega) with
    rfl | rfl | ⟨hr1, hrn⟩
  · have hsub : n - 1 - 1 = n - 2 := by omega
    simp [tailShiftDev, hsub]
  · have hsub : n - 1 - 1 = n - 2 := by omega
    simp [tailShiftDev, hsub]
  · have hlt := sum_Icc_rpow_add_sum_Icc_rpow_lt (a := r - 1) (b := n - 1 - r)
      (by omega) (by omega) hp
    rw [show (r - 1) + (n - 1 - r) = n - 2 by omega] at hlt
    change tailShiftDev n r p < ∑ k ∈ Finset.Icc 1 (n - 2), (k : ℝ) ^ p at hlt
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun hor ↦ by omega⟩⟩

private def canonOneSeq (n : ℕ) : Fin n → ℕ :=
  fun i ↦ if i.val = 0 then 1 else i.val

private lemma hasRangeInOneTo_canonOneSeq {n : ℕ} (hn : 2 ≤ n) :
    HasRangeInOneTo n (canonOneSeq n) := fun i ↦ by
  by_cases hi : i.val = 0 <;> simp [canonOneSeq, hi] <;> omega

private lemma image_canonOneSeq {n : ℕ} (hn : 2 ≤ n) :
    Finset.univ.image (canonOneSeq n) = Finset.Icc 1 (n - 1) := by
  ext d
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val = 0 <;> simp [canonOneSeq, hi] <;> omega
  · rintro ⟨hd1, hd2⟩
    refine ⟨⟨d, by omega⟩, ?_⟩
    simp [canonOneSeq, show d ≠ 0 by omega]

private lemma card_filter_canonOneSeq_one {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ canonOneSeq n i = 1).card = 2 := by
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ canonOneSeq n i = 1) =
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    by_cases hi : i.val = 0 <;> simp [canonOneSeq, hi]
  rw [hfilt, Finset.card_pair]
  intro h
  have := congrArg Fin.val h
  dsimp at this
  omega

private lemma pairPowerDeviation_canonOneSeq {n : ℕ} (hn : 4 ≤ n) {p : ℝ} (hp : 0 < p) :
    pairPowerDeviation p (canonOneSeq n) =
      baseSeqDev n p + ∑ k ∈ Finset.Icc 1 (n - 2), (k : ℝ) ^ p := by
  obtain ⟨r, hr, hfib_r, hfib_other⟩ :=
    existsUnique_repeated_of_image_eq_Icc (by omega) (image_canonOneSeq (by omega : 2 ≤ n))
  have hr1 : r = 1 := by
    by_contra hne
    have := hfib_other 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (Ne.symm hne)
    have h2 := card_filter_canonOneSeq_one (by omega : 2 ≤ n)
    omega
  rw [hr1] at hr hfib_r hfib_other
  have hval := pairPowerDeviation_of_image_eq_Icc
    (image_canonOneSeq (by omega : 2 ≤ n)) hr hfib_r hfib_other hp
  have htail := (tailShiftDev_le_and_eq_iff hn hr hp).2.mpr (Or.inl rfl)
  rw [hval, htail]

private lemma pairPowerDeviation_le_canonOneSeq_of_image_eq_Icc {n : ℕ} (hn : 4 ≤ n)
    {S : Fin n → ℕ} (himg : Finset.univ.image S = Finset.Icc 1 (n - 1))
    {p : ℝ} (hp : 0 < p) :
    pairPowerDeviation p S ≤ pairPowerDeviation p (canonOneSeq n) ∧
      (pairPowerDeviation p S = pairPowerDeviation p (canonOneSeq n) ↔
        (Finset.univ.filter fun i : Fin n ↦ S i = 1).card = 2 ∨
          (Finset.univ.filter fun i : Fin n ↦ S i = n - 1).card = 2) := by
  obtain ⟨r, hr, hfib_r, hfib_other⟩ := existsUnique_repeated_of_image_eq_Icc (by omega) himg
  have hS := pairPowerDeviation_of_image_eq_Icc himg hr hfib_r hfib_other hp
  have hC := pairPowerDeviation_canonOneSeq hn hp
  obtain ⟨hle, heq_iff⟩ := tailShiftDev_le_and_eq_iff hn hr hp
  refine ⟨by linarith, ?_⟩
  have hiff1 : pairPowerDeviation p S = pairPowerDeviation p (canonOneSeq n) ↔ r = 1 ∨ r = n - 1 :=
    ⟨fun h ↦ heq_iff.mp (by linarith), fun hor ↦ by linarith [heq_iff.mpr hor]⟩
  rw [hiff1]
  refine ⟨fun hor ↦ hor.elim (fun h ↦ Or.inl (h ▸ hfib_r)) (fun h ↦ Or.inr (h ▸ hfib_r)), ?_⟩
  rintro (h1 | hn1) <;> by_contra hne
  · have hne1 : r ≠ 1 := fun h ↦ hne (Or.inl h)
    have := hfib_other 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hne1.symm
    omega
  · have hnen : r ≠ n - 1 := fun h ↦ hne (Or.inr h)
    have := hfib_other (n - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnen.symm
    omega

private lemma abs_sub_le_sub_two_of_range {n a b : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a ∧ a ≤ n - 1)
    (hb : 1 ≤ b ∧ b ≤ n - 1) :
    |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) - 2 := by
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha.1
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb.1
  have ha2 : (a : ℝ) ≤ (n : ℝ) - 1 := by
    have := (Nat.cast_le (α := ℝ)).mpr ha.2
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
  have hb2 : (b : ℝ) ≤ (n : ℝ) - 1 := by
    have := (Nat.cast_le (α := ℝ)).mpr hb.2
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma eq_endpoints_of_abs_sub_eq_sub_two {n a b : ℕ} (hn : 2 ≤ n)
    (ha : 1 ≤ a ∧ a ≤ n - 1) (hb : 1 ≤ b ∧ b ≤ n - 1)
    (heq : |(a : ℝ) - (b : ℝ)| = (n : ℝ) - 2) :
    (a = 1 ∧ b = n - 1) ∨ (a = n - 1 ∧ b = 1) := by
  rcases le_total a b with hab | hba
  · have h1 : (b : ℝ) - (a : ℝ) = (n : ℝ) - 2 := by
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab))] at heq
    have hnat : ((b - a : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hab, Nat.cast_sub hn, Nat.cast_ofNat]
      exact h1
    rw [Nat.cast_inj] at hnat
    left
    omega
  · have h1 : (a : ℝ) - (b : ℝ) = (n : ℝ) - 2 := by
      rwa [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hba))] at heq
    have hnat : ((a - b : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hba, Nat.cast_sub hn, Nat.cast_ofNat]
      exact h1
    rw [Nat.cast_inj] at hnat
    right
    omega

private lemma card_diffPairs_canonOneSeq_lt {n : ℕ} (hn : 4 ≤ n) {p : ℝ} (hp : 0 < p) :
    ((n : ℝ) ^ 2 - (n : ℝ) - 2) / 2 < pairPowerDeviation p (canonOneSeq n) := by
  classical
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let vlast : Fin n := ⟨n - 1, by omega⟩
  have hv₀₁ : v₀ ≠ v₁ := by simp [v₀, v₁, Fin.ext_iff]
  let s : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun a b ↦ decide (canonOneSeq n a ≠ canonOneSeq n b),
      fun _ _ ↦ by simp [ne_comm]⟩ e = true
  have hs_eq : s = (⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v₀, v₁) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [s, Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_edgeFinset,
        Sym2.lift_mk, decide_eq_true_eq, ne_eq]
      constructor
      · rintro ⟨huv, hne⟩
        refine ⟨fun heq ↦ hne ?_, huv⟩
        rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [hu, hv]; simp [v₀, v₁, canonOneSeq]
        · rw [hu, hv]; simp [v₀, v₁, canonOneSeq]
      · rintro ⟨heq, huv⟩
        refine ⟨huv, fun hSuv ↦ heq ?_⟩
        have hmem_pair : ∀ x : Fin n, canonOneSeq n x = 1 → x = v₀ ∨ x = v₁ := fun x hx ↦ by
          by_cases hx0 : x.val = 0
          · left; exact Fin.ext hx0
          · right
            have hx_eq : canonOneSeq n x = x.val := by simp [canonOneSeq, hx0]
            exact Fin.ext (hx_eq.symm.trans hx)
        have h1 : canonOneSeq n u = 1 := by
          by_cases hu0 : u.val = 0
          · simp [canonOneSeq, hu0]
          · by_cases hv0 : v.val = 0
            · rw [hSuv]; simp [canonOneSeq, hv0]
            · exfalso; apply huv; apply Fin.ext
              have hSu : canonOneSeq n u = u.val := by simp [canonOneSeq, hu0]
              have hSv : canonOneSeq n v = v.val := by simp [canonOneSeq, hv0]
              exact hSu.symm.trans (hSuv.trans hSv)
        rcases hmem_pair u h1 with hu | hu <;>
          rcases hmem_pair v (hSuv.symm.trans h1) with hv | hv
        · rw [hu, hv] at huv; exact absurd rfl huv
        · rw [hu, hv]
        · rw [hu, hv, Sym2.eq_swap]
        · rw [hu, hv] at huv; exact absurd rfl huv
  have hs_card : #s = n.choose 2 - 1 := by
    have hmem : s(v₀, v₁) ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset :=
      (⊤ : SimpleGraph (Fin n)).mem_edgeFinset.mpr hv₀₁
    rw [hs_eq, Finset.card_erase_of_mem hmem, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hgap : 2 ≤ |(canonOneSeq n v₀ : ℝ) - (canonOneSeq n vlast : ℝ)| := by
    have hv₀_val : canonOneSeq n v₀ = 1 := by simp [v₀, canonOneSeq]
    have hvlast_val : canonOneSeq n vlast = n - 1 := by
      simp [vlast, canonOneSeq, show n - 1 ≠ 0 by omega]
    rw [hv₀_val, hvlast_val, abs_sub_comm,
      abs_of_nonneg (by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; linarith),
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith
  have hlt := card_distinct_pairs_lt_pairPowerDeviation hp (canonOneSeq n) hgap
  change (#s : ℝ) < pairPowerDeviation p (canonOneSeq n) at hlt
  rwa [hs_card, cast_choose_two_sub hn (by decide : 1 ≤ 2), Nat.cast_one,
    show 2 * (1 : ℝ) = 2 by norm_num] at hlt

end SequenceHelpers

/-! ### Binary-Gap Integer Sequences -/

section BinarySequence

private lemma pairPowerDeviation_lt_canonOneSeq_of_not_image_eq_Icc_bin {n : ℕ} (hn : 4 ≤ n)
    {S : Fin n → ℕ} (hS : HasRangeInOneTo n S)
    (hne : Finset.univ.image S ≠ Finset.Icc 1 (n - 1)) :
    let p : ℝ := Real.logb ((n : ℝ) - 2)
      ((((n.choose 2 : ℕ) : ℝ) - 1) / (((n.choose 2 : ℕ) : ℝ) - 2))
    pairPowerDeviation p S < pairPowerDeviation p (canonOneSeq n) := by
  intro p
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hch_eq : ((n.choose 2 : ℕ) : ℝ) = ((n : ℝ) ^ 2 - (n : ℝ)) / 2 := by
    simpa using cast_choose_two_sub hn (by decide : 0 ≤ 2)
  have hch_ge6 : (6 : ℝ) ≤ (n.choose 2 : ℝ) := by rw [hch_eq]; nlinarith
  have hp0 : 0 < p := Real.logb_pos (by linarith) (by rw [lt_div_iff₀ (by linarith)]; linarith)
  have hsub : Finset.univ.image S ⊆ Finset.Icc 1 (n - 1) := fun d hd ↦ by
    rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
    exact Finset.mem_Icc.mpr (hS i)
  have himg_lt : (Finset.univ.image S).card < (Finset.Icc 1 (n - 1)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  have hIcard : (Finset.Icc 1 (n - 1)).card = n - 1 := by
    rw [Nat.card_Icc]
    omega
  rw [hIcard] at himg_lt
  have hS_le := pairPowerDeviation_le_sub_two_mul_rpow_of_card_image_le hp0
    (by linarith : (0 : ℝ) ≤ (n : ℝ) - 2) S (by simp [hn])
    (by simp only [Fintype.card_fin]; omega)
    (fun i j ↦ abs_sub_le_sub_two_of_range (by omega) (hS i) (hS j))
  rw [Fintype.card_fin, cast_choose_two_sub hn le_rfl] at hS_le
  have hrpow : ((n : ℝ) - 2) ^ p =
      (((n.choose 2 : ℕ) : ℝ) - 1) / (((n.choose 2 : ℕ) : ℝ) - 2) :=
    Real.rpow_logb (by linarith) (by linarith) (div_pos (by linarith) (by linarith))
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ 2 - (n : ℝ) - 4 := by nlinarith
  have hratio_eq : (((n.choose 2 : ℕ) : ℝ) - 1) / (((n.choose 2 : ℕ) : ℝ) - 2) =
      ((n : ℝ) ^ 2 - (n : ℝ) - 2) / ((n : ℝ) ^ 2 - (n : ℝ) - 4) := by
    rw [hch_eq]
    field_simp
    ring
  have hmid : (((n : ℝ) ^ 2 - (n : ℝ) - 2 * ((2 : ℕ) : ℝ)) / 2) * ((n : ℝ) - 2) ^ p =
      ((n : ℝ) ^ 2 - (n : ℝ) - 2) / 2 := by
    rw [hrpow, hratio_eq]
    norm_num
    rw [div_mul_div_comm, mul_comm (((n : ℝ) ^ 2 - (n : ℝ) - 4)),
      mul_div_mul_right _ _ hden_pos.ne']
  have hC := card_diffPairs_canonOneSeq_lt hn hp0
  linarith

/-- Counterexample at `n = 4` to the converse of the binary-gap integer sequence theorem:
at `p = Real.logb 2 (5 / 4)`, `S = ![1, 2, 2, 3]` has range in `{1, 2, 3}` and attains full image
`{1, 2, 3}`, yet achieves strictly smaller pair power deviation (`21 / 4`) than `![1, 2, 3, 3]`
(`11 / 2`). -/
theorem cor_se_bin_converse_counterexample :
    let p : ℝ := Real.logb 2 (5 / 4)
    let S : Fin 4 → ℕ := ![1, 2, 2, 3]
    HasRangeInOneTo 4 S ∧
      Finset.univ.image S = Finset.Icc 1 3 ∧
      HasRangeInOneTo 4 ![1, 2, 3, 3] ∧
      pairPowerDeviation p S < pairPowerDeviation p ![1, 2, 3, 3] := by
  intro p S
  have hp : 0 < p := Real.logb_pos (by norm_num) (by norm_num)
  have hrpow : (2 : ℝ) ^ p = 5 / 4 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hS_range : HasRangeInOneTo 4 S := by intro i; fin_cases i <;> decide
  have hT_range : HasRangeInOneTo 4 ![1, 2, 3, 3] := by intro i; fin_cases i <;> decide
  have hS_img : Finset.univ.image S = Finset.Icc 1 3 := by decide
  have hS_val : pairPowerDeviation p S = 21 / 4 := by
    rw [pairPowerDeviation_fin4 hp S]
    simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num [Real.one_rpow, Real.zero_rpow hp.ne', hrpow]
  have hT_val : pairPowerDeviation p ![1, 2, 3, 3] = 11 / 2 := by
    rw [pairPowerDeviation_fin4 hp ![1, 2, 3, 3]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num [Real.one_rpow, Real.zero_rpow hp.ne', hrpow]
  exact ⟨hS_range, hS_img, hT_range, by linarith⟩

/-- Forward necessity for the binary-gap integer sequence theorem: at
`p = Real.logb (n - 2) ((n.choose 2 - 1) / (n.choose 2 - 2))` (`n ≥ 4`), any maximizer `S` with
values in `{1, ..., n - 1}` attains the entire set `{1, ..., n - 1}` as its image. -/
theorem cor_se_bin_only_if {n : ℕ} (hn : 4 ≤ n) (S : Fin n → ℕ) (hS : HasRangeInOneTo n S)
    (hmax : ∀ T : Fin n → ℕ, HasRangeInOneTo n T →
      pairPowerDeviation (Real.logb ((n : ℝ) - 2)
        ((((n.choose 2 : ℕ) : ℝ) - 1) / (((n.choose 2 : ℕ) : ℝ) - 2))) T ≤
      pairPowerDeviation (Real.logb ((n : ℝ) - 2)
        ((((n.choose 2 : ℕ) : ℝ) - 1) / (((n.choose 2 : ℕ) : ℝ) - 2))) S) :
    Finset.univ.image S = Finset.Icc 1 (n - 1) := by
  by_contra hne
  have hlt := pairPowerDeviation_lt_canonOneSeq_of_not_image_eq_Icc_bin hn hS hne
  have hle := hmax (canonOneSeq n) (hasRangeInOneTo_canonOneSeq (by omega))
  linarith

/-- Sharp repaired equivalence for the binary-gap integer sequence theorem: at
`p = Real.logb (n - 2) ((n.choose 2 - 1) / (n.choose 2 - 2))` (`n ≥ 4`), `S` with values in
`{1, ..., n - 1}` maximizes `pairPowerDeviation p` if and only if its image is `{1, ..., n - 1}`
and either `1` or `n - 1` occurs twice. -/
theorem cor_se_bin_iff {n : ℕ} (hn : 4 ≤ n) (S : Fin n → ℕ) (hS : HasRangeInOneTo n S) :
    let p : ℝ := Real.logb ((n : ℝ) - 2)
      ((((n.choose 2 : ℕ) : ℝ) - 1) / (((n.choose 2 : ℕ) : ℝ) - 2))
    (∀ T : Fin n → ℕ, HasRangeInOneTo n T → pairPowerDeviation p T ≤ pairPowerDeviation p S) ↔
      Finset.univ.image S = Finset.Icc 1 (n - 1) ∧
        ((Finset.univ.filter fun i : Fin n ↦ S i = 1).card = 2 ∨
          (Finset.univ.filter fun i : Fin n ↦ S i = n - 1).card = 2) := by
  intro p
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hch_eq : ((n.choose 2 : ℕ) : ℝ) = ((n : ℝ) ^ 2 - (n : ℝ)) / 2 := by
    simpa using cast_choose_two_sub hn (by decide : 0 ≤ 2)
  have hch_real : (6 : ℝ) ≤ (n.choose 2 : ℝ) := by rw [hch_eq]; nlinarith
  have hp0 : 0 < p := Real.logb_pos (by linarith) (by rw [lt_div_iff₀ (by linarith)]; linarith)
  constructor
  · intro hmax
    have himg := cor_se_bin_only_if hn S hS hmax
    refine ⟨himg, ?_⟩
    obtain ⟨hle, heq_iff⟩ := pairPowerDeviation_le_canonOneSeq_of_image_eq_Icc hn himg hp0
    have hge := hmax (canonOneSeq n) (hasRangeInOneTo_canonOneSeq (by omega))
    exact heq_iff.mp (le_antisymm hle hge)
  · rintro ⟨himg, hrep⟩ T hT
    obtain ⟨_, heq_iff⟩ := pairPowerDeviation_le_canonOneSeq_of_image_eq_Icc hn himg hp0
    rw [heq_iff.mpr hrep]
    by_cases hTimg : Finset.univ.image T = Finset.Icc 1 (n - 1)
    · exact (pairPowerDeviation_le_canonOneSeq_of_image_eq_Icc hn hTimg hp0).1
    · exact (pairPowerDeviation_lt_canonOneSeq_of_not_image_eq_Icc_bin hn hT hTimg).le

/-- Non-vacuity witness on `Fin 4`: at `p = Real.logb 2 (5 / 4)`, `![1, 1, 2, 3]` belongs to
`HasRangeInOneTo 4`, maximizes `pairPowerDeviation p` among all `HasRangeInOneTo 4` sequences, and
strictly exceeds `![1, 2, 2, 3]`. -/
theorem cor_se_bin_witness_fin_four :
    let p : ℝ := Real.logb 2 (5 / 4)
    let S : Fin 4 → ℕ := ![1, 1, 2, 3]
    Nontrivial (Fin 4) ∧
      0 < p ∧
      HasRangeInOneTo 4 S ∧
      (∀ T : Fin 4 → ℕ, HasRangeInOneTo 4 T →
        pairPowerDeviation p T ≤ pairPowerDeviation p S) ∧
      pairPowerDeviation p ![1, 2, 2, 3] < pairPowerDeviation p S := by
  intro p S
  have hp0 : 0 < p := Real.logb_pos (by norm_num) (by norm_num)
  have hS_range : HasRangeInOneTo 4 S := by intro i; fin_cases i <;> decide
  have hS_img : Finset.univ.image S = Finset.Icc 1 3 := by decide
  have hS_cnt1 : (Finset.univ.filter fun i : Fin 4 ↦ S i = 1).card = 2 := by decide
  have hp_eq : p = Real.logb ((4 : ℝ) - 2)
      (((((4 : ℕ).choose 2 : ℕ) : ℝ) - 1) / ((((4 : ℕ).choose 2 : ℕ) : ℝ) - 2)) := by
    dsimp [p]
    norm_num [Nat.choose_two_right]
  have hmax : ∀ T : Fin 4 → ℕ, HasRangeInOneTo 4 T →
      pairPowerDeviation p T ≤ pairPowerDeviation p S := by
    rw [hp_eq]
    exact (cor_se_bin_iff (by omega : 4 ≤ 4) S hS_range).mpr ⟨hS_img, Or.inl hS_cnt1⟩
  have hce := cor_se_bin_converse_counterexample
  have hstrict : pairPowerDeviation p ![1, 2, 2, 3] < pairPowerDeviation p S :=
    hce.2.2.2.trans_le (hmax ![1, 2, 3, 3] hce.2.2.1)
  exact ⟨inferInstance, hp0, hS_range, hmax, hstrict⟩

end BinarySequence

/-! ### Exponent Monotonicity Remark -/

section ExponentMonotonicity

/-- For `n ≥ 4`, `x ↦ Real.logb ((n : ℝ) - 2) ((x + 1) / x)` is strictly antitone on
`Set.Ici (1 : ℝ)`. -/
theorem strictAntiOn_logb_add_one_div {n : ℕ} (hn : 4 ≤ n) :
    StrictAntiOn (fun x : ℝ ↦ Real.logb ((n : ℝ) - 2) ((x + 1) / x)) (Set.Ici (1 : ℝ)) := by
  intro x hx y hy hxy
  have hx1 : (1 : ℝ) ≤ x := hx
  have hy1 : (1 : ℝ) ≤ y := hy
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hb_gt1 : (1 : ℝ) < (n : ℝ) - 2 := by linarith
  have hdiv_lt : (y + 1) / y < (x + 1) / x := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hy_pos : 0 < (y + 1) / y := div_pos (by linarith) (by linarith)
  exact Real.logb_lt_logb hb_gt1 hy_pos hdiv_lt

/-- For `n ≥ 4`, the binary-gap exponent is strictly smaller than the linear-gap exponent:
`Real.logb (n - 2) ((n.choose 2 - 1) / (n.choose 2 - 2)) < Real.logb (n - 2) ((n - 1) / (n - 2))`.
-/
theorem logb_bin_lt_logb_lin {n : ℕ} (hn : 4 ≤ n) :
    Real.logb ((n : ℝ) - 2) ((((n.choose 2 : ℕ) : ℝ) - 1) / (((n.choose 2 : ℕ) : ℝ) - 2)) <
      Real.logb ((n : ℝ) - 2) (((n : ℝ) - 1) / ((n : ℝ) - 2)) := by
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hch_eq : ((n.choose 2 : ℕ) : ℝ) = ((n : ℝ) ^ 2 - (n : ℝ)) / 2 := by
    simpa using cast_choose_two_sub hn (by decide : 0 ≤ 2)
  let x : ℝ := (n : ℝ) - 2
  let y : ℝ := ((n.choose 2 : ℕ) : ℝ) - 2
  have hx_mem : x ∈ Set.Ici (1 : ℝ) := by
    rw [Set.mem_Ici]
    dsimp [x]
    linarith
  have hxy : x < y := by
    have hsq : (4 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hn_real (by linarith)
    dsimp [x, y]
    rw [hch_eq]
    linarith
  have hy_mem : y ∈ Set.Ici (1 : ℝ) := le_trans hx_mem hxy.le
  have hx_num : x + 1 = (n : ℝ) - 1 := by dsimp [x]; ring
  have hy_num : y + 1 = ((n.choose 2 : ℕ) : ℝ) - 1 := by dsimp [y]; ring
  simpa only [x, y, hx_num, hy_num] using strictAntiOn_logb_add_one_div hn hx_mem hy_mem hxy

end ExponentMonotonicity

/-! ### Linear-Gap Integer Sequences -/

section LinearSequence

private lemma pairPowerDeviation_update_sub {n : ℕ} {p : ℝ} (hp : 0 < p) (S : Fin n → ℕ)
    (i₀ : Fin n) (b : ℕ) :
    pairPowerDeviation p (Function.update S i₀ b) - pairPowerDeviation p S =
      (∑ j ∈ Finset.univ.erase i₀, |(b : ℝ) - (S j : ℝ)| ^ p) -
        (∑ j ∈ Finset.univ.erase i₀, |(S i₀ : ℝ) - (S j : ℝ)| ^ p) := by
  let splitSum : (Fin n → ℕ) → ℝ := fun f ↦
    2 * (∑ j ∈ Finset.univ.erase i₀, |(f i₀ : ℝ) - (f j : ℝ)| ^ p) +
      ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.univ.erase i₀, |(f i : ℝ) - (f j : ℝ)| ^ p
  have hsplit : ∀ f : Fin n → ℕ, 2 * pairPowerDeviation p f = splitSum f := fun f ↦ by
    rw [two_mul_pairPowerDeviation_eq_sum_pairs hp f,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrow : ∑ j : Fin n, |(f i₀ : ℝ) - (f j : ℝ)| ^ p =
        ∑ j ∈ Finset.univ.erase i₀, |(f i₀ : ℝ) - (f j : ℝ)| ^ p := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        sub_self, abs_zero, Real.zero_rpow hp.ne', zero_add]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin n, |(f i : ℝ) - (f j : ℝ)| ^ p =
        (∑ j ∈ Finset.univ.erase i₀, |(f i₀ : ℝ) - (f j : ℝ)| ^ p) +
          ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.univ.erase i₀,
            |(f i : ℝ) - (f j : ℝ)| ^ p := by
      have hterm : ∀ i ∈ Finset.univ.erase i₀, (∑ j : Fin n, |(f i : ℝ) - (f j : ℝ)| ^ p) =
          |(f i₀ : ℝ) - (f i : ℝ)| ^ p +
            ∑ j ∈ Finset.univ.erase i₀, |(f i : ℝ) - (f j : ℝ)| ^ p := fun i _ ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), abs_sub_comm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    rw [hrow, hrest]
    dsimp only [splitSum]
    ring
  let S' := Function.update S i₀ b
  have hS'_ne : ∀ j ∈ Finset.univ.erase i₀, S' j = S j := fun j hj ↦
    Function.update_of_ne (Finset.mem_erase.mp hj).1 b S
  have h1 : ∑ j ∈ Finset.univ.erase i₀, |(S' i₀ : ℝ) - (S' j : ℝ)| ^ p =
      ∑ j ∈ Finset.univ.erase i₀, |(b : ℝ) - (S j : ℝ)| ^ p :=
    Finset.sum_congr rfl fun j hj ↦ by
      dsimp only [S']
      rw [Function.update_self, Function.update_of_ne (Finset.mem_erase.mp hj).1 b S]
  have h2 : ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.univ.erase i₀,
        |(S' i : ℝ) - (S' j : ℝ)| ^ p =
      ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.univ.erase i₀,
        |(S i : ℝ) - (S j : ℝ)| ^ p :=
    Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
      rw [hS'_ne i hi, hS'_ne j hj]
  have hs' := hsplit S'
  have hs := hsplit S
  dsimp only [splitSum] at hs' hs
  rw [h1, h2] at hs'
  linarith

private lemma pairPowerDeviation_fin4_two_ones_two_threes {S : Fin 4 → ℕ}
    (h1 : (Finset.univ.filter fun i : Fin 4 ↦ S i = 1).card = 2)
    (h3 : (Finset.univ.filter fun i : Fin 4 ↦ S i = 3).card = 2) :
    pairPowerDeviation (Real.logb 2 (3 / 2)) S = 6 := by
  let p : ℝ := Real.logb 2 (3 / 2)
  change pairPowerDeviation p S = 6
  have hp0 : 0 < p := Real.logb_pos (by norm_num) (by norm_num)
  let F₁ := Finset.univ.filter fun i : Fin 4 ↦ S i = 1
  let F₃ := Finset.univ.filter fun i : Fin 4 ↦ S i = 3
  have hdisj : Disjoint F₁ F₃ := Finset.disjoint_left.mpr fun i hi1 hi3 ↦ by
    have := (Finset.mem_filter.mp hi1).2
    have := (Finset.mem_filter.mp hi3).2
    omega
  have huniv : F₁ ∪ F₃ = Finset.univ :=
    Finset.eq_univ_of_card (F₁ ∪ F₃) (by rw [Finset.card_union_of_disjoint hdisj, h1, h3]; decide)
  have hmem : ∀ i : Fin 4, S i ∈ ({1, 3} : Finset ℕ) := fun i ↦ by
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ i) with hi1 | hi3
    · simp [(Finset.mem_filter.mp hi1).2]
    · simp [(Finset.mem_filter.mp hi3).2]
  rw [pairPowerDeviation_eq_sum_classes_of_subset hp0 S hmem]
  have hf1 : ({1, 3} : Finset ℕ).filter (fun y ↦ 1 < y) = {3} := by decide
  have hf3 : ({1, 3} : Finset ℕ).filter (fun y ↦ 3 < y) = ∅ := by decide
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), hf1, hf3, Finset.sum_singleton,
    Finset.sum_empty, add_zero, h1, h3]
  have hrpow : (2 : ℝ) ^ p = 3 / 2 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  norm_num [hrpow]

private lemma pairPowerDeviation_canonOneSeq_fin4_lin :
    pairPowerDeviation (Real.logb 2 (3 / 2)) (canonOneSeq 4) = 6 := by
  let p : ℝ := Real.logb 2 (3 / 2)
  change pairPowerDeviation p (canonOneSeq 4) = 6
  have hp : 0 < p := Real.logb_pos (by norm_num) (by norm_num)
  have hrpow : (2 : ℝ) ^ p = 3 / 2 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  rw [pairPowerDeviation_fin4 hp (canonOneSeq 4)]
  simp only [canonOneSeq]
  push_cast
  norm_num [Real.one_rpow, Real.zero_rpow hp.ne', hrpow]

private lemma pairPowerDeviation_two_ones_two_threes {n : ℕ} (hn4 : n = 4) {p : ℝ}
    {S : Fin n → ℕ}
    (h1 : (Finset.univ.filter fun i : Fin n ↦ S i = 1).card = 2)
    (h3 : (Finset.univ.filter fun i : Fin n ↦ S i = 3).card = 2)
    (hp : p = Real.logb 2 (3 / 2)) :
    pairPowerDeviation p S = 6 := by
  subst hn4
  rw [hp]
  exact pairPowerDeviation_fin4_two_ones_two_threes h1 h3

private lemma pairPowerDeviation_canonOneSeq_eq_six_of_eq_four {n : ℕ} (hn4 : n = 4) {p : ℝ}
    (hp : p = Real.logb 2 (3 / 2)) :
    pairPowerDeviation p (canonOneSeq n) = 6 := by
  subst hn4
  rw [hp]
  exact pairPowerDeviation_canonOneSeq_fin4_lin

private lemma exists_strictly_better_or_fin4_of_not_image_Icc_lin {n : ℕ} (hn : 4 ≤ n)
    {S : Fin n → ℕ} (hS : HasRangeInOneTo n S)
    (hne : Finset.univ.image S ≠ Finset.Icc 1 (n - 1)) :
    let p : ℝ := Real.logb ((n : ℝ) - 2) (((n : ℝ) - 1) / ((n : ℝ) - 2))
    (∃ T : Fin n → ℕ, HasRangeInOneTo n T ∧ pairPowerDeviation p S < pairPowerDeviation p T) ∨
      (n = 4 ∧ (Finset.univ.filter fun i : Fin n ↦ S i = 1).card = 2 ∧
        (Finset.univ.filter fun i : Fin n ↦ S i = 3).card = 2) := by
  intro p
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hp0 : 0 < p := Real.logb_pos (by linarith) (by rw [lt_div_iff₀ (by linarith)]; linarith)
  have hrpow : ((n : ℝ) - 2) ^ p = ((n : ℝ) - 1) / ((n : ℝ) - 2) :=
    Real.rpow_logb (by linarith) (by linarith) (div_pos (by linarith) (by linarith))
  have hsub : Finset.univ.image S ⊆ Finset.Icc 1 (n - 1) := fun d hd ↦ by
    rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
    exact Finset.mem_Icc.mpr (hS i)
  have hex_missing : ∃ b ∈ Finset.Icc 1 (n - 1), b ∉ Finset.univ.image S := by
    by_contra hno
    push Not at hno
    exact hne (Finset.Subset.antisymm hsub hno)
  rcases hex_missing with ⟨b, hb_Icc, hb_not⟩
  have hb_range : 1 ≤ b ∧ b ≤ n - 1 := Finset.mem_Icc.mp hb_Icc
  let img := Finset.univ.image S
  let fib : ℕ → Finset (Fin n) := fun d ↦ Finset.univ.filter fun i ↦ S i = d
  have himg_ne : img.Nonempty := ⟨S ⟨0, by omega⟩, Finset.mem_image_of_mem S (Finset.mem_univ _)⟩
  obtain ⟨c, hc_mem, hc_max⟩ := Finset.exists_max_image img (fun d ↦ (fib d).card) himg_ne
  have hc_range : 1 ≤ c ∧ c ≤ n - 1 := Finset.mem_Icc.mp (hsub hc_mem)
  have himg_lt : img.card < (Finset.Icc 1 (n - 1)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  have hIcard : (Finset.Icc 1 (n - 1)).card = n - 1 := by
    rw [Nat.card_Icc]
    omega
  rw [hIcard] at himg_lt
  have hsum_fib : ∑ d ∈ img, (fib d).card = n := by
    calc ∑ d ∈ img, (fib d).card = #(Finset.univ : Finset (Fin n)) :=
          (Finset.card_eq_sum_card_fiberwise fun i _ ↦
            Finset.mem_image_of_mem S (Finset.mem_univ i)).symm
      _ = n := by simp
  have hle_mul : n ≤ img.card * (fib c).card := by
    calc n = ∑ d ∈ img, (fib d).card := hsum_fib.symm
      _ ≤ ∑ _d ∈ img, (fib c).card := Finset.sum_le_sum fun d hd ↦ hc_max d hd
      _ = img.card * (fib c).card := by rw [Finset.sum_const, smul_eq_mul]
  have hmc_ge2 : 2 ≤ (fib c).card := by
    by_contra hlt
    have hmul1 : img.card * (fib c).card ≤ img.card * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (fib c).card)
  have hSi₀ : S i₀ = c := (Finset.mem_filter.mp hi₀).2
  let S' : Fin n → ℕ := Function.update S i₀ b
  have hS'_range : HasRangeInOneTo n S' := fun i ↦ by
    by_cases hi : i = i₀
    · rw [hi]; simp [S', hb_range]
    · simp [S', hi, hS i]
  let K : Finset (Fin n) := Finset.univ.filter fun j ↦ S j ≠ c
  let E : Finset (Fin n) := (fib c).erase i₀
  have hdisj_KE : Disjoint K E := Finset.disjoint_left.mpr fun j hjK hjE ↦
    (Finset.mem_filter.mp hjK).2 (Finset.mem_filter.mp (Finset.mem_erase.mp hjE).2).2
  have hunion_KE : K ∪ E = Finset.univ.erase i₀ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, K, E, fib]
    by_cases hjc : S j = c <;> by_cases hji : j = i₀ <;> simp [hjc, hji, hSi₀]
  have hE_card : E.card = (fib c).card - 1 := Finset.card_erase_of_mem hi₀
  have hKE_card : K.card + E.card = n - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj_KE, hunion_KE,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hdiff := pairPowerDeviation_update_sub hp0 S i₀ b
  rw [hSi₀] at hdiff
  have hS'_sum_ge : (n : ℝ) - 1 ≤ ∑ j ∈ Finset.univ.erase i₀, |(b : ℝ) - (S j : ℝ)| ^ p := by
    have hcard_er : ((Finset.univ.erase i₀).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    calc (n : ℝ) - 1 = ∑ _j ∈ Finset.univ.erase i₀, (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_er]
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, |(b : ℝ) - (S j : ℝ)| ^ p := by
          refine Finset.sum_le_sum fun j _ ↦ Real.one_le_rpow ?_ hp0.le
          have hne_bj : b ≠ S j := fun heq ↦
            hb_not (heq ▸ Finset.mem_image_of_mem S (Finset.mem_univ j))
          rcases lt_or_gt_of_ne hne_bj with hlt | hgt
          · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt))]
            have : (b : ℝ) + 1 ≤ (S j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            linarith
          · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
            have : (S j : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            linarith
  have hS_term_le : ∀ j ∈ K, |(c : ℝ) - (S j : ℝ)| ^ p ≤ ((n : ℝ) - 2) ^ p := fun j _ ↦
    Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le_sub_two_of_range (by omega) hc_range (hS j)) hp0.le
  have hS_sum_eq : ∑ j ∈ Finset.univ.erase i₀, |(c : ℝ) - (S j : ℝ)| ^ p =
      ∑ j ∈ K, |(c : ℝ) - (S j : ℝ)| ^ p := by
    rw [← hunion_KE, Finset.sum_union hdisj_KE]
    have hE0 : ∑ j ∈ E, |(c : ℝ) - (S j : ℝ)| ^ p = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [(Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2, sub_self, abs_zero,
        Real.zero_rpow hp0.ne']
    rw [hE0, add_zero]
  have hS_sum_le : ∑ j ∈ Finset.univ.erase i₀, |(c : ℝ) - (S j : ℝ)| ^ p ≤
      (K.card : ℝ) * (((n : ℝ) - 1) / ((n : ℝ) - 2)) := by
    rw [hS_sum_eq, ← hrpow]
    calc ∑ j ∈ K, |(c : ℝ) - (S j : ℝ)| ^ p
        ≤ ∑ _j ∈ K, ((n : ℝ) - 2) ^ p := Finset.sum_le_sum hS_term_le
      _ = (K.card : ℝ) * ((n : ℝ) - 2) ^ p := by rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hK_lt : K.card ≤ n - 3
  · left
    refine ⟨S', hS'_range, ?_⟩
    have hK_real : (K.card : ℝ) ≤ (n : ℝ) - 3 := by
      have := (Nat.cast_le (α := ℝ)).mpr hK_lt
      rwa [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat] at this
    have hratio_pos : 0 < ((n : ℝ) - 1) / ((n : ℝ) - 2) := div_pos (by linarith) (by linarith)
    have hstep : (K.card : ℝ) * (((n : ℝ) - 1) / ((n : ℝ) - 2)) < (n : ℝ) - 1 := by
      calc (K.card : ℝ) * (((n : ℝ) - 1) / ((n : ℝ) - 2))
          ≤ ((n : ℝ) - 3) * (((n : ℝ) - 1) / ((n : ℝ) - 2)) :=
            mul_le_mul_of_nonneg_right hK_real hratio_pos.le
        _ < ((n : ℝ) - 2) * (((n : ℝ) - 1) / ((n : ℝ) - 2)) :=
            mul_lt_mul_of_pos_right (by linarith) hratio_pos
        _ = (n : ℝ) - 1 := mul_div_cancel₀ _ (by linarith)
    linarith
  · have hK_eq : K.card = n - 2 := by omega
    have hmc_eq2 : (fib c).card = 2 := by omega
    by_cases hlt_S' : pairPowerDeviation p S < pairPowerDeviation p S'
    · exact Or.inl ⟨S', hS'_range, hlt_S'⟩
    · right
      have hK_real : (K.card : ℝ) = (n : ℝ) - 2 := by
        rw [hK_eq, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
      have hS_sum_eq_top : ∑ j ∈ K, |(c : ℝ) - (S j : ℝ)| ^ p =
          ∑ _j ∈ K, ((n : ℝ) - 2) ^ p := by
        have hsum_const : ∑ _j ∈ K, ((n : ℝ) - 2) ^ p = (n : ℝ) - 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, hrpow, hK_real, mul_div_cancel₀ _ (by linarith)]
        have hle_S' : pairPowerDeviation p (Function.update S i₀ b) ≤ pairPowerDeviation p S :=
          not_lt.mp hlt_S'
        have hle_sum : ∑ j ∈ K, |(c : ℝ) - (S j : ℝ)| ^ p ≤ ∑ _j ∈ K, ((n : ℝ) - 2) ^ p :=
          Finset.sum_le_sum hS_term_le
        linarith [hle_S', hsum_const, hle_sum, hdiff, hS'_sum_ge, hS_sum_eq]
      have hterm_eq : ∀ j ∈ K, |(c : ℝ) - (S j : ℝ)| ^ p = ((n : ℝ) - 2) ^ p := fun j hj ↦ by
        by_contra hne_term
        have hlt_sum := Finset.sum_lt_sum hS_term_le
          ⟨j, hj, lt_of_le_of_ne (hS_term_le j hj) hne_term⟩
        linarith
      have hc_or : ∀ j ∈ K, (c = 1 ∧ S j = n - 1) ∨ (c = n - 1 ∧ S j = 1) := fun j hj ↦ by
        have habs_eq : |(c : ℝ) - (S j : ℝ)| = (n : ℝ) - 2 := by
          by_contra hne_abs
          have hlt_abs := lt_of_le_of_ne
            (abs_sub_le_sub_two_of_range (by omega) hc_range (hS j)) hne_abs
          linarith [Real.rpow_lt_rpow (abs_nonneg _) hlt_abs hp0, hterm_eq j hj]
        exact eq_endpoints_of_abs_sub_eq_sub_two (by omega) hc_range (hS j) habs_eq
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
      rcases hc_or j₀ hj₀ with ⟨hc1, _⟩ | ⟨hcn1, _⟩
      · have hK_eq_fib : K = fib (n - 1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, K, fib]
          exact ⟨fun hne1 ↦ (hc_or j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1⟩)).elim
            (fun h ↦ h.2) (fun h ↦ by omega), fun h ↦ by omega⟩
        have hn1_mem : n - 1 ∈ img := by
          have hj₀' := hj₀
          rw [hK_eq_fib] at hj₀'
          have hj_eq : S j₀ = n - 1 := (Finset.mem_filter.mp hj₀').2
          exact hj_eq ▸ Finset.mem_image_of_mem S (Finset.mem_univ j₀)
        have hle_mc := hc_max (n - 1) hn1_mem
        rw [← hK_eq_fib, hK_eq, hmc_eq2] at hle_mc
        have hn4 : n = 4 := by omega
        have h1 : (fib 1).card = 2 := by rw [← hc1]; exact hmc_eq2
        have h3 : (fib 3).card = 2 := by
          rw [show (3 : ℕ) = n - 1 by omega, ← hK_eq_fib, hK_eq]
          omega
        exact ⟨hn4, h1, h3⟩
      · have hK_eq_fib : K = fib 1 := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, K, fib]
          exact ⟨fun hne_n1 ↦ (hc_or j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_n1⟩)).elim
            (fun h ↦ by omega) (fun h ↦ h.2), fun h ↦ by omega⟩
        have h1_mem : 1 ∈ img := by
          have hj₀' := hj₀
          rw [hK_eq_fib] at hj₀'
          have hj_eq : S j₀ = 1 := (Finset.mem_filter.mp hj₀').2
          exact hj_eq ▸ Finset.mem_image_of_mem S (Finset.mem_univ j₀)
        have hle_mc := hc_max 1 h1_mem
        rw [← hK_eq_fib, hK_eq, hmc_eq2] at hle_mc
        have hn4 : n = 4 := by omega
        have h1 : (fib 1).card = 2 := by rw [← hK_eq_fib, hK_eq]; omega
        have h3 : (fib 3).card = 2 := by
          rw [show (3 : ℕ) = n - 1 by omega, ← hcn1]
          exact hmc_eq2
        exact ⟨hn4, h1, h3⟩

/-- Counterexample at `n = 4` to the converse of the linear-gap integer sequence theorem:
at `p = Real.logb 2 (3 / 2)`, `S = ![1, 2, 2, 3]` has range in `{1, 2, 3}` and attains full image
`{1, 2, 3}`, yet achieves strictly smaller pair power deviation (`11 / 2`) than `![1, 1, 2, 3]`
(`6`). -/
theorem thm_se_lin_converse_counterexample :
    let p : ℝ := Real.logb 2 (3 / 2)
    let S : Fin 4 → ℕ := ![1, 2, 2, 3]
    HasRangeInOneTo 4 S ∧
      Finset.univ.image S = Finset.Icc 1 3 ∧
      HasRangeInOneTo 4 ![1, 1, 2, 3] ∧
      pairPowerDeviation p S < pairPowerDeviation p ![1, 1, 2, 3] := by
  intro p S
  have hp : 0 < p := Real.logb_pos (by norm_num) (by norm_num)
  have hrpow : (2 : ℝ) ^ p = 3 / 2 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hS_range : HasRangeInOneTo 4 S := by intro i; fin_cases i <;> decide
  have hT_range : HasRangeInOneTo 4 ![1, 1, 2, 3] := by intro i; fin_cases i <;> decide
  have hS_img : Finset.univ.image S = Finset.Icc 1 3 := by decide
  have hS_val : pairPowerDeviation p S = 11 / 2 := by
    rw [pairPowerDeviation_fin4 hp S]
    simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num [Real.one_rpow, Real.zero_rpow hp.ne', hrpow]
  have hT_val : pairPowerDeviation p ![1, 1, 2, 3] = 6 := by
    rw [pairPowerDeviation_fin4 hp ![1, 1, 2, 3]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num [Real.one_rpow, Real.zero_rpow hp.ne', hrpow]
  exact ⟨hS_range, hS_img, hT_range, by linarith⟩

/-- Forward necessity for the linear-gap integer sequence theorem: at
`p = Real.logb (n - 2) ((n - 1) / (n - 2))` (`n ≥ 4`), any maximizer `S` with values in
`{1, ..., n - 1}` either attains full image `{1, ..., n - 1}` or satisfies `n = 4` with two `1`s
and two `3`s. -/
theorem thm_se_lin_only_if {n : ℕ} (hn : 4 ≤ n) (S : Fin n → ℕ) (hS : HasRangeInOneTo n S)
    (hmax : ∀ T : Fin n → ℕ, HasRangeInOneTo n T →
      pairPowerDeviation (Real.logb ((n : ℝ) - 2) (((n : ℝ) - 1) / ((n : ℝ) - 2))) T ≤
      pairPowerDeviation (Real.logb ((n : ℝ) - 2) (((n : ℝ) - 1) / ((n : ℝ) - 2))) S) :
    Finset.univ.image S = Finset.Icc 1 (n - 1) ∨
      (n = 4 ∧ (Finset.univ.filter fun i : Fin n ↦ S i = 1).card = 2 ∧
        (Finset.univ.filter fun i : Fin n ↦ S i = 3).card = 2) := by
  by_cases himg : Finset.univ.image S = Finset.Icc 1 (n - 1)
  · exact Or.inl himg
  · rcases exists_strictly_better_or_fin4_of_not_image_Icc_lin hn hS himg with
      ⟨T, hT, hlt⟩ | hfin4
    · exact False.elim (not_le_of_gt hlt (hmax T hT))
    · exact Or.inr hfin4

private lemma canonOneSeq_max_lin {n : ℕ} (hn : 4 ≤ n) :
    let p : ℝ := Real.logb ((n : ℝ) - 2) (((n : ℝ) - 1) / ((n : ℝ) - 2))
    ∀ T : Fin n → ℕ, HasRangeInOneTo n T →
      pairPowerDeviation p T ≤ pairPowerDeviation p (canonOneSeq n) := by
  intro p
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hp0 : 0 < p := Real.logb_pos (by linarith) (by rw [lt_div_iff₀ (by linarith)]; linarith)
  let adm : Finset (Fin n → Fin n) := Finset.univ.filter fun X : Fin n → Fin n ↦
    ∀ i : Fin n, 1 ≤ (X i).val ∧ (X i).val ≤ n - 1
  have hadm_ne : adm.Nonempty := ⟨fun i ↦ ⟨canonOneSeq n i, by
    have := (hasRangeInOneTo_canonOneSeq (by omega) i).2
    omega⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ hasRangeInOneTo_canonOneSeq (by omega) i⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image adm
    (fun X ↦ pairPowerDeviation p fun i ↦ (X i).val) hadm_ne
  let M_nat : Fin n → ℕ := fun i ↦ (M i).val
  have hM_range : HasRangeInOneTo n M_nat := (Finset.mem_filter.mp hM_mem).2
  have hM_global : ∀ T : Fin n → ℕ, HasRangeInOneTo n T →
      pairPowerDeviation p T ≤ pairPowerDeviation p M_nat := fun T hT ↦
    hM_max (fun i ↦ ⟨T i, by have := (hT i).2; omega⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ hT i⟩)
  have hM_le_canon : pairPowerDeviation p M_nat ≤ pairPowerDeviation p (canonOneSeq n) := by
    rcases thm_se_lin_only_if hn M_nat hM_range hM_global with hMimg | ⟨hn4, h1, h3⟩
    · exact (pairPowerDeviation_le_canonOneSeq_of_image_eq_Icc hn hMimg hp0).1
    · have hp_eq : p = Real.logb 2 (3 / 2) := by dsimp [p]; rw [hn4]; norm_num
      rw [pairPowerDeviation_two_ones_two_threes hn4 h1 h3 hp_eq,
        pairPowerDeviation_canonOneSeq_eq_six_of_eq_four hn4 hp_eq]
  intro T hT
  exact (hM_global T hT).trans hM_le_canon

/-- Sharp repaired equivalence for the linear-gap integer sequence theorem: at
`p = Real.logb (n - 2) ((n - 1) / (n - 2))` (`n ≥ 4`), `S` with values in `{1, ..., n - 1}`
maximizes `pairPowerDeviation p` if and only if either its image is `{1, ..., n - 1}` with `1` or
`n - 1` occurring twice, or `n = 4` with two `1`s and two `3`s. -/
theorem thm_se_lin_iff {n : ℕ} (hn : 4 ≤ n) (S : Fin n → ℕ) (hS : HasRangeInOneTo n S) :
    let p : ℝ := Real.logb ((n : ℝ) - 2) (((n : ℝ) - 1) / ((n : ℝ) - 2))
    (∀ T : Fin n → ℕ, HasRangeInOneTo n T → pairPowerDeviation p T ≤ pairPowerDeviation p S) ↔
      (Finset.univ.image S = Finset.Icc 1 (n - 1) ∧
        ((Finset.univ.filter fun i : Fin n ↦ S i = 1).card = 2 ∨
          (Finset.univ.filter fun i : Fin n ↦ S i = n - 1).card = 2)) ∨
        (n = 4 ∧ (Finset.univ.filter fun i : Fin n ↦ S i = 1).card = 2 ∧
          (Finset.univ.filter fun i : Fin n ↦ S i = 3).card = 2) := by
  intro p
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hp0 : 0 < p := Real.logb_pos (by linarith) (by rw [lt_div_iff₀ (by linarith)]; linarith)
  constructor
  · intro hmax
    rcases thm_se_lin_only_if hn S hS hmax with himg | hfin4
    · left
      refine ⟨himg, ?_⟩
      obtain ⟨hle, heq_iff⟩ := pairPowerDeviation_le_canonOneSeq_of_image_eq_Icc hn himg hp0
      have hge := hmax (canonOneSeq n) (hasRangeInOneTo_canonOneSeq (by omega))
      exact heq_iff.mp (le_antisymm hle hge)
    · exact Or.inr hfin4
  · rintro (⟨himg, hrep⟩ | ⟨hn4, h1, h3⟩) T hT
    · rw [(pairPowerDeviation_le_canonOneSeq_of_image_eq_Icc hn himg hp0).2.mpr hrep]
      exact canonOneSeq_max_lin hn T hT
    · have hp_eq : p = Real.logb 2 (3 / 2) := by dsimp [p]; rw [hn4]; norm_num
      rw [pairPowerDeviation_two_ones_two_threes hn4 h1 h3 hp_eq,
        ← pairPowerDeviation_canonOneSeq_eq_six_of_eq_four hn4 hp_eq]
      exact canonOneSeq_max_lin hn T hT

/-- Non-vacuity witness on `Fin 4`: at `p = Real.logb 2 (3 / 2)`, both `![1, 1, 2, 3]` and
`![1, 1, 3, 3]` belong to `HasRangeInOneTo 4`, maximize `pairPowerDeviation p` among all
`HasRangeInOneTo 4` sequences, and strictly exceed `![1, 2, 2, 3]`. -/
theorem thm_se_lin_witness_fin_four :
    let p : ℝ := Real.logb 2 (3 / 2)
    let S₁ : Fin 4 → ℕ := ![1, 1, 2, 3]
    let S₂ : Fin 4 → ℕ := ![1, 1, 3, 3]
    Nontrivial (Fin 4) ∧
      0 < p ∧
      HasRangeInOneTo 4 S₁ ∧
      HasRangeInOneTo 4 S₂ ∧
      (∀ T : Fin 4 → ℕ, HasRangeInOneTo 4 T →
        pairPowerDeviation p T ≤ pairPowerDeviation p S₁) ∧
      (∀ T : Fin 4 → ℕ, HasRangeInOneTo 4 T →
        pairPowerDeviation p T ≤ pairPowerDeviation p S₂) ∧
      pairPowerDeviation p ![1, 2, 2, 3] < pairPowerDeviation p S₁ ∧
      pairPowerDeviation p S₁ = pairPowerDeviation p S₂ := by
  intro p S₁ S₂
  have hp0 : 0 < p := Real.logb_pos (by norm_num) (by norm_num)
  have hS₁_range : HasRangeInOneTo 4 S₁ := by intro i; fin_cases i <;> decide
  have hS₂_range : HasRangeInOneTo 4 S₂ := by intro i; fin_cases i <;> decide
  have hS₁_img : Finset.univ.image S₁ = Finset.Icc 1 3 := by decide
  have hS₁_cnt1 : (Finset.univ.filter fun i : Fin 4 ↦ S₁ i = 1).card = 2 := by decide
  have hS₂_cnt1 : (Finset.univ.filter fun i : Fin 4 ↦ S₂ i = 1).card = 2 := by decide
  have hS₂_cnt3 : (Finset.univ.filter fun i : Fin 4 ↦ S₂ i = 3).card = 2 := by decide
  have hp_eq : p = Real.logb ((4 : ℝ) - 2) (((4 : ℝ) - 1) / ((4 : ℝ) - 2)) := by
    dsimp [p]
    norm_num
  have hmax₁ : ∀ T : Fin 4 → ℕ, HasRangeInOneTo 4 T →
      pairPowerDeviation p T ≤ pairPowerDeviation p S₁ := by
    rw [hp_eq]
    exact (thm_se_lin_iff (by omega : 4 ≤ 4) S₁ hS₁_range).mpr (Or.inl ⟨hS₁_img, Or.inl hS₁_cnt1⟩)
  have hmax₂ : ∀ T : Fin 4 → ℕ, HasRangeInOneTo 4 T →
      pairPowerDeviation p T ≤ pairPowerDeviation p S₂ := by
    rw [hp_eq]
    exact (thm_se_lin_iff (by omega : 4 ≤ 4) S₂ hS₂_range).mpr
      (Or.inr ⟨rfl, hS₂_cnt1, hS₂_cnt3⟩)
  have hstrict : pairPowerDeviation p ![1, 2, 2, 3] < pairPowerDeviation p S₁ :=
    thm_se_lin_converse_counterexample.2.2.2
  have heq : pairPowerDeviation p S₁ = pairPowerDeviation p S₂ :=
    le_antisymm (hmax₂ S₁ hS₁_range) (hmax₁ S₂ hS₂_range)
  exact ⟨inferInstance, hp0, hS₁_range, hS₂_range, hmax₁, hmax₂, hstrict, heq⟩

end LinearSequence

end Papers.arxiv_2411_01530
