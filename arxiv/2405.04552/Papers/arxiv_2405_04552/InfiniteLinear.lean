module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Ross, "Nonstandard arguments for
   results about infinite systems of equations in infinitely many variables", arXiv:2405.04552,
   https://arxiv.org/abs/2405.04552. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Basic.Real.ConjExponents

import PaperLib.ModelTheory.Saturation.SaturatedUltrapower
import PaperLib.ModelTheory.Saturation.TopologicalMonad
import PaperLib.ModelTheory.Saturation.SIntegrability
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.FilterProduct

/-!
# Infinite Systems of Linear Equations in $\ell^q$

This module formalizes Section 2 of David A. Ross, *"Nonstandard arguments for results about
infinite systems of equations in infinitely many variables"*
(`main.tex`, `arXiv:2405.04552`, lines 120–195), in Lean with
standard axioms.

It develops the tail truncation operator on sequences and $\ell^p$ spaces, proves the tail decay
and coordinate bounds in $\ell^q$, establishes the Abian–Eslami solvability theorem for
norm-bounded infinite linear systems in $\ell^q$ via Ross's saturated-ultrapower and standard-part
argument, formalizes Helly's cautionary counterexample showing why boundedness and $\ell^p$
coefficients are needed, and provides an explicit non-vacuity witness on an infinite index set.

## Main declarations

- `Papers.arxiv_2405_04552.tailSeq`, `Papers.arxiv_2405_04552.tailLp`: tail truncation
  $\mathbf{a}^N$ of a real sequence and of an element of $\ell^p$, with norm monotonicity and
  antitonicity (`norm_tailLp_le`, `norm_tailLp_antitone`).
- `Papers.arxiv_2405_04552.memℓp_tailSeq`, `Papers.arxiv_2405_04552.memℓp_tailSeq_ofReal`,
  `Papers.arxiv_2405_04552.tendsto_norm_tailLp`,
  `Papers.arxiv_2405_04552.abs_apply_le_norm`: $\ell^q$-membership of tails, convergence
  $\lim_{N \to \infty} \|\mathbf{c}^N\|_q = 0$ for $1 \le q$, and coordinate bound
  $|c_N| \le \|\mathbf{c}\|_q$.
- `Papers.arxiv_2405_04552.summable_mul_of_holderConjugate`,
  `Papers.arxiv_2405_04552.abs_tsum_mul_le_norm_mul_norm`,
  `Papers.arxiv_2405_04552.tsum_mul_eq_sum_range_add_tsum_tailLp_left`,
  `Papers.arxiv_2405_04552.tsum_mul_eq_sum_range_add_tsum_tailLp_right`: Hölder pairing
  summability, norm bound, and finite-prefix plus tail decompositions.
- `Papers.arxiv_2405_04552.abianEslami_lp`: Abian–Eslami compactness theorem for bounded
  infinite systems of linear equations in $\ell^q$ with $\ell^p$ coefficients, proved via a
  saturated ultrapower and standard parts.
- `Papers.arxiv_2405_04552.hellyCoeff`, `Papers.arxiv_2405_04552.not_memℓp_hellyCoeff`,
  `Papers.arxiv_2405_04552.helly_finite_solvable`,
  `Papers.arxiv_2405_04552.helly_no_global_solution`: Helly's cautionary infinite triangular
  system, showing non-$\ell^p$ rows, finite solvability in the unit ball of $\ell^q$, and global
  insolubility.
- `Papers.arxiv_2405_04552.nonvacuity_abianEslami_lp`: non-vacuity witness on $I = \mathbb{N}$
  with $p = q = 2$, $M = 2$, $a_{in} = 2^{-(i+n)}$, and $b_i = \frac{4}{3} 2^{-i}$.

## Source correspondence

- Specification file: `main.tex` (`arXiv:2405.04552`, Section 2,
  lines 120–195).
- Helly's cautionary example (`main.tex:124–131`):
  `Papers.arxiv_2405_04552.hellyCoeff`, `Papers.arxiv_2405_04552.not_memℓp_hellyCoeff`,
  `Papers.arxiv_2405_04552.helly_finite_solvable`,
  `Papers.arxiv_2405_04552.helly_no_global_solution`.
- Tail truncation operator (`main.tex:149–154`):
  `Papers.arxiv_2405_04552.tailSeq`, `Papers.arxiv_2405_04552.tailLp`.
- `\label{theprop}` (`main.tex:158–164`):
  `Papers.arxiv_2405_04552.memℓp_tailSeq`, `Papers.arxiv_2405_04552.memℓp_tailSeq_ofReal`,
  `Papers.arxiv_2405_04552.tendsto_norm_tailLp`,
  `Papers.arxiv_2405_04552.abs_apply_le_norm`.
- `\label{thetheorem}` (`main.tex:135–143, 168–194`):
  `Papers.arxiv_2405_04552.abianEslami_lp`,
  `Papers.arxiv_2405_04552.nonvacuity_abianEslami_lp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_04552

open scoped ENNReal Topology

section TailTruncation

/-- The tail truncation $\mathbf{a}^N$ of a real sequence $\mathbf{a} : \mathbb{N} \to \mathbb{R}$,
retaining entries with index $n > N$ and setting entries with $n \le N$ to $0$. -/
def tailSeq (a : ℕ → ℝ) (N : ℕ) : ℕ → ℝ :=
  fun n ↦ if N < n then a n else 0

/-- Definitional expansion of `tailSeq`. -/
lemma tailSeq_def (a : ℕ → ℝ) (N : ℕ) :
    tailSeq a N = fun n ↦ if N < n then a n else 0 :=
  rfl

/-- Evaluation of the tail truncation `tailSeq` at index $n$. -/
@[simp, grind =]
lemma tailSeq_apply (a : ℕ → ℝ) (N n : ℕ) :
    tailSeq a N n = if N < n then a n else 0 :=
  rfl

/-- Above the cutoff $N$, `tailSeq a N` agrees with `a`. -/
lemma tailSeq_apply_of_gt {a : ℕ → ℝ} {N n : ℕ} (hn : N < n) :
    tailSeq a N n = a n := by
  simp [hn]

/-- At or below the cutoff $N$, `tailSeq a N` vanishes. -/
lemma tailSeq_apply_of_le {a : ℕ → ℝ} {N n : ℕ} (hn : n ≤ N) :
    tailSeq a N n = 0 := by
  simp [not_lt.mpr hn]

/-- Each entry of the tail truncation `tailSeq a N` is bounded in absolute value by the
corresponding entry of `a`. -/
lemma abs_tailSeq_le (a : ℕ → ℝ) (N n : ℕ) :
    |tailSeq a N n| ≤ |a n| := by
  rw [tailSeq_apply]
  split_ifs
  · exact le_rfl
  · simp

/-- If $\mathbf{c} \in \ell^p(\mathbb{N}, \mathbb{R})$, then its tail truncation $\mathbf{c}^N$
also belongs to $\ell^p(\mathbb{N}, \mathbb{R})$ for every $p \in [0, \infty]$. -/
theorem memℓp_tailSeq {p : ℝ≥0∞} (c : lp (fun _ : ℕ ↦ ℝ) p) (N : ℕ) :
    Memℓp (tailSeq (c : ℕ → ℝ) N) p := by
  refine (lp.memℓp c).mono' fun n ↦ ?_
  simpa [Real.norm_eq_abs] using abs_tailSeq_le (c : ℕ → ℝ) N n

/-- If $\mathbf{c} \in \ell^q(\mathbb{N}, \mathbb{R})$ with $0 < q$, then its tail truncation
$\mathbf{c}^N$ belongs to $\ell^q(\mathbb{N}, \mathbb{R})$. -/
theorem memℓp_tailSeq_ofReal {q : ℝ} (hq : 0 < q)
    (c : lp (fun _ : ℕ ↦ ℝ) (.ofReal q)) (N : ℕ) :
    Memℓp (tailSeq (c : ℕ → ℝ) N) (.ofReal q) := by
  have hpos : 0 < (ENNReal.ofReal q).toReal := by
    simpa [ENNReal.toReal_ofReal hq.le] using hq
  refine (memℓp_gen_iff hpos).mpr ?_
  refine ((lp.memℓp c).summable hpos).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  simpa [Real.norm_eq_abs] using
    Real.rpow_le_rpow (abs_nonneg _) (abs_tailSeq_le (c : ℕ → ℝ) N n) hpos.le

/-- The tail truncation $\mathbf{c}^N$ of an element $\mathbf{c} \in \ell^p(\mathbb{N},
\mathbb{R})$, viewed as an element of $\ell^p(\mathbb{N}, \mathbb{R})$. -/
def tailLp {p : ℝ≥0∞} (c : lp (fun _ : ℕ ↦ ℝ) p) (N : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) p :=
  ⟨tailSeq (c : ℕ → ℝ) N, memℓp_tailSeq c N⟩

/-- Definitional expansion of `tailLp`. -/
lemma tailLp_def {p : ℝ≥0∞} (c : lp (fun _ : ℕ ↦ ℝ) p) (N : ℕ) :
    tailLp c N = ⟨tailSeq (c : ℕ → ℝ) N, memℓp_tailSeq c N⟩ :=
  rfl

/-- Coordinatewise evaluation of `tailLp`. -/
@[simp, grind =]
lemma tailLp_apply {p : ℝ≥0∞} (c : lp (fun _ : ℕ ↦ ℝ) p) (N n : ℕ) :
    tailLp c N n = if N < n then c n else 0 :=
  rfl

/-- The $\ell^p$ norm of the tail truncation $\mathbf{c}^N$ never exceeds $\|\mathbf{c}\|_p$. -/
theorem norm_tailLp_le {p : ℝ≥0∞} (c : lp (fun _ : ℕ ↦ ℝ) p) (N : ℕ) :
    ‖tailLp c N‖ ≤ ‖c‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [lp.norm_eq_card_dsupport, lp.norm_eq_card_dsupport]
    refine Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦ ?_)
    rw [Set.Finite.mem_toFinset] at hn ⊢
    change tailLp c N n ≠ 0 at hn
    rw [tailLp_apply] at hn
    split_ifs at hn
    · exact hn
    · exact (hn rfl).elim
  · refine lp.norm_mono hp fun n ↦ ?_
    simpa [Real.norm_eq_abs] using abs_tailSeq_le (c : ℕ → ℝ) N n

/-- The $\ell^p$ norm of the tail truncation $\mathbf{c}^N$ is antitone (nonincreasing) in the
cutoff $N$. -/
theorem norm_tailLp_antitone {p : ℝ≥0∞} (c : lp (fun _ : ℕ ↦ ℝ) p) :
    Antitone (fun N : ℕ ↦ ‖tailLp c N‖) := by
  intro M N hMN
  dsimp only
  rcases eq_or_ne p 0 with rfl | hp
  · rw [lp.norm_eq_card_dsupport, lp.norm_eq_card_dsupport]
    refine Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦ ?_)
    rw [Set.Finite.mem_toFinset] at hn ⊢
    change tailLp c N n ≠ 0 at hn
    change tailLp c M n ≠ 0
    rw [tailLp_apply] at hn ⊢
    split_ifs at hn with hNn
    · rw [ite_eq_left (lt_of_le_of_lt hMN hNn)]
      exact hn
    · exact (hn rfl).elim
  · refine lp.norm_mono hp fun n ↦ ?_
    simp only [Real.norm_eq_abs, tailLp_apply]
    split_ifs with hNn hMn
    · exact le_rfl
    · exact False.elim (hMn (lt_of_le_of_lt hMN hNn))
    · simp
    · exact le_rfl

private lemma hasSum_ite_range_succ (f : ℕ → ℝ) (N : ℕ) :
    HasSum (fun n : ℕ ↦ if n ∈ Finset.range (N + 1) then f n else 0)
      (∑ n ∈ Finset.range (N + 1), f n) := by
  have h0 :
      HasSum (fun n : ℕ ↦ if n ∈ Finset.range (N + 1) then f n else 0)
        (∑ n ∈ Finset.range (N + 1), if n ∈ Finset.range (N + 1) then f n else 0) :=
    hasSum_sum_of_ne_finset_zero fun _ hn ↦ ite_eq_right hn
  rwa [Finset.sum_congr rfl fun _ hn ↦ ite_eq_left hn] at h0

/-- For any $\mathbf{c} \in \ell^q(\mathbb{N}, \mathbb{R})$ with $1 \le q$, the tail norms
$\|\mathbf{c}^N\|_q$ converge to $0$ as $N \to \infty$. -/
theorem tendsto_norm_tailLp {q : ℝ} (hq : 1 ≤ q)
    (c : lp (fun _ : ℕ ↦ ℝ) (.ofReal q)) :
    Filter.Tendsto (fun N : ℕ ↦ ‖tailLp c N‖) Filter.atTop (nhds 0) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hp_pos : 0 < (ENNReal.ofReal q).toReal := by
    simpa [ENNReal.toReal_ofReal hq_pos.le] using hq_pos
  have htoReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
  have hsum_c : HasSum (fun n : ℕ ↦ |c n| ^ q) (‖c‖ ^ q) := by
    simpa [htoReal, Real.norm_eq_abs] using lp.hasSum_norm hp_pos c
  have hnorm_tail_rpow :
      ∀ N : ℕ, ‖tailLp c N‖ ^ q = ‖c‖ ^ q - ∑ n ∈ Finset.range (N + 1), |c n| ^ q := by
    intro N
    have hsum_tail : HasSum (fun n : ℕ ↦ |tailLp c N n| ^ q) (‖tailLp c N‖ ^ q) := by
      simpa [htoReal, Real.norm_eq_abs] using lp.hasSum_norm hp_pos (tailLp c N)
    have hsum_head := hasSum_ite_range_succ (fun n : ℕ ↦ |c n| ^ q) N
    have hsum_add :
        HasSum (fun n : ℕ ↦ |c n| ^ q)
          (‖tailLp c N‖ ^ q + ∑ n ∈ Finset.range (N + 1), |c n| ^ q) := by
      convert hsum_tail.add hsum_head using 1
      ext n
      rw [tailLp_apply]
      by_cases hn : n ≤ N
      · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
        rw [ite_eq_right (not_lt.mpr hn), ite_eq_left hmem, abs_zero, Real.zero_rpow hq_pos.ne',
          zero_add]
      · have hgt : N < n := lt_of_not_ge hn
        have hnmem : n ∉ Finset.range (N + 1) :=
          fun h ↦ hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp h))
        rw [ite_eq_left hgt, ite_eq_right hnmem, add_zero]
    linarith [hsum_c.unique hsum_add]
  have htend_head :
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), |c n| ^ q)
        Filter.atTop (nhds (‖c‖ ^ q)) :=
    hsum_c.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have htend_rpow : Filter.Tendsto (fun N : ℕ ↦ ‖tailLp c N‖ ^ q) Filter.atTop (nhds 0) := by
    have hsub :
        Filter.Tendsto (fun N : ℕ ↦ ‖c‖ ^ q - ∑ n ∈ Finset.range (N + 1), |c n| ^ q)
          Filter.atTop (nhds (‖c‖ ^ q - ‖c‖ ^ q)) :=
      tendsto_const_nhds.sub htend_head
    rw [sub_self] at hsub
    exact hsub.congr fun N ↦ (hnorm_tail_rpow N).symm
  have hcont : Filter.Tendsto (fun t : ℝ ↦ t ^ (1 / q)) (nhds 0) (nhds ((0 : ℝ) ^ (1 / q))) :=
    (Real.continuousAt_rpow_const 0 (1 / q) (Or.inr (one_div_pos.mpr hq_pos).le)).tendsto
  rw [Real.zero_rpow (one_div_ne_zero hq_pos.ne')] at hcont
  refine (hcont.comp htend_rpow).congr fun N ↦ ?_
  dsimp only [Function.comp_def]
  rw [one_div]
  exact Real.rpow_rpow_inv (lp.norm_nonneg' _) hq_pos.ne'

/-- Every coordinate $|c_N|$ of $\mathbf{c} \in \ell^q(\mathbb{N}, \mathbb{R})$ ($0 < q$) is
bounded by $\|\mathbf{c}\|_q$. -/
theorem abs_apply_le_norm {q : ℝ} (hq : 0 < q)
    (c : lp (fun _ : ℕ ↦ ℝ) (.ofReal q)) (N : ℕ) :
    |c N| ≤ ‖c‖ := by
  have hp : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm hp c N

end TailTruncation

section HolderPairing

private lemma holderConjugate_ofReal {p q : ℝ} (hpq : p.HolderConjugate q) :
    (ENNReal.ofReal p).toReal.HolderConjugate (ENNReal.ofReal q).toReal := by
  simpa [ENNReal.toReal_ofReal hpq.pos.le, ENNReal.toReal_ofReal hpq.symm.pos.le] using hpq

/-- For conjugate exponents $p, q$, the coordinatewise product of $\mathbf{a} \in \ell^p$ and
$\mathbf{x} \in \ell^q$ is summable. -/
theorem summable_mul_of_holderConjugate {p q : ℝ} (hpq : p.HolderConjugate q)
    (a : lp (fun _ : ℕ ↦ ℝ) (.ofReal p)) (x : lp (fun _ : ℕ ↦ ℝ) (.ofReal q)) :
    Summable (fun n : ℕ ↦ a n * x n) := by
  have hnorm : Summable (fun n : ℕ ↦ ‖a n‖ * ‖x n‖) :=
    lp.summable_mul (holderConjugate_ofReal hpq) a x
  refine Summable.of_norm_bounded hnorm fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- Hölder's inequality for the inner pairing of $\mathbf{a} \in \ell^p$ and
$\mathbf{x} \in \ell^q$:
$\left|\sum_{n=0}^\infty a_n x_n\right| \le \|\mathbf{a}\|_p \|\mathbf{x}\|_q$. -/
theorem abs_tsum_mul_le_norm_mul_norm {p q : ℝ} (hpq : p.HolderConjugate q)
    (a : lp (fun _ : ℕ ↦ ℝ) (.ofReal p)) (x : lp (fun _ : ℕ ↦ ℝ) (.ofReal q)) :
    |∑' n : ℕ, a n * x n| ≤ ‖a‖ * ‖x‖ := by
  have h1 : |∑' n : ℕ, a n * x n| ≤ ∑' n : ℕ, |a n| * |x n| := by
    have hle := norm_tsum_le_tsum_norm (summable_mul_of_holderConjugate hpq a x).norm
    simp only [Real.norm_eq_abs, abs_mul] at hle
    exact hle
  have h2 : ∑' n : ℕ, |a n| * |x n| ≤ ‖a‖ * ‖x‖ := by
    have hle := lp.tsum_mul_le_mul_norm' (holderConjugate_ofReal hpq) a x
    simp only [Real.norm_eq_abs] at hle
    exact hle
  exact h1.trans h2

/-- Decomposition of the inner pairing $\sum_{n=0}^\infty a_n x_n$ into a finite prefix up to $N$
and the left tail pairing $\sum_{n=0}^\infty a^N_n x_n$. -/
theorem tsum_mul_eq_sum_range_add_tsum_tailLp_left {p q : ℝ} (hpq : p.HolderConjugate q)
    (a : lp (fun _ : ℕ ↦ ℝ) (.ofReal p)) (x : lp (fun _ : ℕ ↦ ℝ) (.ofReal q)) (N : ℕ) :
    ∑' n : ℕ, a n * x n =
      (∑ n ∈ Finset.range (N + 1), a n * x n) + ∑' n : ℕ, tailLp a N n * x n := by
  have hhead := hasSum_ite_range_succ (fun n : ℕ ↦ a n * x n) N
  have hsum_tail : Summable (fun n : ℕ ↦ tailLp a N n * x n) :=
    summable_mul_of_holderConjugate hpq (tailLp a N) x
  rw [← hhead.tsum_eq, ← hhead.summable.tsum_add hsum_tail]
  congr 1 with n
  rw [tailLp_apply]
  by_cases hn : n ≤ N
  · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    rw [ite_eq_left hmem, ite_eq_right (not_lt.mpr hn), zero_mul, add_zero]
  · have hgt : N < n := lt_of_not_ge hn
    have hnmem : n ∉ Finset.range (N + 1) :=
      fun h ↦ hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp h))
    rw [ite_eq_right hnmem, ite_eq_left hgt, zero_add]

/-- Decomposition of the inner pairing $\sum_{n=0}^\infty a_n x_n$ into a finite prefix up to $N$
and the right tail pairing $\sum_{n=0}^\infty a_n x^N_n$. -/
theorem tsum_mul_eq_sum_range_add_tsum_tailLp_right {p q : ℝ} (hpq : p.HolderConjugate q)
    (a : lp (fun _ : ℕ ↦ ℝ) (.ofReal p)) (x : lp (fun _ : ℕ ↦ ℝ) (.ofReal q)) (N : ℕ) :
    ∑' n : ℕ, a n * x n =
      (∑ n ∈ Finset.range (N + 1), a n * x n) + ∑' n : ℕ, a n * tailLp x N n := by
  have hhead := hasSum_ite_range_succ (fun n : ℕ ↦ a n * x n) N
  have hsum_tail : Summable (fun n : ℕ ↦ a n * tailLp x N n) :=
    summable_mul_of_holderConjugate hpq a (tailLp x N)
  rw [← hhead.tsum_eq, ← hhead.summable.tsum_add hsum_tail]
  congr 1 with n
  rw [tailLp_apply]
  by_cases hn : n ≤ N
  · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    rw [ite_eq_left hmem, ite_eq_right (not_lt.mpr hn), mul_zero, add_zero]
  · have hgt : N < n := lt_of_not_ge hn
    have hnmem : n ∉ Finset.range (N + 1) :=
      fun h ↦ hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp h))
    rw [ite_eq_right hnmem, ite_eq_left hgt, zero_add]

end HolderPairing

section AbianEslami

/-- Abian–Eslami compactness theorem for bounded infinite systems of linear equations in $\ell^q$:
for conjugate exponents $p, q > 1$, a bound $M > 0$, coefficient sequences
$\mathbf{a}_i \in \ell^p$, and targets $b_i \in \mathbb{R}$ ($i \in I$), if every finite subsystem
admits a solution $\mathbf{x} \in \ell^q$ with $\|\mathbf{x}\|_q \le M$, then the entire system
admits a simultaneous solution $\mathbf{x} \in \ell^q$ with $\|\mathbf{x}\|_q \le M$.

Proved via a saturated ultrapower of $\ell^q$ and standard parts of coordinates. -/
theorem abianEslami_lp {p q M : ℝ} (hpq : p.HolderConjugate q) (hM : 0 < M) {I : Type*}
    (a : I → lp (fun _ : ℕ ↦ ℝ) (.ofReal p)) (b : I → ℝ)
    (hfin : ∀ I' : Finset I, ∃ x : lp (fun _ : ℕ ↦ ℝ) (.ofReal q),
      ‖x‖ ≤ M ∧ ∀ i ∈ I', ∑' n : ℕ, a i n * x n = b i) :
    ∃ x : lp (fun _ : ℕ ↦ ℝ) (.ofReal q),
      ‖x‖ ≤ M ∧ ∀ i : I, ∑' n : ℕ, a i n * x n = b i := by
  classical
  let Lq : Type := lp (fun _ : ℕ ↦ ℝ) (.ofReal q)
  have h1q : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  have htoReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hpq.symm.pos.le
  obtain ⟨J, U, hU⟩ := Ultrafilter.exists_isSaturatedUltrapower Lq
  let A : Option I → Set Lq := fun
    | none => {x : Lq | ‖x‖ ≤ M}
    | some i => {x : Lq | ‖x‖ ≤ M ∧ ∑' n : ℕ, a i n * x n = b i}
  have hFIP : ∀ s : Finset (Option I), (⋂ o ∈ s, A o).Nonempty := by
    intro s
    let I' : Finset I := s.preimage some (fun _ _ _ _ h ↦ Option.some.inj h)
    obtain ⟨x, hxnorm, hxsol⟩ := hfin I'
    refine ⟨x, Set.mem_iInter₂.mpr fun o ho ↦ ?_⟩
    cases o with
    | none => exact hxnorm
    | some i => exact ⟨hxnorm, hxsol i (Finset.mem_preimage.mpr ho)⟩
  obtain ⟨gx, hgx⟩ := hU.iInter_starSet_nonempty (A := A) hFIP
  obtain ⟨X, hXeq, hXnorm⟩ :=
    (Ultrafilter.mem_starSet_iff_exists_rep U).mp (Set.mem_iInter.mp hgx none)
  have hXsol : ∀ i : I, ∀ᶠ j in U, ∑' n : ℕ, a i n * X j n = b i := by
    intro i
    have hi : (X : Filter.Germ (U : Filter J) Lq) ∈ U.starSet (A (some i)) :=
      hXeq ▸ Set.mem_iInter.mp hgx (some i)
    exact ((Ultrafilter.coe_mem_starSet U X).mp hi).mono fun _ hj ↦ hj.2
  let y : ℕ → ℝ := fun n ↦ U.st (Filter.Germ.ofFun (fun j : J ↦ X j n))
  have hy_ns : ∀ n : ℕ,
      Filter.Germ.ofFun (l := (U : Filter J)) (fun j : J ↦ X j n) ∈ U.nearstandard ℝ := by
    intro n
    refine PaperLib.Ultrafilter.mem_nearstandard_real_of_abs_le U (C := M) ?_
    have habs :
        |Filter.Germ.ofFun (l := (U : Filter J)) (fun j : J ↦ X j n)| =
          Filter.Germ.ofFun (l := (U : Filter J)) (fun j : J ↦ |X j n|) :=
      Filter.Germ.abs_def _
    rw [habs]
    refine (Filter.Germ.coe_le (f := fun j : J ↦ |X j n|) (g := fun _ : J ↦ M)).mpr ?_
    exact hXnorm.mono fun j hj ↦ (abs_apply_le_norm hpq.symm.pos (X j) n).trans hj
  have hy_tend : ∀ n : ℕ, Filter.Tendsto (fun j : J ↦ X j n) U (nhds (y n)) := fun n ↦
    (U.coe_mem_monadSet_iff_tendsto_nhds (fun j : J ↦ X j n)).mp
      (U.st_mem_monadSet (hy_ns n))
  have hy_pi : Filter.Tendsto (id fun j : J ↦ (X j : ℕ → ℝ)) U (nhds y) :=
    tendsto_pi_nhds.mpr hy_tend
  have hy_sum_le : ∀ s : Finset ℕ, ∑ n ∈ s, |y n| ^ q ≤ M ^ q := by
    intro s
    have hs := lp.sum_rpow_le_of_tendsto (p := ENNReal.ofReal q) ENNReal.ofReal_ne_top
      hXnorm hy_pi s
    simpa [htoReal, Real.norm_eq_abs] using hs
  have hy_mem : Memℓp y (.ofReal q) := by
    refine memℓp_gen' (C := M ^ q) fun s ↦ ?_
    simpa [htoReal, Real.norm_eq_abs] using hy_sum_le s
  let yLp : Lq := ⟨y, hy_mem⟩
  have hy_norm : ‖yLp‖ ≤ M := by
    have hpos : 0 < (ENNReal.ofReal q).toReal := by simpa [htoReal] using hpq.symm.pos
    refine lp.norm_le_of_forall_sum_le hpos hM.le fun s ↦ ?_
    simpa [htoReal, Real.norm_eq_abs] using hy_sum_le s
  refine ⟨yLp, hy_norm, fun i ↦ ?_⟩
  have hbound : ∀ N : ℕ,
      |b i - ∑ n ∈ Finset.range (N + 1), a i n * yLp n| ≤ ‖tailLp (a i) N‖ * M := by
    intro N
    let g : J → ℝ := fun j ↦ |b i - ∑ n ∈ Finset.range (N + 1), a i n * X j n|
    have hg_tend : Filter.Tendsto g U
        (nhds |b i - ∑ n ∈ Finset.range (N + 1), a i n * yLp n|) := by
      have hsum :
          Filter.Tendsto (fun j : J ↦ ∑ n ∈ Finset.range (N + 1), a i n * X j n) U
            (nhds (∑ n ∈ Finset.range (N + 1), a i n * yLp n)) :=
        tendsto_finsetSum _ fun n _ ↦ tendsto_const_nhds.mul (hy_tend n)
      exact (tendsto_const_nhds.sub hsum).abs
    have hg_monad : Filter.Germ.ofFun (l := (U : Filter J)) g ∈
        U.monadSet |b i - ∑ n ∈ Finset.range (N + 1), a i n * yLp n| :=
      (U.coe_mem_monadSet_iff_tendsto_nhds g).mpr hg_tend
    have hg_st : U.st (Filter.Germ.ofFun (l := (U : Filter J)) g) =
        |b i - ∑ n ∈ Finset.range (N + 1), a i n * yLp n| :=
      U.st_of_mem_monadSet hg_monad
    have hg_ns : Filter.Germ.ofFun (l := (U : Filter J)) g ∈ U.nearstandard ℝ :=
      U.mem_nearstandard_of_mem_monadSet hg_monad
    have hg_ev : ∀ᶠ j in U, g j ≤ ‖tailLp (a i) N‖ * M := by
      refine (hXnorm.and (hXsol i)).mono fun j ⟨hj_norm, hj_sol⟩ ↦ ?_
      have hsplit := tsum_mul_eq_sum_range_add_tsum_tailLp_left hpq (a i) (X j) N
      have hsub :
          b i - ∑ n ∈ Finset.range (N + 1), a i n * X j n =
            ∑' n : ℕ, tailLp (a i) N n * X j n := by
        linarith [hj_sol, hsplit]
      calc
        g j = |∑' n : ℕ, tailLp (a i) N n * X j n| := by dsimp only [g]; rw [hsub]
        _ ≤ ‖tailLp (a i) N‖ * ‖X j‖ := abs_tsum_mul_le_norm_mul_norm hpq (tailLp (a i) N) (X j)
        _ ≤ ‖tailLp (a i) N‖ * M :=
          mul_le_mul_of_nonneg_left hj_norm (lp.norm_nonneg' _)
    have hg_le :
        Filter.Germ.ofFun (l := (U : Filter J)) g ≤
          ((‖tailLp (a i) N‖ * M : ℝ) : Filter.Germ (U : Filter J) ℝ) :=
      Filter.Germ.coe_le.mpr hg_ev
    simpa [hg_st] using PaperLib.Ultrafilter.st_le_of_le_const U hg_le hg_ns
  have htend_lhs :
      Filter.Tendsto (fun N : ℕ ↦ |b i - ∑ n ∈ Finset.range (N + 1), a i n * yLp n|)
        Filter.atTop (nhds |b i - ∑' n : ℕ, a i n * yLp n|) := by
    have hsum_y :
        Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), a i n * yLp n)
          Filter.atTop (nhds (∑' n : ℕ, a i n * yLp n)) :=
      (summable_mul_of_holderConjugate hpq (a i) yLp).hasSum.tendsto_sum_nat.comp
        (Filter.tendsto_add_atTop_nat 1)
    exact (tendsto_const_nhds.sub hsum_y).abs
  have htend_rhs :
      Filter.Tendsto (fun N : ℕ ↦ ‖tailLp (a i) N‖ * M) Filter.atTop (nhds 0) := by
    have h0 := (tendsto_norm_tailLp hpq.lt.le (a i)).mul_const M
    simpa using h0
  have hle0 : |b i - ∑' n : ℕ, a i n * yLp n| ≤ 0 :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall hbound)
  have hzero : b i - ∑' n : ℕ, a i n * yLp n = 0 :=
    abs_nonpos_iff.mp hle0
  linarith

end AbianEslami

section HellyExample

/-- The coefficient matrix $a_{in} = \mathbf{1}_{i \le n}$ of Helly's cautionary infinite
upper-triangular system $1 = \sum_{n=i}^\infty x_n$. -/
def hellyCoeff (i n : ℕ) : ℝ :=
  if i ≤ n then 1 else 0

/-- Definitional expansion of `hellyCoeff`. -/
lemma hellyCoeff_def (i n : ℕ) :
    hellyCoeff i n = if i ≤ n then 1 else 0 :=
  rfl

/-- Evaluation of `hellyCoeff`. -/
@[simp, grind =]
lemma hellyCoeff_apply (i n : ℕ) :
    hellyCoeff i n = if i ≤ n then 1 else 0 :=
  rfl

/-- None of the rows `hellyCoeff i` belong to $\ell^p(\mathbb{N}, \mathbb{R})$ for $0 < p$. -/
theorem not_memℓp_hellyCoeff {p : ℝ} (hp : 0 < p) (i : ℕ) :
    ¬ Memℓp (hellyCoeff i) (.ofReal p) := by
  intro hmem
  have hpos : 0 < (ENNReal.ofReal p).toReal := by
    simpa [ENNReal.toReal_ofReal hp.le] using hp
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ‖hellyCoeff i n‖ ^ (ENNReal.ofReal p).toReal)
      Filter.cofinite (nhds 0) :=
    (hmem.summable hpos).tendsto_cofinite_zero
  have hconst : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) := by
    refine (hlim.comp Filter.atTop_le_cofinite).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop i] with n hn
    simp [hellyCoeff_apply, hn]
  exact one_ne_zero (tendsto_const_nhds_iff.mp hconst)

/-- Every finite subsystem of Helly's cautionary system admits a solution in the closed unit ball
of $\ell^q(\mathbb{N}, \mathbb{R})$ for any $1 \le q$. -/
theorem helly_finite_solvable {q : ℝ} (hq : 1 ≤ q) (F : Finset ℕ) :
    ∃ x : lp (fun _ : ℕ ↦ ℝ) (.ofReal q),
      ‖x‖ ≤ 1 ∧ ∀ i ∈ F, ∑' n : ℕ, hellyCoeff i n * x n = 1 := by
  let k : ℕ := F.sup id
  let x : lp (fun _ : ℕ ↦ ℝ) (.ofReal q) := lp.single (.ofReal q) k (1 : ℝ)
  have hpos : (0 : ℝ≥0∞) < .ofReal q := ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hq)
  refine ⟨x, ?_, fun i hi ↦ ?_⟩
  · simpa [x] using (lp.norm_single (E := fun _ : ℕ ↦ ℝ) hpos k (1 : ℝ)).le
  · have hik : i ≤ k := Finset.le_sup (f := id) hi
    have htsum : ∑' n : ℕ, hellyCoeff i n * x n = hellyCoeff i k * x k := by
      refine tsum_eq_single k fun n hn ↦ ?_
      simp [x, Pi.single_eq_of_ne hn]
    rw [htsum, hellyCoeff_apply, ite_eq_left hik]
    simp [x]

/-- Helly's full infinite system admits no real sequence solution $\mathbf{x} : \mathbb{N} \to
\mathbb{R}$, even with conditional series convergence. -/
theorem helly_no_global_solution :
    ¬ ∃ x : ℕ → ℝ, ∀ i : ℕ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, hellyCoeff i n * x n)
        Filter.atTop (nhds 1) := by
  rintro ⟨x, hx⟩
  have hx_zero : ∀ i : ℕ, x i = 0 := by
    intro i
    have hdiff_tend :
        Filter.Tendsto
          (fun N : ℕ ↦
            (∑ n ∈ Finset.range N, hellyCoeff i n * x n) -
              (∑ n ∈ Finset.range N, hellyCoeff (i + 1) n * x n))
          Filter.atTop (nhds (1 - 1)) :=
      (hx i).sub (hx (i + 1))
    rw [sub_self] at hdiff_tend
    have hev :
        (fun N : ℕ ↦
          (∑ n ∈ Finset.range N, hellyCoeff i n * x n) -
            (∑ n ∈ Finset.range N, hellyCoeff (i + 1) n * x n)) =ᶠ[Filter.atTop]
          fun _ ↦ x i := by
      filter_upwards [Filter.eventually_ge_atTop (i + 1)] with N hN
      rw [← Finset.sum_sub_distrib]
      have hterm :
          ∀ n : ℕ, hellyCoeff i n * x n - hellyCoeff (i + 1) n * x n =
            if n = i then x i else 0 := by
        intro n
        rw [hellyCoeff_apply, hellyCoeff_apply]
        by_cases hni : n = i
        · subst hni; simp
        · by_cases hin : i ≤ n
          · have hi1n : i + 1 ≤ n := Nat.lt_of_le_of_ne hin (Ne.symm hni)
            simp [hin, hi1n, hni]
          · have hi1n : ¬ (i + 1 ≤ n) := fun h ↦ hin (Nat.le_of_succ_le h)
            simp [hin, hi1n, hni]
      simp_rw [hterm]
      simp [Finset.mem_range, Nat.lt_of_succ_le hN]
    exact tendsto_const_nhds_iff.mp (hdiff_tend.congr' hev)
  have h0 := hx 0
  have hzero :
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, hellyCoeff 0 n * x n) = fun _ ↦ 0 := by
    ext N
    simp [hx_zero]
  rw [hzero] at h0
  exact zero_ne_one (tendsto_const_nhds_iff.mp h0)

end HellyExample

section Nonvacuity

/-- Non-vacuity witness for `abianEslami_lp` on the infinite index type $I = \mathbb{N}$ with
conjugate exponents $p = q = 2$, bound $M = 2$, coefficient rows $a_{in} = 2^{-(i+n)}$,
nonhomogeneous targets $b_i = \frac{4}{3} 2^{-i}$, and nontrivial solution $x_n = 2^{-n}$. -/
theorem nonvacuity_abianEslami_lp :
    ∃ (p q M : ℝ) (_ : p.HolderConjugate q) (_ : 0 < M)
      (I : Type) (_ : Infinite I)
      (a : I → lp (fun _ : ℕ ↦ ℝ) (.ofReal p)) (b : I → ℝ),
      (∃ i : I, b i ≠ 0) ∧
      (∀ I' : Finset I, ∃ x : lp (fun _ : ℕ ↦ ℝ) (.ofReal q),
        ‖x‖ ≤ M ∧ ∀ i ∈ I', ∑' n : ℕ, a i n * x n = b i) ∧
      (∃ x : lp (fun _ : ℕ ↦ ℝ) (.ofReal q),
        x ≠ 0 ∧ ‖x‖ ≤ M ∧ ∀ i : I, ∑' n : ℕ, a i n * x n = b i) := by
  have h2_toReal : (ENNReal.ofReal 2).toReal = 2 := ENNReal.toReal_ofReal (by norm_num)
  have h2_pos : (0 : ℝ) < (ENNReal.ofReal 2).toReal := by rw [h2_toReal]; norm_num
  have hgeom : HasSum (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) (4 / 3 : ℝ) := by
    have h :=
      hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    norm_num at h
    exact h
  have hhalf : ∀ k : ℕ, ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := fun k ↦ by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have ha_mem : ∀ i : ℕ, Memℓp (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (i + n)) (.ofReal 2) := by
    intro i
    refine (memℓp_gen_iff h2_pos).mpr ?_
    have hpow :
        (fun n : ℕ ↦ ‖(1 / 2 : ℝ) ^ (i + n)‖ ^ (ENNReal.ofReal 2).toReal) =
          fun n : ℕ ↦ (1 / 4 : ℝ) ^ i * (1 / 4 : ℝ) ^ n := by
      ext n
      rw [h2_toReal, Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_two, pow_add,
        mul_pow, hhalf i, hhalf n]
    rw [hpow]
    exact hgeom.summable.mul_left _
  have hx_mem : Memℓp (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) (.ofReal 2) := by
    simpa using ha_mem 0
  let a : ℕ → lp (fun _ : ℕ ↦ ℝ) (.ofReal 2) :=
    fun i ↦ ⟨fun n ↦ (1 / 2 : ℝ) ^ (i + n), ha_mem i⟩
  let b : ℕ → ℝ := fun i ↦ (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ i
  let x₀ : lp (fun _ : ℕ ↦ ℝ) (.ofReal 2) := ⟨fun n ↦ (1 / 2 : ℝ) ^ n, hx_mem⟩
  have hx₀_norm : ‖x₀‖ ≤ 2 := by
    have htsum : ∑' n : ℕ, ‖x₀ n‖ ^ (ENNReal.ofReal 2).toReal = 4 / 3 := by
      have hpow :
          (fun n : ℕ ↦ ‖x₀ n‖ ^ (ENNReal.ofReal 2).toReal) = fun n : ℕ ↦ (1 / 4 : ℝ) ^ n := by
        ext n
        rw [h2_toReal, Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_two]
        exact hhalf n
      rw [hpow, hgeom.tsum_eq]
    refine lp.norm_le_of_tsum_le h2_pos (by norm_num) ?_
    rw [htsum]
    norm_num
  have hx₀_sol : ∀ i : ℕ, ∑' n : ℕ, a i n * x₀ n = b i := by
    intro i
    have hprod :
        (fun n : ℕ ↦ a i n * x₀ n) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ i * (1 / 4 : ℝ) ^ n := by
      ext n
      simp only [a, x₀]
      rw [pow_add, mul_assoc, ← mul_pow]
      norm_num
    rw [hprod, tsum_mul_left, hgeom.tsum_eq, mul_comm]
  have hfin :
      ∀ I' : Finset ℕ, ∃ x : lp (fun _ : ℕ ↦ ℝ) (.ofReal 2),
        ‖x‖ ≤ 2 ∧ ∀ i ∈ I', ∑' n : ℕ, a i n * x n = b i :=
    fun _ ↦ ⟨x₀, hx₀_norm, fun i _ ↦ hx₀_sol i⟩
  obtain ⟨x, hxnorm, hxsol⟩ :=
    abianEslami_lp Real.HolderConjugate.two_two (by norm_num : (0 : ℝ) < 2) a b hfin
  have hx_ne : x ≠ 0 := by
    intro h0
    have hzero := hxsol 0
    simp only [h0, lp.coeFn_zero, Pi.zero_apply, mul_zero, tsum_zero, b, pow_zero,
      mul_one] at hzero
    norm_num at hzero
  refine ⟨2, 2, 2, Real.HolderConjugate.two_two, by norm_num, ℕ, inferInstance, a, b,
    ⟨0, by simp [b]⟩, hfin, ⟨x, hx_ne, hxnorm, hxsol⟩⟩

end Nonvacuity

end Papers.arxiv_2405_04552
