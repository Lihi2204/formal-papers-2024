module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "A remark on the number of
automorphisms of finite abelian groups", arXiv:2412.18640 (v1), https://arxiv.org/abs/2412.18640v1.
Original paper copyright (c) 2024 Marius Tărnăuceanu, licensed under Creative Commons Attribution
4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2412_18640.AutOrderRatio
public import Papers.arxiv_2412_18640.SubsumDensity

import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Density of Automorphism-Order Ratios of Finite Abelian Groups in $[0, \infty)$

Complete formalization of the main density results from Marius Tărnăuceanu, *A remark on the number
of automorphisms of finite abelian groups* (`arXiv:2412.18640v1`):

1. **Logarithmic Euler-factor sequence and subproduct closures**: for $x_i = \ln(p_i / (p_i - 1))$
   (`Nat.primeLogRatioSeq`), where $p_i$ is the $i$-th prime ($p_1 = 2, p_2 = 3, \dots$), we
   establish positivity $x_i > 0$, the sandwich bounds
   $\frac{1}{p_i} \le x_i \le \frac{1}{p_i - 1}$, the null limit $\lim_{i \to \infty} x_i = 0$, the
   asymptotic equivalence $\lim_{i \to \infty} \frac{x_i}{1 / p_i} = 1$, divergence of
   $\sum_{i \ge 1} x_i$, and the topological closure identities for finite subsequence sums and
   Euler-factor subproducts over all primes and over odd primes.
2. **Density in $[0, 1]$ for all finite abelian groups and for odd-order finite abelian groups**:
   `CommGroup.closure_oddAutOrderRatioSet_inter_Icc`,
   `CommGroup.dense_oddAutOrderRatioSet_inter_Icc`, `CommGroup.closure_autOrderRatioSet_inter_Icc`,
   and `CommGroup.dense_autOrderRatioSet_inter_Icc`.
3. **Density of $\mathrm{Im}(f)$ in $[0, \infty)$ and accumulation-point corollaries**: combining
   the elementary abelian $2$-group divergence $\lim_{n \to \infty} f(C_2^n) = \infty$ with coprime
   multiplicativity against odd-order finite abelian groups yields
   `CommGroup.exists_autOrderRatio_mem_Ioo`, `CommGroup.closure_autOrderRatioSet`,
   `CommGroup.dense_autOrderRatioSet_Ici`, and `CommGroup.accPt_autOrderRatioSet`, together with
   additive abelian (`AddCommGroup`) and arbitrary finite group (`Group`) counterparts and the
   boundary non-attainment witness `CommGroup.zero_mem_closure_diff_autOrderRatioSet`.

## Main declarations

- **Prime Euler-factor analysis**: `Nat.primeLogRatioSeq`, `Nat.primeLogRatioSeq_def`,
  `Nat.primeLogRatioSeq_pos`, `Nat.one_div_nth_prime_le_primeLogRatioSeq`,
  `Nat.primeLogRatioSeq_le_one_div_nth_prime_sub_one`, `Nat.tendsto_primeLogRatioSeq_atTop`,
  `Nat.tendsto_primeLogRatioSeq_div_one_div_nth_prime`, `Nat.not_summable_one_div_nth_prime`,
  `Nat.not_summable_primeLogRatioSeq_shift`, `Nat.not_summable_primeLogRatioSeq`,
  `Nat.closure_posSubsumSet_primeLogRatioSeq`, `Nat.closure_log_posSubprod_prime_div_sub_one`,
  `Nat.closure_posSubprod_prime_div_sub_one`, `Nat.closure_posSubprod_prime_sub_one_div`,
  `Nat.closure_subprod_prime_sub_one_div`, `Nat.closure_oddPrime_subprod_sub_one_div`.
- **Unit-interval density**: `CommGroup.closure_oddAutOrderRatioSet_inter_Icc`,
  `CommGroup.dense_oddAutOrderRatioSet_inter_Icc`, `CommGroup.exists_odd_autOrderRatio_mem_Ioo`,
  `CommGroup.closure_autOrderRatioSet_inter_Icc`, `CommGroup.dense_autOrderRatioSet_inter_Icc`.
- **Main $[0, \infty)$ density and accumulation points**: `CommGroup.exists_autOrderRatio_mem_Ioo`,
  `CommGroup.closure_autOrderRatioSet`, `CommGroup.dense_autOrderRatioSet_Ici`,
  `CommGroup.accPt_autOrderRatioSet`, `CommGroup.zero_mem_closure_diff_autOrderRatioSet`,
  `AddCommGroup.closure_autOrderRatioSet`, `AddCommGroup.dense_autOrderRatioSet_Ici`,
  `AddCommGroup.accPt_autOrderRatioSet`, `Group.autOrderRatioSet`,
  `Group.closure_autOrderRatioSet`, `Group.dense_autOrderRatioSet_Ici`,
  `Group.accPt_autOrderRatioSet`.

## Source correspondence

`arXiv:2412.18640v1` (`main.tex`):
- Section 1, accumulation-point statement (line 80) and Theorem 1.1 (lines 82–87) and its proof in
  Section 2 (lines 150–158): `CommGroup.exists_autOrderRatio_mem_Ioo`,
  `CommGroup.closure_autOrderRatioSet`, `CommGroup.dense_autOrderRatioSet_Ici`,
  `CommGroup.accPt_autOrderRatioSet`, `AddCommGroup.closure_autOrderRatioSet`,
  `AddCommGroup.dense_autOrderRatioSet_Ici`, `AddCommGroup.accPt_autOrderRatioSet`,
  `Group.autOrderRatioSet`, `Group.closure_autOrderRatioSet`, `Group.dense_autOrderRatioSet_Ici`,
  `Group.accPt_autOrderRatioSet`, `CommGroup.zero_mem_closure_diff_autOrderRatioSet`.
- Section 2, Lemma 2.1 and its proof (lines 110–143): `Nat.primeLogRatioSeq`,
  `Nat.tendsto_primeLogRatioSeq_atTop`, `Nat.tendsto_primeLogRatioSeq_div_one_div_nth_prime`,
  `Nat.not_summable_primeLogRatioSeq_shift`, `Nat.closure_posSubsumSet_primeLogRatioSeq`,
  `Nat.closure_log_posSubprod_prime_div_sub_one`, `Nat.closure_posSubprod_prime_div_sub_one`,
  `Nat.closure_posSubprod_prime_sub_one_div`, `Nat.closure_subprod_prime_sub_one_div`,
  `CommGroup.closure_autOrderRatioSet_inter_Icc`, `CommGroup.dense_autOrderRatioSet_inter_Icc`.
- Section 2, odd-order finite abelian remark after Lemma 2.1 (line 145):
  `Nat.closure_oddPrime_subprod_sub_one_div`, `CommGroup.closure_oddAutOrderRatioSet_inter_Icc`,
  `CommGroup.dense_oddAutOrderRatioSet_inter_Icc`, `CommGroup.exists_odd_autOrderRatio_mem_Ioo`.

-/

public section

universe u

namespace Papers.arxiv_2412_18640

/-! ### 1. Prime Euler-factor logarithmic sequence and subproduct closures -/

namespace Nat

/-- The $1$-indexed logarithmic Euler-factor sequence
$x_i = \ln\!\left(\frac{p_i}{p_i - 1}\right)$, where $p_i = \mathrm{Nat.nth\ Nat.Prime}\,(i - 1)$
denotes the $i$-th prime number ($p_1 = 2, p_2 = 3, p_3 = 5, \dots$) for $i \ge 1$. -/
noncomputable def primeLogRatioSeq (i : ℕ) : ℝ :=
  _root_.Real.log
    ((_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) /
      ((_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) - 1))

/-- Definitional unfolding of `Nat.primeLogRatioSeq`. -/
theorem primeLogRatioSeq_def (i : ℕ) :
    primeLogRatioSeq i =
      _root_.Real.log
        ((_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) /
          ((_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) - 1)) := by
  rfl

private lemma one_lt_prime_div_sub_one {p : ℕ} (hp : p.Prime) :
    1 < (p : ℝ) / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  exact (one_lt_div (by linarith)).mpr (by linarith)

/-- For every $i \ge 1$, the $i$-th logarithmic Euler-factor term
$x_i = \ln(p_i / (p_i - 1))$ is strictly positive. -/
theorem primeLogRatioSeq_pos {i : ℕ} (hi : 1 ≤ i) : 0 < primeLogRatioSeq i := by
  rw [primeLogRatioSeq_def]
  have hp2_nat : 2 ≤ _root_.Nat.nth _root_.Nat.Prime (i - 1) := by
    calc 2 = 1 + 1 := rfl
      _ ≤ i + 1 := _root_.Nat.add_le_add_right hi 1
      _ = (i - 1) + 2 := by
        rw [show (i - 1) + 2 = ((i - 1) + 1) + 1 from rfl, _root_.Nat.sub_add_cancel hi]
      _ ≤ _root_.Nat.nth _root_.Nat.Prime (i - 1) := _root_.Nat.add_two_le_nth_prime (i - 1)
  have hp2 : (2 : ℝ) ≤ (_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) := by exact_mod_cast hp2_nat
  exact _root_.Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))

/-- Lower bound $\frac{1}{p_i} \le \ln\!\left(\frac{p_i}{p_i - 1}\right)$ from $1 - x^{-1} \le
\ln x$ at $x = p_i / (p_i - 1) > 0$. -/
theorem one_div_nth_prime_le_primeLogRatioSeq (i : ℕ) :
    1 / (_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) ≤ primeLogRatioSeq i := by
  rw [primeLogRatioSeq_def]
  let p : ℝ := (_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ)
  have hp2 : (2 : ℝ) ≤ p :=
    _root_.Nat.ofNat_le_cast.mpr (_root_.Nat.prime_nth_prime (i - 1)).two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have hpm1_pos : (0 : ℝ) < p - 1 := by linarith
  have hlog := _root_.Real.one_sub_inv_le_log_of_pos (_root_.div_pos hp_pos hpm1_pos)
  have hlhs : 1 - (p / (p - 1))⁻¹ = 1 / p := by
    field_simp
    ring
  rwa [hlhs] at hlog

/-- Upper bound $\ln\!\left(\frac{p_i}{p_i - 1}\right) \le \frac{1}{p_i - 1}$ from $\ln x \le x -
1$ at $x = p_i / (p_i - 1) > 0$. -/
theorem primeLogRatioSeq_le_one_div_nth_prime_sub_one (i : ℕ) :
    primeLogRatioSeq i ≤ 1 / ((_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) - 1) := by
  rw [primeLogRatioSeq_def]
  let p : ℝ := (_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ)
  have hp2 : (2 : ℝ) ≤ p :=
    _root_.Nat.ofNat_le_cast.mpr (_root_.Nat.prime_nth_prime (i - 1)).two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have hpm1_pos : (0 : ℝ) < p - 1 := by linarith
  have hlog := _root_.Real.log_le_sub_one_of_pos (_root_.div_pos hp_pos hpm1_pos)
  have hrhs : p / (p - 1) - 1 = 1 / (p - 1) := by
    field_simp
    ring
  rwa [hrhs] at hlog

/-- The sequence $x_i = \ln(p_i / (p_i - 1))$ converges to $0$ as $i \to \infty$. -/
theorem tendsto_primeLogRatioSeq_atTop :
    Filter.Tendsto primeLogRatioSeq Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds tendsto_one_div_atTop_nhds_zero_nat ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with i hi
    exact (primeLogRatioSeq_pos hi).le
  · filter_upwards [Filter.eventually_ge_atTop 1] with i hi
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
    have hge_nat : i + 1 ≤ _root_.Nat.nth _root_.Nat.Prime (i - 1) := by
      have h := _root_.Nat.add_two_le_nth_prime (i - 1)
      omega
    have hge : (i : ℝ) ≤ (_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) - 1 := by
      have hcast : (i : ℝ) + 1 ≤ (_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) := by
        exact_mod_cast hge_nat
      linarith
    exact (primeLogRatioSeq_le_one_div_nth_prime_sub_one i).trans
      (one_div_le_one_div_of_le hi_pos hge)

/-- Asymptotic equivalence $\lim_{i \to \infty} \frac{\ln(p_i / (p_i - 1))}{1 / p_i} = 1$. -/
theorem tendsto_primeLogRatioSeq_div_one_div_nth_prime :
    Filter.Tendsto
      (fun i : ℕ ↦ primeLogRatioSeq i / (1 / (_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ)))
      Filter.atTop (nhds 1) := by
  have hupper : Filter.Tendsto (fun i : ℕ ↦ (1 : ℝ) + 1 / (i : ℝ)) Filter.atTop (nhds 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with i _
    let p : ℝ := (_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ)
    have hp2 : (2 : ℝ) ≤ p :=
      _root_.Nat.ofNat_le_cast.mpr (_root_.Nat.prime_nth_prime (i - 1)).two_le
    have hp_pos : (0 : ℝ) < p := by linarith
    exact (one_le_div (one_div_pos.mpr hp_pos)).mpr (one_div_nth_prime_le_primeLogRatioSeq i)
  · filter_upwards [Filter.eventually_ge_atTop 1] with i hi
    let p : ℝ := (_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ)
    have hp2 : (2 : ℝ) ≤ p :=
      _root_.Nat.ofNat_le_cast.mpr (_root_.Nat.prime_nth_prime (i - 1)).two_le
    have hp_pos : (0 : ℝ) < p := by linarith
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
    have hge_nat : i + 1 ≤ _root_.Nat.nth _root_.Nat.Prime (i - 1) := by
      have h := _root_.Nat.add_two_le_nth_prime (i - 1)
      omega
    have hge : (i : ℝ) ≤ p - 1 := by
      have hcast : ((i + 1 : ℕ) : ℝ) ≤ p := _root_.Nat.cast_le.mpr hge_nat
      push_cast at hcast
      linarith
    have hdiv_le : primeLogRatioSeq i / (1 / p) ≤ (1 / (p - 1)) / (1 / p) :=
      div_le_div_of_nonneg_right (primeLogRatioSeq_le_one_div_nth_prime_sub_one i)
        (one_div_nonneg.mpr hp_pos.le)
    have hpm1_pos : (0 : ℝ) < p - 1 := by linarith
    have hsimp : (1 / (p - 1)) / (1 / p) = 1 + 1 / (p - 1) := by
      field_simp
      ring
    have hone_div := one_div_le_one_div_of_le hi_pos hge
    linarith

/-- Reindexed Euler divergence: the series $\sum_{n = 0}^{\infty} \frac{1}{p_{n + 1}}$ of
reciprocals of the prime enumeration `Nat.nth Nat.Prime` diverges. -/
theorem not_summable_one_div_nth_prime :
    ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / (_root_.Nat.nth _root_.Nat.Prime n : ℝ)) := by
  let e : ℕ ≃ _root_.Nat.Primes :=
    { toFun := fun n ↦ ⟨_root_.Nat.nth _root_.Nat.Prime n, _root_.Nat.prime_nth_prime n⟩
      invFun := fun p ↦ _root_.Nat.count _root_.Nat.Prime p.1
      left_inv := fun n ↦
        _root_.Nat.count_nth_of_infinite _root_.Nat.infinite_setOfPred_prime n
      right_inv := fun p ↦ Subtype.ext (_root_.Nat.nth_count p.2) }
  intro hsum
  exact _root_.Nat.Primes.not_summable_one_div
    ((e.summable_iff (f := fun p : _root_.Nat.Primes ↦ (1 : ℝ) / (p : ℝ))).mp hsum)

/-- Divergence of the $1$-indexed logarithmic Euler-factor series
$\sum_{n = 0}^{\infty} x_{n + 1} = \sum_{i = 1}^{\infty} \ln(p_i / (p_i - 1))$. -/
theorem not_summable_primeLogRatioSeq_shift :
    ¬ Summable (fun n : ℕ ↦ primeLogRatioSeq (n + 1)) := by
  intro hsum
  refine not_summable_one_div_nth_prime (hsum.of_nonneg_of_le (fun n ↦ ?_) fun n ↦ ?_)
  · exact one_div_nonneg.mpr (_root_.Nat.cast_nonneg _)
  · simpa using one_div_nth_prime_le_primeLogRatioSeq (n + 1)

/-- The unshifted sequence `Nat.primeLogRatioSeq` is not summable. -/
theorem not_summable_primeLogRatioSeq : ¬ Summable primeLogRatioSeq :=
  fun h ↦ not_summable_primeLogRatioSeq_shift ((summable_nat_add_iff 1).mpr h)

/-- The set of finite subsequence sums $\left\{\sum_{i \in I} \ln(p_i / (p_i - 1)) \;\middle|\;
I \subset \mathbb{N}^*,\; |I| < \infty\right\}$ has topological closure $[0, \infty)$. -/
theorem closure_posSubsumSet_primeLogRatioSeq :
    closure (Real.posSubsumSet primeLogRatioSeq) = Set.Ici 0 :=
  Real.closure_posSubsumSet_eq_Ici
    (fun _ hi ↦ primeLogRatioSeq_pos hi)
    tendsto_primeLogRatioSeq_atTop
    not_summable_primeLogRatioSeq_shift

/-- Logarithms of finite Euler-factor subproducts
$\left\{\ln\!\left(\prod_{i \in I} \frac{p_i}{p_i - 1}\right) \;\middle|\;
I \subset \mathbb{N}^*,\; |I| < \infty\right\}$ have topological closure $[0, \infty)$. -/
theorem closure_log_posSubprod_prime_div_sub_one :
    closure { y : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧
      _root_.Real.log (∏ i ∈ I, ((_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) /
        ((_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) - 1))) = y } = Set.Ici 0 := by
  have hset : { y : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧
        _root_.Real.log (∏ i ∈ I, ((_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) /
          ((_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) - 1))) = y } =
      Real.posSubsumSet primeLogRatioSeq := by
    ext y
    simp only [Set.mem_ofPred_eq, Real.mem_posSubsumSet_iff]
    refine exists_congr fun I ↦ and_congr_right fun _ ↦ ?_
    have hlog : _root_.Real.log (∏ i ∈ I, ((_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) /
        ((_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) - 1))) = ∑ i ∈ I, primeLogRatioSeq i := by
      rw [_root_.Real.log_prod fun i _ ↦ ne_of_gt
        (zero_lt_one.trans (one_lt_prime_div_sub_one (_root_.Nat.prime_nth_prime (i - 1))))]
      exact Finset.sum_congr rfl fun i _ ↦ (primeLogRatioSeq_def i).symm
    rw [hlog]
  rw [hset]
  exact closure_posSubsumSet_primeLogRatioSeq

/-- Multiplicative Euler-factor subproducts $\left\{\prod_{i \in I} \frac{p_i}{p_i - 1}
\;\middle|\; I \subset \mathbb{N}^*,\; |I| < \infty\right\}$ have topological closure
$[1, \infty)$. -/
theorem closure_posSubprod_prime_div_sub_one :
    closure { y : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧
      (∏ i ∈ I, ((_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) /
        ((_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) - 1))) = y } = Set.Ici 1 := by
  refine Real.closure_posSubprodSet_eq_Ici_one
    (fun i _ ↦ one_lt_prime_div_sub_one (_root_.Nat.prime_nth_prime (i - 1))) ?_
  have hlog : (fun i : ℕ ↦ _root_.Real.log ((_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) /
      ((_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) - 1))) = primeLogRatioSeq :=
    funext fun i ↦ (primeLogRatioSeq_def i).symm
  rw [hlog]
  exact closure_posSubsumSet_primeLogRatioSeq

/-- Reciprocal Euler-factor subproducts $\left\{\prod_{i \in I} \frac{p_i - 1}{p_i}
\;\middle|\; I \subset \mathbb{N}^*,\; |I| < \infty\right\}$ have topological closure $[0, 1]$. -/
theorem closure_posSubprod_prime_sub_one_div :
    closure { y : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧
      (∏ i ∈ I, (((_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) - 1) /
        (_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ))) = y } = Set.Icc 0 1 := by
  let u : ℕ → ℝ := fun i ↦
    (_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) /
      ((_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) - 1)
  have hcl_log : closure (Real.posSubsumSet (fun i ↦ _root_.Real.log (u i))) = Set.Ici 0 := by
    have hlog : (fun i ↦ _root_.Real.log (u i)) = primeLogRatioSeq :=
      funext fun i ↦ (primeLogRatioSeq_def i).symm
    rw [hlog]
    exact closure_posSubsumSet_primeLogRatioSeq
  have hset : { y : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧
        (∏ i ∈ I, (((_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ) - 1) /
          (_root_.Nat.nth _root_.Nat.Prime (i - 1) : ℝ))) = y } =
      { y : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧ ∏ i ∈ I, (u i)⁻¹ = y } := by
    ext y
    simp only [u, inv_div]
  rw [hset]
  exact Real.closure_posInvSubprodSet_eq_Icc
    (fun i _ ↦ one_lt_prime_div_sub_one (_root_.Nat.prime_nth_prime (i - 1))) hcl_log

/-- $0$-indexed Euler-factor subproducts $A = \left\{\prod_{i \in I} \frac{p_i - 1}{p_i}
\;\middle|\; I \subset \mathbb{N},\; |I| < \infty\right\}$ (with $p_0 = 2, p_1 = 3, \dots$) have
topological closure $[0, 1]$. -/
theorem closure_subprod_prime_sub_one_div :
    closure { y : ℝ | ∃ I : Finset ℕ,
      (∏ i ∈ I, (((_root_.Nat.nth _root_.Nat.Prime i : ℝ) - 1) /
        (_root_.Nat.nth _root_.Nat.Prime i : ℝ))) = y } = Set.Icc 0 1 := by
  let u : ℕ → ℝ := fun i ↦
    (_root_.Nat.nth _root_.Nat.Prime i : ℝ) / ((_root_.Nat.nth _root_.Nat.Prime i : ℝ) - 1)
  have hlog : (fun i : ℕ ↦ _root_.Real.log (u i)) = fun i ↦ primeLogRatioSeq (i + 1) :=
    funext fun i ↦ (primeLogRatioSeq_def (i + 1)).symm
  have hcl_log : closure (Real.subsumSet (fun i ↦ _root_.Real.log (u i))) = Set.Ici 0 := by
    rw [hlog, ← Real.posSubsumSet_eq_subsumSet_shift]
    exact closure_posSubsumSet_primeLogRatioSeq
  have hset : { y : ℝ | ∃ I : Finset ℕ,
        (∏ i ∈ I, (((_root_.Nat.nth _root_.Nat.Prime i : ℝ) - 1) /
          (_root_.Nat.nth _root_.Nat.Prime i : ℝ))) = y } =
      { y : ℝ | ∃ I : Finset ℕ, ∏ i ∈ I, (u i)⁻¹ = y } := by
    ext y
    simp only [u, inv_div]
  rw [hset]
  exact Real.closure_invSubprodSet_eq_Icc
    (fun i ↦ one_lt_prime_div_sub_one (_root_.Nat.prime_nth_prime i)) hcl_log

/-- Odd-prime Euler-factor subproducts $\left\{\prod_{i \in I} \frac{q_i - 1}{q_i} \;\middle|\;
I \subset \mathbb{N}^*,\; |I| < \infty\right\}$, where $q_i = \mathrm{Nat.nth\ Nat.Prime}\,i$ runs
over all odd primes ($3, 5, 7, \dots$ for $i \ge 1$), also have topological closure $[0, 1]$. -/
theorem closure_oddPrime_subprod_sub_one_div :
    closure { y : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧
      (∏ i ∈ I, (((_root_.Nat.nth _root_.Nat.Prime i : ℝ) - 1) /
        (_root_.Nat.nth _root_.Nat.Prime i : ℝ))) = y } = Set.Icc 0 1 := by
  let u : ℕ → ℝ := fun i ↦
    (_root_.Nat.nth _root_.Nat.Prime i : ℝ) / ((_root_.Nat.nth _root_.Nat.Prime i : ℝ) - 1)
  have hlog_eq : (fun i : ℕ ↦ _root_.Real.log (u i)) = fun i ↦ primeLogRatioSeq (i + 1) :=
    funext fun i ↦ (primeLogRatioSeq_def (i + 1)).symm
  have hcl_log : closure (Real.posSubsumSet (fun i ↦ _root_.Real.log (u i))) = Set.Ici 0 := by
    rw [hlog_eq]
    refine Real.closure_posSubsumSet_eq_Ici
      (fun i _ ↦ primeLogRatioSeq_pos (_root_.Nat.le_add_left 1 i))
      (tendsto_primeLogRatioSeq_atTop.comp (Filter.tendsto_add_atTop_nat 1)) ?_
    exact (summable_nat_add_iff (f := fun n : ℕ ↦ primeLogRatioSeq (n + 1)) 1).not.mpr
      not_summable_primeLogRatioSeq_shift
  have hset : { y : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧
        (∏ i ∈ I, (((_root_.Nat.nth _root_.Nat.Prime i : ℝ) - 1) /
          (_root_.Nat.nth _root_.Nat.Prime i : ℝ))) = y } =
      { y : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧ ∏ i ∈ I, (u i)⁻¹ = y } := by
    ext y
    simp only [u, inv_div]
  rw [hset]
  exact Real.closure_posInvSubprodSet_eq_Icc
    (fun i _ ↦ one_lt_prime_div_sub_one (_root_.Nat.prime_nth_prime i)) hcl_log

end Nat

/-! ### 2. Density in $[0, 1]$ for odd-order and arbitrary finite abelian groups -/

namespace CommGroup

/-- **Odd-order unit-interval closure**: restricting the automorphism-order ratio $f$ to the class
$Ab_0'$ of finite commutative groups of odd order yields $\overline{\mathrm{Im}(f|_{Ab_0'}) \cap
[0, 1]} = [0, 1]$. -/
theorem closure_oddAutOrderRatioSet_inter_Icc :
    closure (oddAutOrderRatioSet.{u} ∩ Set.Icc 0 1) = Set.Icc 0 1 := by
  apply Set.Subset.antisymm
  · exact isClosed_Icc.closure_subset_iff.mpr Set.inter_subset_right
  · calc Set.Icc (0 : ℝ) 1
        = closure { y : ℝ | ∃ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i) ∧
            (∏ i ∈ I, (((_root_.Nat.nth _root_.Nat.Prime i : ℝ) - 1) /
              (_root_.Nat.nth _root_.Nat.Prime i : ℝ))) = y } :=
            Nat.closure_oddPrime_subprod_sub_one_div.symm
      _ ⊆ closure (oddAutOrderRatioSet.{u} ∩ Set.Icc 0 1) := by
            refine closure_mono ?_
            rintro y ⟨I, hI, rfl⟩
            refine prod_indexed_odd_prime_sub_one_div_mem_oddAutOrderRatioSet_inter_Icc I
              (_root_.Nat.nth _root_.Nat.Prime) (fun i _ ↦ _root_.Nat.prime_nth_prime i)
              (fun i hi ↦ ?_)
              (_root_.Nat.nth_strictMono _root_.Nat.infinite_setOfPred_prime).injective.injOn
            have hgt2 : 2 < _root_.Nat.nth _root_.Nat.Prime i := by
              rw [← _root_.Nat.nth_prime_zero_eq_two]
              exact (_root_.Nat.nth_strictMono _root_.Nat.infinite_setOfPred_prime)
                (_root_.Nat.lt_of_lt_of_le _root_.Nat.zero_lt_one (hI i hi))
            exact (_root_.Nat.prime_nth_prime i).odd_of_ne_two hgt2.ne'

/-- Subspace formulation of `CommGroup.closure_oddAutOrderRatioSet_inter_Icc`:
$\mathrm{Im}(f|_{Ab_0'}) \cap [0, 1]$ is dense in $[0, 1]$. -/
theorem dense_oddAutOrderRatioSet_inter_Icc :
    Dense ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹'
      (oddAutOrderRatioSet.{u} ∩ Set.Icc 0 1)) := by
  rw [Subtype.dense_iff, Subtype.image_preimage_coe,
    Set.inter_eq_right.mpr Set.inter_subset_right,
    closure_oddAutOrderRatioSet_inter_Icc]

/-- For every $a \in [0, 1]$ and every $\varepsilon > 0$, there exists a finite commutative group
$G$ of odd order in `Type u` with $f(G) \in (a - \varepsilon, a + \varepsilon)$. -/
theorem exists_odd_autOrderRatio_mem_Ioo {a ε : ℝ} (ha : a ∈ Set.Icc 0 1) (hε : 0 < ε) :
    ∃ (G : Type u) (_ : CommGroup G) (_ : Finite G),
      Odd (_root_.Nat.card G) ∧ Group.autOrderRatio G ∈ Set.Ioo (a - ε) (a + ε) := by
  have ha_cl : a ∈ closure (oddAutOrderRatioSet.{u} ∩ Set.Icc 0 1) := by
    rwa [closure_oddAutOrderRatioSet_inter_Icc]
  obtain ⟨r, ⟨hr_odd, _⟩, hdist⟩ := Metric.mem_closure_iff.mp ha_cl ε hε
  rcases mem_oddAutOrderRatioSet_iff.mp hr_odd with ⟨G, hG, hFin, hodd, rfl⟩
  rw [_root_.Real.dist_eq, abs_lt] at hdist
  exact ⟨G, hG, hFin, hodd, by linarith, by linarith⟩

/-- **Unit-interval closure of $\mathrm{Im}(f)$**: the intersection $\mathrm{Im}(f) \cap [0, 1]$ of
automorphism-order ratios of finite commutative groups with $[0, 1]$ has topological closure
$[0, 1]$. -/
theorem closure_autOrderRatioSet_inter_Icc :
    closure (autOrderRatioSet.{u} ∩ Set.Icc 0 1) = Set.Icc 0 1 := by
  apply Set.Subset.antisymm
  · exact isClosed_Icc.closure_subset_iff.mpr Set.inter_subset_right
  · calc Set.Icc (0 : ℝ) 1
        = closure (oddAutOrderRatioSet.{u} ∩ Set.Icc 0 1) :=
            closure_oddAutOrderRatioSet_inter_Icc.symm
      _ ⊆ closure (autOrderRatioSet.{u} ∩ Set.Icc 0 1) :=
            closure_mono (Set.inter_subset_inter_left _ oddAutOrderRatioSet_subset_autOrderRatioSet)

/-- Subspace formulation of `CommGroup.closure_autOrderRatioSet_inter_Icc`:
$\mathrm{Im}(f) \cap [0, 1]$ is dense in $[0, 1]$. -/
theorem dense_autOrderRatioSet_inter_Icc :
    Dense ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹'
      (autOrderRatioSet.{u} ∩ Set.Icc 0 1)) := by
  rw [Subtype.dense_iff, Subtype.image_preimage_coe,
    Set.inter_eq_right.mpr Set.inter_subset_right,
    closure_autOrderRatioSet_inter_Icc]

/-! ### 3. Main $[0, \infty)$ density theorem, accumulation points, and group-class variants -/

/-- **Approximation of arbitrary nonnegative reals by $f(G)$**: for every $a \ge 0$ and every
$\varepsilon > 0$, there exists a finite commutative group $G$ in `Type u` such that
$f(G) \in (a - \varepsilon, a + \varepsilon)$. -/
theorem exists_autOrderRatio_mem_Ioo {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ (G : Type u) (_ : CommGroup G) (_ : Finite G),
      Group.autOrderRatio G ∈ Set.Ioo (a - ε) (a + ε) := by
  rcases le_or_gt a 1 with ha1 | ha1
  · obtain ⟨G, hG, hFin, _, hmem⟩ := exists_odd_autOrderRatio_mem_Ioo.{u} ⟨ha, ha1⟩ hε
    exact ⟨G, hG, hFin, hmem⟩
  · obtain ⟨n, hn⟩ := Group.exists_elemAbelianTwo_autOrderRatio_gt a
    set b : ℝ := Group.autOrderRatio (Multiplicative (Fin n → ZMod 2))
    have hb_pos : 0 < b := by linarith
    have hab_mem : a / b ∈ Set.Icc 0 1 :=
      ⟨div_nonneg ha hb_pos.le, div_le_one_of_le₀ hn.le hb_pos.le⟩
    obtain ⟨G₂, hG₂, hFin₂, hodd₂, hlo, hhi⟩ :=
      exists_odd_autOrderRatio_mem_Ioo.{u} hab_mem (div_pos hε hb_pos)
    have hmul_mem : b * Group.autOrderRatio G₂ ∈ autOrderRatioSet.{u} :=
      autOrderRatio_elemAbelianTwo_mul_mem_autOrderRatioSet n
        (autOrderRatio_mem_oddAutOrderRatioSet G₂ hodd₂)
    rcases mem_autOrderRatioSet_iff.mp hmul_mem with ⟨G, hG, hFin, hG_eq⟩
    refine ⟨G, hG, hFin, ?_, ?_⟩
    · have h1 : b * (a / b - ε / b) < b * Group.autOrderRatio G₂ :=
        mul_lt_mul_of_pos_left hlo hb_pos
      have h2 : b * (a / b - ε / b) = a - ε := by
        field_simp
      linarith
    · have h1 : b * Group.autOrderRatio G₂ < b * (a / b + ε / b) :=
        mul_lt_mul_of_pos_left hhi hb_pos
      have h2 : b * (a / b + ε / b) = a + ε := by
        field_simp
      linarith

/-- **Main density theorem (closure form)**: the image $\mathrm{Im}(f) = \{f(G) \mid G \in Ab_0\}$
of the automorphism-order ratio across all finite commutative groups has topological closure
$[0, \infty)$ in $\mathbb{R}$. -/
theorem closure_autOrderRatioSet : closure autOrderRatioSet.{u} = Set.Ici 0 := by
  apply Set.Subset.antisymm
  · exact isClosed_Ici.closure_subset_iff.mpr
      (autOrderRatioSet_subset_Ioi.trans Set.Ioi_subset_Ici_self)
  · intro a ha
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨G, hG, hFin, hlo, hhi⟩ := exists_autOrderRatio_mem_Ioo.{u} ha hε
    refine ⟨Group.autOrderRatio G, autOrderRatio_mem_autOrderRatioSet G, ?_⟩
    rw [_root_.Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- **Main density theorem (subspace form)**: $\mathrm{Im}(f) = \{f(G) \mid G \in Ab_0\}$ is dense
in the topological subspace $[0, \infty)$. -/
theorem dense_autOrderRatioSet_Ici :
    Dense ((Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹' autOrderRatioSet.{u}) := by
  rw [Subtype.dense_iff, Subtype.image_preimage_coe,
    Set.inter_eq_right.mpr (autOrderRatioSet_subset_Ioi.trans Set.Ioi_subset_Ici_self),
    closure_autOrderRatioSet]

private lemma accPt_of_closure_eq_Ici {S : Set ℝ} (hcl : closure S = Set.Ici 0) {a : ℝ}
    (ha : 0 ≤ a) : AccPt a (Filter.principal S) := by
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have ha' : a + ε / 2 ∈ closure S := by
    rw [hcl]
    change 0 ≤ a + ε / 2
    linarith
  obtain ⟨y, hyS, hdist⟩ := Metric.mem_closure_iff.mp ha' (ε / 4) (by linarith)
  rw [_root_.Real.dist_eq, abs_lt] at hdist
  have hy_ball : y ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, _root_.Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  exact ⟨y, ⟨hball hy_ball, hyS⟩, by linarith⟩

/-- Every nonnegative real number $a \ge 0$ is an accumulation point of $\mathrm{Im}(f)$. -/
theorem accPt_autOrderRatioSet {a : ℝ} (ha : 0 ≤ a) :
    AccPt a (Filter.principal autOrderRatioSet.{u}) :=
  accPt_of_closure_eq_Ici closure_autOrderRatioSet ha

/-- Boundary non-attainment: $0$ lies in $\overline{\mathrm{Im}(f)} \setminus \mathrm{Im}(f)$, so
$0$ is an accumulation point of $\mathrm{Im}(f)$ not attained by any finite commutative group. -/
theorem zero_mem_closure_diff_autOrderRatioSet :
    (0 : ℝ) ∈ closure autOrderRatioSet.{u} \ autOrderRatioSet.{u} := by
  refine ⟨?_, zero_notMem_autOrderRatioSet⟩
  rw [closure_autOrderRatioSet]
  exact le_rfl

end CommGroup

namespace AddCommGroup

/-- The image of the automorphism-order ratio across all finite additive commutative groups has
topological closure $[0, \infty)$. -/
theorem closure_autOrderRatioSet : closure autOrderRatioSet.{u} = Set.Ici 0 := by
  rw [autOrderRatioSet_eq_commGroup, CommGroup.closure_autOrderRatioSet]

/-- The image of the automorphism-order ratio across all finite additive commutative groups is
dense in $[0, \infty)$. -/
theorem dense_autOrderRatioSet_Ici :
    Dense ((Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹' autOrderRatioSet.{u}) := by
  rw [autOrderRatioSet_eq_commGroup]
  exact CommGroup.dense_autOrderRatioSet_Ici

/-- Every nonnegative real number $a \ge 0$ is an accumulation point of
`AddCommGroup.autOrderRatioSet`. -/
theorem accPt_autOrderRatioSet {a : ℝ} (ha : 0 ≤ a) :
    AccPt a (Filter.principal autOrderRatioSet.{u}) := by
  rw [autOrderRatioSet_eq_commGroup]
  exact CommGroup.accPt_autOrderRatioSet ha

end AddCommGroup

namespace Group

/-- The image $\{f(G) \mid G \text{ finite group}\} \subseteq \mathbb{R}$ of the automorphism-order
ratio across all finite groups (not necessarily abelian) in `Type u`. -/
def autOrderRatioSet : Set ℝ :=
  { r : ℝ | ∃ (G : Type u) (_ : Group G) (_ : Finite G), autOrderRatio G = r }

/-- Definitional unfolding of `Group.autOrderRatioSet`. -/
theorem autOrderRatioSet_def :
    autOrderRatioSet.{u} =
      { r : ℝ | ∃ (G : Type u) (_ : Group G) (_ : Finite G), autOrderRatio G = r } := by
  rfl

@[simp, grind =]
theorem mem_autOrderRatioSet_iff {r : ℝ} :
    r ∈ autOrderRatioSet.{u} ↔
      ∃ (G : Type u) (_ : Group G) (_ : Finite G), autOrderRatio G = r := by
  rfl

/-- Every finite group $G$ in `Type u` contributes $f(G)$ to `Group.autOrderRatioSet.{u}`. -/
theorem autOrderRatio_mem_autOrderRatioSet (G : Type u) [Group G] [Finite G] :
    autOrderRatio G ∈ autOrderRatioSet.{u} :=
  ⟨G, inferInstance, inferInstance, rfl⟩

/-- Universe invariance of `Group.autOrderRatioSet` across all universe levels. -/
theorem autOrderRatioSet_univ_eq : autOrderRatioSet.{u} = autOrderRatioSet.{0} := by
  ext r
  simp only [mem_autOrderRatioSet_iff]
  constructor
  · rintro ⟨G, hG, hFin, rfl⟩
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin G
    have : Small.{0} G := ⟨Fin n, ⟨e⟩⟩
    exact ⟨Shrink.{0} G, inferInstance, Finite.of_equiv G (equivShrink G),
      autOrderRatio_congr Shrink.mulEquiv⟩
  · rintro ⟨G₀, hG₀, hFin₀, rfl⟩
    exact ⟨ULift.{u} G₀, inferInstance, inferInstance, autOrderRatio_ulift G₀⟩

/-- Every element of `Group.autOrderRatioSet` is strictly positive. -/
theorem autOrderRatioSet_subset_Ioi : autOrderRatioSet.{u} ⊆ Set.Ioi 0 := by
  rintro r ⟨G, hG, hFin, rfl⟩
  exact autOrderRatio_pos

/-- Zero is not attained as $f(G)$ by any finite group $G$. -/
theorem zero_notMem_autOrderRatioSet : (0 : ℝ) ∉ autOrderRatioSet.{u} :=
  fun h ↦ (lt_irrefl (0 : ℝ)) (autOrderRatioSet_subset_Ioi h)

end Group

namespace CommGroup

/-- The abelian automorphism-order ratio image `CommGroup.autOrderRatioSet` is contained in the
full finite-group automorphism-order ratio image `Group.autOrderRatioSet`. -/
theorem autOrderRatioSet_subset_groupAutOrderRatioSet :
    autOrderRatioSet.{u} ⊆ Group.autOrderRatioSet.{u} := by
  intro r hr
  rcases mem_autOrderRatioSet_iff.mp hr with ⟨G, hG, hFin, rfl⟩
  exact Group.mem_autOrderRatioSet_iff.mpr ⟨G, inferInstance, hFin, rfl⟩

end CommGroup

namespace Group

/-- The image of the automorphism-order ratio across all finite groups has topological closure
$[0, \infty)$. -/
theorem closure_autOrderRatioSet : closure autOrderRatioSet.{u} = Set.Ici 0 := by
  apply Set.Subset.antisymm
  · exact isClosed_Ici.closure_subset_iff.mpr
      (autOrderRatioSet_subset_Ioi.trans Set.Ioi_subset_Ici_self)
  · rw [← CommGroup.closure_autOrderRatioSet.{u}]
    exact closure_mono CommGroup.autOrderRatioSet_subset_groupAutOrderRatioSet

/-- The image of the automorphism-order ratio across all finite groups is dense in $[0, \infty)$.
-/
theorem dense_autOrderRatioSet_Ici :
    Dense ((Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹' autOrderRatioSet.{u}) := by
  rw [Subtype.dense_iff, Subtype.image_preimage_coe,
    Set.inter_eq_right.mpr (autOrderRatioSet_subset_Ioi.trans Set.Ioi_subset_Ici_self),
    closure_autOrderRatioSet]

/-- Every nonnegative real number $a \ge 0$ is an accumulation point of `Group.autOrderRatioSet`.
-/
theorem accPt_autOrderRatioSet {a : ℝ} (ha : 0 ≤ a) :
    AccPt a (Filter.principal autOrderRatioSet.{u}) := by
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨y, hyU, hyne⟩ := (accPt_iff_nhds.mp (CommGroup.accPt_autOrderRatioSet.{u} ha)) U hU
  exact ⟨y, ⟨hyU.1, CommGroup.autOrderRatioSet_subset_groupAutOrderRatioSet hyU.2⟩, hyne⟩

end Group

end Papers.arxiv_2412_18640

end
