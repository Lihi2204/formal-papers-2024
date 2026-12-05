module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabi Biswas, Nipen Saikia, "Some restricted
   partition functions in terms of 2-adic valuation", arXiv:2410.20064 (v1),
   https://arxiv.org/abs/2410.20064. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import Papers.arxiv_2410_20064.Preliminaries

import PaperLib.Combinatorics.Overpartition.Regular
import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Even-Denominator $2$-Adic Partition Identities: $\mathrm{pod}(n)$ and $p_e(n)$

Formal power series, analytic generating functions on $\lVert q \rVert < 1$, infinite $2$-adic
binomial products, bounded multiplicity-tuple formulas, and small-$n$ evaluations for
$\mathrm{pod}(n)$ (`Nat.Partition.podCount`) and $p_e(n)$ (`evenPartitionCount`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Formal dyadic bridge**: `evenPartitionCount_eq_binomialPartitionSum`,
  `hasProd_evenPartitionSeries`, `hasProd_int_evenPartitionSeries`.
- **$\mathrm{pod}(n)$**: `podVal` (API, `podVal_one_ne_four`, `hasPolyWeightGrowth_podVal`),
  `podCount_zero`, `hasProd_podSeries`, `podCount_eq_binomialPartitionSum`,
  `podCount_eq_sum_boundedMultiplicityTuples`, `tsum_podCount_eq_div_qPochhammerInf`,
  `tsum_podCount_eq_tprod_pnat`, `div_qPochhammerInf_pod_eq_tprod_pnat` (+ $\mathbb{C}/\mathbb{R}$),
  `image_sort_parts_filter_podVal_five`, `podCount_five`, `podCount_five_eq_choose_sum`.
- **$p_e(n)$**: `qPochhammerInf_sq_self_ne_zero`,
  `tsum_evenPartitionCount_eq_one_div_qPochhammerInf`, `tsum_evenPartitionCount_eq_tprod_pnat`,
  `one_div_qPochhammerInf_sq_eq_tprod_pnat` (+ $\mathbb{C}/\mathbb{R}$),
  `evenPartitionCount_eq_sum_boundedMultiplicityTuples`, `image_sort_parts_evenParts_eight`,
  `image_sort_parts_filter_padicValNat_eight`, `evenPartitionCount_eight`,
  `evenPartitionCount_eight_eq_choose_sum`.

## Source correspondence

`main.tex` (`arXiv:2410.20064v1`), lines 292–366:
- Theorem 2.10 (`\label{th5}`, `(2.8)`/`\label{4}`), Corollary 2.11 (`\label{thm3}`), Remark 2.12
  (lines 324–331): `podCount_zero`, `podVal`, `tsum_podCount_eq_tprod_pnat`,
  `podCount_eq_sum_boundedMultiplicityTuples`, `podCount_five_eq_choose_sum`.
- Theorem 2.13 (`\label{th6}`, `(2.9)`/`\label{5}`), Corollary 2.14 (`\label{thm4}`), Remark 2.15
  (lines 358–365): `tsum_evenPartitionCount_eq_tprod_pnat`,
  `evenPartitionCount_eq_sum_boundedMultiplicityTuples`, `evenPartitionCount_eight_eq_choose_sum`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_20064

open Filter
open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology Topology

/-! ### Formal Power Series Dyadic Bridge for $\prod_{n=1}^\infty (1 + X^n)^{v_2(n)}$ -/

private theorem eq_one_of_eq_expand_two {R : Type*} [CommRing R] {g : R⟦X⟧}
    (h0 : g.constantCoeff = 1) (hg : g = PowerSeries.expand 2 (NeZero.ne 2) g) : g = 1 := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa using h0
    · rw [hg, PowerSeries.coeff_expand 2 (NeZero.ne 2), PowerSeries.coeff_one]
      simp only [hn0, ↓reduceIte]
      split_ifs with hdvd
      · have hdiv0 : n / 2 ≠ 0 := by obtain ⟨m, rfl⟩ := hdvd; omega
        rw [ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) one_lt_two),
          PowerSeries.coeff_one]; simp only [hdiv0, ↓reduceIte]
      · rfl

private theorem mk_binomialPartitionSum_padicValNat_eq_evenPartitionSeries :
    (PowerSeries.mk fun n ↦ (binomialPartitionSum (padicValNat 2) n : ℤ)) =
      evenPartitionSeries ℤ := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  let E := PowerSeries.expand (R := ℤ) 2 (NeZero.ne 2)
  set F : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ (binomialPartitionSum (padicValNat 2) n : ℤ)
  let f : ℕ → ℤ⟦X⟧ := fun k ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) ^ padicValNat 2 (k + 1)
  have hF_prod : HasProd f F := hasProd_one_add_X_pow_binomial ℤ (padicValNat 2)
  have heven : HasProd (fun m : ℕ ↦ f (2 * m)) 1 :=
    hasProd_one.congr_fun fun m ↦ by dsimp only [f]; rw [padicValNat_two_of_odd ⟨m, rfl⟩, pow_zero]
  have hdist_exp : HasProd (fun m : ℕ ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (m + 1))))
      (E (Nat.Partition.distinctsSeries ℤ)) :=
    (PowerSeries.hasProd_expand_comp (Nat.Partition.hasProd_distinctsSeries ℤ) 2
      (NeZero.ne 2)).congr_fun fun m ↦ by simp [← pow_mul]
  have hF_exp : HasProd (fun m : ℕ ↦
      (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (m + 1))) ^ padicValNat 2 (m + 1)) (E F) :=
    (PowerSeries.hasProd_expand_comp hF_prod 2 (NeZero.ne 2)).congr_fun fun m ↦ by
      simp [f, ← pow_mul]
  have hodd : HasProd (fun m : ℕ ↦ f (2 * m + 1)) (E (Nat.Partition.distinctsSeries ℤ) * E F) :=
    (hdist_exp.mul hF_exp).congr_fun fun m ↦ by
      dsimp only [f]
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, padicValNat_two_mul_pos (Nat.succ_pos m),
        pow_add, pow_one]
  have hF_rec : F = E (Nat.Partition.distinctsSeries ℤ) * E F := by
    simpa only [one_mul] using hF_prod.unique (heven.even_mul_odd hodd)
  set G : ℤ⟦X⟧ := F * E (PowerSeries.pentagonalSeries ℤ)
  have hG_one : G = 1 := eq_one_of_eq_expand_two (by
    rw [map_mul, PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_pentagonalSeries,
      mul_one, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk,
      binomialPartitionSum_zero, Nat.cast_one]) (by
    calc G = E (Nat.Partition.distinctsSeries ℤ) * E F * E (PowerSeries.pentagonalSeries ℤ) := by
          dsimp only [G]; rw [← hF_rec]
      _ = E F * (E (Nat.Partition.distinctsSeries ℤ) * E (PowerSeries.pentagonalSeries ℤ)) := by
          ring
      _ = E F * E (E (PowerSeries.pentagonalSeries ℤ)) := by
          rw [← map_mul, Nat.Partition.distinctsSeries_mul_pentagonalSeries]
      _ = E G := by dsimp only [G]; rw [map_mul])
  calc F = F * (E (PowerSeries.pentagonalSeries ℤ) * E (Nat.Partition.partitionSeries ℤ)) := by
        rw [← map_mul, Nat.Partition.pentagonalSeries_mul_partitionSeries, map_one, mul_one]
    _ = G * E (Nat.Partition.partitionSeries ℤ) := (mul_assoc _ _ _).symm
    _ = evenPartitionSeries ℤ := by
        rw [hG_one, one_mul, evenPartitionSeries_eq_expand_two_partitionSeries]

/-- Combinatorial identity $p_e(n) = \mathrm{binomialPartitionSum}(v_2, n)$. -/
theorem evenPartitionCount_eq_binomialPartitionSum (n : ℕ) :
    evenPartitionCount n = binomialPartitionSum (padicValNat 2) n := by
  have hc :=
    congrArg (PowerSeries.coeff n) mk_binomialPartitionSum_padicValNat_eq_evenPartitionSeries
  rw [PowerSeries.coeff_mk, Nat.Partition.coeff_evenPartitionSeries] at hc
  exact Nat.cast_inj.mp hc.symm
/-- Formal infinite product for $p_e(n)$ in `R⟦X⟧` over any commutative semiring $R$. -/
theorem hasProd_evenPartitionSeries (R : Type*) [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun k : ℕ ↦ (1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1)) ^ padicValNat 2 (k + 1))
      (evenPartitionSeries R) := by
  have heq : (PowerSeries.mk fun n ↦ (binomialPartitionSum (padicValNat 2) n : R)) =
      evenPartitionSeries R := by
    ext n; rw [PowerSeries.coeff_mk, Nat.Partition.coeff_evenPartitionSeries]
    exact congrArg Nat.cast (evenPartitionCount_eq_binomialPartitionSum n).symm
  simpa only [heq] using hasProd_one_add_X_pow_binomial R (padicValNat 2)
/-- Formal infinite product for $p_e(n)$ in `ℤ⟦X⟧`. -/
theorem hasProd_int_evenPartitionSeries :
    HasProd (fun k : ℕ ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) ^ padicValNat 2 (k + 1))
      (PowerSeries.mk fun n ↦ (evenPartitionCount n : ℤ)) := by
  rw [← Nat.Partition.evenPartitionSeries_def]; exact hasProd_evenPartitionSeries ℤ

/-! ### Partitions with Odd Parts Distinct $\mathrm{pod}(n)$ -/

/-- Base case $\mathrm{pod}(0) = 1$. -/
theorem podCount_zero : Nat.Partition.podCount 0 = 1 := Nat.Partition.podCount_zero

/-- The $2$-adic weight for $\mathrm{pod}(n)$: $v_2(n)$ if even, $v_2(4n - 2)$ if odd. -/
def podVal (n : ℕ) : ℕ := if Even n then padicValNat 2 n else padicValNat 2 (4 * n - 2)
/-- Definitional unfolding of `podVal`. -/
theorem podVal_def (n : ℕ) :
    podVal n = if Even n then padicValNat 2 n else padicValNat 2 (4 * n - 2) := by rfl
/-- Evaluation `podVal 0 = 0`. -/
@[simp] theorem podVal_zero : podVal 0 = 0 := by simp [podVal_def, Nat.padicValNat_def]
/-- On even inputs, `podVal n = padicValNat 2 n`. -/
theorem podVal_of_even {n : ℕ} (h : Even n) : podVal n = padicValNat 2 n := by
  rw [podVal_def]; simp only [h, ↓reduceIte]
/-- On non-even inputs, `podVal n = padicValNat 2 (4 * n - 2)`. -/
theorem podVal_of_not_even {n : ℕ} (h : ¬ Even n) : podVal n = padicValNat 2 (4 * n - 2) := by
  rw [podVal_def]; simp only [h, ↓reduceIte]
/-- Even-index formula `podVal (2 * k) = padicValNat 2 (2 * k)`. -/
theorem podVal_two_mul (k : ℕ) : podVal (2 * k) = padicValNat 2 (2 * k) :=
  podVal_of_even (even_two_mul k)
/-- Positive even-index recurrence `podVal (2 * k) = 1 + padicValNat 2 k` for $k \ge 1$. -/
theorem podVal_two_mul_pos {k : ℕ} (hk : 1 ≤ k) : podVal (2 * k) = 1 + padicValNat 2 k := by
  rw [podVal_two_mul, padicValNat_two_mul_pos hk]
/-- Odd-index formula `podVal (2 * k - 1) = padicValNat 2 (4 * (2 * k - 1) - 2)` for $k \ge 1$. -/
theorem podVal_two_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    podVal (2 * k - 1) = padicValNat 2 (4 * (2 * k - 1) - 2) :=
  podVal_of_not_even (Nat.not_even_iff_odd.mpr ⟨k - 1, by omega⟩)
/-- For every odd natural number $n$, `podVal n = 1` since $v_2(4n - 2) = 1$. -/
theorem podVal_of_odd {n : ℕ} (h : Odd n) : podVal n = 1 := by
  have hn : 1 ≤ n := by obtain ⟨k, rfl⟩ := h; omega
  rw [podVal_of_not_even (Nat.not_even_iff_odd.mpr h), padicValNat_four_mul_sub_two hn]
/-- Non-constancy witness for `podVal`: `podVal 1 ≠ podVal 4` ($1 \ne 2$). -/
theorem podVal_one_ne_four : podVal 1 ≠ podVal 4 := by
  have h1 : podVal 1 = 1 := podVal_of_odd ⟨0, rfl⟩
  have h4 : podVal 4 = 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, podVal_two_mul_pos (by decide),
      show (2 : ℕ) = 2 * 1 from rfl, padicValNat_two_mul_pos one_pos,
      padicValNat_two_of_odd (n := 1) ⟨0, rfl⟩]
  omega
/-- The weight sequence `podVal` has polynomial weight growth (`podVal m ≤ m` for $m \ge 1$). -/
theorem hasPolyWeightGrowth_podVal : Combinatorics.HasPolyWeightGrowth podVal := by
  rw [Combinatorics.hasPolyWeightGrowth_iff]; refine ⟨1, 1, fun m hm ↦ ?_⟩; rw [one_mul, pow_one]
  by_cases hev : Even m
  · rw [podVal_of_even hev]; exact padicValNat_two_le hm
  · rw [podVal_of_odd (Nat.not_even_iff_odd.mp hev)]; exact hm

private theorem mk_binomialPartitionSum_podVal_eq_podSeries :
    (PowerSeries.mk fun n ↦ (binomialPartitionSum podVal n : ℤ)) = Nat.Partition.podSeries ℤ := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  let f : ℕ → ℤ⟦X⟧ := fun k ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) ^ podVal (k + 1)
  have heven : HasProd (fun m : ℕ ↦ f (2 * m)) (Nat.Partition.oddDistinctsSeries ℤ) :=
    (Nat.Partition.hasProd_oddDistinctsSeries ℤ).congr_fun fun m ↦ by
      dsimp only [f]; rw [podVal_of_odd ⟨m, rfl⟩, pow_one]
  have hout : ∀ k : ℕ, k ∉ Set.range (fun m : ℕ ↦ 2 * m + 1) →
      (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) ^ padicValNat 2 (k + 1) = 1 := fun k hk ↦ by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [padicValNat_two_of_odd ⟨m, rfl⟩, pow_zero]
    · exact absurd ⟨m, rfl⟩ hk
  have hodd : HasProd (fun m : ℕ ↦ f (2 * m + 1)) (evenPartitionSeries ℤ) :=
    ((Function.Injective.hasProd_iff (fun _ _ h ↦ by omega) hout).mpr
      (hasProd_evenPartitionSeries ℤ)).congr_fun fun m ↦ by
        dsimp only [Function.comp_apply, f]
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, podVal_two_mul]
  have hprod : Nat.Partition.oddDistinctsSeries ℤ * evenPartitionSeries ℤ =
      Nat.Partition.podSeries ℤ := by
    rw [evenPartitionSeries_eq_expand_two_partitionSeries,
      Nat.Partition.podSeries_eq_oddDistinctsSeries_mul_expand_partitionSeries]
  exact (hasProd_one_add_X_pow_binomial ℤ podVal).unique (hprod ▸ heven.even_mul_odd hodd)

/-- Combinatorial identity $\mathrm{pod}(n) = \mathrm{binomialPartitionSum}(\mathrm{podVal}, n)$. -/
theorem podCount_eq_binomialPartitionSum (n : ℕ) :
    Nat.Partition.podCount n = binomialPartitionSum podVal n := by
  have hc := congrArg (PowerSeries.coeff n) mk_binomialPartitionSum_podVal_eq_podSeries
  rw [PowerSeries.coeff_mk, Nat.Partition.coeff_podSeries] at hc; exact Nat.cast_inj.mp hc.symm
/-- Formal infinite product for $\mathrm{pod}(n)$ in `R⟦X⟧` over any commutative semiring $R$. -/
theorem hasProd_podSeries (R : Type*) [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun k : ℕ ↦ (1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1)) ^ podVal (k + 1))
      (Nat.Partition.podSeries R) := by
  have heq : (PowerSeries.mk fun n ↦ (binomialPartitionSum podVal n : R)) =
      Nat.Partition.podSeries R := by
    ext n; rw [PowerSeries.coeff_mk, Nat.Partition.coeff_podSeries,
      podCount_eq_binomialPartitionSum]
  simpa only [heq] using hasProd_one_add_X_pow_binomial R podVal
/-- Formal infinite product for $\mathrm{pod}(n)$ in `ℤ⟦X⟧`. -/
theorem hasProd_int_podSeries :
    HasProd (fun k : ℕ ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) ^ podVal (k + 1))
      (PowerSeries.mk fun n ↦ (Nat.Partition.podCount n : ℤ)) := by
  rw [← Nat.Partition.podSeries_def]; exact hasProd_podSeries ℤ
/-- Bounded multiplicity-tuple formula for $\mathrm{pod}(n)$. -/
theorem podCount_eq_sum_boundedMultiplicityTuples (n : ℕ) :
    Nat.Partition.podCount n =
      ∑ t ∈ boundedMultiplicityTuples podVal n, ∏ k : Fin n, (podVal (k.1 + 1)).choose (t k) := by
  rw [podCount_eq_binomialPartitionSum, binomialPartitionSum_def]
/-- Unrestricted multiplicity-tuple formula for $\mathrm{pod}(n)$. -/
theorem podCount_eq_sum_multiplicityTuples (n : ℕ) :
    Nat.Partition.podCount n =
      ∑ t ∈ multiplicityTuples n, ∏ k : Fin n, (podVal (k.1 + 1)).choose (t k) := by
  rw [podCount_eq_binomialPartitionSum, binomialPartitionSum_eq_sum_multiplicityTuples]
/-- Partition-indexed binomial-product formula for $\mathrm{pod}(n)$ over all partitions of $n$. -/
theorem podCount_eq_sum_partitions (n : ℕ) :
    Nat.Partition.podCount n =
      ∑ p : Nat.Partition n, ∏ k ∈ Finset.Icc 1 n, (podVal k).choose (p.parts.count k) := by
  rw [podCount_eq_binomialPartitionSum, binomialPartitionSum_eq_sum_partitions]
/-- Filtered partition-indexed binomial-product formula for $\mathrm{pod}(n)$. -/
theorem podCount_eq_sum_filter_partitions (n : ℕ) :
    Nat.Partition.podCount n =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
        (fun p ↦ ∀ k ∈ Finset.Icc 1 n, p.parts.count k ≤ podVal k),
        ∏ k ∈ Finset.Icc 1 n, (podVal k).choose (p.parts.count k) := by
  rw [podCount_eq_binomialPartitionSum, binomialPartitionSum_eq_sum_filter_partitions]

/-! ### Analytic Generating Functions and Infinite Products -/

section AnalyticIdentities
variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private theorem norm_sq_lt_one {q : 𝕜} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

omit [CompleteSpace 𝕜] in
/-- Non-vanishing of $(q^2; q^2)_\infty$ on $\lVert q \rVert < 1$ in a normed field `𝕜`. -/
theorem qPochhammerInf_sq_self_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 := qPochhammerInf_self_ne_zero (norm_sq_lt_one hq)
/-- Complex specialization of `qPochhammerInf_sq_self_ne_zero`. -/
theorem qPochhammerInf_complex_sq_self_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 := qPochhammerInf_sq_self_ne_zero hq
/-- Real specialization of `qPochhammerInf_sq_self_ne_zero`. -/
theorem qPochhammerInf_real_sq_self_ne_zero {q : ℝ} (hq : |q| < 1) :
    TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
  qPochhammerInf_sq_self_ne_zero (by rwa [Real.norm_eq_abs])

/-! #### Analytic Generating Function and $2$-Adic Product for $p_e(n)$ -/

omit [CompleteSpace 𝕜] in
/-- Absolute summability of $\sum_{n=0}^\infty p_e(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_norm_evenPartitionCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(evenPartitionCount n : 𝕜) * q ^ n‖ :=
  Nat.Partition.summable_norm_evenPartitionCount_mul_pow hq
/-- Summability of $\sum_{n=0}^\infty p_e(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_evenPartitionCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (evenPartitionCount n : 𝕜) * q ^ n :=
  (summable_norm_evenPartitionCount_mul_pow hq).of_norm
/-- Complex specialization of `summable_evenPartitionCount_mul_pow`. -/
theorem summable_complex_evenPartitionCount_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (evenPartitionCount n : ℂ) * q ^ n :=
  summable_evenPartitionCount_mul_pow hq
/-- Real specialization of `summable_evenPartitionCount_mul_pow`. -/
theorem summable_real_evenPartitionCount_mul_pow {q : ℝ} (hq : |q| < 1) :
    Summable fun n : ℕ ↦ (evenPartitionCount n : ℝ) * q ^ n :=
  summable_evenPartitionCount_mul_pow (by rwa [Real.norm_eq_abs])
/-- Analytic generating function $\sum_{n=0}^\infty p_e(n) q^n = \frac{1}{(q^2; q^2)_\infty}$. -/
theorem tsum_evenPartitionCount_eq_one_div_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (evenPartitionCount n : 𝕜) * q ^ n) = 1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
  Nat.Partition.tsum_evenPartitionCount_eq_one_div_qPochhammerInf hq
/-- Complex specialization of `tsum_evenPartitionCount_eq_one_div_qPochhammerInf`. -/
theorem tsum_complex_evenPartitionCount_eq_one_div_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (evenPartitionCount n : ℂ) * q ^ n) = 1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
  tsum_evenPartitionCount_eq_one_div_qPochhammerInf hq
/-- Real specialization of `tsum_evenPartitionCount_eq_one_div_qPochhammerInf`. -/
theorem tsum_real_evenPartitionCount_eq_one_div_qPochhammerInf {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (evenPartitionCount n : ℝ) * q ^ n) = 1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
  tsum_evenPartitionCount_eq_one_div_qPochhammerInf (by rwa [Real.norm_eq_abs])

private theorem hasProd_inv_one_sub_pow_even {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 / (1 - q ^ (2 * (k + 1))))
      (1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
  have hq2 := norm_sq_lt_one hq
  have hp : HasProd (fun k : ℕ ↦ ((1 - (q ^ 2) ^ (k + 1)) ^ (1 : ℕ))⁻¹)
      (∑' n : ℕ, (Fintype.card (Nat.Partition n) : 𝕜) * (q ^ 2) ^ n) := by
    simpa only [Combinatorics.weightedPartitionCount_const_one] using
      Combinatorics.hasProd_weightedPartitionCount (𝕜 := 𝕜)
        Combinatorics.hasPolyWeightGrowth_const_one hq2
  rw [tsum_card_partition_eq_one_div_qPochhammerInf hq2] at hp
  exact hp.congr_fun fun k ↦ by rw [pow_one, ← pow_mul, one_div]

/-- Euler product $\sum_{n=0}^\infty p_e(n) q^n = \prod_{n \in \mathbb{N}_+} (1 - q^{2n})^{-1}$. -/
theorem tsum_evenPartitionCount_eq_tprod_inv_even {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (evenPartitionCount n : 𝕜) * q ^ n) = ∏' n : ℕ+, (1 / (1 - q ^ (2 * (n : ℕ)))) := by
  rw [tsum_evenPartitionCount_eq_one_div_qPochhammerInf hq,
    tprod_pnat_eq_tprod_succ (f := fun n : ℕ ↦ 1 / (1 - q ^ (2 * n))),
    (hasProd_inv_one_sub_pow_even hq).tprod_eq]
/-- Iterated dyadic product expansion for $p_e(n)$ on $\lVert q \rVert < 1$. -/
theorem tsum_evenPartitionCount_eq_tprod_dyadic {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (evenPartitionCount n : 𝕜) * q ^ n) =
      ∏' n : ℕ+, ∏' k : ℕ, (1 + q ^ (2 ^ k * (2 * (n : ℕ)))) := by
  rw [tsum_evenPartitionCount_eq_tprod_inv_even hq]
  exact tprod_congr fun n ↦ inv_one_sub_pow_even_eq_tprod_two_pow hq n.2
/-- `HasSum` identity $\sum_n p_e(n) q^n = \prod_{n \in \mathbb{N}_+} (1 + q^n)^{v_2(n)}$. -/
theorem hasSum_evenPartitionCount_eq_tprod_pnat {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (evenPartitionCount n : 𝕜) * q ^ n)
      (∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ padicValNat 2 (n : ℕ)) :=
  hasSum_pnat_of_hasProd_int hasPolyWeightGrowth_padicValNat_two hasProd_int_evenPartitionSeries hq
/-- Complex specialization of `hasSum_evenPartitionCount_eq_tprod_pnat`. -/
theorem hasSum_complex_evenPartitionCount_eq_tprod_pnat {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (evenPartitionCount n : ℂ) * q ^ n)
      (∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ padicValNat 2 (n : ℕ)) :=
  hasSum_evenPartitionCount_eq_tprod_pnat hq
/-- Real specialization of `hasSum_evenPartitionCount_eq_tprod_pnat`. -/
theorem hasSum_real_evenPartitionCount_eq_tprod_pnat {q : ℝ} (hq : |q| < 1) :
    HasSum (fun n : ℕ ↦ (evenPartitionCount n : ℝ) * q ^ n)
      (∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ padicValNat 2 (n : ℕ)) :=
  hasSum_evenPartitionCount_eq_tprod_pnat (by rwa [Real.norm_eq_abs])
/-- Analytic $2$-adic product $\sum_n p_e(n) q^n = \prod_{n \ge 1} (1 + q^n)^{v_2(n)}$. -/
theorem tsum_evenPartitionCount_eq_tprod_pnat {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (evenPartitionCount n : 𝕜) * q ^ n) =
      ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ padicValNat 2 (n : ℕ) :=
  tsum_eq_tprod_pnat_of_hasProd_int hasPolyWeightGrowth_padicValNat_two
    hasProd_int_evenPartitionSeries hq
/-- Complex specialization of `tsum_evenPartitionCount_eq_tprod_pnat`. -/
theorem tsum_complex_evenPartitionCount_eq_tprod_pnat {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (evenPartitionCount n : ℂ) * q ^ n) =
      ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ padicValNat 2 (n : ℕ) :=
  tsum_evenPartitionCount_eq_tprod_pnat hq
/-- Real specialization of `tsum_evenPartitionCount_eq_tprod_pnat`. -/
theorem tsum_real_evenPartitionCount_eq_tprod_pnat {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (evenPartitionCount n : ℝ) * q ^ n) =
      ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ padicValNat 2 (n : ℕ) :=
  tsum_evenPartitionCount_eq_tprod_pnat (by rwa [Real.norm_eq_abs])
/-- $\mathbb{N}$-indexed analytic $2$-adic product representation of $p_e(n)$. -/
theorem tsum_evenPartitionCount_eq_tprod {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (evenPartitionCount n : 𝕜) * q ^ n) =
      ∏' k : ℕ, (1 + q ^ (k + 1)) ^ padicValNat 2 (k + 1) :=
  tsum_eq_tprod_of_hasProd_int hasPolyWeightGrowth_padicValNat_two
    hasProd_int_evenPartitionSeries hq
/-- Complex specialization of `tsum_evenPartitionCount_eq_tprod`. -/
theorem tsum_complex_evenPartitionCount_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (evenPartitionCount n : ℂ) * q ^ n) =
      ∏' k : ℕ, (1 + q ^ (k + 1)) ^ padicValNat 2 (k + 1) := tsum_evenPartitionCount_eq_tprod hq
/-- Real specialization of `tsum_evenPartitionCount_eq_tprod`. -/
theorem tsum_real_evenPartitionCount_eq_tprod {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (evenPartitionCount n : ℝ) * q ^ n) =
      ∏' k : ℕ, (1 + q ^ (k + 1)) ^ padicValNat 2 (k + 1) :=
  tsum_evenPartitionCount_eq_tprod (by rwa [Real.norm_eq_abs])
/-- Direct identity $\frac{1}{(q^2; q^2)_\infty} = \prod_{n \ge 1} (1 + q^n)^{v_2(n)}$. -/
theorem one_div_qPochhammerInf_sq_eq_tprod_pnat {q : 𝕜} (hq : ‖q‖ < 1) :
    1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
      ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ padicValNat 2 (n : ℕ) := by
  rw [← tsum_evenPartitionCount_eq_one_div_qPochhammerInf hq,
    tsum_evenPartitionCount_eq_tprod_pnat hq]

/-! #### Analytic Generating Function and $2$-Adic Product for $\mathrm{pod}(n)$ -/

private theorem hasProd_one_add_pow_odd_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 + q ^ (2 * k + 1)) (TauCeti.qPochhammerInf (-q) (q ^ 2)) := by
  have hq2 := norm_sq_lt_one hq
  have hp := (multipliable_one_add_of_summable
    (((summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2).mul_left ‖q‖).congr fun k ↦ by
      rw [← norm_pow, ← norm_mul, ← pow_mul, ← pow_succ'] :
      Summable fun k : ℕ ↦ ‖q ^ (2 * k + 1)‖)).hasProd
  have htprod : (∏' k : ℕ, (1 + q ^ (2 * k + 1))) = TauCeti.qPochhammerInf (-q) (q ^ 2) := by
    rw [QSeries.qPochhammerInf_eq_tprod (-q) hq2]
    exact tprod_congr fun k ↦ by rw [neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ']
  rwa [htprod] at hp

omit [CompleteSpace 𝕜] in
/-- Absolute summability of $\sum_{n=0}^\infty \mathrm{pod}(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_norm_podCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(Nat.Partition.podCount n : 𝕜) * q ^ n‖ :=
  summable_norm_of_hasProd_int hasPolyWeightGrowth_podVal hasProd_int_podSeries hq
/-- Summability of $\sum_{n=0}^\infty \mathrm{pod}(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_podCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (Nat.Partition.podCount n : 𝕜) * q ^ n :=
  (summable_norm_podCount_mul_pow hq).of_norm
/-- Complex specialization of `summable_podCount_mul_pow`. -/
theorem summable_complex_podCount_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (Nat.Partition.podCount n : ℂ) * q ^ n := summable_podCount_mul_pow hq
/-- Real specialization of `summable_podCount_mul_pow`. -/
theorem summable_real_podCount_mul_pow {q : ℝ} (hq : |q| < 1) :
    Summable fun n : ℕ ↦ (Nat.Partition.podCount n : ℝ) * q ^ n :=
  summable_podCount_mul_pow (by rwa [Real.norm_eq_abs])
/-- Analytic generating function $\sum_{n=0}^\infty \mathrm{pod}(n) q^n =
(-q; q^2)_\infty / (q^2; q^2)_\infty$. -/
theorem tsum_podCount_eq_div_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Nat.Partition.podCount n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
  (Nat.Partition.hasSum_podSeries_eval (𝕜 := 𝕜) hq).tsum_eq
/-- Complex specialization of `tsum_podCount_eq_div_qPochhammerInf`. -/
theorem tsum_complex_podCount_eq_div_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Nat.Partition.podCount n : ℂ) * q ^ n) =
      TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
  tsum_podCount_eq_div_qPochhammerInf hq
/-- Real specialization of `tsum_podCount_eq_div_qPochhammerInf`. -/
theorem tsum_real_podCount_eq_div_qPochhammerInf {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (Nat.Partition.podCount n : ℝ) * q ^ n) =
      TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
  tsum_podCount_eq_div_qPochhammerInf (by rwa [Real.norm_eq_abs])
/-- Quotient product expansion for $\mathrm{pod}(n)$ on $\lVert q \rVert < 1$. -/
theorem tsum_podCount_eq_tprod_div_even {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Nat.Partition.podCount n : 𝕜) * q ^ n) =
      ∏' n : ℕ+, ((1 + q ^ (2 * (n : ℕ) - 1)) / (1 - q ^ (2 * (n : ℕ)))) := by
  rw [tsum_podCount_eq_div_qPochhammerInf hq,
    tprod_pnat_eq_tprod_succ (f := fun n : ℕ ↦ (1 + q ^ (2 * n - 1)) / (1 - q ^ (2 * n)))]
  have hp : HasProd (fun k : ℕ ↦ (1 + q ^ (2 * (k + 1) - 1)) / (1 - q ^ (2 * (k + 1))))
      (TauCeti.qPochhammerInf (-q) (q ^ 2) * (1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))) :=
    ((hasProd_one_add_pow_odd_eq_qPochhammerInf hq).mul
      (hasProd_inv_one_sub_pow_even hq)).congr_fun fun k ↦ by
        rw [mul_one_div, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  rw [mul_one_div] at hp; exact hp.tprod_eq.symm
/-- Iterated dyadic product expansion for $\mathrm{pod}(n)$ on $\lVert q \rVert < 1$. -/
theorem tsum_podCount_eq_tprod_dyadic {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Nat.Partition.podCount n : 𝕜) * q ^ n) =
      ∏' n : ℕ+, ((1 + q ^ (2 * (n : ℕ) - 1)) * ∏' k : ℕ, (1 + q ^ (2 ^ k * (2 * (n : ℕ))))) := by
  rw [tsum_podCount_eq_tprod_div_even hq]
  exact tprod_congr fun n ↦ by
    rw [div_eq_mul_one_div]
    exact congrArg ((1 + q ^ (2 * (n : ℕ) - 1)) * ·) (inv_one_sub_pow_even_eq_tprod_two_pow hq n.2)
/-- `HasSum` identity for $\mathrm{pod}(n)$ as a $\mathbb{N}_+$-indexed $2$-adic product. -/
theorem hasSum_podCount_eq_tprod_pnat {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (Nat.Partition.podCount n : 𝕜) * q ^ n)
      (∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ podVal n) :=
  hasSum_pnat_of_hasProd_int hasPolyWeightGrowth_podVal hasProd_int_podSeries hq
/-- Complex specialization of `hasSum_podCount_eq_tprod_pnat`. -/
theorem hasSum_complex_podCount_eq_tprod_pnat {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (Nat.Partition.podCount n : ℂ) * q ^ n)
      (∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ podVal n) := hasSum_podCount_eq_tprod_pnat hq
/-- Real specialization of `hasSum_podCount_eq_tprod_pnat`. -/
theorem hasSum_real_podCount_eq_tprod_pnat {q : ℝ} (hq : |q| < 1) :
    HasSum (fun n : ℕ ↦ (Nat.Partition.podCount n : ℝ) * q ^ n)
      (∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ podVal n) :=
  hasSum_podCount_eq_tprod_pnat (by rwa [Real.norm_eq_abs])
/-- Analytic $2$-adic product representation of $\mathrm{pod}(n)$ on $\lVert q \rVert < 1$. -/
theorem tsum_podCount_eq_tprod_pnat {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Nat.Partition.podCount n : 𝕜) * q ^ n) =
      ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ podVal n :=
  tsum_eq_tprod_pnat_of_hasProd_int hasPolyWeightGrowth_podVal hasProd_int_podSeries hq
/-- Complex specialization of `tsum_podCount_eq_tprod_pnat`. -/
theorem tsum_complex_podCount_eq_tprod_pnat {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Nat.Partition.podCount n : ℂ) * q ^ n) =
      ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ podVal n := tsum_podCount_eq_tprod_pnat hq
/-- Real specialization of `tsum_podCount_eq_tprod_pnat`. -/
theorem tsum_real_podCount_eq_tprod_pnat {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (Nat.Partition.podCount n : ℝ) * q ^ n) =
      ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ podVal n :=
  tsum_podCount_eq_tprod_pnat (by rwa [Real.norm_eq_abs])
/-- $\mathbb{N}$-indexed analytic $2$-adic product representation of $\mathrm{pod}(n)$. -/
theorem tsum_podCount_eq_tprod {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Nat.Partition.podCount n : 𝕜) * q ^ n) =
      ∏' k : ℕ, (1 + q ^ (k + 1)) ^ podVal (k + 1) :=
  tsum_eq_tprod_of_hasProd_int hasPolyWeightGrowth_podVal hasProd_int_podSeries hq
/-- Complex specialization of `tsum_podCount_eq_tprod`. -/
theorem tsum_complex_podCount_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Nat.Partition.podCount n : ℂ) * q ^ n) =
      ∏' k : ℕ, (1 + q ^ (k + 1)) ^ podVal (k + 1) := tsum_podCount_eq_tprod hq
/-- Real specialization of `tsum_podCount_eq_tprod`. -/
theorem tsum_real_podCount_eq_tprod {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (Nat.Partition.podCount n : ℝ) * q ^ n) =
      ∏' k : ℕ, (1 + q ^ (k + 1)) ^ podVal (k + 1) :=
  tsum_podCount_eq_tprod (by rwa [Real.norm_eq_abs])
/-- Direct identity $(-q; q^2)_\infty / (q^2; q^2)_\infty =
\prod_{n \in \mathbb{N}_+} (1 + q^n)^{\mathrm{podVal}(n)}$. -/
theorem div_qPochhammerInf_pod_eq_tprod_pnat {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
      ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ podVal n := by
  rw [← tsum_podCount_eq_div_qPochhammerInf hq, tsum_podCount_eq_tprod_pnat hq]

end AnalyticIdentities

/-! ### Combinatorial Multiplicity Formulas for $p_e(n)$ -/

/-- Bounded multiplicity-tuple formula for $p_e(n)$. -/
theorem evenPartitionCount_eq_sum_boundedMultiplicityTuples (n : ℕ) :
    evenPartitionCount n =
      ∑ t ∈ boundedMultiplicityTuples (padicValNat 2) n,
        ∏ k : Fin n, (padicValNat 2 (k.1 + 1)).choose (t k) := by
  rw [evenPartitionCount_eq_binomialPartitionSum, binomialPartitionSum_def]
/-- Unrestricted multiplicity-tuple formula for $p_e(n)$. -/
theorem evenPartitionCount_eq_sum_multiplicityTuples (n : ℕ) :
    evenPartitionCount n =
      ∑ t ∈ multiplicityTuples n, ∏ k : Fin n, (padicValNat 2 (k.1 + 1)).choose (t k) := by
  rw [evenPartitionCount_eq_binomialPartitionSum, binomialPartitionSum_eq_sum_multiplicityTuples]
/-- Partition-indexed binomial-product formula for $p_e(n)$ over all partitions of $n$. -/
theorem evenPartitionCount_eq_sum_partitions (n : ℕ) :
    evenPartitionCount n =
      ∑ p : Nat.Partition n, ∏ k ∈ Finset.Icc 1 n, (padicValNat 2 k).choose (p.parts.count k) := by
  rw [evenPartitionCount_eq_binomialPartitionSum, binomialPartitionSum_eq_sum_partitions]
/-- Filtered partition-indexed binomial-product formula for $p_e(n)$. -/
theorem evenPartitionCount_eq_sum_filter_partitions (n : ℕ) :
    evenPartitionCount n =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
        (fun p ↦ ∀ k ∈ Finset.Icc 1 n, p.parts.count k ≤ padicValNat 2 k),
        ∏ k ∈ Finset.Icc 1 n, (padicValNat 2 k).choose (p.parts.count k) := by
  rw [evenPartitionCount_eq_binomialPartitionSum, binomialPartitionSum_eq_sum_filter_partitions]

/-! ### Concrete Benchmark Evaluations at $n = 5$ and $n = 8$ -/

private def ofList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) : Nat.Partition n :=
  ⟨l, fun ha ↦ hl _ (Multiset.mem_coe.mp ha), (Multiset.sum_coe l).trans hs⟩
private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))
private theorem count_parts_eq_count_sort {n : ℕ} (p : Nat.Partition n) (k : ℕ) :
    p.parts.count k = (p.parts.sort (· ≥ ·)).count k := by
  rw [← Multiset.coe_count, Multiset.sort_eq]
private theorem v2_two_mul {m k : ℕ} (hm : 0 < m) (h : padicValNat 2 m = k) :
    padicValNat 2 (2 * m) = k + 1 := by rw [padicValNat_two_mul_pos hm, h, add_comm]
private theorem v2_1 : padicValNat 2 1 = 0 := padicValNat_two_of_odd ⟨0, rfl⟩
private theorem v2_2 : padicValNat 2 2 = 1 := v2_two_mul one_pos v2_1
private theorem v2_3 : padicValNat 2 3 = 0 := padicValNat_two_of_odd ⟨1, rfl⟩
private theorem v2_4 : padicValNat 2 4 = 2 := v2_two_mul (by decide) v2_2
private theorem v2_5 : padicValNat 2 5 = 0 := padicValNat_two_of_odd ⟨2, rfl⟩
private theorem v2_6 : padicValNat 2 6 = 1 := v2_two_mul (by decide) v2_3
private theorem v2_7 : padicValNat 2 7 = 0 := padicValNat_two_of_odd ⟨3, rfl⟩
private theorem v2_8 : padicValNat 2 8 = 3 := v2_two_mul (by decide) v2_4
private theorem podVal_1 : podVal 1 = 1 := podVal_of_odd ⟨0, rfl⟩
private theorem podVal_2 : podVal 2 = 1 := by rw [podVal_of_even ⟨1, rfl⟩, v2_2]
private theorem podVal_3 : podVal 3 = 1 := podVal_of_odd ⟨1, rfl⟩
private theorem podVal_4 : podVal 4 = 2 := by rw [podVal_of_even ⟨2, rfl⟩, v2_4]
private theorem podVal_5 : podVal 5 = 1 := podVal_of_odd ⟨2, rfl⟩

private theorem forall_Icc_five_iff (P : ℕ → Prop) :
    (∀ k ∈ Finset.Icc 1 5, P k) ↔ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 := by
  refine ⟨fun h ↦ ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide)⟩, fun ⟨_, _, _, _, _⟩ k hk ↦ ?_⟩
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hk; interval_cases k <;> assumption

/-- Filtered partitions of $5$ for `podVal` have sorted parts $[5]$, $[4, 1]$, and $[3, 2]$. -/
theorem image_sort_parts_filter_podVal_five :
    ((Finset.univ : Finset (Nat.Partition 5)).filter
      (fun p ↦ ∀ k ∈ Finset.Icc 1 5, p.parts.count k ≤ podVal k)).image
      (fun p ↦ p.parts.sort (· ≥ ·)) = {[5], [4, 1], [3, 2]} := by
  ext l; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simp_rw [count_parts_eq_count_sort] at hp
    rw [forall_Icc_five_iff, podVal_1, podVal_2, podVal_3, podVal_4, podVal_5] at hp
    rcases Nat.Partition.sort_parts_five p with h | h | h | h | h | h | h <;>
      rw [h] at hp ⊢ <;> first | decide | (exfalso; revert hp; decide)
  · rintro (rfl | rfl | rfl) <;>
      refine ⟨ofList 5 _ (by decide) rfl, ?_, sort_coe_of_pairwise (by decide)⟩ <;>
      · rw [forall_Icc_five_iff, podVal_1, podVal_2, podVal_3, podVal_4, podVal_5]
        dsimp only [ofList]; simp only [Multiset.coe_count]; decide

/-- Partitions of $5$ with odd parts distinct are $[5]$, $[4, 1]$, $[3, 2]$, and $[2, 2, 1]$. -/
theorem image_sort_parts_oddDistinctParts_five :
    (Nat.Partition.oddDistinctParts 5).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[5], [4, 1], [3, 2], [2, 2, 1]} := by
  ext l; simp only [Finset.mem_image, Nat.Partition.mem_oddDistinctParts,
    Nat.Partition.isOddDistinctPart_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h1 : p.parts.count 1 ≤ 1 := by
      by_cases hm : 1 ∈ p.parts
      · exact hp 1 hm ⟨0, rfl⟩
      · rw [Multiset.count_eq_zero_of_notMem hm]; exact Nat.zero_le 1
    rw [count_parts_eq_count_sort] at h1
    rcases Nat.Partition.sort_parts_five p with h | h | h | h | h | h | h <;>
      rw [h] at h1 ⊢ <;> first | decide | (exfalso; revert h1; decide)
  · rintro (rfl | rfl | rfl | rfl) <;>
      refine ⟨ofList 5 _ (by decide) rfl, fun a ha _ ↦ ?_, sort_coe_of_pairwise (by decide)⟩ <;>
      · dsimp only [ofList] at ha ⊢; rw [Multiset.mem_coe] at ha
        rw [Multiset.coe_count]; revert a; decide

/-- Exact evaluation $\mathrm{pod}(5) = 4$. -/
theorem podCount_five : Nat.Partition.podCount 5 = 4 := by
  rw [Nat.Partition.podCount_def,
    ← Finset.card_image_of_injective _ (Nat.Partition.sort_parts_injective (n := 5)),
    image_sort_parts_oddDistinctParts_five]; decide
/-- Binomial-sum evaluation of $\mathrm{pod}(5)$ from $[5]$, $[4, 1]$, and $[3, 2]$. -/
theorem podCount_five_eq_choose_sum :
    Nat.Partition.podCount 5 =
      (podVal 5).choose 1 + (podVal 4).choose 1 * (podVal 1).choose 1 +
        (podVal 3).choose 1 * (podVal 2).choose 1 := by
  rw [podCount_five, podVal_1, podVal_2, podVal_3, podVal_4, podVal_5]; decide

private theorem forall_Icc_eight_iff (P : ℕ → Prop) :
    (∀ k ∈ Finset.Icc 1 8, P k) ↔ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 ∧ P 8 := by
  refine ⟨fun h ↦ ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide)⟩,
    fun ⟨_, _, _, _, _, _, _, _⟩ k hk ↦ ?_⟩
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hk; interval_cases k <;> assumption

/-- Even-part partitions of $8$ are $[8]$, $[6, 2]$, $[4, 4]$, $[4, 2, 2]$, and $[2, 2, 2, 2]$. -/
theorem image_sort_parts_evenParts_eight :
    (evenParts 8).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[8], [6, 2], [4, 4], [4, 2, 2], [2, 2, 2, 2]} := by
  ext l; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp, rfl⟩
    let q : Nat.Partition 4 := evenPartsEquiv 4 ⟨p, hp⟩
    have hpq : p.parts = ((q.parts.sort (· ≥ ·)).map (2 * ·) : List ℕ) := by
      have hsymm := congrArg (fun x ↦ x.1.parts) ((evenPartsEquiv 4).symm_apply_apply ⟨p, hp⟩)
      calc p.parts = q.parts.map (2 * ·) := by
            simpa only [Nat.Partition.evenPartsEquiv_symm_apply_parts] using hsymm.symm
        _ = ((q.parts.sort (· ≥ ·) : Multiset ℕ)).map (2 * ·) :=
            congrArg (Multiset.map (2 * ·)) (Multiset.sort_eq q.parts (· ≥ ·)).symm
        _ = ((q.parts.sort (· ≥ ·)).map (2 * ·) : List ℕ) := Multiset.map_coe _ _
    rcases Nat.Partition.sort_parts_four q with h | h | h | h | h <;>
      (rw [h] at hpq; rw [hpq, sort_coe_of_pairwise (by decide)]; decide)
  · rintro (rfl | rfl | rfl | rfl | rfl) <;>
      refine ⟨ofList 8 _ (by decide) rfl, Nat.Partition.mem_evenParts.mpr fun a ha ↦ ?_,
        sort_coe_of_pairwise (by decide)⟩ <;>
      · dsimp only [ofList] at ha; rw [Multiset.mem_coe] at ha; revert a; decide

/-- Filtered partitions of $8$ for $v_2$ have sorted parts $[8]$, $[6, 2]$, and $[4, 4]$. -/
theorem image_sort_parts_filter_padicValNat_eight :
    ((Finset.univ : Finset (Nat.Partition 8)).filter
      (fun p ↦ ∀ k ∈ Finset.Icc 1 8, p.parts.count k ≤ padicValNat 2 k)).image
      (fun p ↦ p.parts.sort (· ≥ ·)) = {[8], [6, 2], [4, 4]} := by
  ext l; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hpe : p ∈ evenParts 8 := Nat.Partition.mem_evenParts.mpr fun a ha ↦ by
      by_contra hna
      have hcnt := hp a (Finset.mem_Icc.mpr ⟨p.parts_pos ha,
        (Multiset.le_sum_of_mem ha).trans p.parts_sum.le⟩)
      rw [padicValNat_two_of_odd (Nat.not_even_iff_odd.mp hna)] at hcnt
      have hge := Multiset.one_le_count_iff_mem.mpr ha; omega
    have himg : p.parts.sort (· ≥ ·) ∈
        ({[8], [6, 2], [4, 4], [4, 2, 2], [2, 2, 2, 2]} : Finset (List ℕ)) :=
      image_sort_parts_evenParts_eight ▸ Finset.mem_image_of_mem _ hpe
    simp only [Finset.mem_insert, Finset.mem_singleton] at himg
    have hp2 : (p.parts.sort (· ≥ ·)).count 2 ≤ 1 := by
      rw [← count_parts_eq_count_sort, ← v2_2]; exact hp 2 (by decide)
    rcases himg with h | h | h | h | h <;>
      rw [h] at hp2 ⊢ <;> first | decide | (exfalso; revert hp2; decide)
  · rintro (rfl | rfl | rfl) <;>
      refine ⟨ofList 8 _ (by decide) rfl, ?_, sort_coe_of_pairwise (by decide)⟩ <;>
      · rw [forall_Icc_eight_iff, v2_1, v2_2, v2_3, v2_4, v2_5, v2_6, v2_7, v2_8]
        dsimp only [ofList]; simp only [Multiset.coe_count]; decide

/-- Exact evaluation $p_e(8) = 5$. -/
theorem evenPartitionCount_eight : evenPartitionCount 8 = 5 := by
  change (evenParts 8).card = 5
  rw [← Finset.card_image_of_injective _ (Nat.Partition.sort_parts_injective (n := 8)),
    image_sort_parts_evenParts_eight]; decide
/-- Binomial-sum evaluation of $p_e(8)$ from $[8]$, $[6, 2]$, and $[4, 4]$. -/
theorem evenPartitionCount_eight_eq_choose_sum :
    evenPartitionCount 8 =
      (padicValNat 2 8).choose 1 + (padicValNat 2 6).choose 1 * (padicValNat 2 2).choose 1 +
        (padicValNat 2 4).choose 2 := by
  rw [evenPartitionCount_eight, v2_2, v2_4, v2_6, v2_8]; decide

end Papers.arxiv_2410_20064
