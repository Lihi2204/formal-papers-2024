module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Ono and Ajit Singh, "Remarks on
   MacMahon's q-series", arXiv:2402.08783 (v1), https://arxiv.org/abs/2402.08783. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartMultiplicity.Analytic
public import PaperLib.Combinatorics.Enumerative.PartMultiplicity.GeneratingSeries
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

import PaperLib.Combinatorics.Enumerative.PartMultiplicity.DivisorSums

/-!
# MacMahon's Part-Multiplicity $q$-Series $A_k(q)$ and Three-Colored Partitions

Lean 4 formalization of the part-multiplicity generating function $A_k(q)$ and three-colored
partition results of Ken Ono and Ajit Singh, *Remarks on MacMahon's $q$-series*
(`main.tex`, `arXiv:2402.08783v1`), built over `Mathlib`,
`TauCeti`, and `PaperLib`.

## Main declarations

- **MacMahon's $A_k(q)$ and divisor sums**:
  `hasSum_partMultSeries_pnat`, `partMultSeries_eq_tsum_pnat`, `eight_mul_partMultSeries_two`,
  `partMultSeries_two_eq_one_eighth_mk`, `hasSum_partMultSeriesEval_pnat`,
  `eight_mul_partMultSeriesEval_two`, `partMultSeriesEval_two_eq_one_eighth_tsum` (complementing
  `Nat.Partition.partMultSeries_zero`, `Nat.Partition.partMultSeries_eq_tsum`,
  `Nat.Partition.tsum_strictChain_div_eq_partMultSeriesEval`, and
  `Nat.Partition.tsum_strictChain_mul_pow_eq_partMultSeriesEval`).
- **Three-colored partitions**:
  `weightedPartitionSeries_three_mul_pentagonalSeries_cube`,
  `weightedPartitionSeries_three_mul_jacobiCubeSeries`,
  `weightedPartitionSeries_three_eq_ringInverse_jacobiCube`, `threeColoredPartition_low_coeffs`,
  `jacobiCubeSeries_low_coeffs_ten` (complementing
  `Nat.Partition.tsum_card_threeColoredPartition_eq_one_div_qPochhammerInf_cube`).
- **Bivariate triangular-theta identity (`\subsection{MacMahon's $A_k(q)$}`)**:
  `triangular_bivariate_jacobi_threeColored_formal`,
  `coeff_threeColoredSeries_mul_triangular_theta`,
  `summable_norm_partMultSeriesEval_mul_add_inv_sq`, `summable_partMultSeriesEval_mul_add_inv_sq`,
  `summable_norm_zpow_two_mul_pow_natAbs_tri`, `bivariate_triangular_theta_qPochhammerInf`,
  `bivariate_threeColored_jacobi`.
- **Infinite series for $1/(q; q)_{\infty}^3$ and $p_3(n)$ (`\label{Ak}`(2))**:
  `threeColoredPartition_eq_sum_range_choose_mul_partMultSum`,
  `threeColoredPartition_eq_sum_choose_mul_partMultSum`, `hasSum_choose_mul_partMultSeries`,
  `pow_tri_mul_threeColoredSeries_eq_tsum_choose`,
  `pow_tri_mul_ringInverse_jacobiCube_eq_tsum_choose`,
  `summable_norm_choose_mul_partMultSeriesEval`,
  `pow_tri_mul_tsum_threeColoredPartition_eq_tsum_choose`,
  `pow_tri_div_qPochhammerInf_cube_eq_tsum_choose`,
  `inv_qPochhammerInf_cube_eq_zpow_neg_tri_mul_tsum_choose`,
  `inv_qPochhammerInf_cube_eq_zpow_neg_tri_mul_tsum_choose_from`,
  `inv_qPochhammerInf_cube_eq_zpow_neg_tri_mul_tsum_choose_all`.
- **Truncations & asymptotics**:
  `threeColoredPartition_eq_sum_choose_mul_partMultSum_of_lt`,
  `partMultSum_tri_add_eq_threeColoredPartition_of_lt`, `X_pow_shift_dvd_partMultSeries_add`,
  `X_pow_dvd_pow_tri_mul_threeColoredSeries_sub_sum_choose`,
  `X_pow_dvd_threeColoredSeries_sub_sum_choose_shifted`,
  `X_pow_dvd_partMultSeries_sub_pow_tri_mul_threeColoredSeries`,
  `X_pow_dvd_shifted_partMultSeries_sub_threeColoredSeries`,
  `isBigO_zpow_neg_tri_mul_partMultSeriesEval_add`,
  `isBigO_pow_tri_div_qPochhammerInf_cube_sub_sum_choose`,
  `isBigO_inv_qPochhammerInf_cube_sub_zpow_neg_tri_mul_sum_choose`,
  `isBigO_shiftedPartMultSeriesEval_sub_inv_qPochhammerInf_cube`,
  `isBigO_zpow_neg_tri_mul_partMultSeriesEval_sub_inv_qPochhammerInf_cube`.
- **Example (`k = 100`, `j = 2`), $A_0 \dots A_5$, and errata witnesses**:
  `partMultSeries_low_coeffs`, `example_100_2_threeColoredPartition`,
  `example_100_2_threeColored_formal_X_pow_dvd`, `example_100_2_threeColored_isBigO`,
  `example_100_2_threeColored_at_zero`, `example_1_1_threeColored_small_values_decide`,
  `example_2_1_threeColored_small_values_decide`, `bivariate_threeColored_jacobi_witness`,
  `errata_line213_constant_term`, `errata_line214_missing_q_pow_not_summable`.

## Source correspondence

`main.tex`: `\label{Mac1}`,
`(k = 100, j = 2)` example, and Section 2.1 (`\subsection{MacMahon's $A_k(q)$}`, lines 199--288,
323, 366--414).

## Formalization Notes

1. Line 213 prints the leading term of $A_1(q)$ as $1 + 3q^2 + \cdots$ (`1` in place of `q`);
   line 228 prints $q + 3q^2 + 4q^3 + 7q^4 + 6q^5 + \cdots$ (`errata_line213_constant_term`).
2. Line 214 omits $q^n$ inside the sum for $A_2(q)$; formalized with $q^n$ and witnessed
   non-summable without $q^n$ (`errata_line214_missing_q_pow_not_summable`).
-/

public section

namespace Papers.arxiv_2402_08783

open Asymptotics Combinatorics Filter Nat.Partition PaperLib.Nat.Partition
open PowerSeries (X C coeff constantCoeff jacobiCubeSeries pentagonalSeries weightedPartitionSeries)
open scoped BigOperators PowerSeries PowerSeries.WithPiTopology Topology

/-! ### Private Helpers -/

private noncomputable def powersetStrictChainEquiv (k : ℕ) :
    {I : Finset ℕ // I.card = k} ≃ {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i} where
  toFun I := ⟨fun i ↦ I.1.orderEmbOfFin I.2 i + 1,
    fun _ _ hab ↦ Nat.add_lt_add_right ((I.1.orderEmbOfFin I.2).strictMono hab) 1,
    fun _ ↦ Nat.succ_pos _⟩
  invFun s := ⟨Finset.univ.map ⟨fun i ↦ s.1 i - 1, fun a b h ↦ s.2.1.injective (by
    dsimp only at h; have ha := s.2.2 a; have hb := s.2.2 b; omega)⟩, by simp⟩
  left_inv I := Subtype.ext <| Finset.ext fun m ↦ by
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Nat.add_sub_cancel]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem I.1 I.2 i, fun hm ↦ ?_⟩
    rcases Finset.mem_map.mp (by rwa [Finset.map_orderEmbOfFin_univ] :
      m ∈ Finset.map (I.1.orderEmbOfFin I.2).toEmbedding Finset.univ) with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  right_inv s := Subtype.ext <| by
    let emb : Fin k ↪ ℕ := ⟨fun i ↦ s.1 i - 1, fun a b h ↦ s.2.1.injective (by
      dsimp only at h; have ha := s.2.2 a; have hb := s.2.2 b; omega)⟩
    let J : Finset ℕ := Finset.univ.map emb; have hJ : J.card = k := by simp [J]
    have hmono : StrictMono (fun i : Fin k ↦ s.1 i - 1) := fun a b hab ↦ by
      have h1 := s.2.1 hab; have ha := s.2.2 a; have hb := s.2.2 b; dsimp only; omega
    have huniq := (Finset.orderEmbOfFin_unique hJ
      (fun i ↦ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩) hmono).symm
    funext i; have hi := congrFun huniq i; change J.orderEmbOfFin hJ i + 1 = s.1 i
    rw [hi]; change (s.1 i - 1) + 1 = s.1 i; have hs := s.2.2 i; omega

private lemma prod_powerset_eq_prod_strictChain {M : Type*} [CommMonoid M] (k : ℕ)
    (g : ℕ → M) (I : {I : Finset ℕ // I.card = k}) :
    ∏ m ∈ I.1, g m = ∏ i : Fin k, g ((powersetStrictChainEquiv k I).1 i - 1) := by
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ I.1 I.2]
  rw [Finset.prod_map]; exact Finset.prod_congr rfl fun i _ ↦ by
    change g (I.1.orderEmbOfFin I.2 i) = g (I.1.orderEmbOfFin I.2 i + 1 - 1)
    rw [Nat.add_sub_cancel]

private lemma norm_natCast_le {𝕜 : Type*} [NormedField 𝕜] (n : ℕ) : ‖(n : 𝕜)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (norm_add_le (m : 𝕜) 1).trans (by rw [norm_one]; linarith)

private lemma two_mul_nat_tri (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))

private lemma le_nat_tri (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  rcases k with _ | k' <;> [simp; (have h2 := two_mul_nat_tri (k' + 1); nlinarith)]

private lemma tri_add_eq_shift (k m : ℕ) :
    (m + k) * (m + k + 1) / 2 = k * (k + 1) / 2 + (m * (m + 1) / 2 + m * k) := by
  have h1 := two_mul_nat_tri (m + k); have h2 := two_mul_nat_tri k; have h3 := two_mul_nat_tri m
  refine Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two ?_; linarith

private lemma lt_natAbs_tri_int {m : ℕ} {r : ℤ} (hr : r ∉ Finset.Icc (-(m + 1 : ℤ)) m) :
    m < Int.natAbs (r * (r + 1) / 2) := by
  rw [Finset.mem_Icc] at hr
  have h2 : 2 * ((m : ℤ) + 1) ≤ r * (r + 1) := by
    rcases lt_or_ge r (-(m + 1 : ℤ)) with hlt | hge
    · exact (by nlinarith [show r ≤ -(m + 2 : ℤ) by omega])
    · exact (by nlinarith [show (m : ℤ) + 1 ≤ r by omega])
  have hd : (m : ℤ) + 1 ≤ r * (r + 1) / 2 := by omega
  omega

private lemma partMultSum_add_tri_eq_zero_of_lt {m k n : ℕ}
    (hm : n < m * (m + 1) / 2 + m * k) : partMultSum (m + k) (n + k * (k + 1) / 2) = 0 := by
  apply partMultSum_eq_zero_of_lt_tri; rw [tri_add_eq_shift]; omega

private lemma partMultSum_add_tri_eq_zero_of_lt_idx {m k n : ℕ} (hm : n < m) :
    partMultSum (m + k) (n + k * (k + 1) / 2) = 0 :=
  partMultSum_add_tri_eq_zero_of_lt ((hm.trans_le (le_nat_tri m)).trans_le (Nat.le_add_right _ _))

private lemma partMultSum_add_tri_eq_zero_of_lt_trunc {k j m n : ℕ} (hm : j < m)
    (hn : n < (j + 1) * (j + 2 * k + 2) / 2) :
    partMultSum (m + k) (n + k * (k + 1) / 2) = 0 := by
  apply partMultSum_add_tri_eq_zero_of_lt
  have h1 := two_mul_nat_tri m; have h2 : 2 * ((j + 1) * (j + 2 * k + 2) / 2) ≤ _ :=
    Nat.mul_div_le _ 2
  nlinarith

private lemma coeff_laurent_add (p q : LaurentPolynomial ℤ) (r : ℤ) :
    (p + q).coeff r = p.coeff r + q.coeff r := by simp

private lemma coeff_sum_laurent {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial ℤ)
    (r : ℤ) : (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_laurent_add, ih]

private lemma coeff_laurent_T_mul (a : ℤ) (p : LaurentPolynomial ℤ) (b : ℤ) :
    (LaurentPolynomial.T a * p).coeff b = p.coeff (b - a) := by
  induction p using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [mul_add, coeff_laurent_add, coeff_laurent_add, hf, hg]
  | C_mul_T r c =>
    have hL : LaurentPolynomial.T a * (LaurentPolynomial.C c * LaurentPolynomial.T r) =
        LaurentPolynomial.C c * LaurentPolynomial.T (a + r) := by
      rw [mul_left_comm, ← LaurentPolynomial.T_add]
    rw [hL, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    change (Finsupp.single (a + r) c : ℤ →₀ ℤ) b = (Finsupp.single r c : ℤ →₀ ℤ) (b - a)
    simp only [Finsupp.single_apply]; split_ifs <;> first | rfl | omega

private lemma coeff_laurent_T_add_T_neg_pow (m : ℕ) (r : ℤ) :
    ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^ (2 * m)).coeff
        (2 * r) =
      if -((m : ℤ)) ≤ r ∧ r ≤ m then ((2 * m).choose (m + r).toNat : ℤ) else 0 := by
  rw [add_pow]
  have hsum : (∑ j ∈ Finset.range (2 * m + 1), (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ j *
        (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^ (2 * m - j) *
        ((2 * m).choose j : LaurentPolynomial ℤ)) =
      ∑ j ∈ Finset.range (2 * m + 1), LaurentPolynomial.C ((2 * m).choose j : ℤ) *
        LaurentPolynomial.T (2 * (j : ℤ) - 2 * (m : ℤ)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hjle : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add,
        mul_comm _ ((2 * m).choose j : LaurentPolynomial ℤ),
        show ((2 * m).choose j : LaurentPolynomial ℤ) =
          LaurentPolynomial.C ((2 * m).choose j : ℤ) by rw [← map_natCast LaurentPolynomial.C]]
      congr 2; simp only [mul_one, mul_neg]; omega
  rw [hsum, coeff_sum_laurent]
  have hterm (j : ℕ) : (LaurentPolynomial.C ((2 * m).choose j : ℤ) *
      LaurentPolynomial.T (2 * (j : ℤ) - 2 * (m : ℤ))).coeff (2 * r) =
      if 2 * (j : ℤ) - 2 * (m : ℤ) = 2 * r then ((2 * m).choose j : ℤ) else 0 := by
    rw [← LaurentPolynomial.single_eq_C_mul_T]
    change (Finsupp.single (2 * (j : ℤ) - 2 * (m : ℤ)) ((2 * m).choose j : ℤ) : ℤ →₀ ℤ)
        (2 * r) = _; simp only [Finsupp.single_apply]
  simp_rw [hterm]; split_ifs with hrange
  · rw [Finset.sum_eq_single ((m + r).toNat) (fun _ _ _ ↦ ite_eq_right (by omega))
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
    exact ite_eq_left (by omega)
  · exact Finset.sum_eq_zero fun j hj ↦
      ite_eq_right (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega)

private lemma coeff_laurent_one_add_T_neg_two_mul_pow (m k : ℕ) :
    ((1 + LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) *
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^ (2 * m)).coeff
        (2 * (k : ℤ)) = ((2 * m + 1).choose (m + k + 1) : ℤ) := by
  rw [one_add_mul, coeff_laurent_add, coeff_laurent_T_mul,
    show 2 * (k : ℤ) - (-2 : ℤ) = 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring,
    coeff_laurent_T_add_T_neg_pow m (k : ℤ), coeff_laurent_T_add_T_neg_pow m ((k + 1 : ℕ) : ℤ)]
  have h1 : (if -((m : ℤ)) ≤ (k : ℤ) ∧ (k : ℤ) ≤ m then
      ((2 * m).choose (m + (k : ℤ)).toNat : ℤ) else 0) = ((2 * m).choose (m + k) : ℤ) := by
    split_ifs <;> [congr 2; rw [Nat.choose_eq_zero_of_lt (by omega), Int.ofNat_zero]]
  have h2 : (if -((m : ℤ)) ≤ ((k + 1 : ℕ) : ℤ) ∧ ((k + 1 : ℕ) : ℤ) ≤ m then
      ((2 * m).choose (m + ((k + 1 : ℕ) : ℤ)).toNat : ℤ) else 0) =
      ((2 * m).choose (m + k + 1) : ℤ) := by
    split_ifs <;> [congr 2; rw [Nat.choose_eq_zero_of_lt (by omega), Int.ofNat_zero]]
  rw [h1, h2, ← Nat.cast_add, Nat.choose_succ_succ']

private lemma hasSum_pnat_coeff_mk {R : Type*} [Semiring R] [TopologicalSpace R]
    (a : ℕ → ℕ) (ha0 : a 0 = 0) :
    HasSum (fun n : ℕ+ ↦ C (a n : R) * (X : R⟦X⟧) ^ (n : ℕ))
      (PowerSeries.mk fun n ↦ (a n : R)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [PowerSeries.coeff_mk]
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [ha0, Nat.cast_zero]; exact hasSum_zero.congr_fun fun n ↦ by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        ite_eq_right (fun h ↦ absurd h.symm n.pos.ne'), mul_zero]
  · let d' : ℕ+ := ⟨d, Nat.pos_of_ne_zero hd0⟩
    refine (hasSum_ite_eq d' (a d : R)).congr_fun fun n ↦ ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases h : n = d'
    · subst h; change (a d : R) * (if d = d then 1 else 0) = if d' = d' then (a d : R) else 0; simp
    · have hne : d ≠ (n : ℕ) := fun heq ↦ h (Subtype.ext heq.symm); simp [h, hne]

/-! ### Section 1: MacMahon's Series $A_k(q)$ and Divisor Sums -/

section PartMultSeriesSection

/-- Positive-index `HasSum` expansion $A_k(X) = \sum_{n = 1}^{\infty} \mathfrak{m}(k; n)\, X^n$ in
`PowerSeries.WithPiTopology` over any topological semiring `R` for `1 ≤ k`. -/
theorem hasSum_partMultSeries_pnat (R : Type*) [Semiring R] [TopologicalSpace R]
    {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ+ ↦ C (partMultSum k n : R) * (X : R⟦X⟧) ^ (n : ℕ))
      (partMultSeries R k) := by
  rw [partMultSeries_def]; obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact hasSum_pnat_coeff_mk (partMultSum (k' + 1)) (partMultSum_succ_zero k')

/-- Positive-index `tsum` expansion $A_k(X) = \sum_{n = 1}^{\infty} \mathfrak{m}(k; n)\, X^n$ over
any Hausdorff semiring `R` for `1 ≤ k`. -/
theorem partMultSeries_eq_tsum_pnat (R : Type*) [Semiring R] [TopologicalSpace R] [T2Space R]
    {k : ℕ} (hk : 1 ≤ k) :
    partMultSeries R k = ∑' n : ℕ+, C (partMultSum k n : R) * (X : R⟦X⟧) ^ (n : ℕ) :=
  (hasSum_partMultSeries_pnat R hk).tsum_eq.symm

/-- MacMahon's formal $k = 2$ divisor-sum formula over any commutative ring `R`. -/
theorem eight_mul_partMultSeries_two (R : Type*) [CommRing R] :
    8 * partMultSeries R 2 = PowerSeries.mk fun n ↦ ((-2 * (n : R) + 1) *
      (ArithmeticFunction.sigma 1 n : R) + (ArithmeticFunction.sigma 3 n : R)) := by
  ext n; rw [show (8 : R⟦X⟧) = C 8 from by rw [map_ofNat], PowerSeries.coeff_C_mul,
    coeff_partMultSeries, PowerSeries.coeff_mk]
  simpa using congrArg (Int.castRingHom R) (eight_mul_partMultSum_two_int n)

/-- Over any commutative $\mathbb{Q}$-algebra `A`,
$A_2(X) = \frac{1}{8} \sum_{n = 0}^{\infty} \bigl((-2n + 1)\,\sigma_1(n) + \sigma_3(n)\bigr)\, X^n$.
-/
theorem partMultSeries_two_eq_one_eighth_mk (A : Type*) [CommRing A] [Algebra ℚ A] :
    partMultSeries A 2 = C (algebraMap ℚ A (1 / 8)) * PowerSeries.mk fun n ↦
      ((-2 * (n : A) + 1) * (ArithmeticFunction.sigma 1 n : A) +
        (ArithmeticFunction.sigma 3 n : A)) := by
  have h8 : C (algebraMap ℚ A (1 / 8)) * (8 : A⟦X⟧) = 1 := by
    rw [show (8 : A⟦X⟧) = C (algebraMap ℚ A 8) by simp [map_ofNat], ← map_mul, ← map_mul]; norm_num
  rw [← eight_mul_partMultSeries_two A, ← mul_assoc, h8, one_mul]

/-- Positive-index `HasSum` expansion $A_k(q) = \sum_{n = 1}^{\infty} \mathfrak{m}(k; n)\, q^n$ on
$\lVert q \rVert < 1$ over any complete normed field `𝕜` for `1 ≤ k`. -/
theorem hasSum_partMultSeriesEval_pnat {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {k : ℕ} (hk : 1 ≤ k) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ+ ↦ (partMultSum k n : 𝕜) * q ^ (n : ℕ)) (partMultSeriesEval k q) := by
  have hsum := (summable_partMultSum_mul_pow k hq).hasSum; rw [← partMultSeriesEval_def] at hsum
  refine (PNat.coe_injective.hasSum_iff fun n hn ↦ ?_).mpr hsum
  have hn0 : n = 0 := by by_contra hne; exact hn ⟨⟨n, Nat.pos_of_ne_zero hne⟩, rfl⟩
  subst hn0; obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk; simp

/-- Analytic $k = 2$ divisor-sum formula (integer-multiple form) on $\lVert q \rVert < 1$ over any
complete normed field `𝕜`. -/
theorem eight_mul_partMultSeriesEval_two {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    8 * partMultSeriesEval 2 q = ∑' n : ℕ+,
      ((-2 * ((n : ℕ) : 𝕜) + 1) * (ArithmeticFunction.sigma 1 n : 𝕜) +
        (ArithmeticFunction.sigma 3 n : 𝕜)) * q ^ (n : ℕ) := by
  rw [← (hasSum_partMultSeriesEval_pnat (𝕜 := 𝕜) (by decide : 1 ≤ 2) hq).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hZ := congrArg (Int.castRingHom 𝕜) (eight_mul_partMultSum_two_int n)
  simp only [eq_intCast, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add,
    Int.cast_one, Int.cast_neg] at hZ; rw [← mul_assoc, hZ]

/-- Analytic $k = 2$ divisor-sum formula on $\lVert q \rVert < 1$ over any
characteristic-zero complete normed field `𝕜`. -/
theorem partMultSeriesEval_two_eq_one_eighth_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    partMultSeriesEval 2 q = (1 / 8 : 𝕜) * ∑' n : ℕ+,
      ((-2 * ((n : ℕ) : 𝕜) + 1) * (ArithmeticFunction.sigma 1 n : 𝕜) +
        (ArithmeticFunction.sigma 3 n : 𝕜)) * q ^ (n : ℕ) := by
  rw [← eight_mul_partMultSeriesEval_two hq, ← mul_assoc,
    one_div_mul_cancel (by norm_num : (8 : 𝕜) ≠ 0), one_mul]

end PartMultSeriesSection

/-! ### Section 2: Three-Colored Partitions and Jacobi's Cube Identity -/

section ThreeColoredGF

/-- Formal reciprocity `weightedPartitionSeries R (fun _ ↦ 3) * pentagonalSeries R ^ 3 = 1` over
any commutative ring `R`. -/
theorem weightedPartitionSeries_three_mul_pentagonalSeries_cube (R : Type*) [CommRing R] :
    weightedPartitionSeries R (fun _ ↦ 3) * pentagonalSeries R ^ 3 = 1 := by
  have hpow : weightedPartitionSeries R (fun _ ↦ 3) = Nat.Partition.partitionSeries R ^ 3 := by
    rw [show (fun _ : ℕ ↦ (3 : ℕ)) = fun _ ↦ 1 + (1 + 1) from rfl,
      PowerSeries.weightedPartitionSeries_add, PowerSeries.weightedPartitionSeries_add,
      PowerSeries.weightedPartitionSeries_const_one]; ring
  rw [hpow, ← mul_pow, Nat.Partition.partitionSeries_mul_pentagonalSeries, one_pow]

/-- Formal reciprocity `weightedPartitionSeries R (fun _ ↦ 3) * jacobiCubeSeries R = 1` over any
commutative ring `R`. -/
theorem weightedPartitionSeries_three_mul_jacobiCubeSeries (R : Type*) [CommRing R] :
    weightedPartitionSeries R (fun _ ↦ 3) * jacobiCubeSeries R = 1 := by
  rw [← PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]
  exact weightedPartitionSeries_three_mul_pentagonalSeries_cube R

/-- `Ring.inverse` formula for `weightedPartitionSeries R (fun _ ↦ 3)` as the formal reciprocal of
`jacobiCubeSeries R` and `pentagonalSeries R ^ 3`. -/
theorem weightedPartitionSeries_three_eq_ringInverse_jacobiCube (R : Type*) [CommRing R] :
    weightedPartitionSeries R (fun _ ↦ 3) = Ring.inverse (jacobiCubeSeries R) ∧
      weightedPartitionSeries R (fun _ ↦ 3) = Ring.inverse (pentagonalSeries R ^ 3) := by
  have hJ := weightedPartitionSeries_three_mul_jacobiCubeSeries R
  have heq : weightedPartitionSeries R (fun _ ↦ 3) = Ring.inverse (jacobiCubeSeries R) := by
    rw [← mul_one (weightedPartitionSeries R (fun _ ↦ 3)),
      ← Ring.mul_inverse_cancel _ (.of_mul_eq_one_right _ hJ), ← mul_assoc, hJ, one_mul]
  exact ⟨heq, by rwa [← PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries] at heq⟩

/-- Initial values of Jacobi's cube series `(X; X)_\infty^3` up to degree `10`. -/
theorem jacobiCubeSeries_low_coeffs_ten (R : Type*) [CommRing R] :
    (jacobiCubeSeries R).coeff 0 = 1 ∧ (jacobiCubeSeries R).coeff 1 = -3 ∧
      (jacobiCubeSeries R).coeff 2 = 0 ∧ (jacobiCubeSeries R).coeff 3 = 5 ∧
      (jacobiCubeSeries R).coeff 4 = 0 ∧ (jacobiCubeSeries R).coeff 5 = 0 ∧
      (jacobiCubeSeries R).coeff 6 = -7 ∧ (jacobiCubeSeries R).coeff 7 = 0 ∧
      (jacobiCubeSeries R).coeff 8 = 0 ∧ (jacobiCubeSeries R).coeff 9 = 0 ∧
      (jacobiCubeSeries R).coeff 10 = 9 := by
  have htri := PowerSeries.coeff_jacobiCubeSeries_tri R
  have hzero : ∀ {n : ℕ}, (∀ k : ℕ, k * (k + 1) / 2 ≠ n) →
      (jacobiCubeSeries R).coeff n = 0 := PowerSeries.coeff_jacobiCubeSeries_eq_zero R
  have hno : ∀ n ∈ ({2, 4, 5, 7, 8, 9} : Finset ℕ), ∀ k : ℕ, k * (k + 1) / 2 ≠ n := by
    intro n hn k hk; have hmem : n ≤ 9 := by fin_cases hn <;> decide
    have hk5 : k < 5 := by by_contra hge; have h2 := two_mul_nat_tri k; nlinarith
    fin_cases hn <;> interval_cases k <;> omega
  refine ⟨by simp, by have h := htri 1; norm_num at h; exact h, hzero (hno 2 (by simp)),
    by have h := htri 2; norm_num at h; exact h, hzero (hno 4 (by simp)),
    hzero (hno 5 (by simp)), by have h := htri 3; norm_num at h; exact h,
    hzero (hno 7 (by simp)), hzero (hno 8 (by simp)), hzero (hno 9 (by simp)),
    by have h := htri 4; norm_num at h; exact h⟩

/-- Initial coefficients of $p_3(0), \dots, p_3(6)$: `1, 3, 9, 22, 51, 108, 221`. -/
theorem threeColoredPartition_low_coeffs :
    Fintype.card (ColoredPartition (fun _ ↦ 3) 0) = 1 ∧
      Fintype.card (ColoredPartition (fun _ ↦ 3) 1) = 3 ∧
      Fintype.card (ColoredPartition (fun _ ↦ 3) 2) = 9 ∧
      Fintype.card (ColoredPartition (fun _ ↦ 3) 3) = 22 ∧
      Fintype.card (ColoredPartition (fun _ ↦ 3) 4) = 51 ∧
      Fintype.card (ColoredPartition (fun _ ↦ 3) 5) = 108 ∧
      Fintype.card (ColoredPartition (fun _ ↦ 3) 6) = 221 := by
  have hprod := weightedPartitionSeries_three_mul_jacobiCubeSeries ℤ
  obtain ⟨hj0, hj1, hj2, hj3, hj4, hj5, hj6, _⟩ := jacobiCubeSeries_low_coeffs_ten ℤ
  have hstep : ∀ d : ℕ, d ≠ 0 → ∑ x ∈ Finset.range (d + 1),
      (Fintype.card (ColoredPartition (fun _ ↦ 3) x) : ℤ) *
        (jacobiCubeSeries ℤ).coeff (d - x) = 0 := fun d hd ↦ by
    have t := congrArg (PowerSeries.coeff d) hprod
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_one] at t
    simp only [PowerSeries.coeff_weightedPartitionSeries, ← card_coloredPartition] at t
    split_ifs at t <;> [exact absurd ‹_› hd; exact t]
  have hp0 : Fintype.card (ColoredPartition (fun _ ↦ 3) 0) = 1 := by
    rw [card_coloredPartition, weightedPartitionCount_zero]
  have hp1 : Fintype.card (ColoredPartition (fun _ ↦ 3) 1) = 3 := by
    rw [card_coloredPartition, weightedPartitionCount_one]
  have hp2 : Fintype.card (ColoredPartition (fun _ ↦ 3) 2) = 9 := by
    rw [card_coloredPartition, weightedPartitionCount_two]; decide
  have t3 := hstep 3 (by omega); have t4 := hstep 4 (by omega)
  have t5 := hstep 5 (by omega); have t6 := hstep 6 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, hp0, hp1, hp2,
    hj0, hj1, hj2, hj3, hj4, hj5, hj6] at t3 t4 t5 t6
  exact ⟨hp0, hp1, hp2, by omega, by omega, by omega, by omega⟩

end ThreeColoredGF

/-! ### Section 3: Bivariate Triangular-Theta Identity for Three-Colored Partitions -/

section BivariateTriangular

/-- Formal bivariate three-colored Jacobi identity in `(LaurentPolynomial R)⟦X⟧` over any
commutative ring `R` with Hausdorff Laurent topology. -/
theorem triangular_bivariate_jacobi_threeColored_formal (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)] :
    weightedPartitionSeries (LaurentPolynomial R) (fun _ ↦ 3) *
        (∑' r : ℤ, C (LaurentPolynomial.T (2 * r) : LaurentPolynomial R) *
          (X : (LaurentPolynomial R)⟦X⟧) ^ Int.natAbs (r * (r + 1) / 2)) =
      C (1 + LaurentPolynomial.T (-2) : LaurentPolynomial R) * ∑' k : ℕ,
        C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial R) ^ (2 * k)) *
          partMultSeries (LaurentPolynomial R) k := by
  rw [← triangular_bivariate_jacobi R, ← mul_assoc, ← mul_assoc,
    mul_right_comm (weightedPartitionSeries (LaurentPolynomial R) (fun _ ↦ 3))
      (C (1 + LaurentPolynomial.T (-2) : LaurentPolynomial R)) _,
    weightedPartitionSeries_three_mul_pentagonalSeries_cube, one_mul]

/-- Topology-free coefficient form of `triangular_bivariate_jacobi_threeColored_formal` in
`(LaurentPolynomial ℤ)⟦X⟧`. -/
theorem coeff_threeColoredSeries_mul_triangular_theta (d : ℕ) :
    coeff d
        (weightedPartitionSeries (LaurentPolynomial ℤ) (fun _ ↦ 3) *
          ∑ r ∈ Finset.Icc (-(d + 1 : ℤ)) d,
            C (LaurentPolynomial.T (2 * r) : LaurentPolynomial ℤ) *
              (X : (LaurentPolynomial ℤ)⟦X⟧) ^ Int.natAbs (r * (r + 1) / 2)) =
      coeff d
        (C (1 + LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) *
          ∑ k ∈ Finset.range (d + 1),
            C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) :
              LaurentPolynomial ℤ) ^ (2 * k)) *
              partMultSeries (LaurentPolynomial ℤ) k) := by
  set L := LaurentPolynomial ℤ; set W : L⟦X⟧ := weightedPartitionSeries L (fun _ ↦ 3)
  set S_A : L⟦X⟧ := ∑ k ∈ Finset.range (d + 1),
    C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : L) ^ (2 * k)) * partMultSeries L k
  set S_θ : L⟦X⟧ := ∑ r ∈ Finset.Icc (-(d + 1 : ℤ)) d,
    C (LaurentPolynomial.T (2 * r) : L) * (X : L⟦X⟧) ^ Int.natAbs (r * (r + 1) / 2)
  have hdvd : (X : L⟦X⟧) ^ (d + 1) ∣
      C (1 + LaurentPolynomial.T (-2) : L) * pentagonalSeries L ^ 3 * S_A - S_θ := by
    rw [PowerSeries.X_pow_dvd_iff]; intro n hn; rw [map_sub, sub_eq_zero]
    have hSθ : coeff n S_θ = coeff n (∑ r ∈ Finset.Icc (-(n + 1 : ℤ)) n,
        C (LaurentPolynomial.T (2 * r) : L) * (X : L⟦X⟧) ^ Int.natAbs (r * (r + 1) / 2)) := by
      dsimp only [S_θ]; rw [map_sum, map_sum]
      refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun r _ hr ↦ ?_).symm
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        ite_eq_right (fun heq ↦ absurd heq (lt_natAbs_tri_int hr).ne), mul_zero]
    have hmulA : coeff n (C (1 + LaurentPolynomial.T (-2) : L) * pentagonalSeries L ^ 3 * S_A) =
        coeff n (C (1 + LaurentPolynomial.T (-2) : L) * pentagonalSeries L ^ 3 *
          ∑ k ∈ Finset.range (n + 1),
            C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : L) ^ (2 * k)) *
              partMultSeries L k) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp; congr 1; dsimp only [S_A]; rw [map_sum, map_sum]
      refine (Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ d + 1)) fun k _ hk ↦ ?_).symm
      rw [Finset.mem_range, not_lt] at hk; rw [PowerSeries.coeff_C_mul,
        coeff_partMultSeries_eq_zero_of_lt_tri L ((show p.2 < k by omega).trans_le (le_nat_tri k)),
        mul_zero]
    rw [hmulA, hSθ, coeff_triangular_bivariate_jacobi n]
  have hmul := dvd_mul_of_dvd_right hdvd W
  have hrew : W * (C (1 + LaurentPolynomial.T (-2) : L) * pentagonalSeries L ^ 3 * S_A - S_θ) =
      C (1 + LaurentPolynomial.T (-2) : L) * S_A - W * S_θ := by
    calc W * (C (1 + LaurentPolynomial.T (-2) : L) * pentagonalSeries L ^ 3 * S_A - S_θ)
        = (W * pentagonalSeries L ^ 3) * (C (1 + LaurentPolynomial.T (-2) : L) * S_A) - W * S_θ :=
          by ring
      _ = _ := by rw [weightedPartitionSeries_three_mul_pentagonalSeries_cube, one_mul]
  rw [hrew, PowerSeries.X_pow_dvd_iff] at hmul
  have h0 := hmul d (Nat.lt_succ_self d); rw [map_sub, sub_eq_zero] at h0; exact h0.symm

private lemma summable_norm_bivariate_partMult_term {𝕜 : Type*} [NormedField 𝕜] {q z : 𝕜}
    (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ ‖(z + z⁻¹) ^ 2 * (q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2)‖ := by
  refine ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
    (‖z + z⁻¹‖ ^ 2 * ‖q‖ / (1 - ‖q‖) ^ 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  have h1 : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have h2 : 1 - ‖q‖ ≤ 1 - ‖q‖ ^ (m + 1) := by
    have hle := pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.succ_pos m)
    rw [pow_one, Nat.succ_eq_add_one] at hle; linarith
  have hsub : 1 - ‖q‖ ^ (m + 1) ≤ ‖1 - q ^ (m + 1)‖ := by
    have h := norm_sub_norm_le (1 : 𝕜) (q ^ (m + 1)); rw [norm_one, norm_pow] at h; linarith
  rw [norm_mul, norm_div, norm_pow, norm_pow, norm_pow]
  have hdiv : ‖q‖ ^ (m + 1) / ‖1 - q ^ (m + 1)‖ ^ 2 ≤ ‖q‖ ^ (m + 1) / (1 - ‖q‖) ^ 2 :=
    div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg q) _) (pow_pos h1 2)
      (pow_le_pow_left₀ h1.le (h2.trans hsub) 2)
  calc ‖z + z⁻¹‖ ^ 2 * (‖q‖ ^ (m + 1) / ‖1 - q ^ (m + 1)‖ ^ 2)
      ≤ ‖z + z⁻¹‖ ^ 2 * (‖q‖ ^ (m + 1) / (1 - ‖q‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
    _ = ‖z + z⁻¹‖ ^ 2 * ‖q‖ / (1 - ‖q‖) ^ 2 * ‖q‖ ^ m := by rw [pow_succ']; ring

private lemma fiber_elemProd_eq_partMultSeriesEval {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q z : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    (∑' I : {I : Finset ℕ // I.card = k},
        ∏ m ∈ I.1, ((z + z⁻¹) ^ 2 * (q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2))) =
      partMultSeriesEval k q * (z + z⁻¹) ^ (2 * k) := by
  have hpow : (∑' I : {I : Finset ℕ // I.card = k},
        ∏ m ∈ I.1, ((z + z⁻¹) ^ 2 * (q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2))) =
      ((z + z⁻¹) ^ 2) ^ k * ∑' I : {I : Finset ℕ // I.card = k},
        ∏ m ∈ I.1, (q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun I ↦ by rw [Finset.prod_mul_distrib, Finset.prod_const, I.2]
  have hchain : (∑' I : {I : Finset ℕ // I.card = k},
        ∏ m ∈ I.1, (q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2)) = partMultSeriesEval k q := by
    rw [tsum_strictChain_prod_eq_partMultSeriesEval k hq |>.symm,
      ← (powersetStrictChainEquiv k).tsum_eq]
    refine tsum_congr fun I ↦ ?_
    rw [prod_powerset_eq_prod_strictChain k (fun m ↦ q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2) I]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Nat.sub_add_cancel ((powersetStrictChainEquiv k I).2.2 i)]
  rw [hpow, hchain, mul_comm, ← pow_mul]

/-- Absolute summability of $\sum_{k = 0}^{\infty} A_k(q) (z + z^{-1})^{2k}$ for
$\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem summable_norm_partMultSeriesEval_mul_add_inv_sq {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q z : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦ ‖partMultSeriesEval k q * (z + z⁻¹) ^ (2 * k)‖ := by
  have hnorm : Summable fun I : Finset ℕ ↦
      ‖∏ m ∈ I, ((z + z⁻¹) ^ 2 * (q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2))‖ :=
    (summable_finsetProd_of_summable_nonneg (fun _ ↦ norm_nonneg _)
      (summable_norm_bivariate_partMult_term hq)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun I ↦ Finset.norm_prod_le _ _)
  refine (hnorm.hasSum.tsum_fiberwise Finset.card).summable.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [← fiber_elemProd_eq_partMultSeriesEval hq k]; exact norm_tsum_le_tsum_norm (hnorm.subtype _)

/-- Summability of $\sum_{k = 0}^{\infty} A_k(q) (z + z^{-1})^{2k}$ for $\lVert q \rVert < 1$
over any complete normed field `𝕜`. -/
theorem summable_partMultSeriesEval_mul_add_inv_sq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q z : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦ partMultSeriesEval k q * (z + z⁻¹) ^ (2 * k) :=
  (summable_norm_partMultSeriesEval_mul_add_inv_sq hq).of_norm

private lemma zpow_tri_theta_term {𝕜 : Type*} [Field 𝕜] {q z : 𝕜} (hq0 : q ≠ 0) (r : ℤ) :
    q ^ (r * (r - 1) / 2) * (q * z ^ 2) ^ r = z ^ (2 * r) * q ^ Int.natAbs (r * (r + 1) / 2) := by
  have hexp : r * (r - 1) / 2 + r = ((Int.natAbs (r * (r + 1) / 2) : ℕ) : ℤ) := by
    cases r with
    | ofNat m => cases m with
      | zero => simp
      | succ m' =>
        have ha := two_mul_nat_tri m'; have hb := two_mul_nat_tri (m' + 1)
        have h1 : ((m' + 1 : ℕ) : ℤ) * (((m' + 1 : ℕ) : ℤ) - 1) =
            2 * ((m' * (m' + 1) / 2 : ℕ) : ℤ) := by
          have : ((m' * (m' + 1) : ℕ) : ℤ) = 2 * ((m' * (m' + 1) / 2 : ℕ) : ℤ) := by
            exact_mod_cast ha.symm
          push_cast; linarith
        have h2 : ((m' + 1 : ℕ) : ℤ) * (((m' + 1 : ℕ) : ℤ) + 1) =
            2 * (((m' + 1) * (m' + 2) / 2 : ℕ) : ℤ) := by exact_mod_cast hb.symm
        rw [Int.ofNat_eq_natCast, h1, h2, Int.mul_ediv_cancel_left _ (by omega),
          Int.mul_ediv_cancel_left _ (by omega), Int.natAbs_natCast]
        have hdiff : 2 * ((m' + 1) * (m' + 2) / 2) = 2 * (m' * (m' + 1) / 2) + 2 * (m' + 1) := by
          rw [show m' + 1 + 1 = m' + 2 by ring] at hb; linarith
        omega
    | negSucc m =>
      have ha := two_mul_nat_tri m; have hb := two_mul_nat_tri (m + 1)
      have h1 : Int.negSucc m * (Int.negSucc m - 1) = 2 * (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) := by
        have hm : ((m + 1) * (m + 2) : ℤ) = 2 * (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) := by
          exact_mod_cast hb.symm
        rw [Int.negSucc_eq]; linarith
      have h2 : Int.negSucc m * (Int.negSucc m + 1) = 2 * ((m * (m + 1) / 2 : ℕ) : ℤ) := by
        have hm : (m * (m + 1) : ℤ) = 2 * ((m * (m + 1) / 2 : ℕ) : ℤ) := by exact_mod_cast ha.symm
        rw [Int.negSucc_eq]; linarith
      rw [h1, h2, Int.mul_ediv_cancel_left _ (by omega), Int.mul_ediv_cancel_left _ (by omega),
        Int.natAbs_natCast, Int.negSucc_eq]
      have hdiff : 2 * ((m + 1) * (m + 2) / 2) = 2 * (m * (m + 1) / 2) + 2 * (m + 1) := by
        rw [show m + 1 + 1 = m + 2 by ring] at hb; linarith
      omega
  rw [mul_zpow, ← zpow_natCast z 2, ← zpow_mul, ← mul_assoc, ← zpow_add₀ hq0,
    show ((2 : ℕ) : ℤ) * r = 2 * r from rfl, mul_comm 2 r, hexp, zpow_natCast, mul_comm]

/-- Absolute summability of the triangular bilateral theta series
$\sum_{r \in \mathbb{Z}} z^{2r} q^{r(r+1)/2}$ for $\lVert q \rVert < 1$ and $z \ne 0$ over any
complete normed field `𝕜`. -/
theorem summable_norm_zpow_two_mul_pow_natAbs_tri {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    Summable fun r : ℤ ↦ ‖z ^ (2 * r) * q ^ Int.natAbs (r * (r + 1) / 2)‖ := by
  by_cases hq0 : q = 0
  · subst hq0; refine summable_of_ne_finset_zero (s := Finset.Icc (-1 : ℤ) 0) fun r hr ↦ ?_
    simp [zero_pow (lt_natAbs_tri_int (m := 0) (by simpa using hr)).ne']
  · have hqz : -(q * z ^ 2) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hq0 (pow_ne_zero 2 hz))
    refine (QCalculus.summable_norm_jacobi_triple_product hq hqz).congr fun r ↦ ?_
    rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      norm_zpow (-(q * z ^ 2)), norm_neg, ← norm_zpow (q * z ^ 2), ← norm_mul,
      zpow_tri_theta_term hq0 r]

private lemma hasProd_one_add_mul_partMult_eq_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q z : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun m : ℕ ↦ 1 + (z + z⁻¹) ^ 2 * (q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2))
      (∑' k : ℕ, partMultSeriesEval k q * (z + z⁻¹) ^ (2 * k)) := by
  let f : ℕ → 𝕜 := fun m ↦ (z + z⁻¹) ^ 2 * (q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2)
  have hf := summable_norm_bivariate_partMult_term (z := z) hq
  have hsum_f : Summable fun I : Finset ℕ ↦ ∏ m ∈ I, f m :=
    ((summable_finsetProd_of_summable_nonneg (fun _ ↦ norm_nonneg _) hf).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun I ↦ Finset.norm_prod_le _ _)).of_norm
  have hts : (∑' I : Finset ℕ, ∏ m ∈ I, f m) =
      ∑' k : ℕ, partMultSeriesEval k q * (z + z⁻¹) ^ (2 * k) := by
    rw [← (hsum_f.hasSum.tsum_fiberwise Finset.card).tsum_eq]
    exact tsum_congr (fiber_elemProd_eq_partMultSeriesEval hq)
  rw [← hts, ← tprod_one_add hsum_f]; exact (multipliable_one_add_of_summable hf).hasProd

private lemma hasProd_one_add_mul_succ_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (c : 𝕜) :
    HasProd (fun m : ℕ ↦ 1 + c * q ^ (m + 1)) (TauCeti.qPochhammerInf (-(c * q)) q) := by
  have h0 := HasProd.zero_mul (f := fun m : ℕ ↦ 1 - q ^ m * (-(c * q)))
    (TauCeti.multipliable_one_sub_pow_mul hq (-(c * q))).hasProd
  rw [pow_zero, one_mul, ← TauCeti.qPochhammerInf_def] at h0
  exact h0.congr_fun fun m ↦ by rw [mul_neg, sub_neg_eq_add, mul_comm (q ^ m) (c * q), mul_assoc,
    ← pow_succ']

private lemma hasProd_qPochhammerInf_self_sq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun m : ℕ ↦ (1 - q ^ (m + 1)) ^ 2) (TauCeti.qPochhammerInf q q ^ 2) := by
  have hp0 := HasProd.zero_mul (f := fun m : ℕ ↦ 1 - q ^ m * q)
    (TauCeti.multipliable_one_sub_pow_mul hq q).hasProd
  rw [pow_zero, one_mul, ← TauCeti.qPochhammerInf_def] at hp0
  have hp : HasProd (fun m : ℕ ↦ 1 - q ^ (m + 1)) (TauCeti.qPochhammerInf q q) :=
    hp0.congr_fun fun m ↦ by rw [pow_succ]
  rw [sq]; exact (hp.mul hp).congr_fun fun m ↦ sq (1 - q ^ (m + 1))

/-- Analytic triangular-theta bivariate product identity on $\lVert q \rVert < 1$, $z \ne 0$
over any complete normed field `𝕜`. -/
theorem bivariate_triangular_theta_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (∑' r : ℤ, z ^ (2 * r) * q ^ Int.natAbs (r * (r + 1) / 2)) =
      (1 + z⁻¹ ^ 2) * TauCeti.qPochhammerInf q q ^ 3 *
        ∑' k : ℕ, partMultSeriesEval k q * (z + z⁻¹) ^ (2 * k) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hL : (∑' r : ℤ, z ^ (2 * r) * (0 : 𝕜) ^ Int.natAbs (r * (r + 1) / 2)) = 1 + z⁻¹ ^ 2 := by
      rw [← show (∑ r ∈ Finset.Icc (-1 : ℤ) 0, z ^ (2 * r) *
            (0 : 𝕜) ^ Int.natAbs (r * (r + 1) / 2)) = 1 + z⁻¹ ^ 2 by
          rw [show Finset.Icc (-1 : ℤ) 0 = {0, -1} by decide,
            Finset.sum_pair (by decide : (0 : ℤ) ≠ -1)]; simp [zpow_neg, zpow_ofNat]]
      exact tsum_eq_sum fun r hr ↦ by
        simp [zero_pow (lt_natAbs_tri_int (m := 0) (by simpa using hr)).ne']
    have hR : (∑' k : ℕ, partMultSeriesEval k (0 : 𝕜) * (z + z⁻¹) ^ (2 * k)) = 1 :=
      (tsum_eq_single 0 fun k hk ↦ by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hk)
        simp [partMultSeriesEval_succ_zero]).trans (by simp)
    rw [hL, hR]; simp
  · have hjtp := QCalculus.tsum_jacobi_triple_product_pos hq (mul_ne_zero hq0 (pow_ne_zero 2 hz))
    rw [show (∑' r : ℤ, z ^ (2 * r) * q ^ Int.natAbs (r * (r + 1) / 2)) = ∑' r : ℤ,
        q ^ (r * (r - 1) / 2) * (q * z ^ 2) ^ r from tsum_congr fun r ↦
      (zpow_tri_theta_term hq0 r).symm, hjtp, show -q / (q * z ^ 2) = -(z⁻¹ ^ 2) by
      field_simp [hq0, hz]]
    have hprod_inv : TauCeti.qPochhammerInf (-(z⁻¹ ^ 2)) q =
        (1 + z⁻¹ ^ 2) * ∏' m : ℕ, (1 + z⁻¹ ^ 2 * q ^ (m + 1)) := by
      rw [TauCeti.qPochhammerInf_def, show 1 - -(z⁻¹ ^ 2) = 1 + z⁻¹ ^ 2 by ring]
      congr 1; exact tprod_congr fun m ↦ by rw [mul_neg, sub_neg_eq_add, mul_comm]
    have hp_inv : HasProd (fun m : ℕ ↦ 1 + z⁻¹ ^ 2 * q ^ (m + 1))
        (∏' m : ℕ, (1 + z⁻¹ ^ 2 * q ^ (m + 1))) :=
      ((TauCeti.multipliable_one_sub_pow_mul hq (-(z⁻¹ ^ 2))).congr fun m ↦ by
        rw [mul_neg, sub_neg_eq_add, mul_comm]).hasProd
    have hq_prod := (hasProd_qPochhammerInf_self_sq hq).mul
      (hasProd_one_add_mul_partMult_eq_tsum hq (z := z))
    rw [show (fun m : ℕ ↦ (1 - q ^ (m + 1)) ^ 2 * (1 + (z + z⁻¹) ^ 2 * (q ^ (m + 1) /
          (1 - q ^ (m + 1)) ^ 2))) = fun m : ℕ ↦ (1 + z ^ 2 * q ^ (m + 1)) *
        (1 + z⁻¹ ^ 2 * q ^ (m + 1)) from funext fun m ↦ by
        have hne := one_sub_pow_ne_zero_of_norm_lt_one hq (Nat.succ_pos m)
        field_simp [hz, hne]; ring] at hq_prod
    have huniq := congrArg ((1 + z⁻¹ ^ 2) * TauCeti.qPochhammerInf q q * ·)
      (((hasProd_one_add_mul_succ_pow hq (z ^ 2)).mul hp_inv).unique hq_prod)
    rw [mul_comm (z ^ 2) q] at huniq; rw [hprod_inv]; linear_combination huniq

/-- **Bivariate three-colored Jacobi identity** on $\lVert q \rVert < 1$, $z \ne 0$ over any
complete normed field `𝕜`. -/
theorem bivariate_threeColored_jacobi {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (1 + z⁻¹ ^ 2) * (∑' k : ℕ, partMultSeriesEval k q * (z + z⁻¹) ^ (2 * k)) =
        (TauCeti.qPochhammerInf q q ^ 3)⁻¹ *
          (∑' r : ℤ, z ^ (2 * r) * q ^ Int.natAbs (r * (r + 1) / 2)) ∧
      (1 + z⁻¹ ^ 2) * (∑' k : ℕ, partMultSeriesEval k q * (z + z⁻¹) ^ (2 * k)) =
        (∑' n : ℕ, (Fintype.card (ColoredPartition (fun _ ↦ 3) n) : 𝕜) * q ^ n) *
          (∑' r : ℤ, z ^ (2 * r) * q ^ Int.natAbs (r * (r + 1) / 2)) := by
  have h1 : (1 + z⁻¹ ^ 2) * (∑' k : ℕ, partMultSeriesEval k q * (z + z⁻¹) ^ (2 * k)) =
      (TauCeti.qPochhammerInf q q ^ 3)⁻¹ *
        (∑' r : ℤ, z ^ (2 * r) * q ^ Int.natAbs (r * (r + 1) / 2)) := by
    have hmul : TauCeti.qPochhammerInf q q ^ 3 * ((1 + z⁻¹ ^ 2) *
          ∑' k : ℕ, partMultSeriesEval k q * (z + z⁻¹) ^ (2 * k)) =
        ∑' r : ℤ, z ^ (2 * r) * q ^ Int.natAbs (r * (r + 1) / 2) := by
      rw [bivariate_triangular_theta_qPochhammerInf hq hz]; ring
    rw [← hmul, ← mul_assoc, inv_mul_cancel₀ (qPochhammerInf_self_cube_ne_zero hq), one_mul]
  exact ⟨h1, by rwa [← tsum_card_threeColoredPartition_eq_inv_qPochhammerInf_cube hq] at h1⟩

end BivariateTriangular

/-! ### Section 4: Infinite Series Formulas for $1/(q; q)_{\infty}^3$ and $p_3(n)$ -/

section AkInfiniteSeries

/-- Exact finite-sum decomposition of $p_3(n)$ in terms of binomial coefficients and
$\mathfrak{m}(m; n + k(k+1)/2)$ for all `k, n : ℕ`. -/
theorem threeColoredPartition_eq_sum_range_choose_mul_partMultSum (k n : ℕ) :
    Fintype.card (ColoredPartition (fun _ ↦ 3) n) =
      ∑ m ∈ Finset.range (n + k * (k + 1) / 2 + 1),
        (2 * m + 1).choose (m + k + 1) * partMultSum m (n + k * (k + 1) / 2) := by
  set T : ℕ := k * (k + 1) / 2; set d : ℕ := n + T; let L := LaurentPolynomial ℤ
  have hcoeff := congrArg (fun f : L ↦ f.coeff (2 * (k : ℤ)))
    (coeff_threeColoredSeries_mul_triangular_theta d)
  have hkT : k ≤ T := le_nat_tri k
  have hLHS : (coeff d (weightedPartitionSeries L (fun _ ↦ 3) * ∑ r ∈ Finset.Icc (-(d + 1 : ℤ)) d,
        C (LaurentPolynomial.T (2 * r) : L) * (X : L⟦X⟧) ^ Int.natAbs (r * (r + 1) / 2))).coeff
        (2 * (k : ℤ)) = (Fintype.card (ColoredPartition (fun _ ↦ 3) n) : ℤ) := by
    rw [Finset.mul_sum, map_sum, coeff_sum_laurent, Finset.sum_eq_single (k : ℤ)]
    · have hnat : Int.natAbs ((k : ℤ) * ((k : ℤ) + 1) / 2) = T := by
        have h2 : (k : ℤ) * ((k : ℤ) + 1) = 2 * (T : ℤ) := by
          exact_mod_cast (two_mul_nat_tri k).symm
        rw [h2, Int.mul_ediv_cancel_left _ (by omega), Int.natAbs_natCast]
      rw [mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
        ite_eq_left (by rw [hnat]; dsimp [d]; omega), PowerSeries.coeff_weightedPartitionSeries,
        card_coloredPartition, hnat, show d - T = n by dsimp [d]; omega,
        show ((weightedPartitionCount (fun _ ↦ 3) n : ℕ) : L) =
          LaurentPolynomial.C (weightedPartitionCount (fun _ ↦ 3) n : ℤ) by simp,
        mul_comm, ← LaurentPolynomial.single_eq_C_mul_T]
      change (Finsupp.single (2 * (k : ℤ)) (weightedPartitionCount (fun _ ↦ 3) n : ℤ) : ℤ →₀ ℤ)
          (2 * (k : ℤ)) = _; simp
    · intro r _ hrk; rw [mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
      split_ifs
      · rw [PowerSeries.coeff_weightedPartitionSeries,
          show ((weightedPartitionCount (fun _ ↦ 3) (d - Int.natAbs (r * (r + 1) / 2)) : ℕ) : L) =
            LaurentPolynomial.C (weightedPartitionCount (fun _ ↦ 3)
              (d - Int.natAbs (r * (r + 1) / 2)) : ℤ) by simp,
          mul_comm, ← LaurentPolynomial.single_eq_C_mul_T]
        change (Finsupp.single (2 * r) (weightedPartitionCount (fun _ ↦ 3)
          (d - Int.natAbs (r * (r + 1) / 2)) : ℤ) : ℤ →₀ ℤ) (2 * (k : ℤ)) = 0
        simp [show 2 * r ≠ 2 * (k : ℤ) by omega]
      · simp
    · intro hnot; exact absurd (Finset.mem_Icc.mpr (by omega)) hnot
  have hRHS : (coeff d (C (1 + LaurentPolynomial.T (-2) : L) * ∑ m ∈ Finset.range (d + 1),
        C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : L) ^ (2 * m)) *
          partMultSeries L m)).coeff (2 * (k : ℤ)) =
      ∑ m ∈ Finset.range (d + 1), ((2 * m + 1).choose (m + k + 1) : ℤ) * (partMultSum m d : ℤ) := by
    rw [PowerSeries.coeff_C_mul, map_sum, Finset.mul_sum, coeff_sum_laurent]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, coeff_partMultSeries,
      show ((partMultSum m d : ℕ) : L) = LaurentPolynomial.C (partMultSum m d : ℤ) by simp,
      ← mul_assoc, mul_comm _ (LaurentPolynomial.C (partMultSum m d : ℤ)),
      ← LaurentPolynomial.smul_eq_C_mul]
    change (partMultSum m d : ℤ) * ((1 + LaurentPolynomial.T (-2) : L) *
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : L) ^ (2 * m)).coeff (2 * (k : ℤ)) = _
    rw [coeff_laurent_one_add_T_neg_two_mul_pow m k, mul_comm]
  rw [hLHS, hRHS] at hcoeff; exact_mod_cast hcoeff

/-- Shifted finite-sum decomposition of $p_3(n)$ over `m ∈ Finset.range (n + 1)`. -/
theorem threeColoredPartition_eq_sum_choose_mul_partMultSum (k n : ℕ) :
    Fintype.card (ColoredPartition (fun _ ↦ 3) n) =
      ∑ m ∈ Finset.range (n + 1),
        (2 * (m + k) + 1).choose (m + 2 * k + 1) * partMultSum (m + k) (n + k * (k + 1) / 2) := by
  rw [threeColoredPartition_eq_sum_range_choose_mul_partMultSum k n]
  have hkT : k ≤ k * (k + 1) / 2 := le_nat_tri k
  have hsplit := (Finset.sum_range_add
    (fun m ↦ (2 * m + 1).choose (m + k + 1) * partMultSum m (n + k * (k + 1) / 2))
    k (n + k * (k + 1) / 2 + 1 - k)).symm
  rw [Nat.add_sub_of_le (by omega : k ≤ n + k * (k + 1) / 2 + 1), Finset.sum_eq_zero fun m hm ↦ by
      rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp hm; omega), zero_mul],
    zero_add] at hsplit
  rw [← hsplit]; symm; refine Finset.sum_subset_zero_on_sdiff
    (Finset.range_mono (by omega : n + 1 ≤ n + k * (k + 1) / 2 + 1 - k)) (fun m hm ↦ by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hm
      rw [Nat.add_comm k m, partMultSum_add_tri_eq_zero_of_lt_idx (by omega), mul_zero])
    (fun m _ ↦ by rw [Nat.add_comm k m, show m + k + k + 1 = m + 2 * k + 1 by ring])

/-- Formal `HasSum` expansion in `PowerSeries.WithPiTopology` over any commutative semiring `R`. -/
theorem hasSum_choose_mul_partMultSeries (R : Type*) [CommSemiring R] [TopologicalSpace R]
    (k : ℕ) :
    HasSum (fun m : ℕ ↦ C (((2 * (m + k) + 1).choose (m + 2 * k + 1) : ℕ) : R) *
        partMultSeries R (m + k))
      ((X : R⟦X⟧) ^ (k * (k + 1) / 2) * weightedPartitionSeries R (fun _ ↦ 3)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hkd
  · set n : ℕ := d - k * (k + 1) / 2
    have hd_eq : d = n + k * (k + 1) / 2 := (Nat.sub_add_cancel hkd).symm
    rw [PowerSeries.coeff_weightedPartitionSeries, ← card_coloredPartition,
      threeColoredPartition_eq_sum_choose_mul_partMultSum k n, Nat.cast_sum,
      show (fun m : ℕ ↦ coeff d (C (((2 * (m + k) + 1).choose (m + 2 * k + 1) : ℕ) : R) *
            partMultSeries R (m + k))) = fun m : ℕ ↦ (((2 * (m + k) + 1).choose (m + 2 * k + 1) *
            partMultSum (m + k) (n + k * (k + 1) / 2) : ℕ) : R) from funext fun m ↦ by
        rw [PowerSeries.coeff_C_mul, coeff_partMultSeries, ← hd_eq, Nat.cast_mul]]
    exact hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      rw [partMultSum_add_tri_eq_zero_of_lt_idx (by simpa using hm), mul_zero, Nat.cast_zero]
  · refine hasSum_zero.congr_fun fun m ↦ ?_
    have hle : k * (k + 1) / 2 ≤ (m + k) * (m + k + 1) / 2 := by
      rw [Nat.add_comm m k, tri_add_eq_shift]; omega
    rw [PowerSeries.coeff_C_mul, coeff_partMultSeries, partMultSum_eq_zero_of_lt_tri (by omega),
      Nat.cast_zero, mul_zero]

/-- Formal `tsum` expansion in `PowerSeries.WithPiTopology` over any Hausdorff commutative
semiring `R`. -/
theorem pow_tri_mul_threeColoredSeries_eq_tsum_choose (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] (k : ℕ) :
    (X : R⟦X⟧) ^ (k * (k + 1) / 2) * weightedPartitionSeries R (fun _ ↦ 3) =
        ∑' m : ℕ, C (((2 * (m + k) + 1).choose (m + 2 * k + 1) : ℕ) : R) *
          partMultSeries R (m + k) ∧
      (X : R⟦X⟧) ^ (k * (k + 1) / 2) * weightedPartitionSeries R (fun _ ↦ 3) =
        ∑' m : ℕ, C (((2 * m + 1).choose (m + k + 1) : ℕ) : R) * partMultSeries R m := by
  have h1 := hasSum_choose_mul_partMultSeries R k
  refine ⟨h1.tsum_eq.symm, ((add_left_injective k).hasSum_iff fun m hm ↦ ?_).mp
    (h1.congr_fun fun m ↦ by dsimp only [Function.comp_apply]; rw [show m + k + k + 1 =
      m + 2 * k + 1 by ring]) |>.tsum_eq.symm⟩
  have hmk : m < k := by by_contra hle; exact hm ⟨m - k, by dsimp; omega⟩
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, map_zero, zero_mul]

/-- Formal `Ring.inverse` expansion for $(X; X)_{\infty}^{-3}$ over any Hausdorff commutative ring
`R`. -/
theorem pow_tri_mul_ringInverse_jacobiCube_eq_tsum_choose (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (k : ℕ) :
    (X : R⟦X⟧) ^ (k * (k + 1) / 2) * Ring.inverse (jacobiCubeSeries R) =
        ∑' m : ℕ, C (((2 * (m + k) + 1).choose (m + 2 * k + 1) : ℕ) : R) *
          partMultSeries R (m + k) ∧
      (X : R⟦X⟧) ^ (k * (k + 1) / 2) * Ring.inverse (pentagonalSeries R ^ 3) =
        ∑' m : ℕ, C (((2 * (m + k) + 1).choose (m + 2 * k + 1) : ℕ) : R) *
          partMultSeries R (m + k) := by
  have hJ := weightedPartitionSeries_three_eq_ringInverse_jacobiCube R
  have h1 := (pow_tri_mul_threeColoredSeries_eq_tsum_choose R k).1
  exact ⟨by rw [← hJ.1, h1], by rw [← hJ.2, h1]⟩

private noncomputable def partMultChooseTerm {𝕜 : Type*} [NormedField 𝕜]
    (k : ℕ) (q : 𝕜) (m n : ℕ) : ℝ :=
  (((2 * (m + k) + 1).choose (m + 2 * k + 1) *
    partMultSum (m + k) (n + k * (k + 1) / 2) : ℕ) : ℝ) * ‖q‖ ^ (n + k * (k + 1) / 2)

private lemma partMultChooseTerm_nonneg {𝕜 : Type*} [NormedField 𝕜] (k : ℕ) (q : 𝕜) (m n : ℕ) :
    0 ≤ partMultChooseTerm k q m n := by dsimp only [partMultChooseTerm]; positivity

private lemma summable_choose_mul_partMultSum_prod {𝕜 : Type*} [NormedField 𝕜]
    (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) : Summable fun p : ℕ × ℕ ↦ partMultChooseTerm k q p.1 p.2 := by
  have hfib (n : ℕ) : HasSum (fun m ↦ partMultChooseTerm k q m n)
      ((Fintype.card (ColoredPartition (fun _ ↦ 3) n) : ℝ) * ‖q‖ ^ (n + k * (k + 1) / 2)) := by
    dsimp only [partMultChooseTerm]
    rw [threeColoredPartition_eq_sum_choose_mul_partMultSum k n, Nat.cast_sum, Finset.sum_mul]
    exact hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      rw [partMultSum_add_tri_eq_zero_of_lt_idx (by simpa using hm), mul_zero, Nat.cast_zero,
        zero_mul]
  have houter : Summable fun n : ℕ ↦
      (Fintype.card (ColoredPartition (fun _ ↦ 3) n) : ℝ) * ‖q‖ ^ (n + k * (k + 1) / 2) :=
    ((summable_card_threeColoredPartition_mul_pow (𝕜 := ℝ)
      (by rwa [Real.norm_of_nonneg (norm_nonneg q)])).mul_left (‖q‖ ^ (k * (k + 1) / 2))).congr
      fun n ↦ by rw [pow_add]; ring
  exact (Equiv.prodComm ℕ ℕ).summable_iff.mp
    ((summable_prod_of_nonneg (fun p ↦ partMultChooseTerm_nonneg k q p.2 p.1)).mpr
      ⟨fun n ↦ (hfib n).summable, houter.congr fun n ↦ (hfib n).tsum_eq.symm⟩)

private lemma tsum_shifted_partMultSum_eq_eval {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (k m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (partMultSum (m + k) (n + k * (k + 1) / 2) : 𝕜) * q ^ (n + k * (k + 1) / 2)) =
      partMultSeriesEval (m + k) q := by
  have hsplit := (summable_partMultSum_mul_pow (m + k) hq).sum_add_tsum_nat_add (k * (k + 1) / 2)
  have hzero : (∑ n ∈ Finset.range (k * (k + 1) / 2), (partMultSum (m + k) n : 𝕜) * q ^ n) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      have hle : k * (k + 1) / 2 ≤ (m + k) * (m + k + 1) / 2 := by
        rw [Nat.add_comm m k, tri_add_eq_shift]; omega
      rw [partMultSum_eq_zero_of_lt_tri ((Finset.mem_range.mp hn).trans_le hle),
        Nat.cast_zero, zero_mul]
  rw [← partMultSeriesEval_def, hzero, zero_add] at hsplit; exact hsplit

private lemma norm_choose_mul_partMultSeriesEval_le_row {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1)
    (hrow : Summable fun n : ℕ ↦ partMultChooseTerm k q m n) :
    ‖((2 * (m + k) + 1).choose (m + 2 * k + 1) : 𝕜) * partMultSeriesEval (m + k) q‖ ≤
      ∑' n : ℕ, partMultChooseTerm k q m n := by
  rw [← tsum_shifted_partMultSum_eq_eval k m hq, ← tsum_mul_left]
  have hle (n : ℕ) : ‖((2 * (m + k) + 1).choose (m + 2 * k + 1) : 𝕜) * ((partMultSum (m + k)
      (n + k * (k + 1) / 2) : 𝕜) * q ^ (n + k * (k + 1) / 2))‖ ≤ partMultChooseTerm k q m n := by
    dsimp only [partMultChooseTerm]; rw [← mul_assoc, ← Nat.cast_mul, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (norm_natCast_le _) (pow_nonneg (norm_nonneg q) _)
  have hm_sum := hrow.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hm_sum).trans (Summable.tsum_le_tsum hle hm_sum hrow)

/-- Absolute summability of
$\sum_{m = 0}^{\infty} \binom{2m + 2k + 1}{m + 2k + 1} A_{m + k}(q)$ on $\lVert q \rVert < 1$ over
any complete normed field `𝕜`. -/
theorem summable_norm_choose_mul_partMultSeriesEval {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦
      ‖((2 * (m + k) + 1).choose (m + 2 * k + 1) : 𝕜) * partMultSeriesEval (m + k) q‖ := by
  have hp := (summable_prod_of_nonneg (fun p ↦ partMultChooseTerm_nonneg k q p.1 p.2)).mp
    (summable_choose_mul_partMultSum_prod k hq)
  exact hp.2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦
    norm_choose_mul_partMultSeriesEval_le_row k m hq (hp.1 m)

/-- Shifted analytic identity relating $\sum_{n = 0}^{\infty} p_3(n)\, q^n$ and
$\sum_{m = 0}^{\infty} \binom{2m + 2k + 1}{m + 2k + 1} A_{m + k}(q)$ on $\lVert q \rVert < 1$ over
any complete normed field `𝕜` (valid including `q = 0`). -/
theorem pow_tri_mul_tsum_threeColoredPartition_eq_tsum_choose {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    q ^ (k * (k + 1) / 2) * ∑' n : ℕ, (Fintype.card (ColoredPartition (fun _ ↦ 3) n) : 𝕜) * q ^ n =
      ∑' m : ℕ, ((2 * (m + k) + 1).choose (m + 2 * k + 1) : 𝕜) * partMultSeriesEval (m + k) q := by
  let F : ℕ → ℕ → 𝕜 := fun m n ↦ (((2 * (m + k) + 1).choose (m + 2 * k + 1) *
    partMultSum (m + k) (n + k * (k + 1) / 2) : ℕ) : 𝕜) * q ^ (n + k * (k + 1) / 2)
  have hprod_k : Summable (Function.uncurry F) :=
    ((summable_choose_mul_partMultSum_prod k hq).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
      dsimp only [Function.uncurry, F, partMultChooseTerm]; rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (norm_natCast_le _) (pow_nonneg (norm_nonneg q) _)).of_norm
  have hL : (∑' n : ℕ, ∑' m : ℕ, F m n) = q ^ (k * (k + 1) / 2) *
      ∑' n : ℕ, (Fintype.card (ColoredPartition (fun _ ↦ 3) n) : 𝕜) * q ^ n := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    have hf : (∑' m : ℕ, F m n) =
        (Fintype.card (ColoredPartition (fun _ ↦ 3) n) : 𝕜) * q ^ (n + k * (k + 1) / 2) := by
      dsimp only [F]
      rw [threeColoredPartition_eq_sum_choose_mul_partMultSum k n, Nat.cast_sum, Finset.sum_mul]
      exact tsum_eq_sum fun m hm ↦ by
        rw [partMultSum_add_tri_eq_zero_of_lt_idx (by simpa using hm), mul_zero, Nat.cast_zero,
          zero_mul]
    rw [hf, pow_add]; ring
  have hR : (∑' m : ℕ, ∑' n : ℕ, F m n) =
      ∑' m : ℕ, ((2 * (m + k) + 1).choose (m + 2 * k + 1) : 𝕜) * partMultSeriesEval (m + k) q :=
    tsum_congr fun m ↦ by
      dsimp only [F]; rw [← tsum_shifted_partMultSum_eq_eval k m hq, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [Nat.cast_mul, mul_assoc]
  rw [← hL, ← hR]; exact Summable.tsum_comm (f := F) hprod_k

/-- Denominator-free analytic identity for $1 / (q; q)_{\infty}^3$ on $\lVert q \rVert < 1$ over any
complete normed field `𝕜` (valid including `q = 0`). -/
theorem pow_tri_div_qPochhammerInf_cube_eq_tsum_choose {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    q ^ (k * (k + 1) / 2) / TauCeti.qPochhammerInf q q ^ 3 =
      ∑' m : ℕ, ((2 * (m + k) + 1).choose (m + 2 * k + 1) : 𝕜) * partMultSeriesEval (m + k) q := by
  rw [div_eq_mul_inv, mul_comm, ← one_div,
    tsum_card_threeColoredPartition_eq_one_div_qPochhammerInf_cube hq |>.symm,
    ← pow_tri_mul_tsum_threeColoredPartition_eq_tsum_choose k hq]; exact mul_comm _ _

/-- **Analytic MacMahon three-colored partition series (`q^{-k(k+1)/2}` form)** on
$\lVert q \rVert < 1$, `q ≠ 0` over any complete normed field `𝕜`. -/
theorem inv_qPochhammerInf_cube_eq_zpow_neg_tri_mul_tsum_choose {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k : ℕ) {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    1 / TauCeti.qPochhammerInf q q ^ 3 = q ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) *
      ∑' m : ℕ, ((2 * (m + k) + 1).choose (m + 2 * k + 1) : 𝕜) * partMultSeriesEval (m + k) q := by
  rw [← pow_tri_div_qPochhammerInf_cube_eq_tsum_choose k hq, zpow_neg, zpow_natCast,
    ← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq0)]

/-- **Analytic MacMahon three-colored partition series (`\label{Ak}`, `m ≥ k` indexed form)** on
$\lVert q \rVert < 1$, `q ≠ 0` over any complete normed field `𝕜`. -/
theorem inv_qPochhammerInf_cube_eq_zpow_neg_tri_mul_tsum_choose_from {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k : ℕ) {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    1 / TauCeti.qPochhammerInf q q ^ 3 =
      q ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) * ∑' m : {m : ℕ // k ≤ m},
        ((2 * m.1 + 1).choose (m.1 + k + 1) : 𝕜) * partMultSeriesEval m.1 q := by
  rw [inv_qPochhammerInf_cube_eq_zpow_neg_tri_mul_tsum_choose k hq0 hq]; congr 1
  let e : ℕ ≃ {m : ℕ // k ≤ m} := ⟨fun m ↦ ⟨m + k, Nat.le_add_left k m⟩, fun m ↦ m.1 - k,
    fun m ↦ Nat.add_sub_cancel m k, fun m ↦ Subtype.ext (Nat.sub_add_cancel m.2)⟩
  rw [← e.tsum_eq]; exact tsum_congr fun m ↦ by
    change ((2 * (m + k) + 1).choose (m + 2 * k + 1) : 𝕜) * partMultSeriesEval (m + k) q =
      ((2 * (m + k) + 1).choose ((m + k) + k + 1) : 𝕜) * partMultSeriesEval (m + k) q
    rw [show m + k + k + 1 = m + 2 * k + 1 by ring]

/-- Unbounded `ℕ`-indexed form of `\label{Ak}` on $\lVert q \rVert < 1$, `q ≠ 0` over any complete
normed field `𝕜`. -/
theorem inv_qPochhammerInf_cube_eq_zpow_neg_tri_mul_tsum_choose_all {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k : ℕ) {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    1 / TauCeti.qPochhammerInf q q ^ 3 =
      q ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) *
        ∑' m : ℕ, ((2 * m + 1).choose (m + k + 1) : 𝕜) * partMultSeriesEval m q := by
  rw [inv_qPochhammerInf_cube_eq_zpow_neg_tri_mul_tsum_choose k hq0 hq]; congr 1
  let g : ℕ → 𝕜 := fun m ↦ ((2 * m + 1).choose (m + k + 1) : 𝕜) * partMultSeriesEval m q
  have hg_shift : HasSum (fun m : ℕ ↦ g (m + k))
      (∑' m : ℕ, ((2 * (m + k) + 1).choose (m + 2 * k + 1) : 𝕜) * partMultSeriesEval (m + k) q) :=
    ((summable_norm_choose_mul_partMultSeriesEval k hq).of_norm.hasSum).congr_fun fun m ↦ by
      dsimp only [g]; rw [show m + k + k + 1 = m + 2 * k + 1 by ring]
  have hsum : HasSum g
      (∑' m : ℕ, ((2 * (m + k) + 1).choose (m + 2 * k + 1) : 𝕜) * partMultSeriesEval (m + k) q) :=
    ((add_left_injective k).hasSum_iff fun m hm ↦ by
      have hmk : m < k := by by_contra hle; exact hm ⟨m - k, by dsimp; omega⟩
      dsimp only [g]; rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]).mp hg_shift
  exact hsum.tsum_eq.symm

end AkInfiniteSeries

/-! ### Section 5: Truncations and Asymptotics -/

section TruncationsAndAsymptotics

/-- **Exact three-colored finite-truncation formula**: for
$n < (j + 1)(j + 2k + 2)/2$,
$p_3(n) = \sum_{m = 0}^{j} \binom{2m + 2k + 1}{m + 2k + 1}\, \mathfrak{m}(m + k;\, n + k(k+1)/2)$.
-/
theorem threeColoredPartition_eq_sum_choose_mul_partMultSum_of_lt {k j n : ℕ}
    (hn : n < (j + 1) * (j + 2 * k + 2) / 2) :
    Fintype.card (ColoredPartition (fun _ ↦ 3) n) =
      ∑ m ∈ Finset.range (j + 1),
        (2 * m + 2 * k + 1).choose (m + 2 * k + 1) * partMultSum (m + k) (n + k * (k + 1) / 2) := by
  rw [threeColoredPartition_eq_sum_choose_mul_partMultSum k n]
  by_cases hjn : j ≤ n
  · exact (Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ n + 1)) fun m _ hnot ↦ by
        rw [Finset.mem_range, not_lt] at hnot
        rw [partMultSum_add_tri_eq_zero_of_lt_trunc (by omega) hn, mul_zero]).symm.trans
      (Finset.sum_congr rfl fun m _ ↦ by rw [show 2 * (m + k) + 1 = 2 * m + 2 * k + 1 by ring])
  · exact (Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ j + 1)) fun m _ hnot ↦ by
        rw [Finset.mem_range, not_lt] at hnot
        rw [partMultSum_add_tri_eq_zero_of_lt_idx hnot, mul_zero]).trans
      (Finset.sum_congr rfl fun m _ ↦ by rw [show 2 * (m + k) + 1 = 2 * m + 2 * k + 1 by ring])

/-- Specializing $j = 0$: for all `k n : ℕ` with $n < k + 1$,
$\mathfrak{m}(k;\, n + k(k+1)/2) = p_3(n)$. -/
theorem partMultSum_tri_add_eq_threeColoredPartition_of_lt {k n : ℕ} (hn : n < k + 1) :
    partMultSum k (n + k * (k + 1) / 2) = Fintype.card (ColoredPartition (fun _ ↦ 3) n) := by
  simpa using (threeColoredPartition_eq_sum_choose_mul_partMultSum_of_lt (k := k) (j := 0)
    (n := n) (by simpa [show 1 * (0 + 2 * k + 2) / 2 = k + 1 by omega] using hn)).symm

/-- Formal $X$-adic leading-power divisibility in `R⟦X⟧`. -/
theorem X_pow_shift_dvd_partMultSeries_add (R : Type*) [Semiring R] (k m : ℕ) :
    (X : R⟦X⟧) ^ (m * (m + 1) / 2 + m * k + k * (k + 1) / 2) ∣ partMultSeries R (k + m) := by
  rw [PowerSeries.X_pow_dvd_iff]; intro d hd; rw [coeff_partMultSeries]
  have htri : d < (k + m) * (k + m + 1) / 2 := by rw [Nat.add_comm k m, tri_add_eq_shift]; omega
  rw [partMultSum_eq_zero_of_lt_tri htri, Nat.cast_zero]

/-- Formal $X$-adic truncation congruence in `R⟦X⟧`. -/
theorem X_pow_dvd_pow_tri_mul_threeColoredSeries_sub_sum_choose (R : Type*) [CommRing R]
    (k j : ℕ) :
    (X : R⟦X⟧) ^ (k * (k + 1) / 2 + (j + 1) * (j + 2 * k + 2) / 2) ∣
      (X : R⟦X⟧) ^ (k * (k + 1) / 2) * weightedPartitionSeries R (fun _ ↦ 3) -
        ∑ m ∈ Finset.range (j + 1), C (((2 * m + 2 * k + 1).choose
          (m + 2 * k + 1) : ℕ) : R) * partMultSeries R (m + k) := by
  rw [PowerSeries.X_pow_dvd_iff]; intro d hd; rw [map_sub, map_sum, PowerSeries.coeff_X_pow_mul']
  split_ifs with hkd
  · set n : ℕ := d - k * (k + 1) / 2
    rw [PowerSeries.coeff_weightedPartitionSeries, ← card_coloredPartition,
      threeColoredPartition_eq_sum_choose_mul_partMultSum_of_lt (by omega :
        n < (j + 1) * (j + 2 * k + 2) / 2), Nat.cast_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [PowerSeries.coeff_C_mul, coeff_partMultSeries, Nat.sub_add_cancel hkd, Nat.cast_mul]
  · rw [zero_sub, neg_eq_zero]; exact Finset.sum_eq_zero fun m _ ↦ by
      have hle : k * (k + 1) / 2 ≤ (m + k) * (m + k + 1) / 2 := by
        rw [Nat.add_comm m k, tri_add_eq_shift]; omega
      rw [PowerSeries.coeff_C_mul, coeff_partMultSeries, partMultSum_eq_zero_of_lt_tri (by omega),
        Nat.cast_zero, mul_zero]

/-- Formal $X$-adic truncation congruence with $X^{k(k+1)/2}$ factored out in `R⟦X⟧`. -/
theorem X_pow_dvd_threeColoredSeries_sub_sum_choose_shifted (R : Type*) [CommRing R] (k j : ℕ) :
    (X : R⟦X⟧) ^ ((j + 1) * (j + 2 * k + 2) / 2) ∣
      weightedPartitionSeries R (fun _ ↦ 3) -
        ∑ m ∈ Finset.range (j + 1),
          C (((2 * m + 2 * k + 1).choose (m + 2 * k + 1) : ℕ) : R) *
            PowerSeries.mk fun n ↦ (partMultSum (m + k) (n + k * (k + 1) / 2) : R) := by
  rw [PowerSeries.X_pow_dvd_iff]; intro n hn
  rw [map_sub, map_sum, PowerSeries.coeff_weightedPartitionSeries, ← card_coloredPartition,
    threeColoredPartition_eq_sum_choose_mul_partMultSum_of_lt hn, Nat.cast_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, Nat.cast_mul]

/-- Formal $X$-adic congruence for `\label{Limit_k}` in `R⟦X⟧`. -/
theorem X_pow_dvd_partMultSeries_sub_pow_tri_mul_threeColoredSeries (R : Type*) [CommRing R]
    (k : ℕ) :
    (X : R⟦X⟧) ^ ((k + 1) * (k + 2) / 2) ∣
      partMultSeries R k -
        (X : R⟦X⟧) ^ (k * (k + 1) / 2) * weightedPartitionSeries R (fun _ ↦ 3) := by
  have h := X_pow_dvd_pow_tri_mul_threeColoredSeries_sub_sum_choose R k 0
  have h2k : (2 * k + 2) / 2 = k + 1 := by omega
  have hexp : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
    have h1 := two_mul_nat_tri k; have h2 := two_mul_nat_tri (k + 1)
    rw [show k + 1 + 1 = k + 2 by ring] at h2; refine Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two ?_
    linarith
  rw [Finset.sum_range_one, mul_zero, zero_add, Nat.choose_self, Nat.cast_one, map_one, one_mul,
    zero_add, one_mul, Nat.zero_add, h2k, hexp] at h
  have hdvd := dvd_neg.mpr h; rwa [neg_sub] at hdvd

/-- Formal $X$-adic congruence for `\label{Limit_k}` with $X^{k(k+1)/2}$ factored out in `R⟦X⟧`. -/
theorem X_pow_dvd_shifted_partMultSeries_sub_threeColoredSeries (R : Type*) [CommRing R] (k : ℕ) :
    (X : R⟦X⟧) ^ (k + 1) ∣
      (PowerSeries.mk fun n ↦ (partMultSum k (n + k * (k + 1) / 2) : R)) -
        weightedPartitionSeries R (fun _ ↦ 3) := by
  have h := X_pow_dvd_threeColoredSeries_sub_sum_choose_shifted R k 0
  rw [Finset.sum_range_one, mul_zero, zero_add, Nat.choose_self, Nat.cast_one, map_one, one_mul,
    zero_add, one_mul, Nat.zero_add, show (2 * k + 2) / 2 = k + 1 by omega] at h
  have hdvd := dvd_neg.mpr h; rwa [neg_sub] at hdvd

/-- Analytic shifted-monomial asymptotic bound on `𝓝[≠] (0 : 𝕜)` over any
complete normed field `𝕜`. -/
theorem isBigO_zpow_neg_tri_mul_partMultSeriesEval_add {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k m : ℕ) :
    (fun q : 𝕜 ↦ q ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) * partMultSeriesEval (k + m) q)
      =O[𝓝[≠] (0 : 𝕜)] fun q : 𝕜 ↦ q ^ (m * (m + 1) / 2 + m * k) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp
    ((isBigO_partMultSeriesEval_pow_tri (𝕜 := 𝕜) (k + m)).mono nhdsWithin_le_nhds)
  rw [isBigO_iff]; refine ⟨C, ?_⟩; filter_upwards [hC, self_mem_nhdsWithin] with q hq hq0
  have htri : (k + m) * (k + m + 1) / 2 = k * (k + 1) / 2 + (m * (m + 1) / 2 + m * k) := by
    rw [Nat.add_comm k m]; exact tri_add_eq_shift k m
  rw [htri, pow_add, norm_mul, norm_pow, norm_pow] at hq
  rw [norm_mul, norm_zpow, zpow_neg, zpow_natCast, norm_pow]
  have hnq : ‖q‖ ^ (k * (k + 1) / 2) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hq0)
  calc (‖q‖ ^ (k * (k + 1) / 2))⁻¹ * ‖partMultSeriesEval (k + m) q‖
      ≤ (‖q‖ ^ (k * (k + 1) / 2))⁻¹ *
          (C * (‖q‖ ^ (k * (k + 1) / 2) * ‖q‖ ^ (m * (m + 1) / 2 + m * k))) :=
        mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr (pow_nonneg (norm_nonneg q) _))
    _ = C * ‖q‖ ^ (m * (m + 1) / 2 + m * k) := by field_simp [hnq]

private lemma tail_sum_shift_le {G : ℕ → ℕ → ℝ} (hnn : ∀ m n, 0 ≤ G m n)
    (hprod : Summable fun p : ℕ × ℕ ↦ G p.1 p.2) (j M : ℕ)
    (hzero : ∀ m n, n < M → G (m + (j + 1)) n = 0) :
    (∑' m : ℕ, ∑' n : ℕ, G (m + (j + 1)) n) ≤ ∑' r : ℕ, ∑' m : ℕ, G m (r + M) := by
  have hrow := ((summable_prod_of_nonneg fun p ↦ hnn p.1 p.2).mp hprod).1
  have hshift (m : ℕ) : (∑' n : ℕ, G (m + (j + 1)) n) = ∑' r : ℕ, G (m + (j + 1)) (r + M) :=
    ((hrow (m + (j + 1))).sum_add_tsum_nat_add M).symm.trans (by
      rw [Finset.sum_eq_zero (fun n hn ↦ hzero m n (Finset.mem_range.mp hn)), zero_add])
  have hinj : Function.Injective fun p : ℕ × ℕ ↦ (p.1, p.2 + M) := fun a b h ↦ by
    have := Prod.mk.inj h; exact Prod.ext this.1 (by omega)
  have hsub : Summable fun p : ℕ × ℕ ↦ G p.1 (p.2 + M) := hprod.comp_injective hinj
  have hfull := ((summable_prod_of_nonneg fun p ↦ hnn p.1 (p.2 + M)).mp hsub).2
  have hb2 : (∑' m : ℕ, ∑' r : ℕ, G (m + (j + 1)) (r + M)) ≤ ∑' m : ℕ, ∑' r : ℕ, G m (r + M) := by
    have hpos : 0 ≤ ∑ m ∈ Finset.range (j + 1), ∑' r : ℕ, G m (r + M) :=
      Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ hnn _ _
    linarith [(hfull.sum_add_tsum_nat_add (j + 1)).le]
  simp_rw [hshift]; exact hb2.trans_eq (Summable.tsum_comm (f := fun m r ↦ G m (r + M)) hsub).symm

private lemma norm_tail_choose_mul_partMultSeriesEval_le {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k j T M : ℕ) (hT : T = k * (k + 1) / 2)
    (hM : M = (j + 1) * (j + 2 * k + 2) / 2) {q : 𝕜} (hq : ‖q‖ < 1) :
    ‖q ^ T * (∑' n : ℕ, (Fintype.card (ColoredPartition (fun _ ↦ 3) n) : 𝕜) * q ^ n) -
        ∑ m ∈ Finset.range (j + 1),
          ((2 * m + 2 * k + 1).choose (m + 2 * k + 1) : 𝕜) * partMultSeriesEval (m + k) q‖ ≤
      ‖q‖ ^ (T + M) *
        ∑' r : ℕ, (Fintype.card (ColoredPartition (fun _ ↦ 3) (r + M)) : ℝ) * ‖q‖ ^ r := by
  subst hT
  have hsplit := (summable_norm_choose_mul_partMultSeriesEval k hq).of_norm.sum_add_tsum_nat_add
    (j + 1)
  rw [← pow_tri_mul_tsum_threeColoredPartition_eq_tsum_choose k hq] at hsplit
  rw [show (∑ m ∈ Finset.range (j + 1), ((2 * m + 2 * k + 1).choose (m + 2 * k + 1) : 𝕜) *
        partMultSeriesEval (m + k) q) = ∑ m ∈ Finset.range (j + 1),
        ((2 * (m + k) + 1).choose (m + 2 * k + 1) : 𝕜) * partMultSeriesEval (m + k) q from
      Finset.sum_congr rfl fun m _ ↦ by rw [show 2 * (m + k) + 1 = 2 * m + 2 * k + 1 by ring],
    ← hsplit, add_sub_cancel_left]
  have hp := (summable_prod_of_nonneg (fun p ↦ partMultChooseTerm_nonneg k q p.1 p.2)).mp
    (summable_choose_mul_partMultSum_prod k hq)
  have houter := (summable_norm_choose_mul_partMultSeriesEval k hq).comp_injective
    (add_left_injective (j + 1))
  have hb1 : ‖∑' m : ℕ, ((2 * (m + (j + 1) + k) + 1).choose (m + (j + 1) + 2 * k + 1) : 𝕜) *
        partMultSeriesEval (m + (j + 1) + k) q‖ ≤
      ∑' m : ℕ, ∑' n : ℕ, partMultChooseTerm k q (m + (j + 1)) n :=
    (norm_tsum_le_tsum_norm houter).trans (Summable.tsum_le_tsum (fun m ↦
      norm_choose_mul_partMultSeriesEval_le_row k (m + (j + 1)) hq (hp.1 (m + (j + 1))))
      houter (hp.2.comp_injective (add_left_injective (j + 1))))
  have htail := tail_sum_shift_le (partMultChooseTerm_nonneg k q)
      (summable_choose_mul_partMultSum_prod k hq) j M fun m n hn ↦ by
    dsimp only [partMultChooseTerm]
    rw [partMultSum_add_tri_eq_zero_of_lt_trunc (j := j) (m := m + (j + 1)) (by omega)
      (by rw [← hM]; exact hn), mul_zero, Nat.cast_zero, zero_mul]
  have hb3 : (∑' r : ℕ, ∑' m : ℕ, partMultChooseTerm k q m (r + M)) = ‖q‖ ^ (k * (k + 1) / 2 + M) *
      ∑' r : ℕ, (Fintype.card (ColoredPartition (fun _ ↦ 3) (r + M)) : ℝ) * ‖q‖ ^ r := by
    rw [← tsum_mul_left]; refine tsum_congr fun r ↦ ?_
    have hsum_m : (∑' m : ℕ, partMultChooseTerm k q m (r + M)) = (Fintype.card (ColoredPartition
        (fun _ ↦ 3) (r + M)) : ℝ) * ‖q‖ ^ (r + M + k * (k + 1) / 2) := by
      dsimp only [partMultChooseTerm]
      rw [threeColoredPartition_eq_sum_choose_mul_partMultSum k (r + M), Nat.cast_sum,
        Finset.sum_mul]
      exact tsum_eq_sum fun m hm ↦ by
        rw [partMultSum_add_tri_eq_zero_of_lt_idx (by simpa using hm), mul_zero, Nat.cast_zero,
          zero_mul]
    rw [hsum_m, show r + M + k * (k + 1) / 2 = (k * (k + 1) / 2 + M) + r by omega, pow_add]; ring
  exact hb1.trans (htail.trans_eq hb3)

private lemma isBigO_pow_tri_mul_threeColored_sub_sum_choose {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k j : ℕ) :
    (fun q : 𝕜 ↦ q ^ (k * (k + 1) / 2) *
          (∑' n : ℕ, (Fintype.card (ColoredPartition (fun _ ↦ 3) n) : 𝕜) * q ^ n) -
        ∑ m ∈ Finset.range (j + 1),
          ((2 * m + 2 * k + 1).choose (m + 2 * k + 1) : 𝕜) * partMultSeriesEval (m + k) q)
      =O[𝓝 (0 : 𝕜)] fun q : 𝕜 ↦ q ^ (k * (k + 1) / 2 + (j + 1) * (j + 2 * k + 2) / 2) := by
  set T : ℕ := k * (k + 1) / 2; set M : ℕ := (j + 1) * (j + 2 * k + 2) / 2
  have hhalf : Summable fun r : ℕ ↦
      (Fintype.card (ColoredPartition (fun _ ↦ 3) (r + M)) : ℝ) * (1 / 2 : ℝ) ^ r := by
    have hs := (summable_card_threeColoredPartition_mul_pow (𝕜 := ℝ)
        (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).comp_injective (add_left_injective M)
    have h2 : (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ M = 1 := by rw [← mul_pow]; norm_num
    exact (hs.mul_left ((2 : ℝ) ^ M)).congr fun r ↦ by
      dsimp only [Function.comp_apply]; rw [pow_add]; linear_combination
        (Fintype.card (ColoredPartition (fun _ ↦ 3) (r + M)) : ℝ) * (1 / 2 : ℝ) ^ r * h2
  rw [isBigO_iff]
  refine ⟨∑' r : ℕ, (Fintype.card (ColoredPartition (fun _ ↦ 3) (r + M)) : ℝ) * (1 / 2 : ℝ) ^ r, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : 𝕜) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
  have hqr : ‖q‖ ≤ 1 / 2 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hq
  have hq_sum : Summable fun r : ℕ ↦
      (Fintype.card (ColoredPartition (fun _ ↦ 3) (r + M)) : ℝ) * ‖q‖ ^ r := by
    by_cases hq0 : q = 0
    · subst hq0; refine (hasSum_ite_eq 0
        (Fintype.card (ColoredPartition (fun _ ↦ 3) M) : ℝ)).summable.congr fun r ↦ ?_
      rcases eq_or_ne r 0 with rfl | hr <;> simp [*]
    · have hqn : ‖‖q‖‖ < 1 := by
        rw [Real.norm_of_nonneg (norm_nonneg q)]; exact hqr.trans_lt (by norm_num)
      have hs := (summable_card_threeColoredPartition_mul_pow (𝕜 := ℝ) hqn).comp_injective
        (add_left_injective M)
      have hnz : ‖q‖ ^ M ≠ 0 := pow_ne_zero M (norm_ne_zero_iff.mpr hq0)
      exact (hs.mul_left ((‖q‖ ^ M)⁻¹)).congr fun r ↦ by
        dsimp only [Function.comp_apply]; rw [pow_add]; field_simp [hnz]
  have hle_sum := Summable.tsum_le_tsum (fun r ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg q) hqr r) (Nat.cast_nonneg _)) hq_sum hhalf
  refine (norm_tail_choose_mul_partMultSeriesEval_le k j T M rfl rfl
    (hqr.trans_lt (by norm_num))).trans ?_
  rw [norm_pow, mul_comm]; exact mul_le_mul_of_nonneg_right hle_sum (pow_nonneg (norm_nonneg q) _)

/-- Shifted analytic asymptotic truncation (`\label{Ak_Approximation}` in unpunctured `𝓝 (0 : 𝕜)`
form over any complete normed field `𝕜`). -/
theorem isBigO_pow_tri_div_qPochhammerInf_cube_sub_sum_choose {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k j : ℕ) :
    (fun q : 𝕜 ↦ q ^ (k * (k + 1) / 2) / TauCeti.qPochhammerInf q q ^ 3 -
        ∑ m ∈ Finset.range (j + 1),
          ((2 * m + 2 * k + 1).choose (m + 2 * k + 1) : 𝕜) * partMultSeriesEval (m + k) q)
      =O[𝓝 (0 : 𝕜)] fun q : 𝕜 ↦ q ^ (k * (k + 1) / 2 + (j + 1) * (j + 2 * k + 2) / 2) := by
  refine (isBigO_pow_tri_mul_threeColored_sub_sum_choose k j).congr' ?_ EventuallyEq.rfl
  filter_upwards [Metric.closedBall_mem_nhds (0 : 𝕜) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
  have hq1 : ‖q‖ < 1 := (by simpa [dist_zero_right] using Metric.mem_closedBall.mp hq :
    ‖q‖ ≤ 1 / 2).trans_lt (by norm_num)
  rw [tsum_card_threeColoredPartition_eq_one_div_qPochhammerInf_cube hq1, mul_one_div]

/-- **Analytic asymptotic truncation** on `𝓝[≠] (0 : 𝕜)` over any
complete normed field `𝕜`. -/
theorem isBigO_inv_qPochhammerInf_cube_sub_zpow_neg_tri_mul_sum_choose {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k j : ℕ) :
    (fun q : 𝕜 ↦ 1 / TauCeti.qPochhammerInf q q ^ 3 -
        q ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) * ∑ m ∈ Finset.range (j + 1),
          ((2 * m + 2 * k + 1).choose (m + 2 * k + 1) : 𝕜) * partMultSeriesEval (m + k) q)
      =O[𝓝[≠] (0 : 𝕜)] fun q : 𝕜 ↦ q ^ ((j + 1) * (j + 2 * k + 2) / 2) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp
    ((isBigO_pow_tri_div_qPochhammerInf_cube_sub_sum_choose (𝕜 := 𝕜) k j).mono nhdsWithin_le_nhds)
  rw [isBigO_iff]; refine ⟨C, ?_⟩; filter_upwards [hC, self_mem_nhdsWithin] with q hq hq0
  have hrew : 1 / TauCeti.qPochhammerInf q q ^ 3 - q ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) *
        ∑ m ∈ Finset.range (j + 1), ((2 * m + 2 * k + 1).choose (m + 2 * k + 1) : 𝕜) *
          partMultSeriesEval (m + k) q =
      q ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) * (q ^ (k * (k + 1) / 2) / TauCeti.qPochhammerInf q q ^ 3 -
        ∑ m ∈ Finset.range (j + 1), ((2 * m + 2 * k + 1).choose (m + 2 * k + 1) : 𝕜) *
          partMultSeriesEval (m + k) q) := by
    rw [mul_sub, zpow_neg, zpow_natCast, ← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq0)]
  rw [hrew, norm_mul, norm_zpow, zpow_neg, zpow_natCast, norm_pow]; rw [norm_pow, pow_add] at hq
  have hnq : ‖q‖ ^ (k * (k + 1) / 2) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hq0)
  calc (‖q‖ ^ (k * (k + 1) / 2))⁻¹ * ‖q ^ (k * (k + 1) / 2) / _ - _‖
      ≤ (‖q‖ ^ (k * (k + 1) / 2))⁻¹ * (C * (‖q‖ ^ (k * (k + 1) / 2) *
          ‖q‖ ^ ((j + 1) * (j + 2 * k + 2) / 2))) :=
        mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr (pow_nonneg (norm_nonneg q) _))
    _ = C * ‖q‖ ^ ((j + 1) * (j + 2 * k + 2) / 2) := by field_simp [hnq]

/-- Shifted analytic asymptotic formula (`\label{Limit_k}` in unpunctured `𝓝 (0 : 𝕜)` form over any
complete normed field `𝕜`). -/
theorem isBigO_shiftedPartMultSeriesEval_sub_inv_qPochhammerInf_cube {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k : ℕ) :
    (fun q : 𝕜 ↦ shiftedPartMultSeriesEval k q - 1 / TauCeti.qPochhammerInf q q ^ 3)
      =O[𝓝 (0 : 𝕜)] fun q : 𝕜 ↦ q ^ (k + 1) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp
    ((isBigO_inv_qPochhammerInf_cube_sub_zpow_neg_tri_mul_sum_choose (𝕜 := 𝕜) k 0).neg_left)
  rw [isBigO_iff]; refine ⟨max C 0, ?_⟩; filter_upwards [eventually_nhdsWithin_iff.mp hC,
    Metric.closedBall_mem_nhds (0 : 𝕜) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq hqb
  by_cases hq0 : q = 0
  · subst hq0; simp [TauCeti.qPochhammerInf_zero_right]
  · have hq' := hq hq0
    have hq1 : ‖q‖ < 1 := (by simpa [dist_zero_right] using Metric.mem_closedBall.mp hqb :
      ‖q‖ ≤ 1 / 2).trans_lt (by norm_num)
    simp only [Finset.sum_range_one, mul_zero, zero_add, Nat.choose_self, Nat.cast_one,
      one_mul] at hq'
    rw [show (2 * k + 2) / 2 = k + 1 by omega] at hq'
    rw [← zpow_neg_tri_mul_partMultSeriesEval k hq0 hq1]
    simpa only [neg_sub] using
      hq'.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))

/-- **Analytic asymptotic formula** on `𝓝[≠] (0 : 𝕜)` over any complete normed
field `𝕜`. -/
theorem isBigO_zpow_neg_tri_mul_partMultSeriesEval_sub_inv_qPochhammerInf_cube {𝕜 : Type*}
    [NormedField 𝕜] [CompleteSpace 𝕜] (k : ℕ) :
    (fun q : 𝕜 ↦ q ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) * partMultSeriesEval k q -
        1 / TauCeti.qPochhammerInf q q ^ 3) =O[𝓝[≠] (0 : 𝕜)] fun q : 𝕜 ↦ q ^ (k + 1) := by
  have h := (isBigO_inv_qPochhammerInf_cube_sub_zpow_neg_tri_mul_sum_choose (𝕜 := 𝕜) k 0).neg_left
  refine h.congr' (Eventually.of_forall fun q ↦ ?_)
    (Eventually.of_forall fun q ↦ by rw [show (0 + 1) * (0 + 2 * k + 2) / 2 = k + 1 by omega])
  simp only [Finset.sum_range_one, mul_zero, zero_add, Nat.choose_self, Nat.cast_one, one_mul,
    neg_sub]

end TruncationsAndAsymptotics

/-! ### Section 6: Concrete Example (`k = 100`, `j = 2`) and Small-Value Witnesses -/

section ConcreteExampleAndWitnesses

private lemma choose_205_203 : (2 * 2 + 2 * 100 + 1).choose (2 + 2 * 100 + 1) = 20910 := by
  change (203 + 2).choose 203 = 20910; rw [Nat.choose_symm_add, Nat.choose_two_right]

/-- Concrete combinatorial example (`k = 100`, `j = 2`): for every `n < 306`,
$p_3(n) = \mathfrak{m}(100;\, n + 5050) + 203\, \mathfrak{m}(101;\, n + 5050) +
20910\, \mathfrak{m}(102;\, n + 5050)$. -/
theorem example_100_2_threeColoredPartition {n : ℕ} (hn : n < 306) :
    Fintype.card (ColoredPartition (fun _ ↦ 3) n) = partMultSum 100 (n + 5050) +
      203 * partMultSum 101 (n + 5050) + 20910 * partMultSum 102 (n + 5050) := by
  have h := threeColoredPartition_eq_sum_choose_mul_partMultSum_of_lt (k := 100) (j := 2)
    (n := n) (by simpa using hn)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_self,
    Nat.choose_succ_self_right, choose_205_203, one_mul] at h
  simpa [show 100 * (100 + 1) / 2 = 5050 by norm_num, Nat.add_assoc] using h

/-- Concrete formal $X$-adic congruence (`k = 100`, `j = 2`) in `R⟦X⟧`. -/
theorem example_100_2_threeColored_formal_X_pow_dvd (R : Type*) [CommRing R] :
    (X : R⟦X⟧) ^ 5356 ∣ (X : R⟦X⟧) ^ 5050 * weightedPartitionSeries R (fun _ ↦ 3) -
      (partMultSeries R 100 + C (203 : R) * partMultSeries R 101 +
        C (20910 : R) * partMultSeries R 102) := by
  have h := X_pow_dvd_pow_tri_mul_threeColoredSeries_sub_sum_choose R 100 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_self,
    Nat.choose_succ_self_right, choose_205_203, Nat.cast_one, map_one, one_mul] at h
  simpa [show 100 * (100 + 1) / 2 = 5050 by norm_num,
    show 100 * (100 + 1) / 2 + (2 + 1) * (2 + 2 * 100 + 2) / 2 = 5356 by norm_num,
    Nat.add_assoc] using h

/-- Concrete analytic asymptotic truncation (`k = 100`, `j = 2`) over any complete normed field
`𝕜`. -/
theorem example_100_2_threeColored_isBigO {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] :
    (fun q : 𝕜 ↦ 1 / TauCeti.qPochhammerInf q q ^ 3 - q ^ (-5050 : ℤ) *
        (partMultSeriesEval 100 q + 203 * partMultSeriesEval 101 q +
          20910 * partMultSeriesEval 102 q)) =O[𝓝[≠] (0 : 𝕜)] fun q : 𝕜 ↦ q ^ 306 := by
  have h := isBigO_inv_qPochhammerInf_cube_sub_zpow_neg_tri_mul_sum_choose (𝕜 := 𝕜) 100 2
  rw [show (2 + 1) * (2 + 2 * 100 + 2) / 2 = 306 by norm_num] at h
  simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_self,
    show (2 * 1 + 2 * 100 + 1).choose (1 + 2 * 100 + 1) = 203 from Nat.choose_succ_self_right 202,
    choose_205_203] at h
  simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat, show (1 + 100 : ℕ) = 101 by norm_num,
    show (2 + 100 : ℕ) = 102 by norm_num, show ((100 * (100 + 1) / 2 : ℕ) : ℤ) = 5050 by norm_num,
    add_assoc] using h

/-- Explicit evaluation of the `(k = 100, j = 2)` formula at `n = 0`. -/
theorem example_100_2_threeColored_at_zero :
    partMultSum 100 5050 + 203 * partMultSum 101 5050 + 20910 * partMultSum 102 5050 = 1 := by
  rw [show partMultSum 100 5050 = 1 by
      simpa [show 100 * (100 + 1) / 2 = 5050 by norm_num] using partMultSum_tri 100,
    partMultSum_eq_zero_of_lt_tri (by norm_num : 5050 < 101 * (101 + 1) / 2),
    partMultSum_eq_zero_of_lt_tri (by norm_num : 5050 < 102 * (102 + 1) / 2)]

/-- Computable `decide` verification of the `(k = 1, j = 1)` truncation formula for
$n \in \{0, 1, 2, 3, 4\}$ matching `1, 3, 9, 22, 51`. -/
theorem example_1_1_threeColored_small_values_decide :
    (∀ n ∈ Finset.range 5, partMultSum 1 (n + 1) + 5 * partMultSum 2 (n + 1) =
        Fintype.card (ColoredPartition (fun _ ↦ 3) n)) ∧
      partMultSum 1 5 + 5 * partMultSum 2 5 = 51 :=
  ⟨fun n hn ↦ by simpa [Finset.sum_range_succ, Finset.sum_range_one] using
      (threeColoredPartition_eq_sum_choose_mul_partMultSum_of_lt (k := 1) (j := 1)
        (n := n) (by have := Finset.mem_range.mp hn; omega)).symm,
    by rw [← partMultSumCompute_eq, ← partMultSumCompute_eq]; decide⟩

/-- Computable `decide` verification of the `(k = 2, j = 1)` truncation formula for
$n \in \{0, 1, 2, 3, 4, 5, 6\}$ matching `1, 3, 9, 22, 51, 108, 221`. -/
theorem example_2_1_threeColored_small_values_decide :
    (∀ n ∈ Finset.range 7, partMultSum 2 (n + 3) + 7 * partMultSum 3 (n + 3) =
        Fintype.card (ColoredPartition (fun _ ↦ 3) n)) ∧
      partMultSum 2 9 + 7 * partMultSum 3 9 = 221 :=
  ⟨fun n hn ↦ by simpa [Finset.sum_range_succ, Finset.sum_range_one] using
      (threeColoredPartition_eq_sum_choose_mul_partMultSum_of_lt (k := 2) (j := 1)
        (n := n) (by have := Finset.mem_range.mp hn; omega)).symm,
    by rw [← partMultSumCompute_eq, ← partMultSumCompute_eq]; decide⟩

/-- Concrete nontrivial witness for the bivariate three-colored Jacobi identity at `q = 1 / 2 : ℝ`
and `z = 1 : ℝ`. -/
theorem bivariate_threeColored_jacobi_witness :
    2 * (∑' k : ℕ, partMultSeriesEval k (1 / 2 : ℝ) * (4 : ℝ) ^ k) =
        (∑' n : ℕ, (Fintype.card (ColoredPartition (fun _ ↦ 3) n) : ℝ) * (1 / 2 : ℝ) ^ n) *
          (∑' r : ℤ, (1 / 2 : ℝ) ^ Int.natAbs (r * (r + 1) / 2)) ∧
      (1 : ℝ) < ∑' k : ℕ, partMultSeriesEval k (1 / 2 : ℝ) * (4 : ℝ) ^ k := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hbiv := (bivariate_threeColored_jacobi hq one_ne_zero).2
  rw [show (1 + (1 : ℝ)⁻¹ ^ 2) = 2 by norm_num,
    show (fun k : ℕ ↦ partMultSeriesEval k (1 / 2 : ℝ) * ((1 : ℝ) + (1 : ℝ)⁻¹) ^ (2 * k)) =
      fun k : ℕ ↦ partMultSeriesEval k (1 / 2 : ℝ) * (4 : ℝ) ^ k from funext fun k ↦ by
        rw [inv_one, show (1 : ℝ) + 1 = 2 by norm_num, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num],
    show (fun r : ℤ ↦ (1 : ℝ) ^ (2 * r) * (1 / 2 : ℝ) ^ Int.natAbs (r * (r + 1) / 2)) =
      fun r : ℤ ↦ (1 / 2 : ℝ) ^ Int.natAbs (r * (r + 1) / 2) from
      funext fun r ↦ by rw [one_zpow, one_mul]] at hbiv
  have hp1 := one_lt_tsum_real_card_threeColoredPartition_half
  have hsum_theta : Summable fun r : ℤ ↦ (1 / 2 : ℝ) ^ Int.natAbs (r * (r + 1) / 2) :=
    (summable_norm_zpow_two_mul_pow_natAbs_tri (q := (1 / 2 : ℝ)) (z := (1 : ℝ))
      hq one_ne_zero).congr fun r ↦ by
      rw [one_zpow, one_mul, Real.norm_of_nonneg (pow_nonneg (by norm_num) _)]
  have hp2 : (2 : ℝ) ≤ ∑' r : ℤ, (1 / 2 : ℝ) ^ Int.natAbs (r * (r + 1) / 2) := by
    have h2 := hsum_theta.sum_le_tsum ({0, -1} : Finset ℤ) fun r _ ↦ pow_nonneg (by norm_num) _
    rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ -1)] at h2; norm_num at h2; exact h2
  exact ⟨hbiv, by nlinarith⟩

/-- Explicit initial coefficients of $A_0(X), A_1(X), \dots, A_5(X)$ (`main.tex` lines 227--233)
over any semiring `R`. -/
theorem partMultSeries_low_coeffs (R : Type*) [Semiring R] :
    (partMultSeries R 0).coeff 0 = 1 ∧
      ((partMultSeries R 1).coeff 1 = 1 ∧ (partMultSeries R 1).coeff 2 = 3 ∧
        (partMultSeries R 1).coeff 3 = 4 ∧ (partMultSeries R 1).coeff 4 = 7 ∧
        (partMultSeries R 1).coeff 5 = 6) ∧
      ((partMultSeries R 2).coeff 3 = 1 ∧ (partMultSeries R 2).coeff 4 = 3 ∧
        (partMultSeries R 2).coeff 5 = 9 ∧ (partMultSeries R 2).coeff 6 = 15 ∧
        (partMultSeries R 2).coeff 7 = 30) ∧
      ((partMultSeries R 3).coeff 6 = 1 ∧ (partMultSeries R 3).coeff 7 = 3 ∧
        (partMultSeries R 3).coeff 8 = 9 ∧ (partMultSeries R 3).coeff 9 = 22 ∧
        (partMultSeries R 3).coeff 10 = 42) ∧
      ((partMultSeries R 4).coeff 10 = 1 ∧ (partMultSeries R 4).coeff 11 = 3 ∧
        (partMultSeries R 4).coeff 12 = 9 ∧ (partMultSeries R 4).coeff 13 = 22 ∧
        (partMultSeries R 4).coeff 14 = 51) ∧
      ((partMultSeries R 5).coeff 15 = 1 ∧ (partMultSeries R 5).coeff 16 = 3 ∧
        (partMultSeries R 5).coeff 17 = 9 ∧ (partMultSeries R 5).coeff 18 = 22 ∧
        (partMultSeries R 5).coeff 19 = 51) := by
  have h123 : (partMultSum 1 1 = 1 ∧ partMultSum 1 2 = 3 ∧ partMultSum 1 3 = 4 ∧
      partMultSum 1 4 = 7 ∧ partMultSum 1 5 = 6) ∧ (partMultSum 2 3 = 1 ∧ partMultSum 2 4 = 3 ∧
      partMultSum 2 5 = 9 ∧ partMultSum 2 6 = 15 ∧ partMultSum 2 7 = 30) ∧ (partMultSum 3 6 = 1 ∧
      partMultSum 3 7 = 3 ∧ partMultSum 3 8 = 9 ∧ partMultSum 3 9 = 22 ∧
      partMultSum 3 10 = 42) := by simp_rw [← partMultSumCompute_eq]; decide
  obtain ⟨hp0, hp1, hp2, hp3, hp4, _⟩ := threeColoredPartition_low_coeffs
  have hAk {k T n m : ℕ} (hT : T = k * (k + 1) / 2) (hm : m = n + T) (hn : n < k + 1) :
      partMultSum k m = Fintype.card (ColoredPartition (fun _ ↦ 3) n) := by
    subst hT hm; exact partMultSum_tri_add_eq_threeColoredPartition_of_lt hn
  simp only [coeff_partMultSeries, partMultSum_zero_zero, Nat.cast_one, h123.1.1, h123.1.2.1,
    h123.1.2.2.1, h123.1.2.2.2.1, h123.1.2.2.2.2, h123.2.1.1, h123.2.1.2.1, h123.2.1.2.2.1,
    h123.2.1.2.2.2.1, h123.2.1.2.2.2.2, h123.2.2.1, h123.2.2.2.1, h123.2.2.2.2.1,
    h123.2.2.2.2.2.1, h123.2.2.2.2.2.2, hAk (k := 4) rfl (n := 0) rfl (by omega),
    hAk (k := 4) rfl (n := 1) rfl (by omega), hAk (k := 4) rfl (n := 2) rfl (by omega),
    hAk (k := 4) rfl (n := 3) rfl (by omega), hAk (k := 4) rfl (n := 4) rfl (by omega),
    hAk (k := 5) rfl (n := 0) rfl (by omega), hAk (k := 5) rfl (n := 1) rfl (by omega),
    hAk (k := 5) rfl (n := 2) rfl (by omega), hAk (k := 5) rfl (n := 3) rfl (by omega),
    hAk (k := 5) rfl (n := 4) rfl (by omega), hp0, hp1, hp2, hp3, hp4]; trivial

/-- Compiling counterexample to the misprinted constant term `1` in $A_1(q) = 1 + 3q^2 + \cdots$
at line 213 of `main.tex`: `(partMultSeries ℤ 1).coeff 0 = 0`, `(partMultSeries ℤ 1).coeff 1 = 1`,
and `partMultSeriesEval 1 (0 : ℝ) = 0`. -/
theorem errata_line213_constant_term :
    (partMultSeries ℤ 1).coeff 0 = 0 ∧ (partMultSeries ℤ 1).coeff 1 = 1 ∧
      partMultSeriesEval 1 (0 : ℝ) = 0 :=
  ⟨by rw [coeff_partMultSeries, partMultSum_succ_zero, Nat.cast_zero],
    by rw [coeff_partMultSeries, show partMultSum 1 1 = 1 by simpa using partMultSum_tri 1,
      Nat.cast_one], partMultSeriesEval_succ_zero 0⟩

/-- Compiling counterexample showing that the factor $q^n$ omitted at line 214 of `main.tex` is
essential for convergence: without $q^n$, the series
$\frac{1}{8}\sum_{n = 1}^{\infty} \bigl((-2n + 1)\sigma_1(n) + \sigma_3(n)\bigr)$ diverges in
`ℝ`. -/
theorem errata_line214_missing_q_pow_not_summable :
    ¬ Summable fun n : ℕ+ ↦ (1 / 8 : ℝ) *
      ((-2 * ((n : ℕ) : ℝ) + 1) * (ArithmeticFunction.sigma 1 n : ℝ) +
        (ArithmeticFunction.sigma 3 n : ℝ)) := by
  intro hs
  have hsNat := (hs.comp_injective (fun a b (h : (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) =
    ⟨b + 1, Nat.succ_pos b⟩) ↦ by simpa using h)).tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsNat (1 / 2) (by norm_num)
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (max N 3 + 1)
  have hnorm := hN (p - 1) (by omega)
  have hs1 : ArithmeticFunction.sigma 1 p = p + 1 := by
    rw [ArithmeticFunction.sigma_one_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm, add_comm]
  have hs3 : ArithmeticFunction.sigma 3 p = p ^ 3 + 1 := by
    rw [ArithmeticFunction.sigma_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm, one_pow,
      add_comm]
  have hge : (1 : ℝ) ≤ (1 / 8 : ℝ) * ((-2 * (p : ℝ) + 1) * (ArithmeticFunction.sigma 1 p : ℝ) +
      (ArithmeticFunction.sigma 3 p : ℝ)) := by
    rw [hs1, hs3]; push_cast; have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
    have hfact : (-2 * (p : ℝ) + 1) * ((p : ℝ) + 1) + ((p : ℝ) ^ 3 + 1) - 8 =
        ((p : ℝ) - 3) * ((p : ℝ) ^ 2 + p + 2) := by ring
    nlinarith [show (0 : ℝ) ≤ (p : ℝ) - 3 by linarith, show (0 : ℝ) ≤ (p : ℝ) ^ 2 + p + 2 by
      positivity]
  change dist ((1 / 8 : ℝ) * ((-2 * ((p - 1 + 1 : ℕ) : ℝ) + 1) *
    (ArithmeticFunction.sigma 1 (p - 1 + 1) : ℝ) +
      (ArithmeticFunction.sigma 3 (p - 1 + 1) : ℝ))) 0 < 1 / 2 at hnorm
  rw [show p - 1 + 1 = p by omega, dist_zero_right, Real.norm_of_nonneg (by linarith)] at hnorm
  linarith

end ConcreteExampleAndWitnesses
end Papers.arxiv_2402_08783
