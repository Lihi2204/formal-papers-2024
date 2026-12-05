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

public import PaperLib.Combinatorics.Overpartition.Analytic
public import PaperLib.Combinatorics.Enumerative.PartMultiplicity.Analytic
public import PaperLib.Combinatorics.Enumerative.PartMultiplicity.GeneratingSeries

import PaperLib.Combinatorics.Enumerative.PartMultiplicity.BivariateJacobi

/-!
# MacMahon's Odd-Part $q$-Series $C_k(q)$ and Overpartitions

Formalization of the odd-part multiplicity and overpartition theorems of Ken Ono and Ajit Singh,
*Remarks on MacMahon's $q$-series* (`main.tex`,
`arXiv:2402.08783v1`).

## Main declarations

- **Sec. 1–2**: `hasSum_oddPartMultSeries_pnat`,
  `oddPartMultSeries_eq_tsum_pnat`, `hasSum_oddPartMultSeriesEval_pnat`,
  `expand_two_pentagonal_mul_odd_eq_tsum_neg_one_sq`,
  `overpartitionSeries_eq_ringInverse_square_theta`,
  `overpartitionSeries_mul_tsum_neg_one_sq_eq_one`, `overpartitionSeries_low_coeffs`,
  `square_theta_low_coeffs` (complementing `Nat.Partition.oddPartMultSeries_zero`,
  `Nat.Partition.oddPartMultSeriesEval_zero`, `Nat.Partition.oddPartMultSeries_eq_tsum`,
  `Nat.Partition.tsum_strictChain_div_eq_oddPartMultSeriesEval`,
  `Nat.Partition.tsum_strictChain_mul_pow_eq_oddPartMultSeriesEval`, and
  `Nat.Partition.tsum_overpartitionCount_eq_one_div_qPochhammerInf_even_mul_odd_sq`).
- **Sec. 3 (Bivariate)**: `summable_norm_oddPartMultSeriesEval_mul_add_inv_sq`,
  `summable_oddPartMultSeriesEval_mul_add_inv_sq`, `summable_norm_zpow_two_mul_pow_natAbs_sq`,
  `bivariate_square_theta_qPochhammerInf`, `bivariate_overpartition_jacobi`.
- **Sec. 4–5**:
  `overpartitionCount_eq_sum_range_choose_mul_oddPartMultSum`,
  `overpartitionCount_eq_sum_choose_mul_oddPartMultSum`, `hasSum_choose_mul_oddPartMultSeries`,
  `pow_sq_mul_overpartitionSeries_eq_tsum_choose`, `summable_norm_choose_mul_oddPartMultSeriesEval`,
  `pow_sq_mul_tsum_overpartitionCount_eq_tsum_choose`,
  `inv_qPochhammerInf_even_mul_odd_sq_eq_zpow_neg_sq_mul_tsum_choose`,
  `inv_qPochhammerInf_even_mul_odd_sq_eq_zpow_neg_sq_mul_tsum_choose_from`,
  `inv_qPochhammerInf_even_mul_odd_sq_eq_zpow_neg_sq_mul_tsum_choose_all`,
  `overpartitionCount_eq_sum_choose_mul_oddPartMultSum_of_lt`,
  `oddPartMultSum_sq_add_eq_overpartitionCount_of_lt`, `X_pow_shift_dvd_oddPartMultSeries_add`,
  `X_pow_dvd_pow_sq_mul_overpartitionSeries_sub_sum_choose`,
  `X_pow_dvd_oddPartMultSeries_sub_pow_sq_mul_overpartitionSeries`,
  `isBigO_inv_qPochhammerInf_sub_zpow_neg_sq_mul_sum_choose`,
  `isBigO_shiftedOddPartMultSeriesEval_sub_inv_qPochhammerInf`,
  `isBigO_zpow_neg_sq_mul_oddPartMultSeriesEval_sub_inv_qPochhammerInf`,
  `isBigO_zpow_neg_sq_mul_oddPartMultSeriesEval_add`.
- **Sec. 6 (`k = 100`, `j = 2`)**: `example_100_2_overpartitionCount`,
  `example_100_2_formal_X_pow_dvd`, `example_100_2_isBigO`, `example_small_values_decide`,
  `bivariate_overpartition_jacobi_witness`.

## Source correspondence & errata

`main.tex`: `\label{Mac2}`, `(k = 100, j = 2)` (lines 188, 290--351, 419--454). Source
discrepancies: none.
-/

public section

namespace Papers.arxiv_2402_08783

open Asymptotics Filter Nat.Partition PaperLib.Nat.Partition
open PowerSeries (X C coeff constantCoeff expand rescale pentagonalSeries)
open scoped BigOperators PowerSeries PowerSeries.WithPiTopology Topology

/-! ### Private Helpers -/
private noncomputable def powersetCardStrictChainEquiv (k : ℕ) :
    {I : Finset ℕ // I.card = k} ≃ {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i} where
  toFun I := ⟨fun i ↦ I.1.orderEmbOfFin I.2 i + 1,
    fun _ _ hab ↦ Nat.add_lt_add_right ((I.1.orderEmbOfFin I.2).strictMono hab) 1,
    fun _ ↦ Nat.succ_pos _⟩
  invFun s := ⟨Finset.univ.map ⟨fun i ↦ s.1 i - 1, fun a b h ↦ s.2.1.injective (by
    dsimp only at h; have := s.2.2 a; have := s.2.2 b; omega)⟩, by simp⟩
  left_inv I := Subtype.ext <| Finset.ext fun m ↦ by
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Nat.add_sub_cancel]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem I.1 I.2 i, fun hm ↦ ?_⟩
    have hm' : m ∈ Finset.map (I.1.orderEmbOfFin I.2).toEmbedding Finset.univ := by
      rwa [Finset.map_orderEmbOfFin_univ]
    rcases Finset.mem_map.mp hm' with ⟨i, _, hi⟩; exact ⟨i, hi⟩
  right_inv s := Subtype.ext <| by
    let emb : Fin k ↪ ℕ := ⟨fun i ↦ s.1 i - 1, fun a b h ↦ s.2.1.injective (by
      dsimp only at h; have := s.2.2 a; have := s.2.2 b; omega)⟩
    let J : Finset ℕ := Finset.univ.map emb
    have hJ : J.card = k := by simp [J]
    have hmem : ∀ i : Fin k, s.1 i - 1 ∈ J := fun i ↦ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hmono : StrictMono (fun i : Fin k ↦ s.1 i - 1) := fun a b hab ↦ by
      have := s.2.1 hab; have := s.2.2 a; have := s.2.2 b; dsimp only; omega
    have huniq := (Finset.orderEmbOfFin_unique hJ hmem hmono).symm
    funext i; have hi := congrFun huniq i; change J.orderEmbOfFin hJ i + 1 = s.1 i
    rw [hi]; have := s.2.2 i; omega

private lemma norm_natCast_le {𝕜 : Type*} [NormedField 𝕜] (n : ℕ) : ‖(n : 𝕜)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (norm_add_le (m : 𝕜) 1).trans (by rw [norm_one]; linarith)

private lemma coeff_sum_laurent {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial ℤ) (r : ℤ) :
    (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha]; rw [← ih]; simp

private lemma coeff_C_mul_T_int (a n r : ℤ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T n : LaurentPolynomial ℤ).coeff r =
      if n = r then a else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]; change (Finsupp.single n a : ℤ →₀ ℤ) r = _
  simp only [Finsupp.single_apply]

private lemma coeff_laurent_T_add_T_neg_pow_even (m k : ℕ) :
    ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^ (2 * m)).coeff
        (2 * (k : ℤ)) = ((2 * m).choose (m + k) : ℤ) := by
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
          LaurentPolynomial.C ((2 * m).choose j : ℤ) by simp]
      simp only [mul_one, mul_neg]; congr 2; omega
  rw [hsum, coeff_sum_laurent]; simp_rw [coeff_C_mul_T_int]
  by_cases hkm : k ≤ m
  · rw [Finset.sum_eq_single (m + k)]
    · simp only [show 2 * ((m + k : ℕ) : ℤ) - 2 * (m : ℤ) = 2 * (k : ℤ) by push_cast; ring,
        ↓reduceIte]
    · intro j _ _; rw [ite_eq_right_iff]; intro h; omega
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [Nat.choose_eq_zero_of_lt (by omega), Int.ofNat_zero]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hjle : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ite_eq_right_iff]; intro h; omega

private lemma oddPartMultSum_add_sq_eq_zero_of_lt {m k n : ℕ} (hm : n < m) :
    oddPartMultSum (m + k) (n + k ^ 2) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hm
  have e1 : (n + d + 1 + k) ^ 2 = (n + d + 1) ^ 2 + 2 * (n + d + 1) * k + k ^ 2 := by ring
  have e2 : (n + d + 1) ^ 2 = n ^ 2 + 2 * n * d + 2 * n + d ^ 2 + 2 * d + 1 := by ring
  exact oddPartMultSum_eq_zero_of_lt_sq (by omega)

/-! ### Section 1: MacMahon's Odd-Part $q$-Series $C_k(q)$ -/

/-- Positive-index `HasSum` expansion of $C_k(X)$ in `PowerSeries.WithPiTopology` for `1 ≤ k`. -/
theorem hasSum_oddPartMultSeries_pnat (R : Type*) [Semiring R] [TopologicalSpace R] {k : ℕ}
    (hk : 1 ≤ k) :
    HasSum (fun n : ℕ+ ↦ C (oddPartMultSum k n : R) * (X : R⟦X⟧) ^ (n : ℕ))
      (oddPartMultSeries R k) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [coeff_oddPartMultSeries]
  rcases eq_or_ne d 0 with rfl | hd0
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [oddPartMultSum_zero_right,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k')), Nat.cast_zero]
    exact hasSum_zero.congr_fun fun n ↦ by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm n.pos.ne'), mul_zero]
  · let d' : ℕ+ := ⟨d, Nat.pos_of_ne_zero hd0⟩
    refine (hasSum_ite_eq d' (oddPartMultSum k d : R)).congr_fun fun n ↦ ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hnd : n = d'
    · subst hnd; simp [show (d' : ℕ) = d from rfl]
    · have hv : d ≠ (n : ℕ) := fun h ↦ hnd (Subtype.ext h.symm)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnd),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hv), mul_zero]

/-- Positive-index `tsum` expansion of $C_k(X)$ over any Hausdorff semiring `R` for `1 ≤ k`. -/
theorem oddPartMultSeries_eq_tsum_pnat (R : Type*) [Semiring R] [TopologicalSpace R] [T2Space R]
    {k : ℕ} (hk : 1 ≤ k) :
    oddPartMultSeries R k = ∑' n : ℕ+, C (oddPartMultSum k n : R) * (X : R⟦X⟧) ^ (n : ℕ) :=
  (hasSum_oddPartMultSeries_pnat R hk).tsum_eq.symm

/-- Positive-index `HasSum` expansion of $C_k(q)$ on $\lVert q \rVert < 1$ over any complete
normed field `𝕜` for `1 ≤ k`. -/
theorem hasSum_oddPartMultSeriesEval_pnat {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {k : ℕ}
    (hk : 1 ≤ k) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ+ ↦ (oddPartMultSum k n : 𝕜) * q ^ (n : ℕ)) (oddPartMultSeriesEval k q) := by
  have hsum := (summable_oddPartMultSum_mul_pow k hq).hasSum
  rw [← oddPartMultSeriesEval_def] at hsum
  refine (PNat.coe_injective.hasSum_iff fun n hn ↦ ?_).mpr hsum
  have hn0 : n = 0 := by by_contra hne; exact hn ⟨⟨n, Nat.pos_of_ne_zero hne⟩, rfl⟩
  subst hn0; obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk; simp

/-! ### Section 2: Square-Theta & Overpartition Generating Function -/

private lemma two_mul_nat_tri (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))

private lemma neg_one_pow_sq_eq {R : Type*} [Ring R] (n : ℕ) : (-1 : R) ^ (n ^ 2) = (-1 : R) ^ n :=
  (Nat.even_or_odd n).elim (fun h ↦ by rw [(h.pow_of_ne_zero two_ne_zero).neg_one_pow,
    h.neg_one_pow]) (fun h ↦ by rw [h.pow.neg_one_pow, h.neg_one_pow])

private lemma jacobiTerm_neg_X_neg_X (R : Type*) [CommRing R] (r : ℤ) :
    QAnalogue.jacobiTerm (-X : R⟦X⟧) (-X) r =
      C ((-1 : R) ^ r.natAbs) * (X : R⟦X⟧) ^ (r.natAbs ^ 2) := by
  cases r with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, Int.natAbs_natCast, QAnalogue.jacobiTerm_natCast, ← pow_add,
      neg_pow (X : R⟦X⟧)]
    have hexp : m * (m + 1) / 2 + m * (m - 1) / 2 = m ^ 2 := by
      refine Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two ?_; rw [Nat.mul_add, two_mul_nat_tri]
      rcases m with _ | m'
      · simp
      · rw [Nat.add_sub_cancel, Nat.mul_comm (m' + 1) m', two_mul_nat_tri]; ring
    rw [hexp, neg_one_pow_sq_eq, ← map_one C, ← map_neg C, ← map_pow C]
  | negSucc m =>
    rw [QAnalogue.jacobiTerm_negSucc, ← pow_add, neg_pow (X : R⟦X⟧)]
    have hexp : m * (m + 1) / 2 + (m + 1) * (m + 2) / 2 = (m + 1) ^ 2 := by
      refine Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two ?_
      rw [Nat.mul_add, two_mul_nat_tri m, two_mul_nat_tri (m + 1)]; ring
    change _ = C ((-1 : R) ^ (m + 1)) * (X : R⟦X⟧) ^ ((m + 1) ^ 2)
    rw [hexp, neg_one_pow_sq_eq, ← map_one C, ← map_neg C, ← map_pow C]

/-- Formal square-theta identity over any Hausdorff commutative ring `R`:
$(X^2; X^2)_{\infty} (X; X^2)_{\infty}^2 = \sum_{n \in \mathbb{Z}} (-1)^{|n|} X^{n^2}$. -/
theorem expand_two_pentagonal_mul_odd_eq_tsum_neg_one_sq (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) * rescale (-1) (oddDistinctsSeries R) ^ 2 =
      ∑' n : ℤ, C ((-1 : R) ^ n.natAbs) * (X : R⟦X⟧) ^ (n.natAbs ^ 2) := by
  have ha : constantCoeff (-X : R⟦X⟧) = 0 := by simp
  have hjtp := PowerSeries.jacobi_triple_product ha ha
  have h1 : (∏' m : ℕ, (1 - ((-X : R⟦X⟧) * (-X)) ^ (m + 1))) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
    rw [PowerSeries.expand_pentagonalSeries_eq_tprod]
    exact tprod_congr fun m ↦ by rw [neg_mul_neg, ← sq, ← pow_mul]
  have h2 : (∏' m : ℕ, (1 + (-X : R⟦X⟧) * ((-X) * (-X)) ^ m)) =
      rescale (-1) (oddDistinctsSeries R) := by
    rw [← (hasProd_one_sub_X_pow_odd R).tprod_eq]; exact tprod_congr fun m ↦ by
      rw [neg_mul_neg, ← sq, ← pow_mul, neg_mul, ← sub_eq_add_neg, mul_comm (X : R⟦X⟧), ← pow_succ]
  rw [tsum_congr (jacobiTerm_neg_X_neg_X R), h1, h2] at hjtp; rw [← hjtp, sq, mul_assoc]

/-- `Ring.inverse` formula for `overpartitionSeries R` over any commutative ring `R`. -/
theorem overpartitionSeries_eq_ringInverse_square_theta (R : Type*) [CommRing R] :
    overpartitionSeries R = Ring.inverse
      (expand 2 (NeZero.ne 2) (pentagonalSeries R) * rescale (-1) (oddDistinctsSeries R) ^ 2) := by
  have h := overpartitionSeries_mul_expand_two_pentagonal_mul_odd R
  have hu : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
      rescale (-1) (oddDistinctsSeries R) ^ 2) := .of_mul_eq_one_right (overpartitionSeries R) h
  rw [← mul_one (overpartitionSeries R), ← Ring.mul_inverse_cancel _ hu, ← mul_assoc, h, one_mul]

/-- Formal alternating square-theta reciprocity
$\overline{P}(X) \sum_{n \in \mathbb{Z}} (-1)^{|n|} X^{n^2} = 1$. -/
theorem overpartitionSeries_mul_tsum_neg_one_sq_eq_one (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    overpartitionSeries R *
        (∑' n : ℤ, C ((-1 : R) ^ n.natAbs) * (X : R⟦X⟧) ^ (n.natAbs ^ 2)) = 1 := by
  rw [← expand_two_pentagonal_mul_odd_eq_tsum_neg_one_sq R,
    overpartitionSeries_mul_expand_two_pentagonal_mul_odd R]

/-- Initial coefficients of `overpartitionSeries R`: `1, 2, 4, 8, 14, 24`. -/
theorem overpartitionSeries_low_coeffs (R : Type*) [Semiring R] :
    (overpartitionSeries R).coeff 0 = 1 ∧ (overpartitionSeries R).coeff 1 = 2 ∧
      (overpartitionSeries R).coeff 2 = 4 ∧ (overpartitionSeries R).coeff 3 = 8 ∧
      (overpartitionSeries R).coeff 4 = 14 ∧ (overpartitionSeries R).coeff 5 = 24 := by
  simp [overpartitionCount_two, overpartitionCount_three]

/-- Initial coefficients of $(X^2; X^2)_{\infty} (X; X^2)_{\infty}^2$: `1, -2, 0, 0, 2, 0`. -/
theorem square_theta_low_coeffs (R : Type*) [CommRing R] :
    let Θ : R⟦X⟧ :=
      expand 2 (NeZero.ne 2) (pentagonalSeries R) * rescale (-1) (oddDistinctsSeries R) ^ 2
    Θ.coeff 0 = 1 ∧ Θ.coeff 1 = -2 ∧ Θ.coeff 2 = 0 ∧
      Θ.coeff 3 = 0 ∧ Θ.coeff 4 = 2 ∧ Θ.coeff 5 = 0 := by
  intro Θ; have hprod : overpartitionSeries R * Θ = 1 :=
    overpartitionSeries_mul_expand_two_pentagonal_mul_odd R
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ := overpartitionSeries_low_coeffs R
  have hs (d : ℕ) : ∑ x ∈ Finset.range (d + 1),
      (overpartitionSeries R).coeff x * Θ.coeff (d - x) = if d = 0 then 1 else 0 := by
    have t := congrArg (PowerSeries.coeff d) hprod
    rwa [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_one] at t
  have h0 : Θ.coeff 0 = 1 := by simpa [hp0] using hs 0
  have h1 : Θ.coeff 1 = -2 := by
    have t := hs 1; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hp0, hp1,
      h0, Nat.succ_ne_zero, ↓reduceIte] at t; linear_combination t
  have h2 : Θ.coeff 2 = 0 := by
    have t := hs 2; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hp0, hp1,
      hp2, h0, h1, OfNat.ofNat_ne_zero, ↓reduceIte] at t; linear_combination t
  have h3 : Θ.coeff 3 = 0 := by
    have t := hs 3; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hp0, hp1,
      hp2, hp3, h0, h1, h2, OfNat.ofNat_ne_zero, ↓reduceIte] at t; linear_combination t
  have h4 : Θ.coeff 4 = 2 := by
    have t := hs 4; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hp0, hp1,
      hp2, hp3, hp4, h0, h1, h2, h3, OfNat.ofNat_ne_zero, ↓reduceIte] at t; linear_combination t
  have h5 : Θ.coeff 5 = 0 := by
    have t := hs 5; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hp0, hp1,
      hp2, hp3, hp4, hp5, h0, h1, h2, h3, h4, OfNat.ofNat_ne_zero, ↓reduceIte] at t
    linear_combination t
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-! ### Section 3: Bivariate Square-Theta Overpartition Identity -/

private lemma summable_norm_bivariate_odd_term {𝕜 : Type*} [NormedField 𝕜] {q z : 𝕜}
    (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ ‖(z + z⁻¹) ^ 2 * (q ^ (2 * m + 1) / (1 - q ^ (2 * m + 1)) ^ 2)‖ := by
  have hq2 : ‖q‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  refine ((summable_geometric_of_lt_one (sq_nonneg ‖q‖) hq2).mul_left
    (‖z + z⁻¹‖ ^ 2 * ‖q‖ / (1 - ‖q‖) ^ 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  have h1 : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have h2 : 1 - ‖q‖ ≤ 1 - ‖q‖ ^ (2 * m + 1) := by
    have hle := pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega : 1 ≤ 2 * m + 1)
    rw [pow_one] at hle; linarith
  have hsub : 1 - ‖q‖ ^ (2 * m + 1) ≤ ‖1 - q ^ (2 * m + 1)‖ := by
    have h := norm_sub_norm_le (1 : 𝕜) (q ^ (2 * m + 1)); rw [norm_one, norm_pow] at h; linarith
  rw [norm_mul, norm_div, norm_pow, norm_pow, norm_pow]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg q) _)
    (pow_pos h1 2) (pow_le_pow_left₀ h1.le (h2.trans hsub) 2)) (sq_nonneg _)).trans_eq ?_
  rw [← pow_mul, pow_add ‖q‖ (2 * m) 1, pow_one]; ring

private lemma fiber_elemProd_eq_oddPartMultSeriesEval {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q z : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    let w : 𝕜 := (z + z⁻¹) ^ 2
    let a : ℕ → 𝕜 := fun m ↦ q ^ (2 * m + 1) / (1 - q ^ (2 * m + 1)) ^ 2
    (∑' I : {I : Finset ℕ // I.card = k}, ∏ m ∈ I.1, (w * a m)) =
      oddPartMultSeriesEval k q * (z + z⁻¹) ^ (2 * k) := by
  intro w a
  have hpow : (∑' I : {I : Finset ℕ // I.card = k}, ∏ m ∈ I.1, (w * a m)) =
      w ^ k * ∑' I : {I : Finset ℕ // I.card = k}, ∏ m ∈ I.1, a m := by
    rw [← tsum_mul_left]
    exact tsum_congr fun I ↦ by rw [Finset.prod_mul_distrib, Finset.prod_const, I.2]
  have hchain : (∑' I : {I : Finset ℕ // I.card = k}, ∏ m ∈ I.1, a m) =
      oddPartMultSeriesEval k q := by
    rw [(tsum_strictChain_prod_eq_oddPartMultSeriesEval k hq).symm,
      ← (powersetCardStrictChainEquiv k).tsum_eq]
    refine tsum_congr fun I ↦ ?_; let e := I.1.orderEmbOfFin I.2
    calc ∏ m ∈ I.1, a m = ∏ m ∈ Finset.map e.toEmbedding Finset.univ, a m := by
          rw [Finset.map_orderEmbOfFin_univ]
      _ = ∏ i : Fin k, a (e i) := Finset.prod_map Finset.univ e.toEmbedding a
      _ = _ := Finset.prod_congr rfl fun i _ ↦ by
          have hs := (powersetCardStrictChainEquiv k I).2.2 i
          change a (e i) = a ((powersetCardStrictChainEquiv k I).1 i - 1)
          dsimp only [a, powersetCardStrictChainEquiv]; simp [e]
  rw [hpow, hchain]; dsimp only [w]; rw [mul_comm, ← pow_mul]

/-- Absolute summability of $\sum_{k = 0}^{\infty} C_k(q) (z + z^{-1})^{2k}$ on
$\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem summable_norm_oddPartMultSeriesEval_mul_add_inv_sq {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q z : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦ ‖oddPartMultSeriesEval k q * (z + z⁻¹) ^ (2 * k)‖ := by
  let w : 𝕜 := (z + z⁻¹) ^ 2; let a : ℕ → 𝕜 := fun m ↦ q ^ (2 * m + 1) / (1 - q ^ (2 * m + 1)) ^ 2
  have hnorm : Summable fun I : Finset ℕ ↦ ‖∏ m ∈ I, (w * a m)‖ :=
    (summable_finsetProd_of_summable_nonneg (fun _ ↦ norm_nonneg _)
      (summable_norm_bivariate_odd_term hq)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun I ↦ Finset.norm_prod_le _ _)
  refine (hnorm.hasSum.tsum_fiberwise Finset.card).summable.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [← fiber_elemProd_eq_oddPartMultSeriesEval hq k]
  exact norm_tsum_le_tsum_norm (hnorm.subtype _)

/-- Summability of $\sum_{k = 0}^{\infty} C_k(q) (z + z^{-1})^{2k}$ on $\lVert q \rVert < 1$ over
any complete normed field `𝕜`. -/
theorem summable_oddPartMultSeriesEval_mul_add_inv_sq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q z : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦ oddPartMultSeriesEval k q * (z + z⁻¹) ^ (2 * k) :=
  (summable_norm_oddPartMultSeriesEval_mul_add_inv_sq hq).of_norm

private lemma zpow_sq_theta_term {𝕜 : Type*} [Field 𝕜] {q z : 𝕜} (hq0 : q ≠ 0) (n : ℤ) :
    (q ^ 2) ^ (n * (n - 1) / 2) * (z ^ 2 * q) ^ n = z ^ (2 * n) * q ^ (n.natAbs ^ 2) := by
  have hexp : 2 * (n * (n - 1) / 2) + n = ((n.natAbs ^ 2 : ℕ) : ℤ) := by
    obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
    have hsq : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
    rw [hsq, show n * (n - 1) / 2 = m by omega]; linear_combination -hm
  calc (q ^ 2) ^ (n * (n - 1) / 2) * (z ^ 2 * q) ^ n
      = z ^ (2 * n) * (q ^ (2 * (n * (n - 1) / 2)) * q ^ n) := by
          rw [mul_zpow, ← zpow_natCast q 2, ← zpow_mul, ← zpow_natCast z 2, ← zpow_mul z,
            Nat.cast_ofNat]; ring
    _ = z ^ (2 * n) * q ^ (n.natAbs ^ 2) := by
          rw [← zpow_add₀ hq0, ← zpow_natCast q (n.natAbs ^ 2), hexp]

/-- Absolute summability of $\sum_{n \in \mathbb{Z}} z^{2n} q^{n^2}$ on $\lVert q \rVert < 1$,
$z \ne 0$ over any complete normed field `𝕜`. -/
theorem summable_norm_zpow_two_mul_pow_natAbs_sq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    Summable fun n : ℤ ↦ ‖z ^ (2 * n) * q ^ (n.natAbs ^ 2)‖ := by
  by_cases hq0 : q = 0
  · subst hq0; refine (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn <;> simp [Int.natAbs_ne_zero.mpr, *]
  · have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    have hz2q : -(z ^ 2 * q) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hz) hq0)
    refine (QCalculus.summable_norm_jacobi_triple_product hq2 hz2q).congr fun n ↦ ?_
    rw [norm_mul, norm_mul, norm_zpow (-1) n, norm_neg, norm_one, one_zpow, one_mul,
      norm_zpow (-(z ^ 2 * q)), norm_neg, ← norm_zpow (z ^ 2 * q), ← norm_mul,
      zpow_sq_theta_term hq0 n]

private lemma hasProd_one_sub_mul_odd_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (a : 𝕜) :
    HasProd (fun m : ℕ ↦ 1 - a * q ^ (2 * m + 1)) (TauCeti.qPochhammerInf (a * q) (q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have h0 := HasProd.zero_mul (f := fun m : ℕ ↦ 1 - (q ^ 2) ^ m * (a * q))
    (TauCeti.multipliable_one_sub_pow_mul hq2 (a * q)).hasProd
  rw [pow_zero, one_mul, ← TauCeti.qPochhammerInf_def] at h0
  exact h0.congr_fun fun m ↦ by rw [← pow_mul, pow_add q (2 * m) 1, pow_one]; ring

/-- Analytic square-theta bivariate product identity on $\lVert q \rVert < 1$, $z \ne 0$ over any
complete normed field `𝕜`. -/
theorem bivariate_square_theta_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (∑' n : ℤ, z ^ (2 * n) * q ^ (n.natAbs ^ 2)) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2 *
        ∑' k : ℕ, oddPartMultSeriesEval k q * (z + z⁻¹) ^ (2 * k) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hL : (∑' n : ℤ, z ^ (2 * n) * (0 : 𝕜) ^ (n.natAbs ^ 2)) = 1 :=
      (tsum_eq_single (0 : ℤ) fun n hn ↦ by simp [Int.natAbs_ne_zero.mpr hn]).trans (by simp)
    have hR : (∑' k : ℕ, oddPartMultSeriesEval k (0 : 𝕜) * (z + z⁻¹) ^ (2 * k)) = 1 :=
      (tsum_eq_single 0 fun k hk ↦ by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hk)
        simp [oddPartMultSeriesEval_succ_zero]).trans (by simp)
    rw [hL, hR]; simp
  · have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    have hjtp := QCalculus.tsum_jacobi_triple_product_pos hq2 (mul_ne_zero (pow_ne_zero 2 hz) hq0)
    have hL : (∑' n : ℤ, z ^ (2 * n) * q ^ (n.natAbs ^ 2)) =
        ∑' n : ℤ, (q ^ 2) ^ (n * (n - 1) / 2) * (z ^ 2 * q) ^ n :=
      tsum_congr fun n ↦ (zpow_sq_theta_term hq0 n).symm
    rw [hL, hjtp, show -(q ^ 2) / (z ^ 2 * q) = -(z⁻¹ ^ 2 * q) by field_simp [hz, hq0]]
    have hp1 : HasProd (fun m : ℕ ↦ 1 + z ^ 2 * q ^ (2 * m + 1))
        (TauCeti.qPochhammerInf (-(z ^ 2 * q)) (q ^ 2)) := by
      simpa only [neg_mul, sub_neg_eq_add] using hasProd_one_sub_mul_odd_pow hq (-(z ^ 2))
    have hp2 : HasProd (fun m : ℕ ↦ 1 + z⁻¹ ^ 2 * q ^ (2 * m + 1))
        (TauCeti.qPochhammerInf (-(z⁻¹ ^ 2 * q)) (q ^ 2)) := by
      simpa only [neg_mul, sub_neg_eq_add] using hasProd_one_sub_mul_odd_pow hq (-(z⁻¹ ^ 2))
    have hodd : HasProd (fun m : ℕ ↦ 1 - q ^ (2 * m + 1)) (TauCeti.qPochhammerInf q (q ^ 2)) := by
      simpa only [one_mul] using hasProd_one_sub_mul_odd_pow hq 1
    have hsq : HasProd (fun m : ℕ ↦ (1 - q ^ (2 * m + 1)) ^ 2)
        (TauCeti.qPochhammerInf q (q ^ 2) ^ 2) := by
      rw [sq]; exact (hodd.mul hodd).congr_fun fun m ↦ sq (1 - q ^ (2 * m + 1))
    let f : ℕ → 𝕜 := fun m ↦ (z + z⁻¹) ^ 2 * (q ^ (2 * m + 1) / (1 - q ^ (2 * m + 1)) ^ 2)
    have hf := summable_norm_bivariate_odd_term hq (q := q) (z := z)
    have hsum := (summable_finsetProd_of_summable_norm hf).hasSum
    have hts : (∑' I : Finset ℕ, ∏ m ∈ I, f m) =
        ∑' k : ℕ, oddPartMultSeriesEval k q * (z + z⁻¹) ^ (2 * k) := by
      rw [← (hsum.tsum_fiberwise Finset.card).tsum_eq]
      exact tsum_congr (fiber_elemProd_eq_oddPartMultSeriesEval hq)
    have hser : HasProd (fun m : ℕ ↦ 1 + f m)
        (∑' k : ℕ, oddPartMultSeriesEval k q * (z + z⁻¹) ^ (2 * k)) := by
      rw [← hts, ← tprod_one_add hsum.summable]; exact (multipliable_one_add_of_summable hf).hasProd
    have hp_prod := hp1.mul hp2; have hq_prod := hsq.mul hser
    have hfun : (fun m : ℕ ↦ (1 - q ^ (2 * m + 1)) ^ 2 * (1 + f m)) =
        fun m : ℕ ↦ (1 + z ^ 2 * q ^ (2 * m + 1)) * (1 + z⁻¹ ^ 2 * q ^ (2 * m + 1)) := by
      ext m; have hne := one_sub_pow_ne_zero_of_norm_lt_one hq (by omega : 1 ≤ 2 * m + 1)
      dsimp only [f]; field_simp [hz, hne]; ring
    rw [hfun] at hq_prod
    simpa only [mul_assoc] using congrArg (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * ·)
      (hp_prod.unique hq_prod)

/-- **Bivariate overpartition Jacobi identity** on $\lVert q \rVert < 1$, $z \ne 0$. -/
theorem bivariate_overpartition_jacobi {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (∑' k : ℕ, oddPartMultSeriesEval k q * (z + z⁻¹) ^ (2 * k)) =
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2)⁻¹ *
          (∑' n : ℤ, z ^ (2 * n) * q ^ (n.natAbs ^ 2)) ∧
      (∑' k : ℕ, oddPartMultSeriesEval k q * (z + z⁻¹) ^ (2 * k)) =
        (∑' n : ℕ, (overpartitionCount n : 𝕜) * q ^ n) *
          (∑' n : ℤ, z ^ (2 * n) * q ^ (n.natAbs ^ 2)) := by
  have h1 : (∑' k : ℕ, oddPartMultSeriesEval k q * (z + z⁻¹) ^ (2 * k)) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2)⁻¹ *
        (∑' n : ℤ, z ^ (2 * n) * q ^ (n.natAbs ^ 2)) := by
    rw [bivariate_square_theta_qPochhammerInf hq hz, ← mul_assoc,
      inv_mul_cancel₀ (QSeries.qPochhammerInf_even_mul_odd_sq_ne_zero hq), one_mul]
  exact ⟨h1, by rwa [← tsum_overpartitionCount_eq_inv_qPochhammerInf_even_mul_odd_sq hq] at h1⟩

/-! ### Section 4: Infinite Series Formulas for $\overline{P}(q)$ (`\label{Ck}`(2)) -/

/-- Exact finite-sum decomposition of $\overline{p}(n)$ via central-type binomial coefficients and
$\mathfrak{m}_{\mathrm{odd}}(m; n + k^2)$ for all `k, n : ℕ`. -/
theorem overpartitionCount_eq_sum_range_choose_mul_oddPartMultSum (k n : ℕ) :
    overpartitionCount n = ∑ m ∈ Finset.range (n + k ^ 2 + 1),
        (2 * m).choose (m + k) * oddPartMultSum m (n + k ^ 2) := by
  set d : ℕ := n + k ^ 2; let L := LaurentPolynomial ℤ
  have hcoeff := congrArg (fun f : L ↦ f.coeff (2 * (k : ℤ)))
    (coeff_overpartitionSeries_mul_square_theta d)
  have hkd : k ≤ d := le_trans (by nlinarith : k ≤ k ^ 2) (Nat.le_add_left _ _)
  have hLHS : (coeff d (overpartitionSeries L * ∑ r ∈ Finset.Icc (-d : ℤ) d,
      C (LaurentPolynomial.T (2 * r) : L) * (X : L⟦X⟧) ^ (r.natAbs ^ 2))).coeff (2 * (k : ℤ)) =
      (overpartitionCount n : ℤ) := by
    rw [Finset.mul_sum, map_sum, coeff_sum_laurent, Finset.sum_eq_single (k : ℤ)]
    · have hk_sq : (k : ℤ).natAbs ^ 2 ≤ d := by rw [Int.natAbs_natCast]; dsimp only [d]; omega
      rw [mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']; split_ifs
      rw [coeff_overpartitionSeries, Int.natAbs_natCast, show d - k ^ 2 = n by dsimp [d]; omega,
        show (overpartitionCount n : L) = LaurentPolynomial.C (overpartitionCount n : ℤ) by simp,
        mul_comm, coeff_C_mul_T_int, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · intro r _ hrk; rw [mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
      split_ifs
      · rw [coeff_overpartitionSeries, show (overpartitionCount (d - r.natAbs ^ 2) : L) =
            LaurentPolynomial.C (overpartitionCount (d - r.natAbs ^ 2) : ℤ) by simp,
          mul_comm, coeff_C_mul_T_int, ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) hrk)]
      · simp
    · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr (by omega)) hnot
  have hRHS : (coeff d (∑ m ∈ Finset.range (d + 1),
      C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : L) ^ (2 * m)) *
        oddPartMultSeries L m)).coeff (2 * (k : ℤ)) =
      ∑ m ∈ Finset.range (d + 1), ((2 * m).choose (m + k) : ℤ) * (oddPartMultSum m d : ℤ) := by
    rw [map_sum, coeff_sum_laurent]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, coeff_oddPartMultSeries,
      show ((oddPartMultSum m d : ℕ) : L) = LaurentPolynomial.C (oddPartMultSum m d : ℤ) by simp,
      mul_comm _ (LaurentPolynomial.C (oddPartMultSum m d : ℤ)), ← LaurentPolynomial.smul_eq_C_mul]
    change (oddPartMultSum m d : ℤ) *
        ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : L) ^ (2 * m)).coeff (2 * (k : ℤ)) = _
    rw [coeff_laurent_T_add_T_neg_pow_even m k, mul_comm]
  rw [hLHS, hRHS] at hcoeff; exact_mod_cast hcoeff

/-- Shifted finite-sum decomposition of $\overline{p}(n)$ over `m ∈ Finset.range (n + 1)`. -/
theorem overpartitionCount_eq_sum_choose_mul_oddPartMultSum (k n : ℕ) :
    overpartitionCount n = ∑ m ∈ Finset.range (n + 1),
        (2 * (m + k)).choose (m + 2 * k) * oddPartMultSum (m + k) (n + k ^ 2) := by
  rw [overpartitionCount_eq_sum_range_choose_mul_oddPartMultSum k n]
  have hkk : k ≤ k ^ 2 := by nlinarith
  have hsplit := (Finset.sum_range_add
    (fun m ↦ (2 * m).choose (m + k) * oddPartMultSum m (n + k ^ 2)) k (n + k ^ 2 + 1 - k)).symm
  rw [Nat.add_sub_of_le (by omega : k ≤ n + k ^ 2 + 1), Finset.sum_eq_zero fun m hm ↦ by
    rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp hm; omega), zero_mul], zero_add]
    at hsplit
  rw [← hsplit]; symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega : n + 1 ≤ n + k ^ 2 + 1 - k))
    (fun m hm ↦ ?_) (fun m _ ↦ by
      rw [Nat.add_comm k m, show 2 * (m + k) = 2 * m + 2 * k by ring,
        show m + k + k = m + 2 * k by ring])
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hm
  have h1 := Nat.pow_le_pow_left (by omega : n + k + 1 ≤ k + m) 2
  rw [oddPartMultSum_eq_zero_of_lt_sq (by nlinarith), mul_zero]

/-- Formal `HasSum` expansion $X^{k^2} \overline{P}(X) =
\sum_{m = 0}^{\infty} \binom{2m + 2k}{m + 2k} C_{m + k}(X)$ over any commutative semiring `R`. -/
theorem hasSum_choose_mul_oddPartMultSeries (R : Type*) [CommSemiring R] [TopologicalSpace R]
    (k : ℕ) :
    HasSum (fun m : ℕ ↦ C (((2 * (m + k)).choose (m + 2 * k) : ℕ) : R) *
        oddPartMultSeries R (m + k)) ((X : R⟦X⟧) ^ (k ^ 2) * overpartitionSeries R) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hkd
  · set n : ℕ := d - k ^ 2; have hd_eq : d = n + k ^ 2 := (Nat.sub_add_cancel hkd).symm
    rw [coeff_overpartitionSeries, overpartitionCount_eq_sum_choose_mul_oddPartMultSum k n,
      Nat.cast_sum]
    have hcongr : (fun m : ℕ ↦ coeff d (C (((2 * (m + k)).choose (m + 2 * k) : ℕ) : R) *
          oddPartMultSeries R (m + k))) = fun m : ℕ ↦
          (((2 * (m + k)).choose (m + 2 * k) * oddPartMultSum (m + k) (n + k ^ 2) : ℕ) : R) :=
      funext fun m ↦ by rw [PowerSeries.coeff_C_mul, coeff_oddPartMultSeries, ← hd_eq, Nat.cast_mul]
    rw [hcongr]; refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
    rw [oddPartMultSum_add_sq_eq_zero_of_lt (by simpa using hm), mul_zero, Nat.cast_zero]
  · refine hasSum_zero.congr_fun fun m ↦ ?_
    rw [PowerSeries.coeff_C_mul, coeff_oddPartMultSeries, oddPartMultSum_eq_zero_of_lt_sq (by
      have h1 := Nat.pow_le_pow_left (Nat.le_add_left k m) 2; omega), Nat.cast_zero, mul_zero]

/-- Formal `tsum` expansions of $X^{k^2} \overline{P}(X)$ over any Hausdorff semiring `R`. -/
theorem pow_sq_mul_overpartitionSeries_eq_tsum_choose (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] (k : ℕ) :
    (X : R⟦X⟧) ^ (k ^ 2) * overpartitionSeries R =
        ∑' m : ℕ, C (((2 * (m + k)).choose (m + 2 * k) : ℕ) : R) * oddPartMultSeries R (m + k) ∧
      (X : R⟦X⟧) ^ (k ^ 2) * overpartitionSeries R =
        ∑' m : ℕ, C (((2 * m).choose (m + k) : ℕ) : R) * oddPartMultSeries R m := by
  have h1 := hasSum_choose_mul_oddPartMultSeries R k; refine ⟨h1.tsum_eq.symm, ?_⟩
  have h2 : HasSum (fun m : ℕ ↦ C (((2 * m).choose (m + k) : ℕ) : R) * oddPartMultSeries R m)
      ((X : R⟦X⟧) ^ (k ^ 2) * overpartitionSeries R) := by
    refine ((add_left_injective k).hasSum_iff fun m hm ↦ ?_).mp (h1.congr_fun fun m ↦ by
      dsimp only [Function.comp_apply]
      rw [show 2 * (m + k) = 2 * m + 2 * k by ring, show m + k + k = m + 2 * k by ring])
    have hmk : m < k := by by_contra hle; exact hm ⟨m - k, by dsimp; omega⟩
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, map_zero, zero_mul]
  exact h2.tsum_eq.symm

private lemma summable_choose_mul_oddPartMultSum_prod {𝕜 : Type*} [NormedField 𝕜] (k : ℕ)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ (((2 * (p.1 + k)).choose (p.1 + 2 * k) *
        oddPartMultSum (p.1 + k) (p.2 + k ^ 2) : ℕ) : ℝ) * ‖q‖ ^ (p.2 + k ^ 2) := by
  let g : ℕ → ℕ → ℝ := fun n m ↦ (((2 * (m + k)).choose (m + 2 * k) *
      oddPartMultSum (m + k) (n + k ^ 2) : ℕ) : ℝ) * ‖q‖ ^ (n + k ^ 2)
  have hfib : ∀ n : ℕ, HasSum (g n) ((overpartitionCount n : ℝ) * ‖q‖ ^ (n + k ^ 2)) := fun n ↦ by
    dsimp only [g]
    rw [overpartitionCount_eq_sum_choose_mul_oddPartMultSum k n, Nat.cast_sum, Finset.sum_mul]
    refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
    rw [oddPartMultSum_add_sq_eq_zero_of_lt (by simpa using hm), mul_zero, Nat.cast_zero, zero_mul]
  have houter : Summable fun n : ℕ ↦ (overpartitionCount n : ℝ) * ‖q‖ ^ (n + k ^ 2) := by
    have hqn : ‖‖q‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
    exact ((summable_overpartitionCount_mul_pow (𝕜 := ℝ) hqn).mul_left
      (‖q‖ ^ (k ^ 2))).congr fun n ↦ by rw [pow_add]; ring
  have hprod_swap : Summable fun p : ℕ × ℕ ↦ g p.1 p.2 :=
    (summable_prod_of_nonneg (fun p ↦ by dsimp only [g]; positivity)).mpr
      ⟨fun n ↦ (hfib n).summable, houter.congr fun n ↦ (hfib n).tsum_eq.symm⟩
  exact (Equiv.prodComm ℕ ℕ).summable_iff.mp hprod_swap

private lemma tsum_shifted_oddPartMultSum_eq_eval {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (k m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (oddPartMultSum (m + k) (n + k ^ 2) : 𝕜) * q ^ (n + k ^ 2)) =
      oddPartMultSeriesEval (m + k) q := by
  have hsplit := (summable_oddPartMultSum_mul_pow (m + k) hq).sum_add_tsum_nat_add (k ^ 2)
  have hzero : (∑ n ∈ Finset.range (k ^ 2), (oddPartMultSum (m + k) n : 𝕜) * q ^ n) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      have hlt := (Finset.mem_range.mp hn).trans_le (Nat.pow_le_pow_left (Nat.le_add_left k m) 2)
      rw [oddPartMultSum_eq_zero_of_lt_sq hlt, Nat.cast_zero, zero_mul]
  rw [← oddPartMultSeriesEval_def, hzero, zero_add] at hsplit; exact hsplit

private lemma norm_choose_mul_oddPartMultSeriesEval_le_row {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) (hrow : Summable fun n : ℕ ↦
      (((2 * (m + k)).choose (m + 2 * k) * oddPartMultSum (m + k) (n + k ^ 2) : ℕ) : ℝ) *
        ‖q‖ ^ (n + k ^ 2)) :
    ‖((2 * (m + k)).choose (m + 2 * k) : 𝕜) * oddPartMultSeriesEval (m + k) q‖ ≤ ∑' n : ℕ,
      (((2 * (m + k)).choose (m + 2 * k) * oddPartMultSum (m + k) (n + k ^ 2) : ℕ) : ℝ) *
        ‖q‖ ^ (n + k ^ 2) := by
  rw [← tsum_shifted_oddPartMultSum_eq_eval k m hq, ← tsum_mul_left]
  have hm_sum : Summable fun n : ℕ ↦ ‖((2 * (m + k)).choose (m + 2 * k) : 𝕜) *
      ((oddPartMultSum (m + k) (n + k ^ 2) : 𝕜) * q ^ (n + k ^ 2))‖ :=
    hrow.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [← mul_assoc, ← Nat.cast_mul, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (norm_natCast_le _) (pow_nonneg (norm_nonneg q) _)
  refine (norm_tsum_le_tsum_norm hm_sum).trans (Summable.tsum_le_tsum (fun n ↦ ?_) hm_sum hrow)
  rw [← mul_assoc, ← Nat.cast_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_natCast_le _) (pow_nonneg (norm_nonneg q) _)

/-- Absolute summability of $\sum_{m = 0}^{\infty} \binom{2m + 2k}{m + 2k} C_{m + k}(q)$ on
$\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem summable_norm_choose_mul_oddPartMultSeriesEval {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦
      ‖((2 * (m + k)).choose (m + 2 * k) : 𝕜) * oddPartMultSeriesEval (m + k) q‖ := by
  have hp := (summable_prod_of_nonneg (fun _ ↦ by positivity)).mp
    (summable_choose_mul_oddPartMultSum_prod k hq)
  exact hp.2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦
    norm_choose_mul_oddPartMultSeriesEval_le_row k m hq (hp.1 m)

private lemma tsum_comm_prod {G : Type*} [NormedAddCommGroup G] [CompleteSpace G]
    {f : ℕ → ℕ → G} (hf : Summable fun p : ℕ × ℕ ↦ f p.1 p.2) :
    (∑' m : ℕ, ∑' n : ℕ, f m n) = ∑' n : ℕ, ∑' m : ℕ, f m n :=
  (Summable.tsum_comm' (f := f) hf (fun _ ↦ hf.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))
    (fun _ ↦ hf.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).1))).symm

/-- Shifted analytic identity relating $\sum_{n = 0}^{\infty} \overline{p}(n)\, q^n$ and
$\sum_{m = 0}^{\infty} \binom{2m + 2k}{m + 2k} C_{m + k}(q)$ on $\lVert q \rVert < 1$. -/
theorem pow_sq_mul_tsum_overpartitionCount_eq_tsum_choose {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    q ^ (k ^ 2) * ∑' n : ℕ, (overpartitionCount n : 𝕜) * q ^ n =
      ∑' m : ℕ, ((2 * (m + k)).choose (m + 2 * k) : 𝕜) * oddPartMultSeriesEval (m + k) q := by
  let F : ℕ → ℕ → 𝕜 := fun m n ↦ (((2 * (m + k)).choose (m + 2 * k) *
      oddPartMultSum (m + k) (n + k ^ 2) : ℕ) : 𝕜) * q ^ (n + k ^ 2)
  have hprod_k : Summable fun p : ℕ × ℕ ↦ F p.1 p.2 :=
    ((summable_choose_mul_oddPartMultSum_prod k hq).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun p ↦ by
        dsimp only [F]; rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (norm_natCast_le _)
          (pow_nonneg (norm_nonneg q) _)).of_norm
  have hL : (∑' n : ℕ, ∑' m : ℕ, F m n) =
      q ^ (k ^ 2) * ∑' n : ℕ, (overpartitionCount n : 𝕜) * q ^ n := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    have hf : (∑' m : ℕ, F m n) = (overpartitionCount n : 𝕜) * q ^ (n + k ^ 2) := by
      dsimp only [F]
      rw [overpartitionCount_eq_sum_choose_mul_oddPartMultSum k n, Nat.cast_sum, Finset.sum_mul]
      exact tsum_eq_sum fun m hm ↦ by
        rw [oddPartMultSum_add_sq_eq_zero_of_lt (by simpa using hm), mul_zero, Nat.cast_zero,
          zero_mul]
    rw [hf, pow_add]; ring
  have hR : (∑' m : ℕ, ∑' n : ℕ, F m n) =
      ∑' m : ℕ, ((2 * (m + k)).choose (m + 2 * k) : 𝕜) * oddPartMultSeriesEval (m + k) q :=
    tsum_congr fun m ↦ by
      dsimp only [F]; rw [← tsum_shifted_oddPartMultSum_eq_eval k m hq, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [Nat.cast_mul, mul_assoc]
  rw [← hL, ← hR]; exact (tsum_comm_prod hprod_k).symm

/-- **Analytic MacMahon--overpartition series (`q^{-k^2}` form)** for $\lVert q \rVert < 1$,
`q ≠ 0`. -/
theorem inv_qPochhammerInf_even_mul_odd_sq_eq_zpow_neg_sq_mul_tsum_choose {𝕜 : Type*}
    [NormedField 𝕜] [CompleteSpace 𝕜] (k : ℕ) {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2) =
      q ^ (-((k ^ 2 : ℕ) : ℤ)) *
        ∑' m : ℕ, ((2 * (m + k)).choose (m + 2 * k) : 𝕜) * oddPartMultSeriesEval (m + k) q := by
  have h0 : q ^ (k ^ 2) / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
      TauCeti.qPochhammerInf q (q ^ 2) ^ 2) = ∑' m : ℕ,
        ((2 * (m + k)).choose (m + 2 * k) : 𝕜) * oddPartMultSeriesEval (m + k) q := by
    rw [div_eq_mul_inv, mul_comm, ← one_div,
      (tsum_overpartitionCount_eq_one_div_qPochhammerInf_even_mul_odd_sq hq).symm,
      ← pow_sq_mul_tsum_overpartitionCount_eq_tsum_choose k hq]; exact mul_comm _ _
  rw [← h0, zpow_neg, zpow_natCast, ← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq0)]

/-- **Analytic MacMahon--overpartition series (`m ≥ k` indexed form)** for $\lVert q \rVert < 1$,
`q ≠ 0`. -/
theorem inv_qPochhammerInf_even_mul_odd_sq_eq_zpow_neg_sq_mul_tsum_choose_from {𝕜 : Type*}
    [NormedField 𝕜] [CompleteSpace 𝕜] (k : ℕ) {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2) =
      q ^ (-((k ^ 2 : ℕ) : ℤ)) * ∑' m : {m : ℕ // k ≤ m},
        ((2 * m.1).choose (m.1 + k) : 𝕜) * oddPartMultSeriesEval m.1 q := by
  rw [inv_qPochhammerInf_even_mul_odd_sq_eq_zpow_neg_sq_mul_tsum_choose k hq0 hq]; congr 1
  let e : ℕ ≃ {m : ℕ // k ≤ m} := ⟨fun m ↦ ⟨m + k, Nat.le_add_left k m⟩, fun m ↦ m.1 - k,
    fun m ↦ Nat.add_sub_cancel m k, fun m ↦ Subtype.ext (Nat.sub_add_cancel m.2)⟩
  rw [← e.tsum_eq]; exact tsum_congr fun m ↦ by
    change ((2 * (m + k)).choose (m + 2 * k) : 𝕜) * oddPartMultSeriesEval (m + k) q =
      ((2 * (m + k)).choose ((m + k) + k) : 𝕜) * oddPartMultSeriesEval (m + k) q
    rw [show m + k + k = m + 2 * k by ring]

/-- Unbounded `ℕ`-indexed form of `\label{Ck}`(2) on $\lVert q \rVert < 1$, `q ≠ 0` over any
complete normed field `𝕜`. -/
theorem inv_qPochhammerInf_even_mul_odd_sq_eq_zpow_neg_sq_mul_tsum_choose_all {𝕜 : Type*}
    [NormedField 𝕜] [CompleteSpace 𝕜] (k : ℕ) {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2) =
      q ^ (-((k ^ 2 : ℕ) : ℤ)) *
        ∑' m : ℕ, ((2 * m).choose (m + k) : 𝕜) * oddPartMultSeriesEval m q := by
  rw [inv_qPochhammerInf_even_mul_odd_sq_eq_zpow_neg_sq_mul_tsum_choose k hq0 hq]; congr 1
  let g : ℕ → 𝕜 := fun m ↦ ((2 * m).choose (m + k) : 𝕜) * oddPartMultSeriesEval m q
  have hg_shift : HasSum (fun m : ℕ ↦ g (m + k))
      (∑' m : ℕ, ((2 * (m + k)).choose (m + 2 * k) : 𝕜) * oddPartMultSeriesEval (m + k) q) :=
    ((summable_norm_choose_mul_oddPartMultSeriesEval k hq).of_norm.hasSum).congr_fun fun m ↦ by
      dsimp only [g]; rw [show m + k + k = m + 2 * k by ring]
  have hsum : HasSum g
      (∑' m : ℕ, ((2 * (m + k)).choose (m + 2 * k) : 𝕜) * oddPartMultSeriesEval (m + k) q) :=
    ((add_left_injective k).hasSum_iff fun m hm ↦ by
      have hmk : m < k := by by_contra hle; exact hm ⟨m - k, by dsimp; omega⟩
      dsimp only [g]; rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]).mp hg_shift
  exact hsum.tsum_eq.symm

/-! ### Section 5: Truncations and Asymptotics (`\label{Ck}`(1)) -/

/-- **Exact overpartition finite-truncation formula**: for $n < (j + 1)(j + 2k + 1)$,
$\overline{p}(n) = \sum_{m = 0}^{j} \binom{2m + 2k}{m + 2k}\,
\mathfrak{m}_{\mathrm{odd}}(m + k;\, n + k^2)$. -/
theorem overpartitionCount_eq_sum_choose_mul_oddPartMultSum_of_lt {k j n : ℕ}
    (hn : n < (j + 1) * (j + 2 * k + 1)) :
    overpartitionCount n = ∑ m ∈ Finset.range (j + 1),
        (2 * m + 2 * k).choose (m + 2 * k) * oddPartMultSum (m + k) (n + k ^ 2) := by
  rw [overpartitionCount_eq_sum_choose_mul_oddPartMultSum k n]
  by_cases hjn : j ≤ n
  · rw [← Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ n + 1))]
    · exact Finset.sum_congr rfl fun m _ ↦ by rw [show 2 * (m + k) = 2 * m + 2 * k by ring]
    · intro m _ hnot; rw [Finset.mem_range, not_lt] at hnot
      have h1 := Nat.pow_le_pow_left (by omega : j + 1 + k ≤ m + k) 2
      have h2 : (j + 1 + k) ^ 2 = k ^ 2 + (j + 1) * (j + 2 * k + 1) := by ring
      rw [oddPartMultSum_eq_zero_of_lt_sq (by omega), mul_zero]
  · rw [Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ j + 1))]
    · exact Finset.sum_congr rfl fun m _ ↦ by rw [show 2 * (m + k) = 2 * m + 2 * k by ring]
    · intro m _ hnot; rw [Finset.mem_range, not_lt] at hnot
      rw [oddPartMultSum_add_sq_eq_zero_of_lt hnot, mul_zero]

/-- Specializing $j = 0$: for $n < 2k + 1$,
$\mathfrak{m}_{\mathrm{odd}}(k;\, n + k^2) = \overline{p}(n)$. -/
theorem oddPartMultSum_sq_add_eq_overpartitionCount_of_lt {k n : ℕ} (hn : n < 2 * k + 1) :
    oddPartMultSum k (n + k ^ 2) = overpartitionCount n := by
  simpa using (overpartitionCount_eq_sum_choose_mul_oddPartMultSum_of_lt (k := k) (j := 0)
    (n := n) (by simpa using hn)).symm

/-- Formal $X$-adic leading-power divisibility (`main.tex` line 450) in `R⟦X⟧`. -/
theorem X_pow_shift_dvd_oddPartMultSeries_add (R : Type*) [Semiring R] (k m : ℕ) :
    (X : R⟦X⟧) ^ (m * (m + 2 * k) + k ^ 2) ∣ oddPartMultSeries R (k + m) := by
  rw [show m * (m + 2 * k) + k ^ 2 = (k + m) ^ 2 by ring]
  exact PowerSeries.X_pow_dvd_iff.mpr fun d hd ↦ coeff_oddPartMultSeries_eq_zero_of_lt_sq R hd

/-- Formal $X$-adic truncation congruence in `R⟦X⟧`. -/
theorem X_pow_dvd_pow_sq_mul_overpartitionSeries_sub_sum_choose (R : Type*) [CommRing R] (k j : ℕ) :
    (X : R⟦X⟧) ^ (k ^ 2 + (j + 1) * (j + 2 * k + 1)) ∣
      (X : R⟦X⟧) ^ (k ^ 2) * overpartitionSeries R - ∑ m ∈ Finset.range (j + 1),
          C (((2 * m + 2 * k).choose (m + 2 * k) : ℕ) : R) * oddPartMultSeries R (m + k) := by
  rw [PowerSeries.X_pow_dvd_iff]; intro d hd; rw [map_sub, map_sum, PowerSeries.coeff_X_pow_mul']
  split_ifs with hkd
  · set n : ℕ := d - k ^ 2; have hn : n < (j + 1) * (j + 2 * k + 1) := by omega
    rw [coeff_overpartitionSeries, overpartitionCount_eq_sum_choose_mul_oddPartMultSum_of_lt hn,
      Nat.cast_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [PowerSeries.coeff_C_mul, coeff_oddPartMultSeries, Nat.sub_add_cancel hkd, Nat.cast_mul]
  · rw [zero_sub, neg_eq_zero]; exact Finset.sum_eq_zero fun m _ ↦ by
      rw [PowerSeries.coeff_C_mul, coeff_oddPartMultSeries, oddPartMultSum_eq_zero_of_lt_sq (by
        have h1 := Nat.pow_le_pow_left (Nat.le_add_left k m) 2; omega), Nat.cast_zero, mul_zero]

/-- Formal $X$-adic congruence $X^{(k + 1)^2} \mid C_k(X) - X^{k^2} \overline{P}(X)$. -/
theorem X_pow_dvd_oddPartMultSeries_sub_pow_sq_mul_overpartitionSeries (R : Type*) [CommRing R]
    (k : ℕ) :
    (X : R⟦X⟧) ^ ((k + 1) ^ 2) ∣
      oddPartMultSeries R k - (X : R⟦X⟧) ^ (k ^ 2) * overpartitionSeries R := by
  have h := X_pow_dvd_pow_sq_mul_overpartitionSeries_sub_sum_choose R k 0
  simp only [Finset.sum_range_one, mul_zero, zero_add, Nat.choose_self, Nat.cast_one, map_one,
    one_mul] at h
  rw [show k ^ 2 + (2 * k + 1) = (k + 1) ^ 2 by ring] at h; rw [← neg_sub]; exact dvd_neg.mpr h

private lemma summable_overpartitionCount_add_mul_pow (M : ℕ) {r : ℝ} (hr : ‖r‖ < 1) :
    Summable fun n : ℕ ↦ (overpartitionCount (n + M) : ℝ) * r ^ n := by
  by_cases hr0 : r = 0
  · subst hr0; refine (hasSum_ite_eq 0 (overpartitionCount M : ℝ)).summable.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn <;> simp [*]
  · have hs := (summable_overpartitionCount_mul_pow (𝕜 := ℝ) hr).comp_injective
      (add_left_injective M)
    have hnz : r ^ M ≠ 0 := pow_ne_zero M hr0
    exact (hs.mul_left ((r ^ M)⁻¹)).congr fun n ↦ by
      dsimp only [Function.comp_apply]; rw [add_comm n M, pow_add]; field_simp [hnz]

private lemma summable_choose_mul_oddPartMultSum_prod_shift {𝕜 : Type*} [NormedField 𝕜]
    (k M : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ (((2 * (p.1 + k)).choose (p.1 + 2 * k) *
        oddPartMultSum (p.1 + k) (p.2 + M + k ^ 2) : ℕ) : ℝ) * ‖q‖ ^ (p.2 + M + k ^ 2) := by
  have h := (summable_choose_mul_oddPartMultSum_prod k hq).comp_injective
    (show Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.2 + M)) from fun a b hab ↦
      Prod.ext (Prod.mk.inj hab).1 (by have := (Prod.mk.inj hab).2; omega))
  exact h.congr fun p ↦ by dsimp only [Function.comp_apply]

private lemma tsum_shift_sum_le {f : ℕ → ℕ → ℝ} (hf : Summable fun p : ℕ × ℕ ↦ f p.1 p.2)
    (hf0 : ∀ m n, 0 ≤ f m n) (N : ℕ) :
    (∑' m : ℕ, ∑' r : ℕ, f (m + N) r) ≤ ∑' m : ℕ, ∑' r : ℕ, f m r := by
  have hfull := ((summable_prod_of_nonneg fun p ↦ hf0 p.1 p.2).mp hf).2
  have hnn : 0 ≤ ∑ m ∈ Finset.range N, ∑' r : ℕ, f m r :=
    Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ hf0 _ _
  exact (le_add_of_nonneg_left hnn).trans_eq (hfull.sum_add_tsum_nat_add N)

private lemma norm_tail_choose_mul_oddPartMultSeriesEval_le {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k j : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    let M := (j + 1) * (j + 2 * k + 1)
    ‖q ^ (k ^ 2) * (∑' n : ℕ, (overpartitionCount n : 𝕜) * q ^ n) - ∑ m ∈ Finset.range (j + 1),
          ((2 * m + 2 * k).choose (m + 2 * k) : 𝕜) * oddPartMultSeriesEval (m + k) q‖ ≤
      ‖q‖ ^ (k ^ 2 + M) * ∑' r : ℕ, (overpartitionCount (r + M) : ℝ) * ‖q‖ ^ r := by
  intro M
  have hsplit := (summable_norm_choose_mul_oddPartMultSeriesEval k hq).of_norm.sum_add_tsum_nat_add
    (j + 1)
  rw [← pow_sq_mul_tsum_overpartitionCount_eq_tsum_choose k hq] at hsplit
  have hsum_eq : (∑ m ∈ Finset.range (j + 1),
        ((2 * m + 2 * k).choose (m + 2 * k) : 𝕜) * oddPartMultSeriesEval (m + k) q) =
      ∑ m ∈ Finset.range (j + 1),
        ((2 * (m + k)).choose (m + 2 * k) : 𝕜) * oddPartMultSeriesEval (m + k) q :=
    Finset.sum_congr rfl fun m _ ↦ by rw [show 2 * (m + k) = 2 * m + 2 * k by ring]
  rw [hsum_eq, ← hsplit, add_sub_cancel_left]
  let G : ℕ → ℕ → ℝ := fun m n ↦
    (((2 * (m + k)).choose (m + 2 * k) * oddPartMultSum (m + k) (n + k ^ 2) : ℕ) : ℝ) *
      ‖q‖ ^ (n + k ^ 2)
  let Gs : ℕ → ℕ → ℝ := fun m r ↦
    (((2 * (m + k)).choose (m + 2 * k) * oddPartMultSum (m + k) (r + M + k ^ 2) : ℕ) : ℝ) *
      ‖q‖ ^ (r + M + k ^ 2)
  have hprod_r : Summable fun p : ℕ × ℕ ↦ G p.1 p.2 := summable_choose_mul_oddPartMultSum_prod k hq
  have hsub : Summable fun p : ℕ × ℕ ↦ Gs p.1 p.2 :=
    summable_choose_mul_oddPartMultSum_prod_shift k M hq
  have hp := (summable_prod_of_nonneg fun p ↦
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg q) _)).mp hprod_r
  have houter := (summable_norm_choose_mul_oddPartMultSeriesEval k hq).comp_injective
    (add_left_injective (j + 1))
  have hb1 : ‖∑' m : ℕ, ((2 * (m + (j + 1) + k)).choose (m + (j + 1) + 2 * k) : 𝕜) *
        oddPartMultSeriesEval (m + (j + 1) + k) q‖ ≤
      ∑' m : ℕ, ∑' n : ℕ, G (m + (j + 1)) n :=
    (norm_tsum_le_tsum_norm houter).trans (Summable.tsum_le_tsum (fun m ↦
      norm_choose_mul_oddPartMultSeriesEval_le_row k (m + (j + 1)) hq (hp.1 (m + (j + 1))))
      houter (hp.2.comp_injective (add_left_injective (j + 1))))
  have hshift_row : ∀ m : ℕ, (∑' n : ℕ, G (m + (j + 1)) n) = ∑' r : ℕ, Gs (m + (j + 1)) r :=
    fun m ↦ by
      have hs := (hp.1 (m + (j + 1))).sum_add_tsum_nat_add M
      have hz : ∑ n ∈ Finset.range M, G (m + (j + 1)) n = 0 := Finset.sum_eq_zero fun n hn ↦ by
        have h1 := Nat.pow_le_pow_left (by omega : j + 1 + k ≤ m + (j + 1) + k) 2
        have h2 : (j + 1 + k) ^ 2 = k ^ 2 + M := by dsimp only [M]; ring
        have := Finset.mem_range.mp hn
        dsimp only [G]; rw [oddPartMultSum_eq_zero_of_lt_sq (by omega), mul_zero, Nat.cast_zero,
          zero_mul]
      rw [hz, zero_add] at hs; exact hs.symm
  have hb2 : (∑' m : ℕ, ∑' r : ℕ, Gs (m + (j + 1)) r) ≤ ∑' m : ℕ, ∑' r : ℕ, Gs m r :=
    tsum_shift_sum_le hsub (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (norm_nonneg q) _)) (j + 1)
  have hb3 : (∑' m : ℕ, ∑' r : ℕ, Gs m r) =
      ‖q‖ ^ (k ^ 2 + M) * ∑' r : ℕ, (overpartitionCount (r + M) : ℝ) * ‖q‖ ^ r := by
    rw [tsum_comm_prod hsub, ← tsum_mul_left]; refine tsum_congr fun r ↦ ?_
    have hsum_m : (∑' m : ℕ, Gs m r) =
        (overpartitionCount (r + M) : ℝ) * ‖q‖ ^ (r + M + k ^ 2) := by
      dsimp only [Gs]
      rw [overpartitionCount_eq_sum_choose_mul_oddPartMultSum k (r + M), Nat.cast_sum,
        Finset.sum_mul]
      exact tsum_eq_sum fun m hm ↦ by
        rw [oddPartMultSum_add_sq_eq_zero_of_lt (by simpa using hm), mul_zero, Nat.cast_zero,
          zero_mul]
    rw [hsum_m, show r + M + k ^ 2 = (k ^ 2 + M) + r by omega, pow_add]; ring
  simp_rw [hshift_row] at hb1; exact hb1.trans (hb2.trans hb3.le)

private lemma isBigO_pow_sq_mul_overpartition_sub_sum_choose {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k j : ℕ) :
    (fun q : 𝕜 ↦ q ^ (k ^ 2) * (∑' n : ℕ, (overpartitionCount n : 𝕜) * q ^ n) -
          ∑ m ∈ Finset.range (j + 1), ((2 * m + 2 * k).choose (m + 2 * k) : 𝕜) *
              oddPartMultSeriesEval (m + k) q) =O[𝓝 (0 : 𝕜)]
      fun q : 𝕜 ↦ q ^ (k ^ 2 + (j + 1) * (j + 2 * k + 1)) := by
  set M : ℕ := (j + 1) * (j + 2 * k + 1)
  have hhalf := summable_overpartitionCount_add_mul_pow M (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  rw [isBigO_iff]; refine ⟨∑' r : ℕ, (overpartitionCount (r + M) : ℝ) * (1 / 2 : ℝ) ^ r, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : 𝕜) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
  have hqr : ‖q‖ ≤ 1 / 2 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hq
  have hq1 : ‖q‖ < 1 := hqr.trans_lt (by norm_num)
  have hqn : ‖‖q‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  have hle_sum : (∑' r : ℕ, (overpartitionCount (r + M) : ℝ) * ‖q‖ ^ r) ≤
      ∑' r : ℕ, (overpartitionCount (r + M) : ℝ) * (1 / 2 : ℝ) ^ r :=
    Summable.tsum_le_tsum (fun r ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg q) hqr r) (Nat.cast_nonneg _))
      (summable_overpartitionCount_add_mul_pow M hqn) hhalf
  calc ‖q ^ (k ^ 2) * ∑' n : ℕ, (overpartitionCount n : 𝕜) * q ^ n - ∑ m ∈ Finset.range (j + 1),
          ((2 * m + 2 * k).choose (m + 2 * k) : 𝕜) * oddPartMultSeriesEval (m + k) q‖
      ≤ ‖q‖ ^ (k ^ 2 + M) * ∑' r : ℕ, (overpartitionCount (r + M) : ℝ) * ‖q‖ ^ r :=
        norm_tail_choose_mul_oddPartMultSeriesEval_le k j hq1
    _ ≤ (∑' r : ℕ, (overpartitionCount (r + M) : ℝ) * (1 / 2 : ℝ) ^ r) *
          ‖q ^ (k ^ 2 + (j + 1) * (j + 2 * k + 1))‖ := by
        dsimp only [M]; rw [norm_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right hle_sum (pow_nonneg (norm_nonneg q) _)

/-- **Analytic asymptotic truncation** on `𝓝[≠] (0 : 𝕜)` over any complete normed field `𝕜`. -/
theorem isBigO_inv_qPochhammerInf_sub_zpow_neg_sq_mul_sum_choose {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k j : ℕ) :
    (fun q : 𝕜 ↦
        1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2) -
          q ^ (-((k ^ 2 : ℕ) : ℤ)) * ∑ m ∈ Finset.range (j + 1),
            ((2 * m + 2 * k).choose (m + 2 * k) : 𝕜) *
              oddPartMultSeriesEval (m + k) q) =O[𝓝[≠] (0 : 𝕜)]
      fun q : 𝕜 ↦ q ^ ((j + 1) * (j + 2 * k + 1)) := by
  have hdiv : (fun q : 𝕜 ↦ q ^ (k ^ 2) /
          (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2) -
        ∑ m ∈ Finset.range (j + 1), ((2 * m + 2 * k).choose (m + 2 * k) : 𝕜) *
          oddPartMultSeriesEval (m + k) q) =O[𝓝 (0 : 𝕜)]
      fun q : 𝕜 ↦ q ^ (k ^ 2 + (j + 1) * (j + 2 * k + 1)) := by
    refine (isBigO_pow_sq_mul_overpartition_sub_sum_choose k j).congr' ?_ EventuallyEq.rfl
    filter_upwards [Metric.closedBall_mem_nhds (0 : 𝕜) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
    have hq1 : ‖q‖ < 1 := (by simpa [dist_zero_right] using Metric.mem_closedBall.mp hq :
      ‖q‖ ≤ 1 / 2).trans_lt (by norm_num)
    rw [tsum_overpartitionCount_eq_one_div_qPochhammerInf_even_mul_odd_sq hq1, mul_one_div]
  obtain ⟨C, hC⟩ := isBigO_iff.mp (hdiv.mono nhdsWithin_le_nhds)
  rw [isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with q hq hq0
  have hq_ne : q ≠ 0 := hq0
  have hrew : 1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2) -
        q ^ (-((k ^ 2 : ℕ) : ℤ)) * ∑ m ∈ Finset.range (j + 1),
          ((2 * m + 2 * k).choose (m + 2 * k) : 𝕜) * oddPartMultSeriesEval (m + k) q =
      q ^ (-((k ^ 2 : ℕ) : ℤ)) * (q ^ (k ^ 2) / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
            TauCeti.qPochhammerInf q (q ^ 2) ^ 2) - ∑ m ∈ Finset.range (j + 1),
          ((2 * m + 2 * k).choose (m + 2 * k) : 𝕜) * oddPartMultSeriesEval (m + k) q) := by
    rw [mul_sub, zpow_neg, zpow_natCast, ← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq_ne)]
  rw [hrew, norm_mul, norm_zpow, zpow_neg, zpow_natCast]; rw [norm_pow, pow_add] at hq
  have hmul := mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr (pow_nonneg (norm_nonneg q) (k ^ 2)))
  have hnq : ‖q‖ ^ (k ^ 2) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hq_ne)
  rw [norm_pow]; refine hmul.trans_eq (by field_simp [hnq])

/-- Shifted analytic asymptotic formula in `𝓝 (0 : 𝕜)` over any complete normed field `𝕜`. -/
theorem isBigO_shiftedOddPartMultSeriesEval_sub_inv_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k : ℕ) :
    (fun q : 𝕜 ↦ shiftedOddPartMultSeriesEval k q - 1 /
          (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2))
      =O[𝓝 (0 : 𝕜)] fun q : 𝕜 ↦ q ^ (2 * k + 1) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp
    ((isBigO_inv_qPochhammerInf_sub_zpow_neg_sq_mul_sum_choose (𝕜 := 𝕜) k 0).neg_left)
  have hball := Metric.closedBall_mem_nhds (0 : 𝕜) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [isBigO_iff]; refine ⟨max C 0, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp hC, hball] with q hq hqb
  by_cases hq0 : q = 0
  · subst hq0; simp [TauCeti.qPochhammerInf_zero_right]
  · have hqr : ‖q‖ ≤ 1 / 2 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hqb
    have hq' := hq hq0
    simp only [Finset.sum_range_one, mul_zero, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
      at hq'
    rw [← zpow_neg_sq_mul_oddPartMultSeriesEval k hq0 (hqr.trans_lt (by norm_num))]
    simpa only [neg_sub] using
      hq'.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))

/-- **Analytic asymptotic formula** $q^{-k^2} C_k(q) -
((q^2; q^2)_{\infty} (q; q^2)_{\infty}^2)^{-1} = O(q^{2k + 1})$ on `𝓝[≠] (0 : 𝕜)`. -/
theorem isBigO_zpow_neg_sq_mul_oddPartMultSeriesEval_sub_inv_qPochhammerInf {𝕜 : Type*}
    [NormedField 𝕜] [CompleteSpace 𝕜] (k : ℕ) :
    (fun q : 𝕜 ↦ q ^ (-((k ^ 2 : ℕ) : ℤ)) * oddPartMultSeriesEval k q - 1 /
          (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2))
      =O[𝓝[≠] (0 : 𝕜)] fun q : 𝕜 ↦ q ^ (2 * k + 1) := by
  have h := (isBigO_inv_qPochhammerInf_sub_zpow_neg_sq_mul_sum_choose (𝕜 := 𝕜) k 0).neg_left
  refine h.congr' (Eventually.of_forall fun q ↦ ?_) (Eventually.of_forall fun q ↦ by simp)
  simp only [Finset.sum_range_one, mul_zero, zero_add, Nat.choose_self, Nat.cast_one, one_mul,
    neg_sub]

/-- Analytic shifted-monomial asymptotic bound (`main.tex` line 450) on `𝓝[≠] (0 : 𝕜)` over any
complete normed field `𝕜`. -/
theorem isBigO_zpow_neg_sq_mul_oddPartMultSeriesEval_add {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (k m : ℕ) :
    (fun q : 𝕜 ↦ q ^ (-((k ^ 2 : ℕ) : ℤ)) * oddPartMultSeriesEval (k + m) q)
      =O[𝓝[≠] (0 : 𝕜)] fun q : 𝕜 ↦ q ^ (m * (m + 2 * k)) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp
    ((isBigO_oddPartMultSeriesEval_pow_sq (𝕜 := 𝕜) (k + m)).mono nhdsWithin_le_nhds)
  rw [isBigO_iff]; refine ⟨C, ?_⟩; filter_upwards [hC, self_mem_nhdsWithin] with q hq hq0
  have hsq : (k + m) ^ 2 = k ^ 2 + m * (m + 2 * k) := by ring
  rw [hsq, pow_add, norm_mul, norm_pow, norm_pow] at hq
  rw [norm_mul, norm_zpow, zpow_neg, zpow_natCast, norm_pow]
  have hnq : ‖q‖ ^ (k ^ 2) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hq0)
  calc (‖q‖ ^ (k ^ 2))⁻¹ * ‖oddPartMultSeriesEval (k + m) q‖
      ≤ (‖q‖ ^ (k ^ 2))⁻¹ * (C * (‖q‖ ^ (k ^ 2) * ‖q‖ ^ (m * (m + 2 * k)))) :=
        mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr (pow_nonneg (norm_nonneg q) _))
    _ = C * ‖q‖ ^ (m * (m + 2 * k)) := by field_simp [hnq]

/-! ### Section 6: Concrete Example (`k = 100`, `j = 2`) and Small-Value Witnesses -/

private lemma choose_202_201 : (2 * 1 + 2 * 100).choose (1 + 2 * 100) = 202 := by
  simp [Nat.choose_succ_self_right]

private lemma choose_204_202 : (2 * 2 + 2 * 100).choose (2 + 2 * 100) = 20706 := by
  change (202 + 2).choose 202 = 20706; rw [Nat.choose_symm_add, Nat.choose_two_right]

/-- Concrete combinatorial example (`k = 100`, `j = 2`) for `n < 609`. -/
theorem example_100_2_overpartitionCount {n : ℕ} (hn : n < 609) :
    overpartitionCount n = oddPartMultSum 100 (n + 10000) +
      202 * oddPartMultSum 101 (n + 10000) + 20706 * oddPartMultSum 102 (n + 10000) := by
  have h := overpartitionCount_eq_sum_choose_mul_oddPartMultSum_of_lt (k := 100) (j := 2)
    (n := n) (by simpa using hn)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_self,
    choose_202_201, choose_204_202, one_mul] at h
  simpa [show (100 : ℕ) ^ 2 = 10000 by norm_num, Nat.add_assoc] using h

/-- Concrete formal $X$-adic congruence (`k = 100`, `j = 2`) in `R⟦X⟧`. -/
theorem example_100_2_formal_X_pow_dvd (R : Type*) [CommRing R] :
    (X : R⟦X⟧) ^ 10609 ∣ (X : R⟦X⟧) ^ 10000 * overpartitionSeries R -
        (oddPartMultSeries R 100 + C (202 : R) * oddPartMultSeries R 101 +
          C (20706 : R) * oddPartMultSeries R 102) := by
  have h := X_pow_dvd_pow_sq_mul_overpartitionSeries_sub_sum_choose R 100 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_self,
    choose_202_201, choose_204_202, Nat.cast_one, map_one, one_mul] at h
  simpa [show (100 : ℕ) ^ 2 = 10000 by norm_num,
    show (100 : ℕ) ^ 2 + (2 + 1) * (2 + 2 * 100 + 1) = 10609 by norm_num, Nat.add_assoc] using h

/-- Concrete analytic asymptotic truncation (`k = 100`, `j = 2`) over `𝕜`. -/
theorem example_100_2_isBigO {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] :
    (fun q : 𝕜 ↦
        1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2) -
          q ^ (-10000 : ℤ) * (oddPartMultSeriesEval 100 q + 202 * oddPartMultSeriesEval 101 q +
            20706 * oddPartMultSeriesEval 102 q)) =O[𝓝[≠] (0 : 𝕜)]
      fun q : 𝕜 ↦ q ^ 609 := by
  have h := isBigO_inv_qPochhammerInf_sub_zpow_neg_sq_mul_sum_choose (𝕜 := 𝕜) 100 2
  simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    show (2 * 0 + 2 * 100).choose (0 + 2 * 100) = 1 from Nat.choose_self 200,
    choose_202_201, choose_204_202] at h
  simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat, show (1 + 100 : ℕ) = 101 by rfl,
    show (2 + 100 : ℕ) = 102 by rfl, show ((100 ^ 2 : ℕ) : ℤ) = 10000 by norm_num,
    show (2 + 1) * (2 + (2 * 100 + 1)) = 609 by norm_num, add_assoc] using h

/-- Computable `decide` verification of `(k = 1, j = 1)` and `(k = 2, j = 1)` for `n < 6` and the
first mismatched values at `n = 6`. -/
theorem example_small_values_decide :
    (∀ n ∈ Finset.range 6,
        oddPartMultSum 1 (n + 1) + 4 * oddPartMultSum 2 (n + 1) = overpartitionCount n ∧
          oddPartMultSum 2 (n + 4) + 6 * oddPartMultSum 3 (n + 4) = overpartitionCount n) ∧
      oddPartMultSum 1 6 + 4 * oddPartMultSum 2 6 = 24 ∧
      oddPartMultSum 2 9 + 6 * oddPartMultSum 3 9 = 24 := by
  refine ⟨fun n hn ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · have hn_lt : n < 6 := Finset.mem_range.mp hn
    simpa [Finset.sum_range_succ, Finset.sum_range_one] using
      (overpartitionCount_eq_sum_choose_mul_oddPartMultSum_of_lt (k := 1) (j := 1)
        (n := n) (by omega)).symm
  · have hn_lt : n < 6 := Finset.mem_range.mp hn
    simpa [Finset.sum_range_succ, Finset.sum_range_one] using
      (overpartitionCount_eq_sum_choose_mul_oddPartMultSum_of_lt (k := 2) (j := 1)
        (n := n) (by omega)).symm
  · rw [← oddPartMultSumCompute_eq, ← oddPartMultSumCompute_eq]; decide
  · rw [← oddPartMultSumCompute_eq, ← oddPartMultSumCompute_eq]; decide

/-- Concrete nontrivial witness for the bivariate overpartition Jacobi identity at `q = 1 / 2`,
`z = 1`. -/
theorem bivariate_overpartition_jacobi_witness :
    (∑' k : ℕ, oddPartMultSeriesEval k (1 / 2 : ℝ) * (4 : ℝ) ^ k) =
        (∑' n : ℕ, (overpartitionCount n : ℝ) * (1 / 2 : ℝ) ^ n) *
          (∑' n : ℤ, (1 / 2 : ℝ) ^ (n.natAbs ^ 2)) ∧
      (1 : ℝ) < ∑' k : ℕ, oddPartMultSeriesEval k (1 / 2 : ℝ) * (4 : ℝ) ^ k := by
  have hbiv := (bivariate_overpartition_jacobi (by norm_num : ‖(1 / 2 : ℝ)‖ < 1) one_ne_zero).2
  simp only [inv_one, show (1 : ℝ) + 1 = 2 by norm_num, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
    one_zpow, one_mul] at hbiv
  refine ⟨hbiv, ?_⟩; rw [hbiv]
  have hp1 := one_lt_tsum_real_overpartitionCount_half
  have hsum := (summable_norm_zpow_two_mul_pow_natAbs_sq (q := (1 / 2 : ℝ)) (z := (1 : ℝ))
    (by norm_num) one_ne_zero).congr fun n ↦ by
      rw [one_zpow, one_mul, Real.norm_of_nonneg (pow_nonneg (by norm_num) _)]
  have hp2 : (1 : ℝ) ≤ ∑' n : ℤ, (1 / 2 : ℝ) ^ (n.natAbs ^ 2) := by
    simpa using hsum.le_tsum (0 : ℤ) fun n _ ↦ pow_nonneg (by norm_num) _
  nlinarith

end Papers.arxiv_2402_08783
