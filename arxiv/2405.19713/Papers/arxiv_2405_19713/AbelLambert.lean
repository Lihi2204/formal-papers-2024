module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Wang, JungHo Lee, Lek-Heng Lim,
   "Summing divergent matrix series", arXiv:2405.19713v2, https://arxiv.org/abs/2405.19713v2,
   journal DOI: https://doi.org/10.1007/s00211-025-01493-4. Original preprint copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19713.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Papers.arxiv_2405_19713.Functional

/-!
# Sections 4.1–4.2: Abel Summation and Lambert Summation of Matrix Series

Formalization of Sections 4.1 (Theorem 4.5, repaired Lemma 4.6, Corollary 4.7) and 4.2
(Corollary 4.9) of Rongbiao Wang, JungHo Lee, and Lek-Heng Lim, *Summing divergent matrix series*
(`arXiv:2405.19713v2`, Numerische Mathematik, 2025), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_19713.abelianMeanWeight_succ` and
  `Papers.arxiv_2405_19713.not_abelianMeanWeight_nat`: the shifted scalar-multiple identity
  sequence `P_k = (k + 1) I` satisfies `AbelianMeanWeight` for `d ≥ 1`, whereas `P_k = k I`
  fails positive definiteness at `k = 0`.
* `Papers.arxiv_2405_19713.abelSummable_iff_abelianMeanSummable_nat` and
  `Papers.arxiv_2405_19713.abelSummable_iff_abelianMeanSummable_succ`: reduction of matrix
  Abel summation to Abelian means with respect to `P_k = k I` and `P_k = (k + 1) I`.
* `Papers.arxiv_2405_19713.abelSummable_of_cesaroSummable`: Theorem 4.5 (every Cesàro-summable
  matrix series is Abel-summable to the same sum).
* `Papers.arxiv_2405_19713.abelSummable_upperJordanBlock_neumann_iff`: repaired Lemma 4.6
  (`∑_{k=0}^∞ J_λ^k =_A (I - J_λ)⁻¹` iff `λ ∈ closedUnitDisc \ {1}` for `d ≥ 1`).
* `Papers.arxiv_2405_19713.abelSummable_neumann_iff`: Corollary 4.7 (`∑_{k=0}^∞ X^k =_A (I - X)⁻¹`
  iff `spectrum ℂ X ⊆ closedUnitDisc \ {1}`).
* `Papers.arxiv_2405_19713.lambertSummable_of_convSummableFromOne` and
  `Papers.arxiv_2405_19713.lambertSummableZero_of_convSummable`: Corollary 4.9 (regularity of
  matrix Lambert summation).

## Source correspondence

Corresponds to Section 4.1 (Abelian-mean reduction at line 723 and `fig:tree`, Theorem 4.5,
Lemma 4.6, Corollary 4.7, lines 723–831) and Section 4.2 (Corollary 4.9, lines 845–858) of
`arXiv.tex`.

## Formalization notes

In `arXiv.tex` (lines 773 and 787), Lemma 4.6 writes
`∑_{k=1}^∞ J_λ^k =_A (I - J_λ)⁻¹`, omitting the `k = 0` term `I`; the repaired identity starts
at `k = 0`. See `Papers/arxiv_2405_19713/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2405_19713

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator

private theorem Ioo_mem_nhdsLT : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := by
  rw [← Set.Ioi_inter_Iio, Set.inter_comm]
  exact Filter.inter_mem
    (self_mem_nhdsWithin : Set.Iio (1 : ℝ) ∈ 𝓝[<] 1)
    (nhdsWithin_le_nhds (Ioi_mem_nhds (one_pos : (0 : ℝ) < 1)))

private theorem nhdsWithin_Ioo_eq_nhdsLT : 𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ) = 𝓝[<] (1 : ℝ) := by
  rw [← Set.Ioi_inter_Iio]
  exact nhdsWithin_inter_of_mem
    (nhdsWithin_le_nhds (Ioi_mem_nhds (one_pos : (0 : ℝ) < 1)))

private theorem matrix_eq_sum_single {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    X = ∑ i : Fin d, ∑ j : Fin d, X i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    rw [ite_eq_right_iff.mpr (by tauto)]
  · intro hb
    exact False.elim (hb (Finset.mem_univ b))
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ ↦ ?_
    rw [ite_eq_right_iff.mpr (by tauto)]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

/-! ### Section 4.1: Cesàro Summability Implies Abel Summability (Theorem 4.5) -/

private theorem summation_by_parts_geom {E : Type*} [AddCommGroup E] [Module ℂ E]
    (a s : ℕ → E) (hs0 : s 0 = a 0) (hs_succ : ∀ k, s (k + 1) = s k + a (k + 1))
    (z : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), z ^ k • a k =
      (1 - z) • (∑ k ∈ Finset.range n, z ^ k • s k) + z ^ n • s n := by
  induction n with
  | zero =>
    simp [hs0]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, smul_add]
    have ha : a (n + 1) = s (n + 1) - s n := eq_sub_of_add_eq' (hs_succ n).symm
    rw [ha, smul_sub]
    simp_rw [sub_smul, one_smul, pow_succ', mul_smul]
    abel

private theorem nat_cast_mul_cesaroMean_succ {d : ℕ}
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    ((k + 1 : ℂ) • cesaroMean A (k + 1)) = ∑ j ∈ Finset.range (k + 1), partialSum A j := by
  rw [cesaroMean_def, smul_smul]
  have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  push_cast
  rw [mul_inv_cancel₀ (by simpa using hne), one_smul]

private theorem nat_cast_mul_cesaroMean {d : ℕ}
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    (k : ℂ) • cesaroMean A k = ∑ j ∈ Finset.range k, partialSum A j := by
  cases k with
  | zero => simp
  | succ k => simpa using nat_cast_mul_cesaroMean_succ A k

private theorem partialSum_eq_cesaroMean_diff {d : ℕ}
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    partialSum A k = ((k + 1 : ℂ) • cesaroMean A (k + 1)) - ((k : ℂ) • cesaroMean A k) := by
  rw [nat_cast_mul_cesaroMean_succ, nat_cast_mul_cesaroMean, Finset.sum_range_succ]
  abel

private theorem abel_double_abp {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (x : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), ((x ^ k : ℝ) : ℂ) • A k =
      (((1 - x) ^ 2 : ℝ) : ℂ) •
        (∑ k ∈ Finset.range (n - 1),
          (((k + 1 : ℝ) * x ^ k : ℝ) : ℂ) • cesaroMean A (k + 1)) +
      (((1 - x) * (n : ℝ) * x ^ (n - 1) : ℝ) : ℂ) • cesaroMean A n +
      ((x ^ n : ℝ) : ℂ) • partialSum A n := by
  let z : ℂ := (x : ℂ)
  have hpow : ∀ k : ℕ, ((x ^ k : ℝ) : ℂ) = z ^ k := fun k ↦ by simp [z]
  have h1 := summation_by_parts_geom A (partialSum A) (partialSum_zero A)
    (partialSum_succ A) z n
  let Q : ℕ → Matrix (Fin d) (Fin d) ℂ := fun k ↦ (k + 1 : ℂ) • cesaroMean A (k + 1)
  have hQ0 : Q 0 = partialSum A 0 := by
    dsimp [Q]
    rw [nat_cast_mul_cesaroMean_succ, Finset.sum_range_one]
  have hQsucc : ∀ k, Q (k + 1) = Q k + partialSum A (k + 1) := fun k ↦ by
    dsimp [Q]
    rw [nat_cast_mul_cesaroMean_succ, nat_cast_mul_cesaroMean_succ, Finset.sum_range_succ]
  have h2 := summation_by_parts_geom (partialSum A) Q hQ0 hQsucc z (n - 1)
  have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hn_eq] at h2
  have h1' : ∑ k ∈ Finset.range (n + 1), ((x ^ k : ℝ) : ℂ) • A k =
      (1 - z) • (∑ k ∈ Finset.range n, z ^ k • partialSum A k) + z ^ n • partialSum A n := by
    simpa only [hpow] using h1
  rw [h1', h2, smul_add, smul_smul, smul_smul]
  have hQlast : Q (n - 1) = (n : ℂ) • cesaroMean A n := by
    dsimp [Q]
    have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
      have hnat : n - 1 + 1 = n := hn_eq
      exact_mod_cast hnat
    rw [hn_eq, hcast]
  rw [hQlast, smul_smul]
  have hsum_eq : ∑ k ∈ Finset.range (n - 1), z ^ k • Q k =
      ∑ k ∈ Finset.range (n - 1), (((k + 1 : ℝ) * x ^ k : ℝ) : ℂ) • cesaroMean A (k + 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [Q, z]
    rw [smul_smul, ← Complex.coe_smul]
    congr 1
    push_cast
    ring
  rw [hsum_eq]
  have hc1 : (1 - z) * (1 - z) = (((1 - x) ^ 2 : ℝ) : ℂ) := by
    dsimp [z]
    push_cast
    ring
  have hc2 : (1 - z) * z ^ (n - 1) * (n : ℂ) = (((1 - x) * (n : ℝ) * x ^ (n - 1) : ℝ) : ℂ) := by
    dsimp [z]
    push_cast
    ring
  rw [hc1, hc2, hpow n]

private theorem summable_succ_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun k : ℕ ↦ (k + 1 : ℝ) * x ^ k) := by
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_of_nonneg hx0]
    exact hx1
  simpa [Nat.choose_one_right, Nat.cast_add_one] using
    summable_choose_mul_geometric_of_norm_lt_one 1 hnorm

private theorem hasSum_one_sub_sq_mul_succ_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun k : ℕ ↦ (1 - x) ^ 2 * ((k + 1 : ℝ) * x ^ k)) 1 := by
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_of_nonneg hx0]
    exact hx1
  have hs := hasSum_choose_mul_geometric_of_norm_lt_one 1 hnorm
  have hs' : HasSum (fun k : ℕ ↦ (k + 1 : ℝ) * x ^ k) (1 / (1 - x) ^ 2) := by
    simpa [Nat.choose_one_right, Nat.cast_add_one] using hs
  have hmul := hs'.mul_left ((1 - x) ^ 2)
  have hne : (1 - x) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx1.ne')
  rw [mul_one_div, div_self hne] at hmul
  exact hmul

private theorem tendsto_bounded_of_tendsto_nhds {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E} {S : E} (h : Tendsto f atTop (𝓝 S)) :
    ∃ M > 0, ∀ n : ℕ, ‖f n‖ ≤ M := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h 1 one_pos
  refine ⟨1 + ‖S‖ + ∑ n ∈ Finset.range N, ‖f n‖, by positivity, fun n ↦ ?_⟩
  by_cases hn : n < N
  · have hmem := Finset.single_le_sum (fun k _ ↦ norm_nonneg (f k)) (Finset.mem_range.mpr hn)
    linarith [norm_nonneg S]
  · have hge : N ≤ n := Nat.le_of_not_lt hn
    have hdist : ‖f n - S‖ < 1 := by simpa [dist_eq_norm] using hN n hge
    have htri : ‖f n‖ ≤ ‖f n - S‖ + ‖S‖ := by
      calc ‖f n‖ = ‖(f n - S) + S‖ := by simp
        _ ≤ ‖f n - S‖ + ‖S‖ := norm_add_le _ _
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ‖f k‖ :=
      Finset.sum_nonneg fun k _ ↦ norm_nonneg _
    linarith

/-- **Theorem 4.5 (Cesàro summability implies Abel summability)**: for any matrix series
`A : ℕ → ℂ^{d × d}` and `S ∈ ℂ^{d × d}`, `CesaroSummable A S → AbelSummable A S`. -/
theorem abelSummable_of_cesaroSummable {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} (hA : CesaroSummable A S) :
    AbelSummable A S := by
  rw [cesaroSummable_iff] at hA
  obtain ⟨M, hM_pos, hM_bd⟩ := tendsto_bounded_of_tendsto_nhds hA
  let g : ℝ → ℕ → Matrix (Fin d) (Fin d) ℂ := fun x k ↦
    (((k + 1 : ℝ) * x ^ k : ℝ) : ℂ) • cesaroMean A (k + 1)
  have hg_summ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Summable (g x) := fun x hx ↦ by
    have hscal := (summable_succ_mul_pow hx.1.le hx.2).mul_left M
    refine Summable.of_norm_bounded hscal fun k ↦ ?_
    dsimp [g]
    have hnn : 0 ≤ (k + 1 : ℝ) * x ^ k := mul_nonneg (by positivity) (pow_nonneg hx.1.le k)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn]
    calc (k + 1 : ℝ) * x ^ k * ‖cesaroMean A (k + 1)‖
        ≤ (k + 1 : ℝ) * x ^ k * M := mul_le_mul_of_nonneg_left (hM_bd (k + 1)) hnn
      _ = M * ((k + 1 : ℝ) * x ^ k) := by ring
  let L : ℝ → Matrix (Fin d) (Fin d) ℂ := fun x ↦
    (((1 - x) ^ 2 : ℝ) : ℂ) • ∑' k : ℕ, g x k
  have hconv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ConvSummable (fun k ↦ ((x ^ k : ℝ) : ℂ) • A k) (L x) := fun x hx ↦ by
    rw [convSummable_iff]
    have hs1 := summable_succ_mul_pow hx.1.le hx.2
    have hterm_zero : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * x ^ n) atTop (𝓝 0) :=
      hs1.tendsto_atTop_zero
    have hterm_pred_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) * x ^ (n - 1)) atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      simpa using hterm_zero
    have hsum_lim :
        Tendsto (fun n : ℕ ↦ (((1 - x) ^ 2 : ℝ) : ℂ) • ∑ k ∈ Finset.range (n - 1), g x k)
          atTop (𝓝 (L x)) := by
      have htsum : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, g x k) atTop (𝓝 (∑' k, g x k)) :=
        (hg_summ x hx).hasSum.tendsto_sum_nat
      have hsub1 : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
      exact (htsum.comp hsub1).const_smul (((1 - x) ^ 2 : ℝ) : ℂ)
    have hmid_zero : Tendsto
        (fun n : ℕ ↦ (((1 - x) * (n : ℝ) * x ^ (n - 1) : ℝ) : ℂ) • cesaroMean A n)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun n : ℕ ↦ (1 - x) * (n : ℝ) * x ^ (n - 1) * M)
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
      · rw [norm_smul, Complex.norm_real]
        have hnn : 0 ≤ (1 - x) * (n : ℝ) * x ^ (n - 1) :=
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.2.le) (Nat.cast_nonneg n))
            (pow_nonneg hx.1.le _)
        rw [Real.norm_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left (hM_bd n) hnn
      · have hlim : Tendsto (fun n : ℕ ↦ (1 - x) * ((n : ℝ) * x ^ (n - 1)) * M) atTop (𝓝 0) := by
          simpa using ((hterm_pred_zero.const_mul (1 - x)).mul_const M)
        refine hlim.congr fun n ↦ ?_
        ring
    have htail_zero : Tendsto (fun n : ℕ ↦ ((x ^ n : ℝ) : ℂ) • partialSum A n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd : ∀ n : ℕ, 1 ≤ n →
          ‖((x ^ n : ℝ) : ℂ) • partialSum A n‖ ≤
            ((n + 1 : ℝ) * x ^ n + x * ((n : ℝ) * x ^ (n - 1))) * M := fun n hn ↦ by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hx.1.le n)]
        have hps : ‖partialSum A n‖ ≤ (n + 1 : ℝ) * M + (n : ℝ) * M := by
          rw [partialSum_eq_cesaroMean_diff]
          calc ‖(n + 1 : ℂ) • cesaroMean A (n + 1) - (n : ℂ) • cesaroMean A n‖
              ≤ ‖(n + 1 : ℂ) • cesaroMean A (n + 1)‖ + ‖(n : ℂ) • cesaroMean A n‖ :=
                norm_sub_le _ _
            _ = (n + 1 : ℝ) * ‖cesaroMean A (n + 1)‖ + (n : ℝ) * ‖cesaroMean A n‖ := by
                rw [norm_smul, norm_smul, Complex.norm_natCast]
                have hnorm_n1 : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
                  simpa [Nat.cast_add_one] using Complex.norm_natCast (n + 1)
                rw [hnorm_n1]
            _ ≤ (n + 1 : ℝ) * M + (n : ℝ) * M :=
                add_le_add (mul_le_mul_of_nonneg_left (hM_bd (n + 1)) (by positivity))
                  (mul_le_mul_of_nonneg_left (hM_bd n) (Nat.cast_nonneg n))
        have hxn : x ^ n = x * x ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        calc x ^ n * ‖partialSum A n‖
            ≤ x ^ n * ((n + 1 : ℝ) * M + (n : ℝ) * M) :=
              mul_le_mul_of_nonneg_left hps (pow_nonneg hx.1.le n)
          _ = ((n + 1 : ℝ) * x ^ n + (n : ℝ) * x ^ n) * M := by ring
          _ = ((n + 1 : ℝ) * x ^ n + x * ((n : ℝ) * x ^ (n - 1))) * M := by
              rw [hxn]
              ring
      refine squeeze_zero'
        (g := fun n : ℕ ↦ ((n + 1 : ℝ) * x ^ n + x * ((n : ℝ) * x ^ (n - 1))) * M)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        exact hbd n hn
      · simpa using ((hterm_zero.add (hterm_pred_zero.const_mul x)).mul_const M)
    have hcomb : Tendsto (fun n : ℕ ↦
        (((1 - x) ^ 2 : ℝ) : ℂ) • ∑ k ∈ Finset.range (n - 1), g x k +
        (((1 - x) * (n : ℝ) * x ^ (n - 1) : ℝ) : ℂ) • cesaroMean A n +
        ((x ^ n : ℝ) : ℂ) • partialSum A n) atTop (𝓝 (L x + 0 + 0)) :=
      (hsum_lim.add hmid_zero).add htail_zero
    rw [add_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    conv_rhs => rw [partialSum_def]
    dsimp [g]
    exact (abel_double_abp A x hn).symm
  rw [abelSummable_iff]
  refine ⟨fun x hx ↦ ⟨L x, hconv x hx⟩, ?_⟩
  have hL_tendsto : Tendsto L (𝓝[<] (1 : ℝ)) (𝓝 S) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hA (ε / 2) (half_pos hε)
    let C : ℝ := ∑ k ∈ Finset.range m, (k + 1 : ℝ) * ‖cesaroMean A (k + 1) - S‖
    have h1x_lim : Tendsto (fun x : ℝ ↦ (1 - x) ^ 2 * C) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ 2 * C) 1 := by fun_prop
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
      simpa using ht
    have h1x_ev : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), (1 - x) ^ 2 * C < ε / 2 :=
      h1x_lim.eventually_lt_const (half_pos hε)
    filter_upwards [Ioo_mem_nhdsLT, h1x_ev] with x hx hx_lt
    rw [dist_eq_norm]
    let w : ℕ → ℝ := fun k ↦ (1 - x) ^ 2 * ((k + 1 : ℝ) * x ^ k)
    have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k ↦
      mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (pow_nonneg hx.1.le k))
    have hw_hasSum : HasSum w 1 := hasSum_one_sub_sq_mul_succ_mul_pow hx.1.le hx.2
    have hS_hasSum : HasSum (fun k : ℕ ↦ ((w k : ℝ) : ℂ) • S) S := by
      have h := hw_hasSum.smul_const S
      simpa only [one_smul, Complex.coe_smul] using h
    have hL_series : HasSum (fun k : ℕ ↦ ((w k : ℝ) : ℂ) • cesaroMean A (k + 1)) (L x) := by
      have h0 : HasSum (g x) (∑' k : ℕ, g x k) := (hg_summ x hx).hasSum
      have h1 := h0.const_smul (((1 - x) ^ 2 : ℝ) : ℂ)
      refine h1.congr_fun fun k ↦ ?_
      dsimp [g, w]
      rw [smul_smul]
    have hdiff_hasSum : HasSum
        (fun k : ℕ ↦ ((w k : ℝ) : ℂ) • (cesaroMean A (k + 1) - S)) (L x - S) := by
      simpa only [smul_sub] using hL_series.sub hS_hasSum
    have hnorm_summ : Summable (fun k : ℕ ↦ w k * ‖cesaroMean A (k + 1) - S‖) := by
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw_nn k) (norm_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_left (by
          calc ‖cesaroMean A (k + 1) - S‖ ≤ ‖cesaroMean A (k + 1)‖ + ‖S‖ := norm_sub_le _ _
            _ ≤ M + ‖S‖ := add_le_add (hM_bd (k + 1)) le_rfl) (hw_nn k))
        (hw_hasSum.summable.mul_right (M + ‖S‖))
    have hdiff_norm_le : ‖L x - S‖ ≤ ∑' k : ℕ, w k * ‖cesaroMean A (k + 1) - S‖ := by
      rw [← hdiff_hasSum.tsum_eq]
      have hsumm_term : Summable (fun k : ℕ ↦ ‖((w k : ℝ) : ℂ) • (cesaroMean A (k + 1) - S)‖) := by
        refine hnorm_summ.congr fun k ↦ ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw_nn k)]
      calc ‖∑' k : ℕ, ((w k : ℝ) : ℂ) • (cesaroMean A (k + 1) - S)‖
          ≤ ∑' k : ℕ, ‖((w k : ℝ) : ℂ) • (cesaroMean A (k + 1) - S)‖ :=
            norm_tsum_le_tsum_norm hsumm_term
        _ = ∑' k : ℕ, w k * ‖cesaroMean A (k + 1) - S‖ := by
            refine tsum_congr fun k ↦ ?_
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw_nn k)]
    have hsplit : ∑' k : ℕ, w k * ‖cesaroMean A (k + 1) - S‖ =
        (∑ k ∈ Finset.range m, w k * ‖cesaroMean A (k + 1) - S‖) +
          ∑' k : ℕ, w (k + m) * ‖cesaroMean A (k + m + 1) - S‖ :=
      (hnorm_summ.sum_add_tsum_nat_add m).symm
    have hhead_le : ∑ k ∈ Finset.range m, w k * ‖cesaroMean A (k + 1) - S‖ ≤
        (1 - x) ^ 2 * C := by
      dsimp [C]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      dsimp [w]
      have hxk_le : x ^ k ≤ 1 := pow_le_one₀ hx.1.le hx.2.le
      have hcoef : (1 - x) ^ 2 * ((k + 1 : ℝ) * x ^ k) ≤ (1 - x) ^ 2 * (k + 1 : ℝ) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hxk_le) (sq_nonneg _)
      calc (1 - x) ^ 2 * ((k + 1 : ℝ) * x ^ k) * ‖cesaroMean A (k + 1) - S‖
          ≤ (1 - x) ^ 2 * (k + 1 : ℝ) * ‖cesaroMean A (k + 1) - S‖ :=
            mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
        _ = (1 - x) ^ 2 * ((k + 1 : ℝ) * ‖cesaroMean A (k + 1) - S‖) := by ring
    have htail_le : ∑' k : ℕ, w (k + m) * ‖cesaroMean A (k + m + 1) - S‖ ≤ ε / 2 := by
      have hw_shift_summ : Summable (fun k : ℕ ↦ w (k + m)) :=
        (summable_nat_add_iff m).mpr hw_hasSum.summable
      have hle_pt : ∀ k : ℕ,
          w (k + m) * ‖cesaroMean A (k + m + 1) - S‖ ≤ w (k + m) * (ε / 2) := fun k ↦ by
        have hkm : m ≤ k + m + 1 := by omega
        have hlt : ‖cesaroMean A (k + m + 1) - S‖ < ε / 2 := by
          simpa [dist_eq_norm] using hm (k + m + 1) hkm
        exact mul_le_mul_of_nonneg_left hlt.le (hw_nn (k + m))
      have hsumm_lhs : Summable (fun k : ℕ ↦ w (k + m) * ‖cesaroMean A (k + m + 1) - S‖) :=
        (summable_nat_add_iff m).mpr hnorm_summ
      have htsum_shift : ∑' k : ℕ, w (k + m) ≤ ∑' k : ℕ, w k := by
        have hsp := hw_hasSum.summable.sum_add_tsum_nat_add m
        have h0 : 0 ≤ ∑ k ∈ Finset.range m, w k := Finset.sum_nonneg fun k _ ↦ hw_nn k
        linarith
      calc ∑' k : ℕ, w (k + m) * ‖cesaroMean A (k + m + 1) - S‖
          ≤ ∑' k : ℕ, w (k + m) * (ε / 2) :=
            hsumm_lhs.tsum_le_tsum hle_pt (hw_shift_summ.mul_right (ε / 2))
        _ = (∑' k : ℕ, w (k + m)) * (ε / 2) := tsum_mul_right
        _ ≤ (∑' k : ℕ, w k) * (ε / 2) := mul_le_mul_of_nonneg_right htsum_shift (half_pos hε).le
        _ = ε / 2 := by rw [hw_hasSum.tsum_eq, one_mul]
    calc ‖L x - S‖
        ≤ ∑' k : ℕ, w k * ‖cesaroMean A (k + 1) - S‖ := hdiff_norm_le
      _ = (∑ k ∈ Finset.range m, w k * ‖cesaroMean A (k + 1) - S‖) +
            ∑' k : ℕ, w (k + m) * ‖cesaroMean A (k + m + 1) - S‖ := hsplit
      _ ≤ (1 - x) ^ 2 * C + ε / 2 := add_le_add hhead_le htail_le
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hx_lt le_rfl
      _ = ε := add_halves ε
  refine hL_tendsto.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT] with x hx
  exact (hconv x hx).convSum_eq.symm

/-! ### Section 4.1: Lemma 4.6 (Repaired) and Corollary 4.7 (Neumann Series) -/

private theorem mem_spectrum_iff_hasEigenvalue {d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℂ) (lam : ℂ) :
    lam ∈ spectrum ℂ X ↔ Module.End.HasEigenvalue X.mulVecLin lam := by
  rw [spectrum.mem_iff, Module.End.hasEigenvalue_iff, Module.End.eigenspace_def]
  have hsub : X.mulVecLin - lam • 1 =
      (X - algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) lam).mulVecLin := by
    ext v i
    simp [Algebra.algebraMap_eq_smul_one]
  rw [hsub]
  have hker : LinearMap.ker (X - algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) lam).mulVecLin ≠ ⊥ ↔
      ∃ v : Fin d → ℂ, v ≠ 0 ∧ (X - algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) lam) *ᵥ v = 0 := by
    constructor
    · intro hne
      obtain ⟨v, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨v, hv.2, LinearMap.mem_ker.mp hv.1⟩
    · rintro ⟨v, hv, hmul⟩ hbot
      have hmem : v ∈ LinearMap.ker (X - algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) lam).mulVecLin :=
        LinearMap.mem_ker.mpr hmul
      rw [hbot] at hmem
      exact hv hmem
  rw [hker, Matrix.exists_mulVec_eq_zero_iff, Matrix.isUnit_iff_isUnit_det]
  have hneg : algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) lam - X =
      -(X - algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) lam) := by abel
  rw [hneg, Matrix.det_neg, isUnit_iff_ne_zero, ne_eq, mul_eq_zero]
  simp

private theorem continuous_mulVec_left {d : ℕ} (v : Fin d → ℂ) :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M *ᵥ v) :=
  let L : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun A B ↦ Matrix.add_mulVec A B v
      map_smul' := fun c A ↦ Matrix.smul_mulVec c A v }
  L.continuous_of_finiteDimensional

private theorem mulVec_pow_of_hasEigenvector {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    {lam : ℂ} {v : Fin d → ℂ} (hv : Module.End.HasEigenvector X.mulVecLin lam v) :
    ∀ k : ℕ, (X ^ k) *ᵥ v = (lam ^ k) • v := fun k ↦ by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
    have hx : X *ᵥ v = lam • v := hv.apply_eq_smul
    rw [hx, smul_smul, pow_succ', mul_comm]

private theorem spectrum_subset_of_abelSummable_pow {d : ℕ}
    {X S : Matrix (Fin d) (Fin d) ℂ} (hA : AbelSummable (fun k ↦ X ^ k) S) :
    spectrum ℂ X ⊆ closedUnitDisc \ {1} := by
  rw [abelSummable_iff] at hA
  intro lam hlam
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector
    ((mem_spectrum_iff_hasEigenvalue X lam).mp hlam)
  have hpow : ∀ k : ℕ, (X ^ k) *ᵥ v = (lam ^ k) • v := mulVec_pow_of_hasEigenvector hv
  rw [Module.End.hasEigenvector_iff] at hv
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv.2
  have hnorm_le : ‖lam‖ ≤ 1 := by
    by_contra! hgt
    let x : ℝ := (1 + ‖lam‖⁻¹) / 2
    have hlam_pos : 0 < ‖lam‖ := lt_trans zero_lt_one hgt
    have hx0 : 0 < x := by
      dsimp [x]
      have : 0 < ‖lam‖⁻¹ := inv_pos.mpr hlam_pos
      linarith
    have hx1 : x < 1 := by
      dsimp [x]
      have : ‖lam‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      linarith
    obtain ⟨L, hconv⟩ := hA.1 x ⟨hx0, hx1⟩
    have htend : Tendsto (fun k ↦ (((x ^ k : ℝ) : ℂ) • X ^ k) *ᵥ v) atTop (𝓝 0) := by
      have h0 := ((continuous_mulVec_left v).tendsto 0).comp hconv.tendsto_zero
      simpa only [Function.comp_def, Matrix.zero_mulVec] using h0
    have hscal : Tendsto (fun k ↦ ((x : ℂ) * lam) ^ k * v i) atTop (𝓝 0) := by
      have h0 := ((continuous_apply i).tendsto 0).comp htend
      refine h0.congr fun k ↦ ?_
      simp only [Function.comp_def, Matrix.smul_mulVec, hpow k, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    have hpow_lim : Tendsto (fun k ↦ ((x : ℂ) * lam) ^ k) atTop (𝓝 0) := by
      simpa [hi] using hscal.div_const (v i)
    have hnorm_gt : 1 < ‖(x : ℂ) * lam‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      dsimp [x]
      have heq : (1 + ‖lam‖⁻¹) / 2 * ‖lam‖ = (‖lam‖ + 1) / 2 := by
        field_simp [hlam_pos.ne']
      linarith
    have hge_one : ∀ k : ℕ, 1 ≤ ‖((x : ℂ) * lam) ^ k‖ := fun k ↦ by
      rw [norm_pow]
      exact one_le_pow₀ hnorm_gt.le
    have hnorm0 := tendsto_zero_iff_norm_tendsto_zero.mp hpow_lim
    have h1_le_0 : (1 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hnorm0 (Eventually.of_forall hge_one)
    linarith
  have hne1 : lam ≠ 1 := by
    intro heq
    subst heq
    let F : ℝ → Matrix (Fin d) (Fin d) ℂ := fun x ↦
      convSum (fun k ↦ ((x ^ k : ℝ) : ℂ) • X ^ k)
    have hF_eval : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        (F x *ᵥ v) i = v i * (1 - (x : ℂ))⁻¹ := fun x hx ↦ by
      obtain ⟨L, hconv⟩ := hA.1 x hx
      have hlim_mat : Tendsto (partialSum (fun k ↦ ((x ^ k : ℝ) : ℂ) • X ^ k)) atTop (𝓝 (F x)) := by
        have hF_eq : F x = L := hconv.convSum_eq
        rw [hF_eq]
        exact convSummable_iff.mp hconv
      have hlim_coord : Tendsto (fun n ↦ (partialSum (fun k ↦ ((x ^ k : ℝ) : ℂ) • X ^ k) n *ᵥ v) i)
          atTop (𝓝 ((F x *ᵥ v) i)) :=
        ((continuous_apply i).comp (continuous_mulVec_left v)).continuousAt.tendsto.comp hlim_mat
      have hlim_geom : Tendsto (fun n ↦ v i * ∑ k ∈ Finset.range (n + 1), (x : ℂ) ^ k)
          atTop (𝓝 (v i * (1 - (x : ℂ))⁻¹)) := by
        have hnorm_x : ‖(x : ℂ)‖ < 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]
          exact hx.2
        have hgeom := (hasSum_geometric_of_norm_lt_one hnorm_x).tendsto_sum_nat.comp
          (tendsto_add_atTop_nat 1)
        exact hgeom.const_mul (v i)
      have hcong : ∀ n : ℕ, (partialSum (fun k ↦ ((x ^ k : ℝ) : ℂ) • X ^ k) n *ᵥ v) i =
          v i * ∑ k ∈ Finset.range (n + 1), (x : ℂ) ^ k := fun n ↦ by
        rw [partialSum_def, Matrix.sum_mulVec, Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.smul_mulVec, hpow k, one_pow, one_smul, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      exact tendsto_nhds_unique (hlim_coord.congr hcong) hlim_geom
    have hF_lim : Tendsto (fun x : ℝ ↦ (F x *ᵥ v) i) (𝓝[<] (1 : ℝ)) (𝓝 ((S *ᵥ v) i)) :=
      ((continuous_apply i).comp (continuous_mulVec_left v)).continuousAt.tendsto.comp hA.2
    let B : ℝ := ‖(S *ᵥ v) i‖ + 1
    have hB_pos : 0 < B := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hF_lim 1 one_pos
    have hvi_pos : 0 < ‖v i‖ := norm_pos_iff.mpr hi
    let eps : ℝ := min δ (‖v i‖ / B) / 2
    have heps_pos : 0 < eps := by positivity
    let x : ℝ := max (1 / 2) (1 - eps)
    have hx_ge : 1 / 2 ≤ x := le_max_left _ _
    have hx_lt1 : x < 1 := max_lt (by norm_num) (by linarith)
    have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hx_lt1⟩
    have hx_dist : dist x 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt1)]
      have h1 : 1 - x ≤ eps := by
        have : 1 - eps ≤ x := le_max_right _ _
        linarith
      have h2 : eps < δ := by
        dsimp [eps]
        linarith [min_le_left δ (‖v i‖ / B)]
      linarith
    have hFx_bd : ‖(F x *ᵥ v) i‖ < B := by
      have hd := hδ hx_lt1 hx_dist
      rw [dist_eq_norm] at hd
      have htri : ‖(F x *ᵥ v) i‖ ≤ ‖(F x *ᵥ v) i - (S *ᵥ v) i‖ + ‖(S *ᵥ v) i‖ := by
        calc ‖(F x *ᵥ v) i‖ = ‖((F x *ᵥ v) i - (S *ᵥ v) i) + (S *ᵥ v) i‖ := by simp
          _ ≤ ‖(F x *ᵥ v) i - (S *ᵥ v) i‖ + ‖(S *ᵥ v) i‖ := norm_add_le _ _
      linarith
    have hFx_lb : B < ‖(F x *ᵥ v) i‖ := by
      rw [hF_eval x hx_mem, norm_mul, norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hx_lt1.le)]
      have h1x_pos : 0 < 1 - x := sub_pos.mpr hx_lt1
      have h1x_le : 1 - x ≤ (‖v i‖ / B) / 2 := by
        have : 1 - eps ≤ x := le_max_right _ _
        have heps_le : eps ≤ (‖v i‖ / B) / 2 := by
          dsimp [eps]
          linarith [min_le_right δ (‖v i‖ / B)]
        linarith
      have h1x_lt : 1 - x < ‖v i‖ / B := by
        have : 0 < ‖v i‖ / B := div_pos hvi_pos hB_pos
        linarith
      rw [lt_div_iff₀ hB_pos] at h1x_lt
      rw [← div_eq_mul_inv, lt_div_iff₀ h1x_pos]
      linarith
    linarith
  exact ⟨mem_closedUnitDisc.mpr hnorm_le, hne1⟩

private theorem inv_one_sub_upperJordanBlock_apply (d : ℕ) {lam : ℂ} (hlam : lam ≠ 1)
    (i j : Fin d) :
    ((1 - Matrix.upperJordanBlock d lam)⁻¹) i j =
      if (i : ℕ) ≤ j then 1 / (1 - lam) ^ ((j : ℕ) - i + 1) else 0 := by
  let M : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun a b ↦
    if (a : ℕ) ≤ b then 1 / (1 - lam) ^ ((b : ℕ) - a + 1) else 0
  have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  have hprod : (1 - Matrix.upperJordanBlock d lam) * M = 1 := by
    ext a b
    rw [Matrix.mul_apply]
    have hrow : ∀ k : Fin d, (1 - Matrix.upperJordanBlock d lam) a k * M k b =
        (if k = a then (1 - lam) * M a b else 0) +
          (if (k : ℕ) = (a : ℕ) + 1 then -M k b else 0) := fun k ↦ by
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.upperJordanBlock_apply]
      by_cases hka : k = a
      · subst hka
        simp
      · have hak : a ≠ k := fun h ↦ hka h.symm
        by_cases hsucc : (k : ℕ) = (a : ℕ) + 1
        · simp [hka, hak, hsucc]
        · simp [hka, hak, hsucc]
    simp_rw [hrow, Finset.sum_add_distrib]
    have hdiag : ∑ k : Fin d, (if k = a then (1 - lam) * M a b else 0) = (1 - lam) * M a b := by
      simp
    have hsuper : ∑ k : Fin d, (if (k : ℕ) = (a : ℕ) + 1 then -M k b else 0) =
        if h : (a : ℕ) + 1 < d then -M ⟨(a : ℕ) + 1, h⟩ b else 0 := by
      split_ifs with hlt
      · have huniq : ∀ k : Fin d, (k : ℕ) = (a : ℕ) + 1 ↔ k = ⟨(a : ℕ) + 1, hlt⟩ :=
          fun k ↦ ⟨fun hk ↦ Fin.ext hk, fun hk ↦ congrArg Fin.val hk⟩
        rw [Finset.sum_eq_single ⟨(a : ℕ) + 1, hlt⟩]
        · simp
        · intro k _ hk
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((huniq k).mp h) hk)]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : (k : ℕ) ≠ (a : ℕ) + 1 := fun h ↦ hlt (h ▸ k.isLt)
        simp [hne]
    rw [hdiag, hsuper]
    by_cases hab : a = b
    · subst hab
      have h1 : M a a = 1 / (1 - lam) := by
        simp only [M, Matrix.of_apply, le_rfl, ↓reduceIte, Nat.sub_self, zero_add, pow_one]
      have h2 : (if h : (a : ℕ) + 1 < d then -M ⟨(a : ℕ) + 1, h⟩ a else 0) = 0 := by
        split_ifs with hlt
        · simp only [M, Matrix.of_apply]
          split_ifs with h_le
          · exfalso; omega
          · simp
        · rfl
      rw [h1, h2, add_zero, Matrix.one_apply_eq, mul_one_div_cancel h1lam]
    · rw [Matrix.one_apply_ne hab]
      by_cases hlt : (a : ℕ) < b
      · have ha1_lt : (a : ℕ) + 1 < d := lt_of_le_of_lt hlt b.isLt
        split_ifs
        have hMa : M a b = 1 / (1 - lam) ^ ((b : ℕ) - a + 1) := by
          simp only [M, Matrix.of_apply]
          split_ifs with h_le
          · rfl
          · omega
        have hMa1 : M ⟨(a : ℕ) + 1, ha1_lt⟩ b = 1 / (1 - lam) ^ ((b : ℕ) - (a + 1) + 1) := by
          simp only [M, Matrix.of_apply]
          split_ifs with h_le
          · rfl
          · exfalso; omega
        rw [hMa, hMa1]
        have hexp : (b : ℕ) - a + 1 = ((b : ℕ) - (a + 1) + 1) + 1 := by omega
        rw [hexp, pow_succ']
        have hpow_ne : (1 - lam) ^ ((b : ℕ) - (a + 1) + 1) ≠ 0 := pow_ne_zero _ h1lam
        field_simp [h1lam, hpow_ne]
        ring
      · have hgt : (b : ℕ) < a := by
          have : (a : ℕ) ≠ b := fun h ↦ hab (Fin.ext h)
          omega
        have hMa : M a b = 0 := by
          simp only [M, Matrix.of_apply]
          split_ifs with h_le
          · omega
          · rfl
        have hsuper0 : (if h : (a : ℕ) + 1 < d then -M ⟨(a : ℕ) + 1, h⟩ b else 0) = 0 := by
          split_ifs with hlt2
          · simp only [M, Matrix.of_apply]
            split_ifs with h_le
            · exfalso; omega
            · simp
          · rfl
        rw [hMa, hsuper0, mul_zero, add_zero]
  have hinv := Matrix.inv_eq_right_inv hprod
  rw [hinv]
  rfl

private theorem abelSummable_upperJordanBlock_neumann_of_mem (d : ℕ) {lam : ℂ}
    (hlam : lam ∈ closedUnitDisc \ {1}) :
    AbelSummable (fun k ↦ (Matrix.upperJordanBlock d lam) ^ k)
      (1 - Matrix.upperJordanBlock d lam)⁻¹ := by
  have hnorm_le : ‖lam‖ ≤ 1 := mem_closedUnitDisc.mp hlam.1
  have hne1 : lam ≠ 1 := hlam.2
  let L : ℝ → Matrix (Fin d) (Fin d) ℂ := fun x ↦ Matrix.of fun i j ↦
    if (i : ℕ) ≤ j then
      (x : ℂ) ^ ((j : ℕ) - i) / (1 - (x : ℂ) * lam) ^ ((j : ℕ) - i + 1)
    else 0
  have hconv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ConvSummable (fun k ↦ ((x ^ k : ℝ) : ℂ) • (Matrix.upperJordanBlock d lam) ^ k) (L x) :=
    fun x hx ↦ by
      have hnorm_xlam : ‖(x : ℂ) * lam‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
        calc x * ‖lam‖ ≤ x * 1 := mul_le_mul_of_nonneg_left hnorm_le hx.1.le
          _ = x := mul_one x
          _ < 1 := hx.2
      have hentry : ∀ i j : Fin d,
          HasSum (fun k : ℕ ↦ ((x ^ k : ℝ) : ℂ) * ((Matrix.upperJordanBlock d lam) ^ k) i j)
            (L x i j) := fun i j ↦ by
        simp_rw [Matrix.upperJordanBlock_pow_apply]
        by_cases hij : (i : ℕ) ≤ j
        · simp only [hij, ↓reduceIte]
          let r : ℕ := (j : ℕ) - i
          have hL_eq : L x i j = (x : ℂ) ^ r / (1 - (x : ℂ) * lam) ^ (r + 1) := by
            simp only [L, Matrix.of_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hij h), r]
          rw [hL_eq]
          have hnegbin := hasSum_choose_mul_geometric_of_norm_lt_one r hnorm_xlam
          have hmul := hnegbin.mul_left ((x : ℂ) ^ r)
          have hshift : HasSum (fun n : ℕ ↦
              ((x ^ (n + r) : ℝ) : ℂ) * (↑((n + r).choose r) * lam ^ ((n + r) - r)))
              ((x : ℂ) ^ r / (1 - (x : ℂ) * lam) ^ (r + 1)) := by
            rw [mul_one_div] at hmul
            refine hmul.congr_fun fun n ↦ ?_
            rw [Nat.add_sub_cancel, mul_pow]
            push_cast
            ring
          have hsum_zero :
              ∑ k ∈ Finset.range r,
                ((x ^ k : ℝ) : ℂ) * (↑(k.choose r) * lam ^ (k - r)) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hkr : k < r := Finset.mem_range.mp hk
            rw [Nat.choose_eq_zero_of_lt hkr]
            simp
          have hgoal : HasSum (fun n : ℕ ↦
              ((x ^ (n + r) : ℝ) : ℂ) * (↑((n + r).choose r) * lam ^ ((n + r) - r)))
              ((x : ℂ) ^ r / (1 - (x : ℂ) * lam) ^ (r + 1) -
                ∑ k ∈ Finset.range r,
                  ((x ^ k : ℝ) : ℂ) * (↑(k.choose r) * lam ^ (k - r))) := by
            rw [hsum_zero, sub_zero]
            exact hshift
          exact (hasSum_nat_add_iff' r).mp hgoal
        · simp only [hij, ↓reduceIte, mul_zero, L, Matrix.of_apply]
          exact hasSum_zero
      have hmat_hasSum : HasSum
          (fun k : ℕ ↦ ((x ^ k : ℝ) : ℂ) • (Matrix.upperJordanBlock d lam) ^ k) (L x) := by
        have hdecomp : (fun k : ℕ ↦ ((x ^ k : ℝ) : ℂ) • (Matrix.upperJordanBlock d lam) ^ k) =
            fun k ↦ ∑ i : Fin d, ∑ j : Fin d,
              (((x ^ k : ℝ) : ℂ) * ((Matrix.upperJordanBlock d lam) ^ k) i j) •
                Matrix.single i j (1 : ℂ) := by
          ext k a b
          rw [matrix_eq_sum_single (((x ^ k : ℝ) : ℂ) • (Matrix.upperJordanBlock d lam) ^ k)]
          rfl
        rw [hdecomp, matrix_eq_sum_single (L x)]
        exact hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ (hentry i j).smul_const _
      exact ConvSummable.of_hasSum hmat_hasSum
  rw [abelSummable_iff]
  refine ⟨fun x hx ↦ ⟨L x, hconv x hx⟩, ?_⟩
  have hL_lim : Tendsto L (𝓝[<] (1 : ℝ)) (𝓝 (1 - Matrix.upperJordanBlock d lam)⁻¹) := by
    have hL_decomp : L = fun x : ℝ ↦
        ∑ i : Fin d, ∑ j : Fin d, L x i j • Matrix.single i j (1 : ℂ) :=
      funext fun x ↦ matrix_eq_sum_single (L x)
    have hinv_decomp : (1 - Matrix.upperJordanBlock d lam)⁻¹ =
        ∑ i : Fin d, ∑ j : Fin d,
          ((1 - Matrix.upperJordanBlock d lam)⁻¹ i j) • Matrix.single i j (1 : ℂ) :=
      matrix_eq_sum_single _
    rw [hL_decomp, hinv_decomp]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    refine Tendsto.smul_const ?_ _
    rw [inv_one_sub_upperJordanBlock_apply d hne1 i j]
    by_cases hij : (i : ℕ) ≤ j
    · simp only [L, Matrix.of_apply, hij, ↓reduceIte]
      let r : ℕ := (j : ℕ) - i
      have hden_ne : (1 - (1 : ℂ) * lam) ^ (r + 1) ≠ 0 := by
        simpa using pow_ne_zero (r + 1) (sub_ne_zero.mpr hne1.symm)
      have hcont : ContinuousAt
          (fun x : ℝ ↦ (x : ℂ) ^ r / (1 - (x : ℂ) * lam) ^ (r + 1)) 1 :=
        ((Complex.continuous_ofReal.continuousAt.pow r).div
          (((continuousAt_const.sub
            (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).pow (r + 1)))
          (by simpa using hden_ne))
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
      simpa [r] using ht
    · simp only [L, Matrix.of_apply, hij, ↓reduceIte]
      exact tendsto_const_nhds
  refine hL_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT] with x hx
  exact (hconv x hx).convSum_eq.symm

/-- **Lemma 4.6 (repaired)**: for `d ≥ 1` and `lam : ℂ`, the Neumann series of the Jordan block
`J_lam` is Abel-summable to `(I - J_lam)⁻¹` if and only if `lam ∈ closedUnitDisc \ {1}`.
(Repairs the `k = 1` lower index typo in the source paper.) -/
theorem abelSummable_upperJordanBlock_neumann_iff {d : ℕ} (hd : 1 ≤ d) (lam : ℂ) :
    AbelSummable (fun k ↦ (Matrix.upperJordanBlock d lam) ^ k)
      (1 - Matrix.upperJordanBlock d lam)⁻¹ ↔
      lam ∈ closedUnitDisc \ {1} := by
  constructor
  · intro hA
    have hspec := spectrum_subset_of_abelSummable_pow hA
    have hmem : lam ∈ spectrum ℂ (Matrix.upperJordanBlock d lam) := by
      rw [mem_spectrum_iff_hasEigenvalue, Module.End.hasEigenvalue_iff,
        Module.End.eigenspace_def]
      have hsub : (Matrix.upperJordanBlock d lam).mulVecLin - lam • 1 =
          (Matrix.upperJordanBlock d lam -
            algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) lam).mulVecLin := by
        ext v i
        simp [Algebra.algebraMap_eq_smul_one]
      rw [hsub]
      intro hbot
      have hpow1 := Matrix.finrank_ker_upperJordanBlock_sub_pow d lam lam 1
      rw [pow_one] at hpow1
      simp only [↓reduceIte] at hpow1
      rw [hbot, finrank_bot] at hpow1
      omega
    exact hspec hmem
  · exact abelSummable_upperJordanBlock_neumann_of_mem d

/-! ### Section 4.1: Corollary 4.7 (Abel Summability of Matrix Neumann Series) -/

private theorem conj_units_pow {d : ℕ} (P : (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (A B : Matrix (Fin d) (Fin d) ℂ) (hsim : P.val * A * P.inv = B) (k : ℕ) :
    P.val * A ^ k * P.inv = B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc P.val * A ^ (k + 1) * P.inv
        = (P.val * A ^ k * P.inv) * (P.val * A * P.inv) := by
            simp only [pow_succ, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc P.inv, P.inv_val, Matrix.one_mul]
      _ = B ^ (k + 1) := by rw [ih, hsim, pow_succ]

private theorem inv_conj_units {d : ℕ} (P : (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (A B : Matrix (Fin d) (Fin d) ℂ) (hsim : P.val * A * P.inv = B) :
    P.inv * B * P.val = A := by
  calc P.inv * B * P.val = P.inv * (P.val * A * P.inv) * P.val := by rw [← hsim]
    _ = (P.inv * P.val) * A * (P.inv * P.val) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [P.inv_val, Matrix.one_mul, Matrix.mul_one]

/-- **Corollary 4.7 (Abel summability of matrix Neumann series)**:
`∑_{k=0}^∞ X^k =_A (I - X)⁻¹` if and only if `spectrum ℂ X ⊆ closedUnitDisc \ {1}`. -/
theorem abelSummable_neumann_iff {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    AbelSummable (fun k ↦ X ^ k) (1 - X)⁻¹ ↔ spectrum ℂ X ⊆ closedUnitDisc \ {1} := by
  constructor
  · exact spectrum_subset_of_abelSummable_pow
  · intro hspec
    obtain ⟨p, r, μ, hsum, hpos, hsim_rel⟩ := Matrix.exists_isSimilar_jordanNormalMatrix X
    obtain ⟨P, hsim⟩ := Matrix.isSimilar_iff.mp hsim_rel
    let J := Matrix.jordanNormalMatrix r μ hsum
    have hμ_mem : ∀ i : Fin p, μ i ∈ spectrum ℂ X := fun i ↦ by
      have heigJ : Module.End.HasEigenvalue J.mulVecLin (μ i) :=
        (Matrix.hasEigenvalue_jordanNormalMatrix_iff r μ hsum hpos (μ i)).mpr ⟨i, rfl⟩
      exact (mem_spectrum_iff_hasEigenvalue X (μ i)).mpr
        ((hsim_rel.hasEigenvalue_iff (μ i)).mpr heigJ)
    have hblock_abel : ∀ i : Fin p,
        AbelSummable (fun k ↦ (Matrix.upperJordanBlock (r i) (μ i)) ^ k)
          (1 - Matrix.upperJordanBlock (r i) (μ i))⁻¹ := fun i ↦
      abelSummable_upperJordanBlock_neumann_of_mem (r i) (hspec (hμ_mem i))
    have hJ_unit_blocks :
        ∀ i : Fin p, IsUnit (1 - Matrix.upperJordanBlock (r i) (μ i)) := fun i ↦ by
      rw [Matrix.isUnit_iff_isUnit_det]
      have htri_one : (1 : Matrix (Fin (r i)) (Fin (r i)) ℂ).IsUpperTriangular :=
        fun _ _ h ↦ Matrix.one_apply_ne h.ne'
      have htri : (1 - Matrix.upperJordanBlock (r i) (μ i)).IsUpperTriangular :=
        htri_one.sub (Matrix.upperJordanBlock_isUpperTriangular (r i) (μ i))
      rw [Matrix.det_of_isUpperTriangular htri]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.upperJordanBlock_apply_diag,
        Finset.prod_const, Finset.card_fin]
      have hne : μ i ≠ 1 := (hspec (hμ_mem i)).2
      exact (pow_ne_zero (r i) (sub_ne_zero.mpr hne.symm)).isUnit
    have h1J : 1 - J = Matrix.sigmaBlockDiag r hsum
        (fun i ↦ 1 - Matrix.upperJordanBlock (r i) (μ i)) := by
      dsimp only [J]
      rw [Matrix.jordanNormalMatrix_def, ← Matrix.sigmaBlockDiag_one r hsum,
        ← Matrix.sigmaBlockDiag_sub]
      rfl
    have hprod1 : (fun i : Fin p ↦ (1 - Matrix.upperJordanBlock (r i) (μ i)) *
        (1 - Matrix.upperJordanBlock (r i) (μ i))⁻¹) = 1 := by
      ext i a b
      rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hJ_unit_blocks i))]
      rfl
    have hJ_inv : (1 - J)⁻¹ = Matrix.sigmaBlockDiag r hsum
        (fun i ↦ (1 - Matrix.upperJordanBlock (r i) (μ i))⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [h1J, ← Matrix.sigmaBlockDiag_mul, hprod1, Matrix.sigmaBlockDiag_one]
    have hsim' : P⁻¹.val * J * P⁻¹.inv = X := inv_conj_units P X J hsim
    have hX : X = P.inv * J * P.val := hsim'.symm
    have hX_inv : (1 - X)⁻¹ = P.inv * (1 - J)⁻¹ * P.val := by
      refine Matrix.inv_eq_right_inv ?_
      have h1X : 1 - X = P.inv * (1 - J) * P.val := by
        calc 1 - X = P.inv * P.val - P.inv * J * P.val := by rw [P.inv_val, hX]
          _ = P.inv * (1 - J) * P.val := by rw [mul_sub, sub_mul, Matrix.mul_one]
      have h1J_unit : IsUnit (1 - J) := by
        rw [h1J]
        exact IsUnit.of_mul_eq_one (Matrix.sigmaBlockDiag r hsum
          (fun i ↦ (1 - Matrix.upperJordanBlock (r i) (μ i))⁻¹)) (by
          rw [← Matrix.sigmaBlockDiag_mul, hprod1, Matrix.sigmaBlockDiag_one])
      calc (1 - X) * (P.inv * (1 - J)⁻¹ * P.val)
          = P.inv * ((1 - J) * (P.val * P.inv) * (1 - J)⁻¹) * P.val := by
              rw [h1X]; simp only [Matrix.mul_assoc]
        _ = P.inv * ((1 - J) * (1 - J)⁻¹) * P.val := by simp [Matrix.mul_assoc]
        _ = P.inv * 1 * P.val := by
              rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1J_unit)]
        _ = 1 := by simp
    have hcont_σ : Continuous (Matrix.sigmaBlockDiag (R := ℂ) r hsum) :=
      let L : ((i : Fin p) → Matrix (Fin (r i)) (Fin (r i)) ℂ) →ₗ[ℂ]
          Matrix (Fin d) (Fin d) ℂ :=
        { toFun := Matrix.sigmaBlockDiag r hsum
          map_add' := fun _ _ ↦ Matrix.sigmaBlockDiag_add r hsum _ _
          map_smul' := fun c _ ↦ Matrix.sigmaBlockDiag_smul r hsum c _ }
      L.continuous_of_finiteDimensional
    have hcont_conj : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ P.inv * M * P.val) :=
      (continuous_const.mul continuous_id).mul continuous_const
    let blockSum : ℝ → ∀ i : Fin p, Matrix (Fin (r i)) (Fin (r i)) ℂ := fun x i ↦
      convSum (fun k ↦ ((x ^ k : ℝ) : ℂ) • (Matrix.upperJordanBlock (r i) (μ i)) ^ k)
    have hX_pow : ∀ k : ℕ, X ^ k = P.inv * J ^ k * P.val := fun k ↦
      (conj_units_pow P⁻¹ J X hsim' k).symm
    have hJ_pow : ∀ k : ℕ, J ^ k = Matrix.sigmaBlockDiag r hsum
        (fun i ↦ (Matrix.upperJordanBlock (r i) (μ i)) ^ k) := fun k ↦ by
      dsimp only [J]
      rw [Matrix.jordanNormalMatrix_def, ← Matrix.sigmaBlockDiag_pow]
    have hconv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        ConvSummable (fun k ↦ ((x ^ k : ℝ) : ℂ) • X ^ k)
          (P.inv * Matrix.sigmaBlockDiag r hsum (blockSum x) * P.val) := fun x hx ↦ by
      rw [convSummable_iff]
      have hblock_lim : Tendsto
          (fun n : ℕ ↦ fun i : Fin p ↦
            partialSum (fun k ↦ ((x ^ k : ℝ) : ℂ) • (Matrix.upperJordanBlock (r i) (μ i)) ^ k) n)
          atTop (𝓝 (blockSum x)) := by
        refine tendsto_pi_nhds.mpr fun i ↦ ?_
        obtain ⟨Li, hLi⟩ := (abelSummable_iff.mp (hblock_abel i)).1 x hx
        have hLi_eq : blockSum x i = Li := hLi.convSum_eq
        dsimp [blockSum] at hLi_eq ⊢
        rw [hLi_eq]
        exact convSummable_iff.mp hLi
      have hlim := (hcont_conj.comp hcont_σ).continuousAt.tendsto.comp hblock_lim
      refine hlim.congr fun n ↦ ?_
      simp only [Function.comp_def, partialSum_def]
      have hps_diag :
          ∑ k ∈ Finset.range (n + 1), ((x ^ k : ℝ) : ℂ) • J ^ k =
            Matrix.sigmaBlockDiag r hsum (fun i ↦
              ∑ k ∈ Finset.range (n + 1),
                ((x ^ k : ℝ) : ℂ) • (Matrix.upperJordanBlock (r i) (μ i)) ^ k) := by
        let φ := Matrix.sigmaBlockDiagAlgHom (R := ℂ) r hsum
        have hJ_φ : J = φ (fun i ↦ Matrix.upperJordanBlock (r i) (μ i)) := by
          dsimp [J, φ]
          exact Matrix.jordanNormalMatrix_def r μ hsum
        rw [hJ_φ]
        change ∑ k ∈ Finset.range (n + 1), ((x ^ k : ℝ) : ℂ) •
            φ (fun i ↦ Matrix.upperJordanBlock (r i) (μ i)) ^ k =
          φ (fun i ↦ ∑ k ∈ Finset.range (n + 1),
            ((x ^ k : ℝ) : ℂ) • (Matrix.upperJordanBlock (r i) (μ i)) ^ k)
        simp_rw [← map_pow, ← map_smul, ← map_sum]
        congr 1
        ext i
        simp
      calc P.inv * Matrix.sigmaBlockDiag r hsum (fun i ↦
            ∑ k ∈ Finset.range (n + 1),
              ((x ^ k : ℝ) : ℂ) • (Matrix.upperJordanBlock (r i) (μ i)) ^ k) * P.val
          = P.inv * (∑ k ∈ Finset.range (n + 1), ((x ^ k : ℝ) : ℂ) • J ^ k) * P.val := by
              rw [hps_diag]
        _ = ∑ k ∈ Finset.range (n + 1), ((x ^ k : ℝ) : ℂ) • (P.inv * J ^ k * P.val) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = ∑ k ∈ Finset.range (n + 1), ((x ^ k : ℝ) : ℂ) • X ^ k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hX_pow k]
    rw [abelSummable_iff]
    refine ⟨fun x hx ↦ ⟨_, hconv x hx⟩, ?_⟩
    have hblock_tendsto : Tendsto blockSum (𝓝[<] (1 : ℝ))
        (𝓝 fun i : Fin p ↦ (1 - Matrix.upperJordanBlock (r i) (μ i))⁻¹) :=
      tendsto_pi_nhds.mpr fun i ↦ (abelSummable_iff.mp (hblock_abel i)).2
    have hlim := (hcont_conj.comp hcont_σ).continuousAt.tendsto.comp hblock_tendsto
    dsimp only [Function.comp_def] at hlim
    rw [← hJ_inv, ← hX_inv] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT] with x hx
    exact (hconv x hx).convSum_eq.symm

/-! ### Section 4.2: Regularity of Matrix Lambert Summation (Corollary 4.9) -/

private theorem geom_partialSum_pos {x : ℝ} (hx0 : 0 < x) {k : ℕ} (hk : 0 < k) :
    0 < ∑ j ∈ Finset.range k, x ^ j := by
  have hk_ne : k ≠ 0 := hk.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  rw [Finset.sum_range_succ']
  have h1 : 0 < (x ^ 0 : ℝ) := by simp
  have h2 : 0 ≤ ∑ j ∈ Finset.range m, x ^ (j + 1) :=
    Finset.sum_nonneg fun j _ ↦ pow_nonneg hx0.le _
  linarith

private theorem lambertWeight_eq_div_geomSum {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ≠ 1) :
    lambertWeight k x = (k : ℝ) * x ^ k / ∑ j ∈ Finset.range k, x ^ j := by
  rw [lambertWeight_pos hk]
  have hgeom : (∑ j ∈ Finset.range k, x ^ j) * (1 - x) = 1 - x ^ k := by
    rw [← neg_neg (1 - x), neg_sub, mul_neg, geom_sum_mul, neg_sub]
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [← hgeom]
  field_simp [h1x]

private theorem lambertWeight_nonneg {k : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ lambertWeight k x := by
  cases k with
  | zero =>
    rw [lambertWeight_zero]
    exact zero_le_one
  | succ k =>
    rw [lambertWeight_pos (Nat.succ_pos k)]
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1.le
    have h1xk : 0 ≤ 1 - x ^ (k + 1) := sub_nonneg.mpr (pow_le_one₀ hx0 hx1.le)
    positivity

private theorem lambertWeight_one (x : ℝ) (hx : x ≠ 1) : lambertWeight 1 x = x := by
  rw [lambertWeight_eq_div_geomSum one_pos hx]
  simp

private theorem lambertWeight_antitone {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    lambertWeight (k + 1) x ≤ lambertWeight k x := by
  rw [lambertWeight_eq_div_geomSum (by omega : 0 < k + 1) hx1.ne,
    lambertWeight_eq_div_geomSum (by omega : 0 < k) hx1.ne]
  let G : ℝ := ∑ j ∈ Finset.range k, x ^ j
  have hG_pos : 0 < G := geom_partialSum_pos hx0 hk
  have hG_succ : ∑ j ∈ Finset.range (k + 1), x ^ j = 1 + x * G := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', ← Finset.mul_sum]
    dsimp [G]
    ring
  have hG_succ_pos : 0 < 1 + x * G := by positivity
  rw [hG_succ, div_le_div_iff₀ hG_succ_pos hG_pos]
  have hbound : x * G ≤ (k : ℝ) := by
    dsimp [G]
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range k, x * x ^ j
        ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          rw [← pow_succ']
          exact pow_le_one₀ hx0.le hx1.le
      _ = k := by simp
  have hx_nn : 0 ≤ x ^ k := pow_nonneg hx0.le k
  have hdiff : ((k : ℝ) * x ^ k) * (1 + x * G) - (((k + 1 : ℕ) : ℝ) * x ^ (k + 1)) * G =
      x ^ k * ((k : ℝ) - x * G) := by
    rw [pow_succ', Nat.cast_add_one]
    ring
  have hnonneg : 0 ≤ x ^ k * ((k : ℝ) - x * G) := mul_nonneg hx_nn (sub_nonneg.mpr hbound)
  linarith

private theorem lambertWeight_le_one {k : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    lambertWeight k x ≤ 1 := by
  induction k with
  | zero =>
    rw [lambertWeight_zero]
  | succ k ih =>
    cases k with
    | zero =>
      rw [Nat.zero_add, lambertWeight_one x hx1.ne]
      exact hx1.le
    | succ k =>
      exact (lambertWeight_antitone hx0 hx1 (Nat.succ_pos k)).trans ih

private theorem lambertWeight_continuousOn_Ioo (k : ℕ) :
    ContinuousOn (lambertWeight k) (Set.Ioo (0 : ℝ) 1) := by
  cases k with
  | zero =>
    have heq : Set.EqOn (lambertWeight 0) (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
      fun x _ ↦ lambertWeight_zero x
    exact continuousOn_const.congr heq
  | succ k =>
    have heq : Set.EqOn (lambertWeight (k + 1))
        (fun x : ℝ ↦ ((k + 1 : ℕ) : ℝ) * x ^ (k + 1) / ∑ j ∈ Finset.range (k + 1), x ^ j)
        (Set.Ioo (0 : ℝ) 1) := fun x hx ↦
      lambertWeight_eq_div_geomSum (Nat.succ_pos k) hx.2.ne
    refine ContinuousOn.congr ?_ heq
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
    exact (geom_partialSum_pos hx.1 (Nat.succ_pos k)).ne'

private theorem lambertWeight_tendsto_one (k : ℕ) :
    Tendsto (lambertWeight k) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  cases k with
  | zero =>
    have heq : lambertWeight 0 = fun _ ↦ (1 : ℝ) := funext lambertWeight_zero
    rw [heq]
    exact tendsto_const_nhds
  | succ k =>
    have hcont : ContinuousAt
        (fun x : ℝ ↦ ((k + 1 : ℕ) : ℝ) * x ^ (k + 1) / ∑ j ∈ Finset.range (k + 1), x ^ j) 1 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simp [Nat.cast_add_one_ne_zero]
    have ht : Tendsto
        (fun x : ℝ ↦ ((k + 1 : ℕ) : ℝ) * x ^ (k + 1) / ∑ j ∈ Finset.range (k + 1), x ^ j)
        (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have h1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
      have heval : ((k + 1 : ℕ) : ℝ) * (1 : ℝ) ^ (k + 1) /
          ∑ j ∈ Finset.range (k + 1), (1 : ℝ) ^ j = 1 := by
        have hne : (k + 1 : ℝ) ≠ 0 := by positivity
        simp [div_self hne]
      simpa only [heval] using h1
    refine ht.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds one_pos), self_mem_nhdsWithin] with x _ hx1
    exact (lambertWeight_eq_div_geomSum (Nat.succ_pos k) (ne_of_lt hx1)).symm

private theorem l2_opNorm_real_smul_one_le {d : ℕ} (r : ℝ) :
    ‖((r : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ |r| := by
  have h1_le : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg r) h1_le

private noncomputable def lambertWeightBCF (d : ℕ) (w : ℕ → ℝ → ℝ)
    (hw_cont : ∀ k, ContinuousOn (w k) (Set.Ioo (0 : ℝ) 1))
    (hw_nn : ∀ k, ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w k x)
    (hw_le1 : ∀ k, ∀ x ∈ Set.Ioo (0 : ℝ) 1, w k x ≤ 1)
    (k : ℕ) : BoundedContinuousFunction (Set.Ioo (0 : ℝ) 1) (Matrix (Fin d) (Fin d) ℂ) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Set.Ioo (0 : ℝ) 1 ↦ ((w k x.1 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    ((Complex.continuous_ofReal.comp
      (continuousOn_iff_continuous_domRestrict.mp (hw_cont k))).smul continuous_const)
    1 fun x ↦ by
      calc ‖((w k x.1 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)‖
          ≤ |w k x.1| := l2_opNorm_real_smul_one_le (w k x.1)
        _ = w k x.1 := abs_of_nonneg (hw_nn k x.1 x.2)
        _ ≤ 1 := hw_le1 k x.1 x.2

private theorem lambertWeightBCF_regularity {d : ℕ} (w : ℕ → ℝ → ℝ)
    (hw_cont : ∀ k, ContinuousOn (w k) (Set.Ioo (0 : ℝ) 1))
    (hw_nn : ∀ k, ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w k x)
    (hw_le1 : ∀ k, ∀ x ∈ Set.Ioo (0 : ℝ) 1, w k x ≤ 1)
    (hw_anti : ∀ k, ∀ x ∈ Set.Ioo (0 : ℝ) 1, w (k + 1) x ≤ w k x)
    (hw_lim : ∀ k, Tendsto (w k) (𝓝[<] (1 : ℝ)) (𝓝 1))
    {B : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hB : ConvSummable B S) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∃ L, ConvSummable (fun k ↦ ((w k x : ℝ) : ℂ) • B k) L) ∧
    Tendsto (fun x : ℝ ↦ convSum (fun k ↦ ((w k x : ℝ) : ℂ) • B k)) (𝓝[<] (1 : ℝ)) (𝓝 S) := by
  let Ω : Set ℝ := Set.Ioo (0 : ℝ) 1
  let D : ℕ → BoundedContinuousFunction Ω (Matrix (Fin d) (Fin d) ℂ) :=
    lambertWeightBCF d w hw_cont hw_nn hw_le1
  have hD_apply : ∀ k (x : Ω), D k x =
      ((w k x.1 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := fun _ _ ↦ rfl
  have h1 : ∃ η₀ > 0, ∀ x : Ω, ‖D 0 x‖ ≤ η₀ := ⟨1, one_pos, fun x ↦ by
    rw [hD_apply]
    calc ‖((w 0 x.1 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)‖
        ≤ |w 0 x.1| := l2_opNorm_real_smul_one_le (w 0 x.1)
      _ = w 0 x.1 := abs_of_nonneg (hw_nn 0 x.1 x.2)
      _ ≤ 1 := hw_le1 0 x.1 x.2⟩
  have h2 : ∀ k, Tendsto (fun x : Ω ↦ D k x)
      (Filter.comap Subtype.val (𝓝[Ω] (1 : ℝ))) (𝓝 1) := fun k ↦ by
    rw [nhdsWithin_Ioo_eq_nhdsLT]
    have hmat_lim : Tendsto
        (fun t : ℝ ↦ ((w k t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
        (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have h0 := ((Complex.continuous_ofReal.tendsto 1).comp (hw_lim k)).smul_const
        (1 : Matrix (Fin d) (Fin d) ℂ)
      simpa using h0
    exact hmat_lim.comp tendsto_comap
  have h3 : ∃ η₁ > 0, ∀ x : Ω,
      Summable (fun k ↦ ‖D k x - D (k + 1) x‖) ∧ ∑' k, ‖D k x - D (k + 1) x‖ < η₁ := by
    refine ⟨2, by norm_num, fun x ↦ ?_⟩
    have hbd : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖D k x - D (k + 1) x‖ ≤ 1 := fun N ↦ by
      have hterm : ∀ k : ℕ, ‖D k x - D (k + 1) x‖ ≤ w k x.1 - w (k + 1) x.1 := fun k ↦ by
        rw [hD_apply, hD_apply, ← sub_smul, ← Complex.ofReal_sub]
        calc ‖((w k x.1 - w (k + 1) x.1 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)‖
            ≤ |w k x.1 - w (k + 1) x.1| := l2_opNorm_real_smul_one_le _
          _ = w k x.1 - w (k + 1) x.1 :=
              abs_of_nonneg (sub_nonneg.mpr (hw_anti k x.1 x.2))
      calc ∑ k ∈ Finset.range N, ‖D k x - D (k + 1) x‖
          ≤ ∑ k ∈ Finset.range N, (w k x.1 - w (k + 1) x.1) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = w 0 x.1 - w N x.1 := Finset.sum_range_sub' (fun k ↦ w k x.1) N
        _ ≤ 1 - 0 := sub_le_sub (hw_le1 0 x.1 x.2) (hw_nn N x.1 x.2)
        _ = 1 := sub_zero 1
    have hsumm : Summable (fun k ↦ ‖D k x - D (k + 1) x‖) :=
      summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hbd
    have htsum : ∑' k, ‖D k x - D (k + 1) x‖ ≤ 1 :=
      Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) hbd
    exact ⟨hsumm, htsum.trans_lt (by norm_num)⟩
  have hl : 𝓝[Ω] (1 : ℝ) ≤ 𝓟 Ω := inf_le_right
  have hl_ne : (𝓝[Ω] (1 : ℝ)).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT]
    infer_instance
  obtain ⟨_, hconv, F, hF_eq, hF_lim⟩ := functional_summation_regular hl hl_ne D h1 h2 h3 hB
  have hterm : ∀ (x : Ω) (k : ℕ), D k x * B k = ((w k x.1 : ℝ) : ℂ) • B k := fun x k ↦ by
    rw [hD_apply, smul_mul_assoc, Matrix.one_mul]
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · obtain ⟨L, hL⟩ := hconv ⟨x, hx⟩
    exact ⟨L, by simpa only [hterm ⟨x, hx⟩] using hL⟩
  · have hrng : Set.range (Subtype.val : Ω → ℝ) = Ω := Subtype.range_coe
    have hmap : Filter.map (Subtype.val : Ω → ℝ) (Filter.comap Subtype.val (𝓝[Ω] (1 : ℝ))) =
        𝓝[Ω] (1 : ℝ) := by
      refine Filter.map_comap_of_mem ?_
      rw [hrng]
      exact self_mem_nhdsWithin
    have hF_eq' : ∀ x : Ω, F x = convSum (fun k ↦ ((w k x.1 : ℝ) : ℂ) • B k) := fun x ↦ by
      have h1_eq : F x = convSum (fun k ↦ D k x * B k) := hF_eq x
      simp_rw [h1_eq, hterm x]
    have hlim_comap : Tendsto
        (fun x : Ω ↦ convSum (fun k ↦ ((w k x.1 : ℝ) : ℂ) • B k))
        (Filter.comap Subtype.val (𝓝[Ω] (1 : ℝ))) (𝓝 S) :=
      hF_lim.congr hF_eq'
    rw [← nhdsWithin_Ioo_eq_nhdsLT, ← hmap, Filter.tendsto_map'_iff]
    exact hlim_comap

private theorem sum_range_shift_one {E : Type*} [AddCommMonoid E] (f : ℕ → E) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), f (k + 1) = ∑ k ∈ Finset.Icc 1 (n + 1), f k := by
  rw [← Nat.Ico_zero_eq_range]
  have hbi := Finset.sum_Ico_add' f 0 (n + 1) 1
  have hIco : Finset.Ico (0 + 1) (n + 1 + 1) = Finset.Icc 1 (n + 1) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hIco] at hbi
  exact hbi

/-- **Corollary 4.9 (Regularity of matrix Lambert summation, index `k ≥ 1`)**:
every series conventionally summable from `k = 1` (`ConvSummableFromOne A S`) is Lambert-summable
(`LambertSummable A S`) to the same sum `S`. -/
theorem lambertSummable_of_convSummableFromOne {d : ℕ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hA : ConvSummableFromOne A S) :
    LambertSummable A S := by
  let w : ℕ → ℝ → ℝ := fun k ↦ lambertWeight (k + 1)
  let B : ℕ → Matrix (Fin d) (Fin d) ℂ := fun k ↦ A (k + 1)
  have hB : ConvSummable B S := by
    rw [convSummable_iff]
    rw [convSummableFromOne_iff] at hA
    have hshift := hA.comp (tendsto_add_atTop_nat 1)
    refine hshift.congr fun n ↦ ?_
    rw [Function.comp_def, partialSum_def]
    exact (sum_range_shift_one A n).symm
  obtain ⟨hconv, hlim⟩ := lambertWeightBCF_regularity (d := d) w
    (fun k ↦ lambertWeight_continuousOn_Ioo (k + 1))
    (fun k x hx ↦ lambertWeight_nonneg hx.1.le hx.2)
    (fun k x hx ↦ lambertWeight_le_one hx.1 hx.2)
    (fun k x hx ↦ lambertWeight_antitone hx.1 hx.2 (Nat.succ_pos k))
    (fun k ↦ lambertWeight_tendsto_one (k + 1))
    hB
  have hconv_iff : ∀ (x : ℝ) (L : Matrix (Fin d) (Fin d) ℂ),
      ConvSummable (fun k ↦ ((w k x : ℝ) : ℂ) • B k) L →
      ConvSummableFromOne (fun k ↦ ((lambertWeight k x : ℝ) : ℂ) • A k) L := fun x L hL ↦ by
    rw [convSummableFromOne_iff, ← tendsto_add_atTop_iff_nat 1]
    rw [convSummable_iff] at hL
    refine hL.congr fun n ↦ ?_
    rw [partialSum_def]
    exact sum_range_shift_one (fun k ↦ ((lambertWeight k x : ℝ) : ℂ) • A k) n
  rw [lambertSummable_iff]
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · obtain ⟨L, hL⟩ := hconv x hx
    exact ⟨L, hconv_iff x L hL⟩
  · refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT] with x hx
    obtain ⟨L, hL⟩ := hconv x hx
    rw [hL.convSum_eq, (hconv_iff x L hL).convSumFromOne_eq]

/-- **Corollary 4.9 (Regularity of matrix Lambert summation, index `k ≥ 0`)**:
every conventionally summable series `ConvSummable A S` is Lambert-summable from `k = 0`
(`LambertSummableZero A S`) to the same sum `S`. -/
theorem lambertSummableZero_of_convSummable {d : ℕ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hA : ConvSummable A S) :
    LambertSummableZero A S := by
  have hw_anti : ∀ k, ∀ x ∈ Set.Ioo (0 : ℝ) 1, lambertWeight (k + 1) x ≤ lambertWeight k x :=
    fun k x hx ↦ by
      cases k with
      | zero =>
        rw [lambertWeight_zero, Nat.zero_add, lambertWeight_one x hx.2.ne]
        exact hx.2.le
      | succ k =>
        exact lambertWeight_antitone hx.1 hx.2 (Nat.succ_pos k)
  rw [lambertSummableZero_iff]
  exact lambertWeightBCF_regularity (d := d) lambertWeight
    lambertWeight_continuousOn_Ioo
    (fun k x hx ↦ lambertWeight_nonneg hx.1.le hx.2)
    (fun k x hx ↦ lambertWeight_le_one hx.1 hx.2)
    hw_anti
    lambertWeight_tendsto_one
    hA

/-! ### Section 4.1 (Remark): Reduction of Matrix Abel Summation to Abelian Means -/

section AbelianMeanReduction

open scoped ComplexOrder

private theorem exp_smul_one_eq {d : ℕ} (z : ℂ) :
    NormedSpace.exp (z • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      Complex.exp z • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hdiag : z • (1 : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal (fun _ : Fin d ↦ z) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.exp_diagonal]
  ext i j
  by_cases hij : i = j <;> simp [hij, Pi.exp_def, Complex.exp_eq_exp_ℂ]

private theorem mul_exp_neg_nat_smul_one {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (x : ℝ) (k : ℕ) :
    A * NormedSpace.exp ((-(x : ℂ)) • (((k : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))) =
      (((Real.exp (-x)) ^ k : ℝ) : ℂ) • A := by
  have hsmul : (-(x : ℂ)) • (((k : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      ((((k : ℝ) * (-x) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    rw [smul_smul]
    congr 1
    push_cast
    ring
  rw [hsmul, exp_smul_one_eq, ← Complex.ofReal_exp, Real.exp_nat_mul, Matrix.mul_smul,
    Matrix.mul_one]

private theorem mul_exp_neg_succ_smul_one {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (x : ℝ) (k : ℕ) :
    A * NormedSpace.exp
        ((-(x : ℂ)) • ((((k + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))) =
      ((Real.exp (-x) : ℝ) : ℂ) •
        (A * NormedSpace.exp ((-(x : ℂ)) • (((k : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)))) := by
  have hsmul : (-(x : ℂ)) • ((((k + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      (((-x + (k : ℝ) * (-x) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    rw [smul_smul]
    congr 1
    push_cast
    ring
  rw [hsmul, exp_smul_one_eq, ← Complex.ofReal_exp, Real.exp_add, Real.exp_nat_mul,
    Complex.ofReal_mul, Matrix.mul_smul, Matrix.mul_one, mul_exp_neg_nat_smul_one, smul_smul]

private theorem tendsto_exp_neg_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ Real.exp (-x)) (𝓝[>] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousAt (fun x : ℝ ↦ Real.exp (-x)) 0 := by fun_prop
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa using ht
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)

private theorem tendsto_neg_log_nhdsLT_one :
    Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousAt (fun t : ℝ ↦ -Real.log t) 1 :=
      (Real.continuousAt_log one_ne_zero).neg
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
    simpa using ht
  · filter_upwards [Ioo_mem_nhdsLT] with t ht
    have hlt : Real.log t < Real.log 1 := Real.log_lt_log ht.1 ht.2
    rw [Real.log_one] at hlt
    exact neg_pos.mpr hlt

/-- The shifted scalar-multiple identity weight sequence `P_k = (k + 1) I` satisfies
`AbelianMeanWeight` for `d ≥ 1`. -/
theorem abelianMeanWeight_succ {d : ℕ} (hd : 0 < d) :
    AbelianMeanWeight (fun k ↦ (((k + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  rw [abelianMeanWeight_iff]
  refine ⟨?_, fun k ↦ ?_, ?_⟩
  · have h0 : (((0 + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by simp
    rw [h0]
    exact Matrix.PosDef.one
  · have hdiff :
        (((k + 1 + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          (((k + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
      rw [← sub_smul]
      have hc : (((k + 1 + 1 : ℕ) : ℝ) : ℂ) - (((k + 1 : ℕ) : ℝ) : ℂ) = 1 := by
        push_cast
        ring
      rw [hc, one_smul]
    rw [hdiff]
    exact Matrix.PosDef.one
  · have h1_norm : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ = 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num) ?_
      calc (1 : ℝ) = ‖(1 : Fin d → ℂ) ⟨0, hd⟩‖ := by simp
        _ ≤ ‖(1 : Fin d → ℂ)‖ := norm_le_pi_norm (1 : Fin d → ℂ) ⟨0, hd⟩
    have hnorm : (fun k : ℕ ↦
        ‖(((k + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)‖) =
        fun k : ℕ ↦ (k : ℝ) + 1 := by
      ext k
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg (k + 1)),
        h1_norm, mul_one, Nat.cast_add_one]
    rw [hnorm]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- The unshifted weight sequence `P_k = k I` fails `AbelianMeanWeight` for `d ≥ 1` since
`P_0 = 0` is not positive definite. -/
theorem not_abelianMeanWeight_nat {d : ℕ} (hd : 0 < d) :
    ¬ AbelianMeanWeight (fun k ↦ ((k : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  rw [abelianMeanWeight_iff]
  rintro ⟨h0, -⟩
  have hz : (((0 : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = 0 := by simp
  rw [hz] at h0
  let v : Fin d → ℂ := fun _ ↦ 1
  have hv : v ≠ 0 := by
    intro h
    have h0' : v ⟨0, hd⟩ = 0 := congrFun h ⟨0, hd⟩
    simp [v] at h0'
  have hpos := h0.re_dotProduct_pos hv
  simp at hpos

/-- Matrix Abel summability of `∑ A_k` to `S` is equivalent to Abelian-mean summability with
respect to `P_k = k I` under the change of variables `t = e^{-x}`. -/
theorem abelSummable_iff_abelianMeanSummable_nat {d : ℕ}
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (S : Matrix (Fin d) (Fin d) ℂ) :
    AbelSummable A S ↔
      AbelianMeanSummable (fun k ↦ ((k : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) A S := by
  rw [abelSummable_iff, abelianMeanSummable_iff]
  have hterm : ∀ (x : ℝ) (k : ℕ),
      A k * NormedSpace.exp ((-(x : ℂ)) • (((k : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))) =
        (((Real.exp (-x)) ^ k : ℝ) : ℂ) • A k :=
    fun x k ↦ mul_exp_neg_nat_smul_one (A k) x k
  simp_rw [hterm]
  constructor
  · rintro ⟨hconv, hlim⟩
    refine ⟨fun x hx ↦ hconv (Real.exp (-x)) ⟨Real.exp_pos (-x),
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩, ?_⟩
    exact hlim.comp tendsto_exp_neg_nhdsGT_zero
  · rintro ⟨hconv, hlim⟩
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · have hlog_pos : 0 < -Real.log t := by
        have hlt := Real.log_lt_log ht.1 ht.2
        rw [Real.log_one] at hlt
        exact neg_pos.mpr hlt
      simpa [Real.exp_log ht.1] using hconv (-Real.log t) hlog_pos
    · have hcomp := hlim.comp tendsto_neg_log_nhdsLT_one
      refine hcomp.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT] with t ht
      simp only [Function.comp_def, neg_neg, Real.exp_log ht.1]

private theorem abelianMeanSummable_nat_iff_succ {d : ℕ}
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (S : Matrix (Fin d) (Fin d) ℂ) :
    AbelianMeanSummable (fun k ↦ ((k : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) A S ↔
      AbelianMeanSummable
        (fun k ↦ (((k + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) A S := by
  rw [abelianMeanSummable_iff, abelianMeanSummable_iff]
  let B : ℝ → ℕ → Matrix (Fin d) (Fin d) ℂ := fun x k ↦
    A k * NormedSpace.exp ((-(x : ℂ)) • (((k : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)))
  let c : ℝ → ℂ := fun x ↦ ((Real.exp (-x) : ℝ) : ℂ)
  have hsucc : ∀ (x : ℝ) (k : ℕ),
      A k * NormedSpace.exp
          ((-(x : ℂ)) • ((((k + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))) =
        c x • B x k :=
    fun x k ↦ mul_exp_neg_succ_smul_one (A k) x k
  have hc_ne : ∀ x : ℝ, c x ≠ 0 := fun x ↦ Complex.ofReal_ne_zero.mpr (Real.exp_pos (-x)).ne'
  have hconv_iff : ∀ x : ℝ,
      (∃ L, ConvSummable (B x) L) ↔ (∃ L, ConvSummable (fun k ↦ c x • B x k) L) :=
    fun x ↦ ⟨fun ⟨L, hL⟩ ↦ ⟨c x • L, hL.smul (c x)⟩, fun ⟨L, hL⟩ ↦ ⟨(c x)⁻¹ • L, by
      have h := hL.smul (c x)⁻¹
      simpa only [inv_smul_smul₀ (hc_ne x)] using h⟩⟩
  have hsum_eq : ∀ x : ℝ, (∃ L, ConvSummable (B x) L) →
      convSum (fun k ↦ c x • B x k) = c x • convSum (B x) := fun x ⟨L, hL⟩ ↦ by
    rw [hL.convSum_eq, (hL.smul (c x)).convSum_eq]
  have hc_lim : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    have hcont : ContinuousAt c 0 := by fun_prop
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa [c] using ht
  simp_rw [hsucc]
  change (∀ x : ℝ, 0 < x → ∃ L, ConvSummable (B x) L) ∧
      Tendsto (fun x : ℝ ↦ convSum (B x)) (𝓝[>] 0) (𝓝 S) ↔
    (∀ x : ℝ, 0 < x → ∃ L, ConvSummable (fun k ↦ c x • B x k) L) ∧
      Tendsto (fun x : ℝ ↦ convSum (fun k ↦ c x • B x k)) (𝓝[>] 0) (𝓝 S)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx ↦ (hconv_iff x).mp (h1 x hx), ?_⟩
    have hsmul : Tendsto (fun x : ℝ ↦ c x • convSum (B x)) (𝓝[>] 0) (𝓝 ((1 : ℂ) • S)) :=
      hc_lim.smul h2
    rw [one_smul] at hsmul
    refine hsmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hsum_eq x (h1 x hx)).symm
  · rintro ⟨h1, h2⟩
    have h1' : ∀ x : ℝ, 0 < x → ∃ L, ConvSummable (B x) L :=
      fun x hx ↦ (hconv_iff x).mpr (h1 x hx)
    refine ⟨h1', ?_⟩
    have hcinv_lim : Tendsto (fun x : ℝ ↦ (c x)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
      have hcont : ContinuousAt (fun x : ℝ ↦ (c x)⁻¹) 0 :=
        (by fun_prop : ContinuousAt c 0).inv₀ (hc_ne 0)
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      simpa [c] using ht
    have hsmul : Tendsto (fun x : ℝ ↦ (c x)⁻¹ • convSum (fun k ↦ c x • B x k))
        (𝓝[>] 0) (𝓝 ((1 : ℂ) • S)) := hcinv_lim.smul h2
    rw [one_smul] at hsmul
    refine hsmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hsum_eq x (h1' x hx), inv_smul_smul₀ (hc_ne x)]

/-- Matrix Abel summability of `∑ A_k` to `S` is equivalent to Abelian-mean summability with
respect to the valid weight sequence `P_k = (k + 1) I`. -/
theorem abelSummable_iff_abelianMeanSummable_succ {d : ℕ}
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (S : Matrix (Fin d) (Fin d) ℂ) :
    AbelSummable A S ↔
      AbelianMeanSummable
        (fun k ↦ (((k + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) A S :=
  (abelSummable_iff_abelianMeanSummable_nat A S).trans (abelianMeanSummable_nat_iff_succ A S)

end AbelianMeanReduction

end Papers.arxiv_2405_19713
