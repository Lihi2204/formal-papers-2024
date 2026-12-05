module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiong Hu, Xuebing Hao, Baode Li, "Endpoint
   estimates of discrete fractional operators on discrete weighted Lebesgue spaces",
   arXiv:2412.19402, https://arxiv.org/abs/2412.19402. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.DiscreteHarmonic.FractionalOperators
public import PaperLib.Analysis.DiscreteHarmonic.Muckenhoupt
public import PaperLib.Analysis.DiscreteHarmonic.SymmCube
public import PaperLib.Analysis.DiscreteHarmonic.TwoWeightMuckenhoupt
public import Papers.arxiv_2412_19402.Preliminaries

/-!
# Endpoint `A(p, ∞)` Discrete Mean Oscillation and Necessity (`arXiv:2412.19402`, Section 3.2)

This module defines discrete mean oscillation on symmetric intervals $S_{m, N}$ and proves the
necessity direction of Theorem 3.7 of Xiong Hu, Xuebing Hao, and Baode Li, *Endpoint estimates of
discrete fractional operators on discrete weighted Lebesgue spaces* (`arXiv:2412.19402`), under
standard Lean axioms:

- **Discrete mean oscillation** (`discreteMeanOscillation`): interval-averaged oscillation
  $|S_{m,N}|^{-1} \sum_{k \in S_{m,N}} |y(k) - |S_{m,N}|^{-1} \sum_{j \in S_{m,N}} y(j)|$.
- **Theorem 3.7 (necessity)** (`theorem_3_7_weighted_BMO_of_discreteApInfty`):
  for $0 < \alpha < 1$, $p = 1/\alpha$, and $\omega \in \mathcal{A}(p, \infty)(\mathbb{Z})$,
  the discrete Riesz potential `discreteIntRieszPotential α x` satisfies the uniform weighted
  discrete mean oscillation estimate.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace Papers.arxiv_2412_19402

public section

/-! ### 1. Discrete Mean Oscillation -/

/-- The discrete mean oscillation of `y : ℤ → ℝ` over the symmetric interval
`S_{m, N} = [m - N, m + N] ∩ ℤ`:
`|S_{m, N}|⁻¹ ∑_{k ∈ S_{m, N}} |y(k) - |S_{m, N}|⁻¹ ∑_{j ∈ S_{m, N}} y(j)|`. -/
@[expose] noncomputable def discreteMeanOscillation (y : ℤ → ℝ) (m : ℤ) (N : ℕ) : ℝ :=
  (1 / ((discreteSymmInterval m N).card : ℝ)) *
    ∑ k ∈ discreteSymmInterval m N,
      |y k - (1 / ((discreteSymmInterval m N).card : ℝ)) *
        ∑ j ∈ discreteSymmInterval m N, y j|

theorem discreteMeanOscillation_def (y : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    discreteMeanOscillation y m N =
      (1 / ((discreteSymmInterval m N).card : ℝ)) *
        ∑ k ∈ discreteSymmInterval m N,
          |y k - (1 / ((discreteSymmInterval m N).card : ℝ)) *
            ∑ j ∈ discreteSymmInterval m N, y j| := rfl

theorem discreteMeanOscillation_nonneg (y : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    0 ≤ discreteMeanOscillation y m N := by
  rw [discreteMeanOscillation_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

@[simp] theorem discreteMeanOscillation_zero_radius (y : ℤ → ℝ) (m : ℤ) :
    discreteMeanOscillation y m 0 = 0 := by
  simp [discreteMeanOscillation_def]

lemma discreteMeanOscillation_eq_div (y : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    discreteMeanOscillation y m N =
      (∑ k ∈ discreteSymmInterval m N,
        |y k - (∑ j ∈ discreteSymmInterval m N, y j) /
          ((discreteSymmInterval m N).card : ℝ)|) /
        ((discreteSymmInterval m N).card : ℝ) := by
  rw [discreteMeanOscillation_def]
  simp only [one_div_mul_eq_div]

lemma discreteSymmBMOENorm_le_of_meanOscillation_le {y : ℤ → ℝ} {B : ℝ}
    (h : ∀ (m : ℤ) (N : ℕ), discreteMeanOscillation y m N ≤ B) :
    discreteSymmBMOENorm y ≤ ENNReal.ofReal B := by
  rw [discreteSymmBMOENorm_le_iff]
  intro m N
  rw [← discreteMeanOscillation_eq_div]
  exact ENNReal.ofReal_le_ofReal (h m N)

/-! ### 2. Necessity Helpers for Theorem 3.7 (`ω ∈ A(p, ∞) ⇒ Weighted BMO Bound`) -/

private lemma rieszPotential_split_symmInterval_compl {α : ℝ} {x : ℤ → ℝ} {m k : ℤ} {N : ℕ}
    (hk : k ∈ discreteSymmInterval m N)
    (hI : Summable (fun i : ℤ ↦
      if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α))) :
    Summable (fun i : ℤ ↦
      if i ∈ discreteSymmInterval m (2 * N) then (0 : ℝ)
      else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) ∧
    discreteIntRieszPotential α x k =
      (∑ i ∈ (discreteSymmInterval m (2 * N)).erase k,
        x i / ((k - i).natAbs : ℝ) ^ (1 - α)) +
      (∑' i : ℤ,
        if i ∈ discreteSymmInterval m (2 * N) then (0 : ℝ)
        else x i / ((k - i).natAbs : ℝ) ^ (1 - α)) := by
  let S2 : Finset ℤ := discreteSymmInterval m (2 * N)
  have hk2 : k ∈ S2 := discreteSymmInterval_subset_doubling m N hk
  have htail_abs : Summable (fun i : ℤ ↦
      if i ∈ S2 then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) := by
    refine Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity) (fun i ↦ ?_) hI
    by_cases hi2 : i ∈ S2
    · rw [ite_eq_left hi2]; split_ifs <;> positivity
    · rw [ite_eq_right hi2, ite_eq_right (fun h : i = k ↦ hi2 (h ▸ hk2))]
  have htail_signed : Summable (fun i : ℤ ↦
      if i ∈ S2 then (0 : ℝ) else x i / ((k - i).natAbs : ℝ) ^ (1 - α)) := by
    refine Summable.of_norm_bounded htail_abs fun i ↦ ?_
    by_cases hi2 : i ∈ S2
    · simp [hi2]
    · simp only [hi2, ↓reduceIte, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), le_rfl]
  have hnear_signed : Summable (fun i : ℤ ↦
      if i ∈ S2.erase k then x i / ((k - i).natAbs : ℝ) ^ (1 - α) else 0) :=
    summable_of_ne_finset_zero (s := S2.erase k) fun i hi ↦ by simp [hi]
  have hnear_sum :
      (∑' i : ℤ, if i ∈ S2.erase k then x i / ((k - i).natAbs : ℝ) ^ (1 - α) else 0) =
        ∑ i ∈ S2.erase k, x i / ((k - i).natAbs : ℝ) ^ (1 - α) := by
    rw [tsum_eq_sum (s := S2.erase k) fun i hi ↦ by simp [hi]]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  refine ⟨htail_abs, ?_⟩
  rw [discreteIntRieszPotential_def, ← hnear_sum, ← hnear_signed.tsum_add htail_signed]
  refine tsum_congr fun i ↦ ?_
  by_cases hik : i = k
  · subst hik; simp [hk2]
  · by_cases hi2 : i ∈ S2
    · have hie : i ∈ S2.erase k := Finset.mem_erase.mpr ⟨hik, hi2⟩
      simp [hik, hi2, hie]
    · have hie : i ∉ S2.erase k := fun h ↦ hi2 (Finset.mem_of_mem_erase h)
      simp [hik, hi2, hie]

lemma conjugate_exponent_props {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp : p = 1 / α) :
    0 < p ∧ 1 < p ∧ 0 < p / (p - 1) ∧ 1 / p = α ∧ 1 / (p / (p - 1)) = 1 - α := by
  have hp0 : 0 < p := hp ▸ one_div_pos.mpr hα0
  have hp1 : 1 < p := hp ▸ one_lt_one_div hα0 hα1
  have h1p : 1 / p = α := by rw [hp, one_div_one_div]
  refine ⟨hp0, hp1, div_pos hp0 (sub_pos.mpr hp1), h1p, ?_⟩
  rw [one_div_div, show (p - 1) / p = 1 - 1 / p by field_simp [hp0.ne'], h1p]

private lemma weighted_meanOscillation_near_le {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp : p = 1 / α) {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (hApI : IsDiscreteApInfty p ω)
    (m : ℤ) {N : ℕ} (hN : 1 ≤ N) (x : ℤ → ℝ)
    (hx : Summable (fun i ↦ |x i| ^ p * (ω i) ^ p)) :
    let S : Finset ℤ := discreteSymmInterval m N
    let S2 : Finset ℤ := discreteSymmInterval m (2 * N)
    let yNear : ℤ → ℝ := fun k ↦
      ∑ i ∈ S2.erase k, x i / ((k - i).natAbs : ℝ) ^ (1 - α)
    (Finset.sup' S (discreteSymmInterval_nonempty m N) ω) *
      discreteMeanOscillation yNear m N ≤
        ((16 / α) * discreteApInftyNorm p ω) *
          (∑' i : ℤ, |x i| ^ p * (ω i) ^ p) ^ (1 / p) := by
  intro S S2 yNear
  obtain ⟨hp0, hp1, hp'0, h1p, h1p'⟩ := conjugate_exponent_props hα0 hα1 hp
  set p' : ℝ := p / (p - 1)
  have hcardS_pos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos
  have hcardS2_pos : (0 : ℝ) < (S2.card : ℝ) :=
    Nat.cast_pos.mpr (discreteSymmInterval_nonempty m (2 * N)).card_pos
  set B : ℝ := Finset.sup' S (discreteSymmInterval_nonempty m N) ω
  have hB_pos : 0 < B := lt_of_lt_of_le (hω.pos m)
    (Finset.le_sup' ω (self_mem_discreteSymmInterval m N))
  have hosc_le : discreteMeanOscillation yNear m N ≤ (2 / (S.card : ℝ)) * ∑ k ∈ S, |yNear k| := by
    rw [discreteMeanOscillation_def]
    have htri : ∑ k ∈ S, |yNear k - (1 / (S.card : ℝ)) * ∑ j ∈ S, yNear j| ≤
        2 * ∑ k ∈ S, |yNear k| := by
      calc ∑ k ∈ S, |yNear k - (1 / (S.card : ℝ)) * ∑ j ∈ S, yNear j|
          ≤ ∑ k ∈ S, (|yNear k| + |(1 / (S.card : ℝ)) * ∑ j ∈ S, yNear j|) :=
            Finset.sum_le_sum fun k _ ↦ abs_sub _ _
        _ = (∑ k ∈ S, |yNear k|) +
              (S.card : ℝ) * |(1 / (S.card : ℝ)) * ∑ j ∈ S, yNear j| := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (∑ k ∈ S, |yNear k|) +
              (S.card : ℝ) * ((1 / (S.card : ℝ)) * ∑ j ∈ S, |yNear j|) := by
            refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hcardS_pos.le) _
            rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr hcardS_pos.le)]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (one_div_nonneg.mpr hcardS_pos.le)
        _ = 2 * ∑ k ∈ S, |yNear k| := by
            rw [← mul_assoc, mul_one_div_cancel hcardS_pos.ne', one_mul]; ring
    calc (1 / (S.card : ℝ)) * ∑ k ∈ S, |yNear k - (1 / (S.card : ℝ)) * ∑ j ∈ S, yNear j|
        ≤ (1 / (S.card : ℝ)) * (2 * ∑ k ∈ S, |yNear k|) :=
          mul_le_mul_of_nonneg_left htri (one_div_nonneg.mpr hcardS_pos.le)
      _ = (2 / (S.card : ℝ)) * ∑ k ∈ S, |yNear k| := by ring
  have hker_bound : ∀ i ∈ S2,
      ∑ k ∈ S.erase i, ((k - i).natAbs : ℝ) ^ (α - 1) ≤ (4 / α) * (S.card : ℝ) ^ α := by
    intro i hi2
    have hi_abs : -(2 * (N : ℤ)) ≤ i - m ∧ i - m ≤ 2 * (N : ℤ) :=
      abs_le.mp (mem_discreteSymmInterval_iff_abs.mp hi2)
    let f : ℤ → ℕ := fun k ↦ (k - i).natAbs
    have hmaps : Set.MapsTo f (S.erase i) (Finset.Icc 1 (3 * N)) := by
      intro k hk
      rw [Finset.coe_Icc, Set.mem_Icc]
      rw [Finset.mem_coe, Finset.mem_erase, mem_discreteSymmInterval_iff_abs, abs_le] at hk
      have habs : ((k - i).natAbs : ℤ) = |k - i| := (Int.abs_eq_natAbs _).symm
      dsimp [f]; exact ⟨Int.natAbs_pos.mpr (sub_ne_zero.mpr hk.1), by omega⟩
    have hcard_pre : ∀ j ∈ Finset.Icc 1 (3 * N),
        ((S.erase i).filter (fun k ↦ f k = j)).card ≤ 2 := by
      intro j _
      have hsub : (S.erase i).filter (fun k ↦ f k = j) ⊆ {i + (j : ℤ), i - (j : ℤ)} := by
        intro k hk
        rw [Finset.mem_filter] at hk
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have habs : ((k - i).natAbs : ℤ) = |k - i| := (Int.abs_eq_natAbs _).symm
        have hkj : |k - i| = (j : ℤ) := by dsimp [f] at hk; omega
        rcases le_total 0 (k - i) with h | h
        · left; rw [abs_of_nonneg h] at hkj; omega
        · right; rw [abs_of_nonpos h] at hkj; omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hfiber : ∑ k ∈ S.erase i, ((k - i).natAbs : ℝ) ^ (α - 1) ≤
        2 * ∑ j ∈ Finset.Icc 1 (3 * N), (j : ℝ) ^ (α - 1) := by
      have hgroup := Finset.sum_fiberwise_of_maps_to (s := S.erase i) (t := Finset.Icc 1 (3 * N))
        (g := f) (f := fun k ↦ ((k - i).natAbs : ℝ) ^ (α - 1)) hmaps
      rw [← hgroup, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hconst : ∑ k ∈ (S.erase i).filter (fun k ↦ f k = j),
          ((k - i).natAbs : ℝ) ^ (α - 1) =
          (((S.erase i).filter (fun k ↦ f k = j)).card : ℝ) * (j : ℝ) ^ (α - 1) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_filter] at hk; dsimp [f] at hk; rw [hk.2]
      rw [hconst]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_pre j hj)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hsum_le : ∑ j ∈ Finset.Icc 1 (3 * N), (j : ℝ) ^ (α - 1) ≤
        (3 * (N : ℝ)) ^ α / α := by
      simpa [Nat.cast_mul] using sum_Icc_rpow_sub_one_le hα0 hα1 (3 * N)
    have h3N_le : (3 * (N : ℝ)) ≤ 2 * (S.card : ℝ) := by
      dsimp [S]; rw [card_discreteSymmInterval]; push_cast
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have h2_le : (2 : ℝ) ^ α ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hα1.le).trans_eq (Real.rpow_one 2)
    have hrpow_le : (3 * (N : ℝ)) ^ α ≤ 2 * (S.card : ℝ) ^ α := by
      calc (3 * (N : ℝ)) ^ α ≤ (2 * (S.card : ℝ)) ^ α :=
            Real.rpow_le_rpow (by positivity) h3N_le hα0.le
        _ = (2 : ℝ) ^ α * (S.card : ℝ) ^ α := Real.mul_rpow zero_le_two hcardS_pos.le
        _ ≤ 2 * (S.card : ℝ) ^ α :=
            mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hcardS_pos.le _)
    calc ∑ k ∈ S.erase i, ((k - i).natAbs : ℝ) ^ (α - 1)
        ≤ 2 * ∑ j ∈ Finset.Icc 1 (3 * N), (j : ℝ) ^ (α - 1) := hfiber
      _ ≤ 2 * ((3 * (N : ℝ)) ^ α / α) := mul_le_mul_of_nonneg_left hsum_le zero_le_two
      _ ≤ 2 * ((2 * (S.card : ℝ) ^ α) / α) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrpow_le hα0.le) zero_le_two
      _ = (4 / α) * (S.card : ℝ) ^ α := by ring
  have hswap : ∑ k ∈ S, |yNear k| ≤ ((4 / α) * (S.card : ℝ) ^ α) * ∑ i ∈ S2, |x i| := by
    calc ∑ k ∈ S, |yNear k|
        ≤ ∑ k ∈ S, ∑ i ∈ S2.erase k, |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          dsimp [yNear]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      _ = ∑ k ∈ S, ∑ i ∈ S2,
            (if i = k then (0 : ℝ) else |x i| * ((k - i).natAbs : ℝ) ^ (α - 1)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [← Finset.sum_erase_add S2 _ (discreteSymmInterval_subset_doubling m N hk),
            ite_eq_left rfl, add_zero]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase hi), div_eq_mul_inv,
            ← Real.rpow_neg (Nat.cast_nonneg _), neg_sub]
      _ = ∑ i ∈ S2, ∑ k ∈ S,
            (if i = k then (0 : ℝ) else |x i| * ((k - i).natAbs : ℝ) ^ (α - 1)) := Finset.sum_comm
      _ = ∑ i ∈ S2, |x i| * ∑ k ∈ S.erase i, ((k - i).natAbs : ℝ) ^ (α - 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hiS : i ∈ S
          · rw [← Finset.sum_erase_add S _ hiS, ite_eq_left rfl, add_zero, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k hk ↦ ite_eq_right (Finset.ne_of_mem_erase hk).symm
          · rw [Finset.erase_eq_of_notMem hiS, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            exact ite_eq_right (fun h : i = k ↦ hiS (h ▸ hk))
      _ ≤ ∑ i ∈ S2, |x i| * ((4 / α) * (S.card : ℝ) ^ α) :=
          Finset.sum_le_sum fun i hi2 ↦ mul_le_mul_of_nonneg_left (hker_bound i hi2) (abs_nonneg _)
      _ = ((4 / α) * (S.card : ℝ) ^ α) * ∑ i ∈ S2, |x i| := by rw [← Finset.sum_mul, mul_comm]
  have hhol := sum_abs_le_rpow_mul_inv_weight hp1 (J := S2)
    (fun i _ ↦ Real.rpow_pos_of_pos (hω.pos i) p) x
  have hhol_rew : ∑ i ∈ S2, |x i| ≤
      (∑' i : ℤ, |x i| ^ p * (ω i) ^ p) ^ (1 / p) * (∑ i ∈ S2, (ω i) ^ (-p')) ^ (1 / p') := by
    have hv : ∑ i ∈ S2, ((ω i) ^ p) ^ (-(1 / (p - 1))) = ∑ i ∈ S2, (ω i) ^ (-p') :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Real.rpow_mul (hω.nonneg i)]; congr 1; dsimp [p']; ring
    rw [hv, show 1 - 1 / p = 1 / p' by rw [h1p, h1p']] at hhol
    refine hhol.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hω.nonneg i) _) _))
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hω.nonneg i) _))
      (hx.sum_le_tsum S2 fun i _ ↦ mul_nonneg
        (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hω.nonneg i) _))
      (one_div_nonneg.mpr hp0.le)
  have hB_ap : B * (∑ i ∈ S2, (ω i) ^ (-p')) ^ (1 / p') ≤
      2 * (S.card : ℝ) ^ (1 / p') * discreteApInftyNorm p ω := by
    obtain ⟨k₀, hk₀S, hk₀_eq⟩ := Finset.exists_mem_eq_sup' (discreteSymmInterval_nonempty m N) ω
    have hterm := hApI.term_le_norm (isDiscreteInterval_discreteSymmInterval m (2 * N))
      (discreteSymmInterval_subset_doubling m N hk₀S)
    have hS2_sum_nonneg : 0 ≤ ∑ j ∈ S2, (ω j) ^ (-p') :=
      Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hω.nonneg j) _
    rw [Real.div_rpow hS2_sum_nonneg hcardS2_pos.le, ← mul_div_assoc,
      div_le_iff₀ (Real.rpow_pos_of_pos hcardS2_pos _), ← hk₀_eq] at hterm
    have hS2_le_2S : (S2.card : ℝ) ^ (1 / p') ≤ 2 * (S.card : ℝ) ^ (1 / p') := by
      have hcard_le : (S2.card : ℝ) ≤ 2 * (S.card : ℝ) := by
        dsimp [S, S2]
        rw [card_discreteSymmInterval, card_discreteSymmInterval]; push_cast; linarith
      calc (S2.card : ℝ) ^ (1 / p') ≤ (2 * (S.card : ℝ)) ^ (1 / p') :=
            Real.rpow_le_rpow hcardS2_pos.le hcard_le (one_div_nonneg.mpr hp'0.le)
        _ = (2 : ℝ) ^ (1 / p') * (S.card : ℝ) ^ (1 / p') := Real.mul_rpow zero_le_two hcardS_pos.le
        _ ≤ 2 * (S.card : ℝ) ^ (1 / p') :=
            mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two
              (by rw [h1p']; linarith : 1 / p' ≤ 1)).trans_eq (Real.rpow_one 2))
              (Real.rpow_nonneg hcardS_pos.le _)
    exact hterm.trans ((mul_le_mul_of_nonneg_left hS2_le_2S ENNReal.toReal_nonneg).trans_eq
      (by rw [← discreteApInftyNorm_def]; ring))
  have hcard_cancel : (S.card : ℝ) ^ α * (S.card : ℝ) ^ (1 / p') = (S.card : ℝ) := by
    rw [← Real.rpow_add hcardS_pos, h1p', add_sub_cancel, Real.rpow_one]
  set Np : ℝ := (∑' i : ℤ, |x i| ^ p * (ω i) ^ p) ^ (1 / p)
  have hNp_nonneg : 0 ≤ Np := Real.rpow_nonneg (tsum_nonneg fun i ↦ mul_nonneg
    (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hω.nonneg i) _)) _
  calc B * discreteMeanOscillation yNear m N
      ≤ B * ((2 / (S.card : ℝ)) * ∑ k ∈ S, |yNear k|) := mul_le_mul_of_nonneg_left hosc_le hB_pos.le
    _ ≤ B * ((2 / (S.card : ℝ)) * (((4 / α) * (S.card : ℝ) ^ α) * ∑ i ∈ S2, |x i|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hswap
          (div_nonneg zero_le_two hcardS_pos.le)) hB_pos.le
    _ ≤ B * ((2 / (S.card : ℝ)) * (((4 / α) * (S.card : ℝ) ^ α) *
          (Np * (∑ i ∈ S2, (ω i) ^ (-p')) ^ (1 / p')))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhol_rew
          (by positivity)) (div_nonneg zero_le_two hcardS_pos.le)) hB_pos.le
    _ = (8 / α) * ((S.card : ℝ) ^ α / (S.card : ℝ)) * Np *
          (B * (∑ i ∈ S2, (ω i) ^ (-p')) ^ (1 / p')) := by ring
    _ ≤ (8 / α) * ((S.card : ℝ) ^ α / (S.card : ℝ)) * Np *
          (2 * (S.card : ℝ) ^ (1 / p') * discreteApInftyNorm p ω) :=
        mul_le_mul_of_nonneg_left hB_ap (by positivity)
    _ = ((16 / α) * discreteApInftyNorm p ω) *
          (((S.card : ℝ) ^ α * (S.card : ℝ) ^ (1 / p')) / (S.card : ℝ)) * Np := by ring
    _ = ((16 / α) * discreteApInftyNorm p ω) * Np := by
        rw [hcard_cancel, div_self hcardS_pos.ne', mul_one]

private lemma tail_annulus_rpow_sum_le {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp : p = 1 / α) {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (hApI : IsDiscreteApInfty p ω)
    (m : ℤ) {N : ℕ} (hN : 1 ≤ N) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    let S : Finset ℤ := discreteSymmInterval m N
    let A : Finset ℤ := discreteSymmInterval m (2 ^ ℓ * N) \
      discreteSymmInterval m (2 ^ (ℓ - 1) * N)
    (Finset.sup' S (discreteSymmInterval_nonempty m N) ω) * (S.card : ℝ) *
      (∑ i ∈ A, ((m - i).natAbs : ℝ) ^ ((α - 2) * (p / (p - 1))) *
        (ω i) ^ (-(p / (p - 1)))) ^ (1 / (p / (p - 1))) ≤
      36 * (1 / 2 : ℝ) ^ ℓ * discreteApInftyNorm p ω := by
  intro S A
  obtain ⟨hp0, hp1, hp'0, h1p, h1p'⟩ := conjugate_exponent_props hα0 hα1 hp
  set p' : ℝ := p / (p - 1)
  have hcardS_pos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos
  set B : ℝ := Finset.sup' S (discreteSymmInterval_nonempty m N) ω
  have hB_pos : 0 < B := lt_of_lt_of_le (hω.pos m)
    (Finset.le_sup' ω (self_mem_discreteSymmInterval m N))
  let Sℓ : Finset ℤ := discreteSymmInterval m (2 ^ ℓ * N)
  have hcardSℓ_pos : (0 : ℝ) < (Sℓ.card : ℝ) :=
    Nat.cast_pos.mpr (discreteSymmInterval_nonempty m (2 ^ ℓ * N)).card_pos
  have hdist_ge : ∀ i ∈ A,
      ((2 : ℝ) ^ ℓ * (S.card : ℝ)) / 6 ≤ ((m - i).natAbs : ℝ) := by
    intro i hi
    rw [Finset.mem_sdiff, mem_discreteSymmInterval_iff_abs, mem_discreteSymmInterval_iff_abs] at hi
    push Not at hi
    have habs : ((m - i).natAbs : ℤ) = |m - i| := (Int.abs_eq_natAbs _).symm
    have hiZ : ((2 ^ (ℓ - 1) * N : ℕ) : ℤ) < ((m - i).natAbs : ℤ) := by
      rw [habs, abs_sub_comm]; exact hi.2
    have hiR : (2 : ℝ) ^ (ℓ - 1) * (N : ℝ) ≤ ((m - i).natAbs : ℝ) := by
      have h1 : (((2 ^ (ℓ - 1) * N : ℕ) : ℝ)) ≤ ((m - i).natAbs : ℝ) := by exact_mod_cast hiZ.le
      simpa [Nat.cast_mul, Nat.cast_pow] using h1
    have h3N : (S.card : ℝ) ≤ 3 * (N : ℝ) := by
      dsimp [S]
      rw [card_discreteSymmInterval]
      push_cast
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have h2ℓ : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
      conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
    calc (2 : ℝ) ^ ℓ * (S.card : ℝ)
        ≤ (2 : ℝ) ^ ℓ * (3 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h3N (by positivity)
      _ = 6 * ((2 : ℝ) ^ (ℓ - 1) * (N : ℝ)) := by rw [h2ℓ]; ring
      _ ≤ 6 * ((m - i).natAbs : ℝ) := mul_le_mul_of_nonneg_left hiR (by norm_num)
      _ = ((m - i).natAbs : ℝ) * 6 := by ring
  have hexp_neg : (α - 2) * p' ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hp'0.le
  have h6_pos : (0 : ℝ) < 6 := by norm_num
  have h6_rpow_nonneg : 0 ≤ (6 : ℝ) ^ (2 - α) := Real.rpow_nonneg h6_pos.le _
  have hterm_le : ∀ i ∈ A,
      (S.card : ℝ) ^ p' * ((m - i).natAbs : ℝ) ^ ((α - 2) * p') ≤
        ((1 / 2 : ℝ) ^ ℓ) ^ p' * (6 ^ (2 - α)) ^ p' * (Sℓ.card : ℝ)⁻¹ := by
    intro i hi
    have hdi := hdist_ge i hi
    have hr1 : ((m - i).natAbs : ℝ) ^ ((α - 2) * p') ≤
        (((2 : ℝ) ^ ℓ * (S.card : ℝ)) / 6) ^ ((α - 2) * p') :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hdi hexp_neg
    rw [Real.div_rpow (by positivity) h6_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg h6_pos.le,
      Real.mul_rpow (by positivity) hcardS_pos.le] at hr1
    have hmul1 : (S.card : ℝ) ^ p' * ((m - i).natAbs : ℝ) ^ ((α - 2) * p') ≤
        ((S.card : ℝ) ^ p' * (S.card : ℝ) ^ ((α - 2) * p')) *
          ((2 : ℝ) ^ ℓ) ^ ((α - 2) * p') * (6 : ℝ) ^ (-((α - 2) * p')) := by
      calc (S.card : ℝ) ^ p' * ((m - i).natAbs : ℝ) ^ ((α - 2) * p')
          ≤ (S.card : ℝ) ^ p' * (((2 : ℝ) ^ ℓ) ^ ((α - 2) * p') *
              (S.card : ℝ) ^ ((α - 2) * p') * (6 : ℝ) ^ (-((α - 2) * p'))) :=
            mul_le_mul_of_nonneg_left hr1 (Real.rpow_nonneg hcardS_pos.le _)
        _ = ((S.card : ℝ) ^ p' * (S.card : ℝ) ^ ((α - 2) * p')) *
              ((2 : ℝ) ^ ℓ) ^ ((α - 2) * p') * (6 : ℝ) ^ (-((α - 2) * p')) := by ring
    have hexp_id : (α - 1) * p' = -1 := by
      have : (α - 1) = -(1 / p') := by rw [h1p']; ring
      rw [this, neg_mul, one_div_mul_cancel hp'0.ne']
    have hScard_pow : (S.card : ℝ) ^ p' * (S.card : ℝ) ^ ((α - 2) * p') = (S.card : ℝ)⁻¹ := by
      rw [← Real.rpow_add hcardS_pos]
      have : p' + (α - 2) * p' = -1 := by
        linarith [show p' + (α - 2) * p' = (α - 1) * p' by ring]
      rw [this, Real.rpow_neg_one]
    have h2ℓ_neg : ((2 : ℝ) ^ ℓ) ^ (-p') = ((1 / 2 : ℝ) ^ ℓ) ^ p' := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (pow_nonneg zero_le_two ℓ)]
      congr 1; rw [← inv_pow, one_div]
    have h2ℓ_pow : ((2 : ℝ) ^ ℓ) ^ ((α - 2) * p') =
        ((1 / 2 : ℝ) ^ ℓ) ^ p' * ((2 : ℝ) ^ ℓ)⁻¹ := by
      have hexp2 : (α - 2) * p' = -p' + (-1) := by
        linarith [show (α - 2) * p' = (α - 1) * p' - p' by ring]
      rw [hexp2, Real.rpow_add (by positivity), Real.rpow_neg_one, h2ℓ_neg]
    have h6_pow : (6 : ℝ) ^ (-((α - 2) * p')) = (6 ^ (2 - α)) ^ p' := by
      rw [← Real.rpow_mul h6_pos.le]
      congr 1; ring
    have hSℓ_le : (Sℓ.card : ℝ) ≤ (2 : ℝ) ^ ℓ * (S.card : ℝ) := by
      dsimp [Sℓ, S]
      rw [card_discreteSymmInterval, card_discreteSymmInterval]
      push_cast
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ one_le_two
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hinv_le : ((2 : ℝ) ^ ℓ * (S.card : ℝ))⁻¹ ≤ (Sℓ.card : ℝ)⁻¹ :=
      inv_anti₀ hcardSℓ_pos hSℓ_le
    rw [hScard_pow, h2ℓ_pow, h6_pow] at hmul1
    calc (S.card : ℝ) ^ p' * ((m - i).natAbs : ℝ) ^ ((α - 2) * p')
        ≤ (S.card : ℝ)⁻¹ * (((1 / 2 : ℝ) ^ ℓ) ^ p' * ((2 : ℝ) ^ ℓ)⁻¹) *
            (6 ^ (2 - α)) ^ p' := hmul1
      _ = ((1 / 2 : ℝ) ^ ℓ) ^ p' * (6 ^ (2 - α)) ^ p' *
            ((2 : ℝ) ^ ℓ * (S.card : ℝ))⁻¹ := by
          rw [mul_inv]; ring
      _ ≤ ((1 / 2 : ℝ) ^ ℓ) ^ p' * (6 ^ (2 - α)) ^ p' * (Sℓ.card : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le
            (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg h6_rpow_nonneg _))
  have hsum_A : (S.card : ℝ) ^ p' *
      ∑ i ∈ A, ((m - i).natAbs : ℝ) ^ ((α - 2) * p') * (ω i) ^ (-p') ≤
      (((1 / 2 : ℝ) ^ ℓ * (6 ^ (2 - α))) ^ p') *
        ((∑ j ∈ Sℓ, (ω j) ^ (-p')) / (Sℓ.card : ℝ)) := by
    have hcoef_nonneg : 0 ≤ ((1 / 2 : ℝ) ^ ℓ * (6 ^ (2 - α))) ^ p' :=
      Real.rpow_nonneg (mul_nonneg (by positivity) h6_rpow_nonneg) _
    rw [Finset.mul_sum]
    calc ∑ i ∈ A, (S.card : ℝ) ^ p' *
          (((m - i).natAbs : ℝ) ^ ((α - 2) * p') * (ω i) ^ (-p'))
        ≤ ∑ i ∈ A, (((1 / 2 : ℝ) ^ ℓ) ^ p' * (6 ^ (2 - α)) ^ p' * (Sℓ.card : ℝ)⁻¹) *
            (ω i) ^ (-p') := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hterm_le i hi)
            (Real.rpow_nonneg (hω.nonneg i) _)
      _ = (((1 / 2 : ℝ) ^ ℓ * (6 ^ (2 - α))) ^ p' * (Sℓ.card : ℝ)⁻¹) *
            ∑ i ∈ A, (ω i) ^ (-p') := by
          rw [← Finset.mul_sum, Real.mul_rpow (by positivity) h6_rpow_nonneg]
      _ ≤ (((1 / 2 : ℝ) ^ ℓ * (6 ^ (2 - α))) ^ p' * (Sℓ.card : ℝ)⁻¹) *
            ∑ j ∈ Sℓ, (ω j) ^ (-p') := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            Finset.sdiff_subset fun _ _ _ ↦ Real.rpow_nonneg (hω.nonneg _) _)
            (mul_nonneg hcoef_nonneg (inv_nonneg.mpr hcardSℓ_pos.le))
      _ = (((1 / 2 : ℝ) ^ ℓ * (6 ^ (2 - α))) ^ p') *
            ((∑ j ∈ Sℓ, (ω j) ^ (-p')) / (Sℓ.card : ℝ)) := by ring
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hcardS_pos.le _)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (hω.nonneg _) _)))
    hsum_A (one_div_nonneg.mpr hp'0.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hcardS_pos.le _)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (hω.nonneg _) _)),
    ← Real.rpow_mul hcardS_pos.le, mul_one_div_cancel hp'0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg (mul_nonneg (by positivity) h6_rpow_nonneg) _)
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hω.nonneg _) _) hcardSℓ_pos.le),
    ← Real.rpow_mul (mul_nonneg (by positivity) h6_rpow_nonneg),
    mul_one_div_cancel hp'0.ne', Real.rpow_one] at hpow
  obtain ⟨k₀, hk₀S, hk₀_eq⟩ := Finset.exists_mem_eq_sup' (discreteSymmInterval_nonempty m N) ω
  have hk₀ℓ : k₀ ∈ Sℓ :=
    discreteSymmInterval_dilate_mono m N (Nat.one_le_pow ℓ 2 zero_lt_two) hk₀S
  have hterm_ap : ω k₀ * ((∑ j ∈ Sℓ, (ω j) ^ (-p')) / (Sℓ.card : ℝ)) ^ (1 / p') ≤
      discreteApInftyNorm p ω :=
    hApI.term_le_norm (isDiscreteInterval_discreteSymmInterval m (2 ^ ℓ * N)) hk₀ℓ
  have h6_le : (6 : ℝ) ^ (2 - α) ≤ 36 := by
    calc (6 : ℝ) ^ (2 - α) ≤ (6 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 36 := by norm_num
  have hnorm_nonneg : 0 ≤ discreteApInftyNorm p ω := ENNReal.toReal_nonneg
  have hB_eq : B = ω k₀ := hk₀_eq
  calc B * (S.card : ℝ) *
        (∑ i ∈ A, ((m - i).natAbs : ℝ) ^ ((α - 2) * p') * (ω i) ^ (-p')) ^ (1 / p')
      = B * ((S.card : ℝ) *
          (∑ i ∈ A, ((m - i).natAbs : ℝ) ^ ((α - 2) * p') * (ω i) ^ (-p')) ^ (1 / p')) := by ring
    _ ≤ B * ((1 / 2 : ℝ) ^ ℓ * (6 ^ (2 - α)) *
          ((∑ j ∈ Sℓ, (ω j) ^ (-p')) / (Sℓ.card : ℝ)) ^ (1 / p')) :=
        mul_le_mul_of_nonneg_left hpow hB_pos.le
    _ = (1 / 2 : ℝ) ^ ℓ * (6 ^ (2 - α)) *
          (ω k₀ * ((∑ j ∈ Sℓ, (ω j) ^ (-p')) / (Sℓ.card : ℝ)) ^ (1 / p')) := by
        rw [hB_eq]; ring
    _ ≤ (1 / 2 : ℝ) ^ ℓ * 36 * discreteApInftyNorm p ω :=
        mul_le_mul (mul_le_mul_of_nonneg_left h6_le (by positivity)) hterm_ap
          (mul_nonneg (hω.nonneg k₀) (Real.rpow_nonneg
            (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hω.nonneg _) _)
              hcardSℓ_pos.le) _))
          (by positivity)
    _ = 36 * (1 / 2 : ℝ) ^ ℓ * discreteApInftyNorm p ω := by ring

private lemma weighted_meanOscillation_far_le {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp : p = 1 / α) {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (hApI : IsDiscreteApInfty p ω)
    (m : ℤ) {N : ℕ} (hN : 1 ≤ N) (x : ℤ → ℝ)
    (hx : Summable (fun i ↦ |x i| ^ p * (ω i) ^ p))
    (hI : ∀ k : ℤ, Summable (fun i : ℤ ↦
      if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α))) :
    let S : Finset ℤ := discreteSymmInterval m N
    let S2 : Finset ℤ := discreteSymmInterval m (2 * N)
    let yFar : ℤ → ℝ := fun k ↦
      ∑' i : ℤ, if i ∈ S2 then (0 : ℝ) else x i / ((k - i).natAbs : ℝ) ^ (1 - α)
    (Finset.sup' S (discreteSymmInterval_nonempty m N) ω) *
      discreteMeanOscillation yFar m N ≤
        (2592 * discreteApInftyNorm p ω) *
          (∑' i : ℤ, |x i| ^ p * (ω i) ^ p) ^ (1 / p) := by
  intro S S2 yFar
  obtain ⟨hp0, hp1, hp'0, h1p, h1p'⟩ := conjugate_exponent_props hα0 hα1 hp
  have hpm1 : 0 < p - 1 := sub_pos.mpr hp1
  set p' : ℝ := p / (p - 1)
  have hcardS_pos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos
  set B : ℝ := Finset.sup' S (discreteSymmInterval_nonempty m N) ω
  have hB_pos : 0 < B := lt_of_lt_of_le (hω.pos m)
    (Finset.le_sup' ω (self_mem_discreteSymmInterval m N))
  have hnorm_nonneg : 0 ≤ discreteApInftyNorm p ω := ENNReal.toReal_nonneg
  let g : ℤ → ℝ := fun i ↦
    if i ∈ S2 then (0 : ℝ) else 36 * (S.card : ℝ) * (|x i| * ((m - i).natAbs : ℝ) ^ (α - 2))
  have hg_nonneg : ∀ i : ℤ, 0 ≤ g i := fun i ↦ by
    dsimp [g]; split_ifs
    · exact le_rfl
    · positivity
  have hg_summ : Summable g := by
    refine Summable.of_nonneg_of_le hg_nonneg (fun i ↦ ?_) ((hI m).mul_left (36 * (S.card : ℝ)))
    dsimp [g]
    by_cases hi2 : i ∈ S2
    · rw [ite_eq_left hi2]
      refine mul_nonneg (by positivity) ?_
      split_ifs
      · exact le_rfl
      · exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have him : i ≠ m := fun h ↦ hi2 (h ▸ self_mem_discreteSymmInterval m (2 * N))
      rw [ite_eq_right hi2, ite_eq_right him]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hpos1 : (1 : ℝ) ≤ ((m - i).natAbs : ℝ) := by
        exact_mod_cast Int.natAbs_pos.mpr (sub_ne_zero.mpr him.symm)
      have hsub2 : α - 2 ≤ α - 1 := by linarith
      calc |x i| * ((m - i).natAbs : ℝ) ^ (α - 2)
          ≤ |x i| * ((m - i).natAbs : ℝ) ^ (α - 1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hpos1 hsub2) (abs_nonneg _)
        _ = |x i| / ((m - i).natAbs : ℝ) ^ (1 - α) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _), neg_sub]
  have hdiff_le : ∀ k ∈ S, ∀ j ∈ S, |yFar k - yFar j| ≤ ∑' i : ℤ, g i := by
    have hsum_far : ∀ u ∈ S, Summable (fun i : ℤ ↦
        if i ∈ S2 then (0 : ℝ) else x i / ((u - i).natAbs : ℝ) ^ (1 - α)) := by
      intro u hu
      refine Summable.of_norm_bounded (rieszPotential_split_symmInterval_compl hu (hI u)).1
        fun i ↦ ?_
      by_cases hi2 : i ∈ S2
      · rw [ite_eq_left hi2, ite_eq_left hi2, norm_zero]
      · rw [ite_eq_right hi2, ite_eq_right hi2, Real.norm_eq_abs, abs_div,
          abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    intro k hk j hj
    dsimp [yFar]
    rw [← (hsum_far k hk).tsum_sub (hsum_far j hj)]
    refine (norm_tsum_le_tsum_norm ((hsum_far k hk).sub (hsum_far j hj)).norm).trans
      (((hsum_far k hk).sub (hsum_far j hj)).norm.tsum_le_tsum (fun i ↦ ?_) hg_summ)
    dsimp [g]
    by_cases hi2 : i ∈ S2
    · rw [ite_eq_left hi2, ite_eq_left hi2, ite_eq_left hi2, sub_self, abs_zero]
    · rw [ite_eq_right hi2, ite_eq_right hi2, ite_eq_right hi2]
      have hker_eq : x i / ((k - i).natAbs : ℝ) ^ (1 - α) -
          x i / ((j - i).natAbs : ℝ) ^ (1 - α) =
          x i * (((k - i).natAbs : ℝ) ^ (α - 1) - ((j - i).natAbs : ℝ) ^ (α - 1)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _),
          ← Real.rpow_neg (Nat.cast_nonneg _), neg_sub]; ring
      rw [hker_eq, abs_mul]
      have hlip := abs_rpow_sub_rpow_le_of_mem_symmInterval hα0 hα1 hk hj hi2
      have hcen := abs_rpow_le_two_rpow_mul_center_of_not_mem (by linarith : α ≤ 2) hk hi2
      have h3 : (3 : ℝ) ^ (2 - α) ≤ 9 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 2 - α ≤ 2)).trans_eq
          (by norm_num)
      have h2 : (2 : ℝ) ^ (2 - α) ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 2 - α ≤ 2)).trans_eq
          (by norm_num)
      have hc6 : (1 - α) * (3 : ℝ) ^ (2 - α) * (2 : ℝ) ^ (2 - α) ≤ 36 := by
        calc (1 - α) * (3 : ℝ) ^ (2 - α) * (2 : ℝ) ^ (2 - α) ≤ 1 * 9 * 4 := by gcongr; linarith
          _ = 36 := by norm_num
      calc |x i| * |((k - i).natAbs : ℝ) ^ (α - 1) - ((j - i).natAbs : ℝ) ^ (α - 1)|
          ≤ |x i| * ((1 - α) * (3 : ℝ) ^ (2 - α) * (S.card : ℝ) *
              ((k - i).natAbs : ℝ) ^ (α - 2)) := mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
        _ ≤ |x i| * ((1 - α) * (3 : ℝ) ^ (2 - α) * (S.card : ℝ) *
              ((2 : ℝ) ^ (2 - α) * ((m - i).natAbs : ℝ) ^ (α - 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcen (by positivity))
              (abs_nonneg _)
        _ = ((1 - α) * (3 : ℝ) ^ (2 - α) * (2 : ℝ) ^ (2 - α)) * (S.card : ℝ) *
              (|x i| * ((m - i).natAbs : ℝ) ^ (α - 2)) := by ring
        _ ≤ 36 * (S.card : ℝ) * (|x i| * ((m - i).natAbs : ℝ) ^ (α - 2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc6 hcardS_pos.le)
              (by positivity)
  have hosc_le : discreteMeanOscillation yFar m N ≤ ∑' i : ℤ, g i := by
    rw [discreteMeanOscillation_def, one_div_mul_eq_div, div_le_iff₀ hcardS_pos]
    have hpt : ∀ k ∈ S, |yFar k - (1 / (S.card : ℝ)) * ∑ j ∈ S, yFar j| ≤ ∑' i : ℤ, g i := by
      intro k hk
      have heq : yFar k - (1 / (S.card : ℝ)) * ∑ j ∈ S, yFar j =
          (1 / (S.card : ℝ)) * ∑ j ∈ S, (yFar k - yFar j) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
        congr 1; field_simp [hcardS_pos.ne']
      rw [heq, abs_mul, abs_of_nonneg (one_div_nonneg.mpr hcardS_pos.le), one_div_mul_eq_div,
        div_le_iff₀ hcardS_pos]
      calc |∑ j ∈ S, (yFar k - yFar j)|
          ≤ ∑ j ∈ S, |yFar k - yFar j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ S, ∑' i : ℤ, g i := Finset.sum_le_sum fun j hj ↦ hdiff_le k hk j hj
        _ = (∑' i : ℤ, g i) * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    calc ∑ k ∈ S, |yFar k - (1 / (S.card : ℝ)) * ∑ j ∈ S, yFar j|
        ≤ ∑ _ ∈ S, ∑' i : ℤ, g i := Finset.sum_le_sum hpt
      _ = (∑' i : ℤ, g i) * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  set Np : ℝ := (∑' i : ℤ, |x i| ^ p * (ω i) ^ p) ^ (1 / p)
  have hNp_nonneg : 0 ≤ Np := Real.rpow_nonneg (tsum_nonneg fun i ↦ mul_nonneg
    (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hω.nonneg i) _)) _
  have htsum_g : B * ∑' i : ℤ, g i ≤ (2592 * discreteApInftyNorm p ω) * Np := by
    rw [← tsum_mul_left]
    refine (hg_summ.mul_left B).tsum_le_of_sum_le fun F ↦ ?_
    let L : ℕ := max 2 (F.sup (fun i ↦ (i - m).natAbs) + 2)
    have hL2 : 2 ≤ L := le_max_left _ _
    let A : ℕ → Finset ℤ := fun ℓ ↦
      discreteSymmInterval m (2 ^ ℓ * N) \ discreteSymmInterval m (2 ^ (ℓ - 1) * N)
    have hF_cov : F \ S2 ⊆ (Finset.Icc 2 L).biUnion A := by
      intro i hi
      rw [Finset.mem_sdiff, mem_discreteSymmInterval_iff_abs] at hi
      push Not at hi
      have habs : ((i - m).natAbs : ℤ) = |i - m| := (Int.abs_eq_natAbs _).symm
      have hge1 : 2 * N < (i - m).natAbs := by omega
      have hleL : (i - m).natAbs ≤ 2 ^ L * N := by
        have h1 : (i - m).natAbs ≤ L :=
          (Finset.le_sup (f := fun j ↦ (j - m).natAbs) hi.1).trans (by dsimp [L]; omega)
        exact (h1.trans Nat.lt_two_pow_self.le).trans (Nat.le_mul_of_pos_right _ hN)
      have hrec : ∀ d : ℕ, (i - m).natAbs ≤ 2 ^ (2 + d) * N →
          ∃ ℓ ∈ Finset.Icc 2 (2 + d),
            2 ^ (ℓ - 1) * N < (i - m).natAbs ∧ (i - m).natAbs ≤ 2 ^ ℓ * N := by
        intro d
        induction d with
        | zero =>
          intro h2; exact ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simpa using hge1, h2⟩
        | succ d ih =>
          intro hsucc
          by_cases hprev : (i - m).natAbs ≤ 2 ^ (2 + d) * N
          · obtain ⟨ℓ, hℓ, hlo, hhi⟩ := ih hprev
            rw [Finset.mem_Icc] at hℓ
            exact ⟨ℓ, Finset.mem_Icc.mpr ⟨hℓ.1, by omega⟩, hlo, hhi⟩
          · push Not at hprev
            exact ⟨2 + d + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
              by simpa [Nat.add_sub_cancel] using hprev, hsucc⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hL2
      rw [hd] at hleL ⊢
      obtain ⟨ℓ, hℓ, hlo, hhi⟩ := hrec d hleL
      rw [Finset.mem_biUnion]
      refine ⟨ℓ, hℓ, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · rw [mem_discreteSymmInterval_iff_abs]; omega
      · rw [mem_discreteSymmInterval_iff_abs]; omega
    have hdisj : (Finset.Icc 2 L : Set ℕ).PairwiseDisjoint A := by
      intro ℓ₁ _ ℓ₂ _ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [A, Finset.mem_sdiff, mem_discreteSymmInterval_iff_abs, not_le] at hi₁ hi₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.mul_le_mul_right N (Nat.pow_le_pow_right two_pos (by omega : ℓ₁ ≤ ℓ₂ - 1))
        omega
      · have := Nat.mul_le_mul_right N (Nat.pow_le_pow_right two_pos (by omega : ℓ₂ ≤ ℓ₁ - 1))
        omega
    have hann : ∀ ℓ ∈ Finset.Icc 2 L,
        ∑ i ∈ A ℓ, B * g i ≤ (1296 * discreteApInftyNorm p ω * Np) * (1 / 2 : ℝ) ^ ℓ := by
      intro ℓ hℓ
      rw [Finset.mem_Icc] at hℓ
      have hA_eq : ∑ i ∈ A ℓ, B * g i =
          (36 * B * (S.card : ℝ)) * ∑ i ∈ A ℓ, |x i| * ((m - i).natAbs : ℝ) ^ (α - 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_not2 : i ∉ S2 := by
          rw [Finset.mem_sdiff] at hi
          intro hi2
          have hpow : 2 ≤ 2 ^ (ℓ - 1) := by
            have : (2 : ℕ) = 2 ^ 1 := rfl
            rw [this]; exact Nat.pow_le_pow_right two_pos (by omega : 1 ≤ ℓ - 1)
          exact hi.2 (discreteSymmInterval_mono m (Nat.mul_le_mul_right N hpow) hi2)
        dsimp [g]; rw [ite_eq_right hi_not2]; ring
      have hA_pos_dist : ∀ i ∈ A ℓ, 0 < (m - i).natAbs := by
        intro i hi
        simp only [A, Finset.mem_sdiff, mem_discreteSymmInterval_iff_abs, not_le] at hi
        have habs : ((m - i).natAbs : ℤ) = |i - m| := by
          rw [abs_sub_comm]; exact (Int.abs_eq_natAbs _).symm
        have h1Z : (1 : ℤ) ≤ ((2 ^ (ℓ - 1) * N : ℕ) : ℤ) := by
          exact_mod_cast Nat.mul_pos (Nat.one_le_pow (ℓ - 1) 2 two_pos) hN
        omega
      let v : ℤ → ℝ := fun i ↦ ((m - i).natAbs : ℝ) ^ ((2 - α) * p) * (ω i) ^ p
      have hv_pos : ∀ i ∈ A ℓ, 0 < v i := fun i hi ↦
        mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hA_pos_dist i hi)) _)
          (Real.rpow_pos_of_pos (hω.pos i) _)
      have hhol := sum_abs_le_rpow_mul_inv_weight hp1 (J := A ℓ) hv_pos
        (fun i ↦ x i * ((m - i).natAbs : ℝ) ^ (α - 2))
      have hhol' : ∑ i ∈ A ℓ, |x i| * ((m - i).natAbs : ℝ) ^ (α - 2) ≤
          Np * (∑ i ∈ A ℓ, ((m - i).natAbs : ℝ) ^ ((α - 2) * p') *
            (ω i) ^ (-p')) ^ (1 / p') := by
        have h0 : ∑ i ∈ A ℓ, |x i * ((m - i).natAbs : ℝ) ^ (α - 2)| =
            ∑ i ∈ A ℓ, |x i| * ((m - i).natAbs : ℝ) ^ (α - 2) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        have h1 : ∑ i ∈ A ℓ, |x i * ((m - i).natAbs : ℝ) ^ (α - 2)| ^ p * v i =
            ∑ i ∈ A ℓ, |x i| ^ p * (ω i) ^ p := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hpos : (0 : ℝ) < ((m - i).natAbs : ℝ) := Nat.cast_pos.mpr (hA_pos_dist i hi)
          dsimp [v]
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _),
            Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hpos.le _),
            ← Real.rpow_mul hpos.le, mul_assoc, ← mul_assoc (((m - i).natAbs : ℝ) ^ _),
            ← Real.rpow_add hpos, show (α - 2) * p + (2 - α) * p = 0 by ring,
            Real.rpow_zero, one_mul]
        have h2 : ∑ i ∈ A ℓ, (v i) ^ (-(1 / (p - 1))) =
            ∑ i ∈ A ℓ, ((m - i).natAbs : ℝ) ^ ((α - 2) * p') * (ω i) ^ (-p') := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [v]
          rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (Real.rpow_nonneg (hω.nonneg i) _),
            ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (hω.nonneg i)]
          congr 2
          · dsimp [p']; field_simp [hpm1.ne']; ring
          · dsimp [p']; field_simp [hpm1.ne']
        have hexp1 : 1 - 1 / p = 1 / p' := by rw [h1p, h1p']
        rw [h0, h1, h2, hexp1] at hhol
        refine hhol.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (Real.rpow_nonneg (hω.nonneg i) _)) _))
        exact Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ mul_nonneg
          (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hω.nonneg i) _))
          (hx.sum_le_tsum (A ℓ) fun i _ ↦ mul_nonneg
            (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hω.nonneg i) _))
          (one_div_nonneg.mpr hp0.le)
      have htail := tail_annulus_rpow_sum_le hα0 hα1 hp hω hApI m hN hℓ.1
      calc ∑ i ∈ A ℓ, B * g i
          = (36 * B * (S.card : ℝ)) *
              ∑ i ∈ A ℓ, |x i| * ((m - i).natAbs : ℝ) ^ (α - 2) := hA_eq
        _ ≤ (36 * B * (S.card : ℝ)) * (Np *
              (∑ i ∈ A ℓ, ((m - i).natAbs : ℝ) ^ ((α - 2) * p') *
                (ω i) ^ (-p')) ^ (1 / p')) := mul_le_mul_of_nonneg_left hhol' (by positivity)
        _ = 36 * Np * (B * (S.card : ℝ) *
              (∑ i ∈ A ℓ, ((m - i).natAbs : ℝ) ^ ((α - 2) * p') *
                (ω i) ^ (-p')) ^ (1 / p')) := by ring
        _ ≤ 36 * Np * (36 * (1 / 2 : ℝ) ^ ℓ * discreteApInftyNorm p ω) :=
            mul_le_mul_of_nonneg_left htail (by positivity)
        _ = (1296 * discreteApInftyNorm p ω * Np) * (1 / 2 : ℝ) ^ ℓ := by ring
    have hgeom : ∑ ℓ ∈ Finset.Icc 2 L, (1 / 2 : ℝ) ^ ℓ ≤ 2 :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
        fun _ _ ↦ by positivity).trans_eq tsum_geometric_two
    calc ∑ i ∈ F, B * g i
        = ∑ i ∈ F \ S2, B * g i := by
          refine (Finset.sum_subset Finset.sdiff_subset fun i hi hnot ↦ ?_).symm
          have hi2 : i ∈ S2 := by
            by_contra h; exact hnot (Finset.mem_sdiff.mpr ⟨hi, h⟩)
          dsimp [g]; simp [hi2]
      _ ≤ ∑ i ∈ (Finset.Icc 2 L).biUnion A, B * g i :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_cov fun i _ _ ↦
            mul_nonneg hB_pos.le (hg_nonneg i)
      _ = ∑ ℓ ∈ Finset.Icc 2 L, ∑ i ∈ A ℓ, B * g i := Finset.sum_biUnion hdisj
      _ ≤ ∑ ℓ ∈ Finset.Icc 2 L, (1296 * discreteApInftyNorm p ω * Np) * (1 / 2 : ℝ) ^ ℓ :=
          Finset.sum_le_sum hann
      _ = (1296 * discreteApInftyNorm p ω * Np) * ∑ ℓ ∈ Finset.Icc 2 L, (1 / 2 : ℝ) ^ ℓ := by
          rw [← Finset.mul_sum]
      _ ≤ (1296 * discreteApInftyNorm p ω * Np) * 2 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (2592 * discreteApInftyNorm p ω) * Np := by ring
  calc B * discreteMeanOscillation yFar m N
      ≤ B * ∑' i : ℤ, g i := mul_le_mul_of_nonneg_left hosc_le hB_pos.le
    _ ≤ (2592 * discreteApInftyNorm p ω) * Np := htsum_g

/-- **Theorem 3.7 (necessity)** (`main.tex:425-431`): if
$\omega \in \mathcal{A}(p, \infty)(\mathbb{Z})$ ($p = 1/\alpha$, $0 < \alpha < 1$), then
$I_\alpha$ satisfies the uniform weighted discrete mean oscillation bound over all symmetric
intervals $S_{m, N}$. -/
theorem theorem_3_7_weighted_BMO_of_discreteApInfty {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp : p = 1 / α) {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (hApI : IsDiscreteApInfty p ω) :
    ∃ C > 0, ∀ (m : ℤ) (N : ℕ) (x : ℤ → ℝ),
      Summable (fun i ↦ |x i| ^ p * (ω i) ^ p) →
      (∀ k : ℤ, Summable (fun i : ℤ ↦
        if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α))) →
      (Finset.sup' (discreteSymmInterval m N) (discreteSymmInterval_nonempty m N) ω) *
        discreteMeanOscillation (discreteIntRieszPotential α x) m N ≤
          C * (∑' k : ℤ, |x k| ^ p * (ω k) ^ p) ^ (1 / p) := by
  set C : ℝ := max 1 ((16 / α + 2592) * discreteApInftyNorm p ω)
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), fun m N x hx hI ↦ ?_⟩
  set Np : ℝ := (∑' k : ℤ, |x k| ^ p * (ω k) ^ p) ^ (1 / p)
  have hNp_nonneg : 0 ≤ Np := Real.rpow_nonneg (tsum_nonneg fun k ↦ mul_nonneg
    (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hω.nonneg k) _)) _
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [discreteMeanOscillation_zero_radius, mul_zero]
    exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) hNp_nonneg
  · let S : Finset ℤ := discreteSymmInterval m N
    let S2 : Finset ℤ := discreteSymmInterval m (2 * N)
    let yNear : ℤ → ℝ := fun k ↦
      ∑ i ∈ S2.erase k, x i / ((k - i).natAbs : ℝ) ^ (1 - α)
    let yFar : ℤ → ℝ := fun k ↦
      ∑' i : ℤ, if i ∈ S2 then (0 : ℝ) else x i / ((k - i).natAbs : ℝ) ^ (1 - α)
    have hcardS_pos : (0 : ℝ) < (S.card : ℝ) :=
      Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos
    have hosc_sub : discreteMeanOscillation (discreteIntRieszPotential α x) m N ≤
        discreteMeanOscillation yNear m N + discreteMeanOscillation yFar m N := by
      simp only [discreteMeanOscillation_def]
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_)
        (one_div_nonneg.mpr hcardS_pos.le)
      have havg : ∑ j ∈ S, discreteIntRieszPotential α x j =
          (∑ j ∈ S, yNear j) + (∑ j ∈ S, yFar j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj ↦
          (rieszPotential_split_symmInterval_compl hj (hI j)).2
      rw [(rieszPotential_split_symmInterval_compl hk (hI k)).2, havg,
        show yNear k + yFar k - (1 / (S.card : ℝ)) * ((∑ j ∈ S, yNear j) + ∑ j ∈ S, yFar j) =
          (yNear k - (1 / (S.card : ℝ)) * ∑ j ∈ S, yNear j) +
          (yFar k - (1 / (S.card : ℝ)) * ∑ j ∈ S, yFar j) by ring]
      exact abs_add_le _ _
    set B : ℝ := Finset.sup' S (discreteSymmInterval_nonempty m N) ω
    have hB_pos : 0 < B := lt_of_lt_of_le (hω.pos m)
      (Finset.le_sup' ω (self_mem_discreteSymmInterval m N))
    have hnear := weighted_meanOscillation_near_le hα0 hα1 hp hω hApI m hN x hx
    have hfar := weighted_meanOscillation_far_le hα0 hα1 hp hω hApI m hN x hx hI
    calc B * discreteMeanOscillation (discreteIntRieszPotential α x) m N
        ≤ B * (discreteMeanOscillation yNear m N + discreteMeanOscillation yFar m N) :=
          mul_le_mul_of_nonneg_left hosc_sub hB_pos.le
      _ ≤ ((16 / α) * discreteApInftyNorm p ω) * Np +
            (2592 * discreteApInftyNorm p ω) * Np := by linarith
      _ = ((16 / α + 2592) * discreteApInftyNorm p ω) * Np := by ring
      _ ≤ C * Np := mul_le_mul_of_nonneg_right (le_max_right _ _) hNp_nonneg

end

end Papers.arxiv_2412_19402
