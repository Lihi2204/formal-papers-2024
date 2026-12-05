module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiong Hu, Xuebing Hao, Baode Li, "Endpoint
   estimates of discrete fractional operators on discrete weighted Lebesgue spaces",
   arXiv:2412.19402v1, https://arxiv.org/abs/2412.19402. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.DiscreteHarmonic.FractionalOperators
public import PaperLib.Analysis.DiscreteHarmonic.Muckenhoupt
public import PaperLib.Analysis.DiscreteHarmonic.SymmCube
public import PaperLib.Analysis.DiscreteHarmonic.TwoWeightMuckenhoupt
public import Papers.arxiv_2412_19402.EndpointApInftyNecessity
public import Papers.arxiv_2412_19402.Preliminaries

/-!
# Endpoint `A(p, ∞)` Weighted BMO Characterization (`arXiv:2412.19402v1`, Section 3.2)

This module completes the formalization of the upper-endpoint results from Section 3 of Xiong Hu,
Xuebing Hao, and Baode Li, *Endpoint estimates of discrete fractional operators on discrete weighted
Lebesgue spaces* (`arXiv:2412.19402v1`), under standard Lean axioms:

- **Theorem 3.7** (`theorem_3_7_discreteApInfty_iff_weighted_BMO`): for
  $0 < \alpha < 1$ and $p = 1/\alpha$, $\omega \in \mathcal{A}(p, \infty)(\mathbb{Z})$ if and only
  if $I_\alpha$ satisfies the uniform weighted mean oscillation estimate
  $\sup_{k \in S_{m,N}} \omega(k) \cdot \mathrm{MO}_{S_{m,N}}(I_\alpha x) \le
  C \|x\|_{\ell^p_{\omega^p}}$ for sequences in the absolute-convergence domain of $I_\alpha$.
- **Corollary 3.8 repair & counterexamples** (`corollary_3_8_repair`,
  `corollary_3_8_counterexample_inverted_bound`, `corollary_3_8_counterexample_unbounded_inv`):
  proof of the sharp repaired $\mathrm{BMO}(\mathbb{Z})$ bound under a uniform
  positive lower bound $0 < c \le \omega(k)$ (so $\sup_{S_{m,N}} \omega \ge c$), together with
  explicit counterexamples showing that replacing $(\sup_{S_{m,N}} \omega)^{-1}$ by
  $\|\omega\|_{\ell^\infty}^{-1}$ fails both when $\|\omega\|_{\ell^\infty}$ grows with
  $\inf_{\mathbb{Z}} \omega = 1$ and when $\|\omega\|_{\ell^\infty} = 1$ with
  $\inf_{\mathbb{Z}} \omega \to 0$.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace Papers.arxiv_2412_19402

public section

/-! ### 1. Sufficiency Helpers for Theorem 3.7 (`Weighted BMO Bound ⇒ ω ∈ A(p, ∞)`) -/

private lemma sum_Icc_rpow_sub_one_ge_const_mul_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ((1 - (2 : ℝ) ^ (-α)) / α) * (N : ℝ) ^ α ≤
      ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ (α - 1) := by
  have hge := sum_Icc_rpow_sub_one_ge hα0 hα1 N
  rw [div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_right ?_ hα0.le).trans hge
  rcases eq_or_lt_of_le hN with rfl | hN2
  · simp only [Nat.cast_one, Real.one_rpow, mul_one]
    rw [show (1 + 1 : ℝ) = 2 by norm_num]
    have h2neg_le : (2 : ℝ) ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    have h2pos_ge : 1 ≤ (2 : ℝ) ^ α := Real.one_le_rpow one_le_two hα0.le
    have hprod : 1 - (2 : ℝ) ^ (-α) = (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ α - 1) := by
      rw [mul_sub, ← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [hprod]; nlinarith
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2_le_N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hNneg : (N : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos zero_lt_two h2_le_N (by linarith)
    have hN_lt_Np1 : (N : ℝ) ^ α ≤ ((N : ℝ) + 1) ^ α :=
      Real.rpow_le_rpow hN_pos.le (by linarith) hα0.le
    have hcancel : (N : ℝ) ^ α * (N : ℝ) ^ (-α) = 1 := by
      rw [← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero]
    have hmul : (1 - (2 : ℝ) ^ (-α)) * (N : ℝ) ^ α =
        (N : ℝ) ^ α - (N : ℝ) ^ α * (2 : ℝ) ^ (-α) := by ring
    rw [hmul]; nlinarith [Real.rpow_nonneg hN_pos.le α]

private lemma exists_dilate_kernel_sum_lt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ t : ℕ, 2 ≤ t ∧ ∀ (m : ℤ) (N : ℕ), 1 ≤ N → ∀ i ∈ discreteSymmInterval m N,
      ∑ k ∈ (discreteSymmInterval m (t * N)).erase i, ((k - i).natAbs : ℝ) ^ (α - 1) <
        ((t : ℝ) / 4) *
          ∑ k ∈ (discreteSymmInterval m N).erase i, ((k - i).natAbs : ℝ) ^ (α - 1) := by
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  have h2neg_lt : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set cα : ℝ := (1 - (2 : ℝ) ^ (-α)) / α
  have hcα : 0 < cα := div_pos (sub_pos.mpr h2neg_lt) hα0
  set K : ℝ := (4 * (4 / α) / cα) + 2
  have hK : 0 < K := by positivity
  let t : ℕ := max 2 (⌈K ^ (1 / (1 - α))⌉₊ + 1)
  have ht2 : 2 ≤ t := le_max_left _ _
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_rpow : K < (t : ℝ) ^ (1 - α) := by
    have hceil : K ^ (1 / (1 - α)) < (t : ℝ) := by
      have h1 : K ^ (1 / (1 - α)) ≤ (⌈K ^ (1 / (1 - α))⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈K ^ (1 / (1 - α))⌉₊ + 1 : ℕ) ≤ t := le_max_right _ _
      have h3 : ((⌈K ^ (1 / (1 - α))⌉₊ : ℝ)) + 1 ≤ (t : ℝ) := by exact_mod_cast h2
      linarith
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hK.le _) hceil h1a
    rwa [← Real.rpow_mul hK.le, one_div_mul_cancel h1a.ne', Real.rpow_one] at hpow
  have ht_ineq : (4 / α) * (t : ℝ) ^ α < ((t : ℝ) / 4) * cα := by
    have hmul := mul_lt_mul_of_pos_right ht_rpow (Real.rpow_pos_of_pos ht_pos α)
    rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one] at hmul
    have hK_gt : 4 * (4 / α) / cα < K := by dsimp [K]; linarith
    have hmul2 := lt_trans (mul_lt_mul_of_pos_right hK_gt (Real.rpow_pos_of_pos ht_pos α)) hmul
    rw [div_mul_eq_mul_div, div_lt_iff₀ hcα] at hmul2
    linarith
  refine ⟨t, ht2, fun m N hN i hi ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi_abs : -(N : ℤ) ≤ i - m ∧ i - m ≤ (N : ℤ) :=
    abs_le.mp (mem_discreteSymmInterval_iff_abs.mp hi)
  have hLHS : ∑ k ∈ (discreteSymmInterval m (t * N)).erase i, ((k - i).natAbs : ℝ) ^ (α - 1) ≤
      (4 / α) * (t : ℝ) ^ α * (N : ℝ) ^ α := by
    let f : ℤ → ℕ := fun k ↦ (k - i).natAbs
    have hmaps : Set.MapsTo f ((discreteSymmInterval m (t * N)).erase i)
        (Finset.Icc 1 (2 * t * N)) := by
      intro k hk
      rw [Finset.coe_Icc, Set.mem_Icc]
      rw [Finset.mem_coe, Finset.mem_erase, mem_discreteSymmInterval_iff_abs, abs_le] at hk
      have hne : k - i ≠ 0 := sub_ne_zero.mpr hk.1
      have habs : ((k - i).natAbs : ℤ) = |k - i| := (Int.abs_eq_natAbs _).symm
      have h2t : ((t * N : ℕ) : ℤ) + (N : ℤ) ≤ ((2 * t * N : ℕ) : ℤ) := by
        push_cast; nlinarith [show (1 : ℤ) ≤ (t : ℤ) by exact_mod_cast (by omega : 1 ≤ t)]
      dsimp [f]
      exact ⟨Int.natAbs_pos.mpr hne, by omega⟩
    have hcard_pre : ∀ j ∈ Finset.Icc 1 (2 * t * N),
        (((discreteSymmInterval m (t * N)).erase i).filter (fun k ↦ f k = j)).card ≤ 2 := by
      intro j _
      have hsub : ((discreteSymmInterval m (t * N)).erase i).filter (fun k ↦ f k = j) ⊆
          {i + (j : ℤ), i - (j : ℤ)} := by
        intro k hk
        rw [Finset.mem_filter] at hk
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have habs : ((k - i).natAbs : ℤ) = |k - i| := (Int.abs_eq_natAbs _).symm
        have hkj : |k - i| = (j : ℤ) := by dsimp [f] at hk; omega
        rcases le_total 0 (k - i) with h | h
        · left; rw [abs_of_nonneg h] at hkj; omega
        · right; rw [abs_of_nonpos h] at hkj; omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hfiber : ∑ k ∈ (discreteSymmInterval m (t * N)).erase i, ((k - i).natAbs : ℝ) ^ (α - 1) ≤
        2 * ∑ j ∈ Finset.Icc 1 (2 * t * N), (j : ℝ) ^ (α - 1) := by
      have hgroup := Finset.sum_fiberwise_of_maps_to
        (s := (discreteSymmInterval m (t * N)).erase i) (t := Finset.Icc 1 (2 * t * N))
        (g := f) (f := fun k ↦ ((k - i).natAbs : ℝ) ^ (α - 1)) hmaps
      rw [← hgroup, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hconst : ∑ k ∈ ((discreteSymmInterval m (t * N)).erase i).filter (fun k ↦ f k = j),
          ((k - i).natAbs : ℝ) ^ (α - 1) =
          ((((discreteSymmInterval m (t * N)).erase i).filter (fun k ↦ f k = j)).card : ℝ) *
            (j : ℝ) ^ (α - 1) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_filter] at hk; dsimp [f] at hk; rw [hk.2]
      rw [hconst]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_pre j hj)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hsum_le : ∑ j ∈ Finset.Icc 1 (2 * t * N), (j : ℝ) ^ (α - 1) ≤
        (2 * (t : ℝ) * (N : ℝ)) ^ α / α := by
      simpa [Nat.cast_mul, mul_assoc] using sum_Icc_rpow_sub_one_le hα0 hα1 (2 * t * N)
    have h2_le : (2 : ℝ) ^ α ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hα1.le).trans_eq (Real.rpow_one 2)
    calc ∑ k ∈ (discreteSymmInterval m (t * N)).erase i, ((k - i).natAbs : ℝ) ^ (α - 1)
        ≤ 2 * ∑ j ∈ Finset.Icc 1 (2 * t * N), (j : ℝ) ^ (α - 1) := hfiber
      _ ≤ 2 * ((2 * (t : ℝ) * (N : ℝ)) ^ α / α) := mul_le_mul_of_nonneg_left hsum_le zero_le_two
      _ = (2 * (2 : ℝ) ^ α / α) * (t : ℝ) ^ α * (N : ℝ) ^ α := by
          rw [Real.mul_rpow (by positivity) hN_pos.le, Real.mul_rpow zero_le_two ht_pos.le]; ring
      _ ≤ (4 / α) * (t : ℝ) ^ α * (N : ℝ) ^ α := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (by positivity)
          exact div_le_div_of_nonneg_right (by linarith) hα0.le
  have hRHS_sub : ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ (α - 1) ≤
      ∑ k ∈ (discreteSymmInterval m N).erase i, ((k - i).natAbs : ℝ) ^ (α - 1) := by
    by_cases him : m ≤ i
    · have hsub : (Finset.Icc 1 N).image (fun j : ℕ ↦ i - (j : ℤ)) ⊆
          (discreteSymmInterval m N).erase i := by
        rw [Finset.image_subset_iff]
        intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_erase, mem_discreteSymmInterval_iff_abs, abs_le]
        omega
      calc ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ (α - 1)
          = ∑ k ∈ (Finset.Icc 1 N).image (fun j : ℕ ↦ i - (j : ℤ)),
              ((k - i).natAbs : ℝ) ^ (α - 1) := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show i - (j : ℤ) - i = -((j : ℤ)) by ring, Int.natAbs_neg, Int.natAbs_natCast]
        _ ≤ ∑ k ∈ (discreteSymmInterval m N).erase i, ((k - i).natAbs : ℝ) ^ (α - 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
              Real.rpow_nonneg (Nat.cast_nonneg _) _
    · have hsub : (Finset.Icc 1 N).image (fun j : ℕ ↦ i + (j : ℤ)) ⊆
          (discreteSymmInterval m N).erase i := by
        rw [Finset.image_subset_iff]
        intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_erase, mem_discreteSymmInterval_iff_abs, abs_le]
        omega
      calc ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ (α - 1)
          = ∑ k ∈ (Finset.Icc 1 N).image (fun j : ℕ ↦ i + (j : ℤ)),
              ((k - i).natAbs : ℝ) ^ (α - 1) := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show i + (j : ℤ) - i = (j : ℤ) by ring, Int.natAbs_natCast]
        _ ≤ ∑ k ∈ (discreteSymmInterval m N).erase i, ((k - i).natAbs : ℝ) ^ (α - 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
              Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hRHS_ge : cα * (N : ℝ) ^ α ≤
      ∑ k ∈ (discreteSymmInterval m N).erase i, ((k - i).natAbs : ℝ) ^ (α - 1) :=
    (sum_Icc_rpow_sub_one_ge_const_mul_rpow hα0 hα1 hN).trans hRHS_sub
  calc ∑ k ∈ (discreteSymmInterval m (t * N)).erase i, ((k - i).natAbs : ℝ) ^ (α - 1)
      ≤ (4 / α) * (t : ℝ) ^ α * (N : ℝ) ^ α := hLHS
    _ < (((t : ℝ) / 4) * cα) * (N : ℝ) ^ α :=
        mul_lt_mul_of_pos_right ht_ineq (Real.rpow_pos_of_pos hN_pos α)
    _ = ((t : ℝ) / 4) * (cα * (N : ℝ) ^ α) := by ring
    _ ≤ ((t : ℝ) / 4) *
          ∑ k ∈ (discreteSymmInterval m N).erase i, ((k - i).natAbs : ℝ) ^ (α - 1) :=
        mul_le_mul_of_nonneg_left hRHS_ge (by positivity)

private lemma isDiscreteApInfty_of_weighted_BMO {α p C : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp : p = 1 / α) {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω)
    (hbound : ∀ (m : ℤ) (N : ℕ) (x : ℤ → ℝ),
      Summable (fun i ↦ |x i| ^ p * (ω i) ^ p) →
      (∀ k : ℤ, Summable (fun i : ℤ ↦
        if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α))) →
      (Finset.sup' (discreteSymmInterval m N) (discreteSymmInterval_nonempty m N) ω) *
        discreteMeanOscillation (discreteIntRieszPotential α x) m N ≤
          C * (∑' k : ℤ, |x k| ^ p * (ω k) ^ p) ^ (1 / p)) :
    IsDiscreteApInfty p ω := by
  obtain ⟨hp0, hp1, hp'0, h1p, h1p'⟩ := conjugate_exponent_props hα0 hα1 hp
  have hpm1 : 0 < p - 1 := sub_pos.mpr hp1
  set p' : ℝ := p / (p - 1)
  obtain ⟨t, ht2, ht_ker⟩ := exists_dilate_kernel_sum_lt hα0 hα1
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [isDiscreteApInfty_iff_symmInterval hp1 hω]
  refine ⟨max 1 (4 * (1 + (t : ℝ)) * C), zero_lt_one.trans_le (le_max_left _ _),
    fun m N k hk ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [discreteSymmInterval_zero, Finset.mem_singleton] at hk
    subst hk
    simp only [discreteSymmInterval_zero, Finset.sum_singleton, Finset.card_singleton,
      Nat.cast_one, div_one]
    rw [← Real.rpow_mul (hω.nonneg k), neg_mul, mul_one_div_cancel hp'0.ne', Real.rpow_neg_one,
      mul_inv_cancel₀ (hω.pos k).ne']
    exact le_max_left _ _
  · let S : Finset ℤ := discreteSymmInterval m N
    let tS : Finset ℤ := discreteSymmInterval m (t * N)
    have hS_sub_tS : S ⊆ tS := discreteSymmInterval_dilate_mono m N (by omega : 1 ≤ t)
    have hcardS_pos : (0 : ℝ) < (S.card : ℝ) :=
      Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos
    have hcardtS_pos : (0 : ℝ) < (tS.card : ℝ) :=
      Nat.cast_pos.mpr (discreteSymmInterval_nonempty m (t * N)).card_pos
    have hcardS_ge3 : (3 : ℝ) ≤ (S.card : ℝ) := by
      dsimp [S]; rw [card_discreteSymmInterval]; push_cast
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hcardtS_le : (tS.card : ℝ) ≤ (t : ℝ) * (S.card : ℝ) := by
      dsimp [S, tS]; rw [card_discreteSymmInterval, card_discreteSymmInterval]; push_cast
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    let x : ℤ → ℝ := fun i ↦ if i ∈ S then (ω i) ^ (-p') else 0
    have hx_nonneg : ∀ i, 0 ≤ x i := fun i ↦ by
      dsimp [x]; split_ifs
      · exact Real.rpow_nonneg (hω.nonneg i) _
      · exact le_rfl
    have hx_supp : ∀ i, i ∉ S → x i = 0 := fun i hi ↦ by dsimp [x]; rw [ite_eq_right hi]
    have hx_lp : Summable (fun i ↦ |x i| ^ p * (ω i) ^ p) :=
      summable_of_ne_finset_zero (s := S) fun i hi ↦ by
        simp [hx_supp i hi, Real.zero_rpow hp0.ne']
    have hx_I : ∀ j : ℤ, Summable (fun i : ℤ ↦
        if i = j then (0 : ℝ) else |x i| / ((j - i).natAbs : ℝ) ^ (1 - α)) := fun j ↦
      summable_of_ne_finset_zero (s := S) fun i hi ↦ by simp [hx_supp i hi]
    let A : ℝ := ∑ i ∈ S, (ω i) ^ (-p')
    have hA_pos : 0 < A := Finset.sum_pos
      (fun i _ ↦ Real.rpow_pos_of_pos (hω.pos i) _) (discreteSymmInterval_nonempty m N)
    have hx_tsum : ∑' i : ℤ, |x i| ^ p * (ω i) ^ p = A := by
      rw [tsum_eq_sum (s := S) fun i hi ↦ by simp [hx_supp i hi, Real.zero_rpow hp0.ne']]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      dsimp [x]
      rw [ite_eq_left hi, abs_of_nonneg (Real.rpow_nonneg (hω.nonneg i) _),
        ← Real.rpow_mul (hω.nonneg i), ← Real.rpow_add (hω.pos i)]
      congr 1; dsimp [p']; field_simp [hpm1.ne']; ring
    set y : ℤ → ℝ := discreteIntRieszPotential α x
    have hy_nonneg : ∀ j : ℤ, 0 ≤ y j := discreteIntRieszPotential_nonneg hx_nonneg
    set yS : ℝ := (1 / (S.card : ℝ)) * ∑ j ∈ S, y j
    set ytS : ℝ := (1 / (tS.card : ℝ)) * ∑ j ∈ tS, y j
    have hsum_riesz : ∀ U : Finset ℤ, S ⊆ U →
        ∑ j ∈ U, discreteIntRieszPotential α x j =
          ∑ i ∈ S, x i * ∑ j ∈ U.erase i, ((j - i).natAbs : ℝ) ^ (α - 1) := by
      intro U hSU
      calc ∑ j ∈ U, discreteIntRieszPotential α x j
          = ∑ j ∈ U, ∑ i ∈ S.erase j, x i / ((j - i).natAbs : ℝ) ^ (1 - α) :=
            Finset.sum_congr rfl fun j _ ↦ discreteIntRieszPotential_eq_sum_of_support hx_supp j
        _ = ∑ j ∈ U, ∑ i ∈ S,
              (if i = j then (0 : ℝ) else x i * ((j - i).natAbs : ℝ) ^ (α - 1)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hjS : j ∈ S
            · rw [← Finset.sum_erase_add S _ hjS, ite_eq_left rfl, add_zero]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [ite_eq_right (Finset.ne_of_mem_erase hi), div_eq_mul_inv,
                ← Real.rpow_neg (Nat.cast_nonneg _), neg_sub]
            · rw [Finset.erase_eq_of_notMem hjS]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [ite_eq_right (fun h : i = j ↦ hjS (h ▸ hi)), div_eq_mul_inv,
                ← Real.rpow_neg (Nat.cast_nonneg _), neg_sub]
        _ = ∑ i ∈ S, ∑ j ∈ U,
              (if i = j then (0 : ℝ) else x i * ((j - i).natAbs : ℝ) ^ (α - 1)) :=
            Finset.sum_comm
        _ = ∑ i ∈ S, x i * ∑ j ∈ U.erase i, ((j - i).natAbs : ℝ) ^ (α - 1) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [← Finset.sum_erase_add U _ (hSU hi), ite_eq_left rfl, add_zero, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]
    have hyS_eq : yS = (1 / (S.card : ℝ)) *
        ∑ i ∈ S, x i * ∑ j ∈ S.erase i, ((j - i).natAbs : ℝ) ^ (α - 1) := by
      dsimp [yS, y]; rw [hsum_riesz S Finset.Subset.rfl]
    have hytS_eq : ytS = (1 / (S.card : ℝ)) *
        ∑ i ∈ S, x i * (((S.card : ℝ) / (tS.card : ℝ)) *
          ∑ j ∈ tS.erase i, ((j - i).natAbs : ℝ) ^ (α - 1)) := by
      dsimp [ytS, y]
      rw [hsum_riesz tS hS_sub_tS, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hcardS_pos.ne', hcardtS_pos.ne']
    have hdiff_ge : (1 / 2 : ℝ) * yS ≤ yS - ytS := by
      rw [hyS_eq, hytS_eq, ← mul_sub, ← Finset.sum_sub_distrib,
        ← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc]
      conv_lhs => arg 2; rw [Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_)
        (one_div_nonneg.mpr hcardS_pos.le)
      rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc, ← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (hx_nonneg i)
      have hratio : (S.card : ℝ) / (tS.card : ℝ) ≤ 3 / (2 * (t : ℝ)) := by
        rw [div_le_div_iff₀ hcardtS_pos (by positivity)]
        dsimp [S, tS]; rw [card_discreteSymmInterval, card_discreteSymmInterval]; push_cast
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith [mul_le_mul_of_nonneg_left hN1 (show (0 : ℝ) ≤ 2 * (t : ℝ) by positivity)]
      have hker := (ht_ker m N hN i hi).le
      have hsum_nonneg : 0 ≤ ∑ j ∈ tS.erase i, ((j - i).natAbs : ℝ) ^ (α - 1) :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hprod : ((S.card : ℝ) / (tS.card : ℝ)) *
          ∑ j ∈ tS.erase i, ((j - i).natAbs : ℝ) ^ (α - 1) ≤
          (3 / 8 : ℝ) * ∑ j ∈ S.erase i, ((j - i).natAbs : ℝ) ^ (α - 1) := by
        calc ((S.card : ℝ) / (tS.card : ℝ)) *
              ∑ j ∈ tS.erase i, ((j - i).natAbs : ℝ) ^ (α - 1)
            ≤ (3 / (2 * (t : ℝ))) * ∑ j ∈ tS.erase i, ((j - i).natAbs : ℝ) ^ (α - 1) :=
              mul_le_mul_of_nonneg_right hratio hsum_nonneg
          _ ≤ (3 / (2 * (t : ℝ))) * (((t : ℝ) / 4) *
                ∑ j ∈ S.erase i, ((j - i).natAbs : ℝ) ^ (α - 1)) :=
              mul_le_mul_of_nonneg_left hker (by positivity)
          _ = (3 / 8 : ℝ) * ∑ j ∈ S.erase i, ((j - i).natAbs : ℝ) ^ (α - 1) := by
              field_simp [ht_pos.ne']; ring
      linarith [Finset.sum_nonneg (s := S.erase i)
        (fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg ((j - i).natAbs)) (α - 1))]
    set BS : ℝ := Finset.sup' S (discreteSymmInterval_nonempty m N) ω
    set BtS : ℝ := Finset.sup' tS (discreteSymmInterval_nonempty m (t * N)) ω
    have hBS_pos : 0 < BS := lt_of_lt_of_le (hω.pos m)
      (Finset.le_sup' ω (self_mem_discreteSymmInterval m N))
    have hBS_le_BtS : BS ≤ BtS :=
      Finset.sup'_le _ _ fun j hj ↦ Finset.le_sup' ω (hS_sub_tS hj)
    have hosc_upper : BS * (yS - ytS) ≤ (1 + (t : ℝ)) * C * A ^ (1 / p) := by
      have hsplit : yS - ytS ≤
          discreteMeanOscillation y m N + (t : ℝ) * discreteMeanOscillation y m (t * N) := by
        have h1 : yS - ytS = (1 / (S.card : ℝ)) * ∑ _ ∈ S, (yS - ytS) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
            one_div_mul_cancel hcardS_pos.ne', one_mul]
        have h2 : ∑ _ ∈ S, (yS - ytS) ≤
            (∑ j ∈ S, |y j - yS|) + (∑ j ∈ S, |y j - ytS|) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans ?_
          simpa only [sub_sub_sub_cancel_left, add_comm] using abs_sub (y j - ytS) (y j - yS)
        have h3 : (1 / (S.card : ℝ)) * ∑ j ∈ S, |y j - ytS| ≤
            (t : ℝ) * discreteMeanOscillation y m (t * N) := by
          rw [discreteMeanOscillation_def]
          have hsub_sum : ∑ j ∈ S, |y j - ytS| ≤ ∑ j ∈ tS, |y j - ytS| :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub_tS fun _ _ _ ↦ abs_nonneg _
          calc (1 / (S.card : ℝ)) * ∑ j ∈ S, |y j - ytS|
              ≤ (1 / (S.card : ℝ)) * ∑ j ∈ tS, |y j - ytS| :=
                mul_le_mul_of_nonneg_left hsub_sum (one_div_nonneg.mpr hcardS_pos.le)
            _ = ((tS.card : ℝ) / (S.card : ℝ)) *
                  ((1 / (tS.card : ℝ)) * ∑ j ∈ tS, |y j - ytS|) := by
                rw [← mul_assoc]
                congr 1
                rw [mul_one_div, div_div, mul_comm (S.card : ℝ), ← div_div,
                  div_self hcardtS_pos.ne']
            _ ≤ (t : ℝ) * ((1 / (tS.card : ℝ)) * ∑ j ∈ tS, |y j - ytS|) :=
                mul_le_mul_of_nonneg_right ((div_le_iff₀ hcardS_pos).mpr hcardtS_le)
                  (mul_nonneg (one_div_nonneg.mpr hcardtS_pos.le)
                    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        rw [h1]
        calc (1 / (S.card : ℝ)) * ∑ _ ∈ S, (yS - ytS)
            ≤ (1 / (S.card : ℝ)) * ((∑ j ∈ S, |y j - yS|) + (∑ j ∈ S, |y j - ytS|)) :=
              mul_le_mul_of_nonneg_left h2 (one_div_nonneg.mpr hcardS_pos.le)
          _ = discreteMeanOscillation y m N + (1 / (S.card : ℝ)) * ∑ j ∈ S, |y j - ytS| := by
              rw [discreteMeanOscillation_def]; ring
          _ ≤ discreteMeanOscillation y m N + (t : ℝ) * discreteMeanOscillation y m (t * N) :=
              add_le_add_right h3 _
      have hb1 := hbound m N x hx_lp hx_I
      have hb2 := hbound m (t * N) x hx_lp hx_I
      rw [hx_tsum] at hb1 hb2
      have hmo_t_nonneg := discreteMeanOscillation_nonneg y m (t * N)
      calc BS * (yS - ytS)
          ≤ BS * (discreteMeanOscillation y m N +
              (t : ℝ) * discreteMeanOscillation y m (t * N)) :=
            mul_le_mul_of_nonneg_left hsplit hBS_pos.le
        _ ≤ BS * discreteMeanOscillation y m N +
              (t : ℝ) * (BtS * discreteMeanOscillation y m (t * N)) := by
            rw [mul_add, mul_left_comm BS]; gcongr
        _ ≤ C * A ^ (1 / p) + (t : ℝ) * (C * A ^ (1 / p)) :=
            add_le_add hb1 (mul_le_mul_of_nonneg_left hb2 ht_pos.le)
        _ = (1 + (t : ℝ)) * C * A ^ (1 / p) := by ring
    have hyS_lower : (1 / 2 : ℝ) * ((S.card : ℝ) ^ (α - 1) * A) ≤ yS := by
      have hpair_le : ∀ j ∈ S, ∀ i ∈ S.erase j,
          (S.card : ℝ) ^ (α - 1) ≤ ((j - i).natAbs : ℝ) ^ (α - 1) := by
        intro j hj i hi
        rw [Finset.mem_erase, mem_discreteSymmInterval_iff_abs, abs_le] at hi
        rw [mem_discreteSymmInterval_iff_abs, abs_le] at hj
        have hpos : (0 : ℝ) < ((j - i).natAbs : ℝ) :=
          Nat.cast_pos.mpr (Int.natAbs_pos.mpr (sub_ne_zero.mpr hi.1.symm))
        have hle_card : ((j - i).natAbs : ℝ) ≤ (S.card : ℝ) := by
          dsimp [S]; rw [card_discreteSymmInterval]; push_cast
          have habs : ((j - i).natAbs : ℤ) = |j - i| := (Int.abs_eq_natAbs _).symm
          exact_mod_cast (by omega : ((j - i).natAbs : ℤ) ≤ 2 * (N : ℤ) + 1)
        exact Real.rpow_le_rpow_of_nonpos hpos hle_card (by linarith)
      have hdbl : ∑ j ∈ S, ∑ i ∈ S.erase j, (ω i) ^ (-p') =
          ((S.card : ℝ) - 1) * A := by
        calc ∑ j ∈ S, ∑ i ∈ S.erase j, (ω i) ^ (-p')
            = ∑ j ∈ S, ∑ i ∈ S, (if i = j then (0 : ℝ) else (ω i) ^ (-p')) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [← Finset.sum_erase_add S _ hj, ite_eq_left rfl, add_zero]
              exact Finset.sum_congr rfl fun i hi ↦
                (ite_eq_right (Finset.ne_of_mem_erase hi)).symm
          _ = ∑ i ∈ S, ∑ j ∈ S, (if i = j then (0 : ℝ) else (ω i) ^ (-p')) := Finset.sum_comm
          _ = ∑ i ∈ S, ((S.card : ℝ) - 1) * (ω i) ^ (-p') := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [← Finset.sum_erase_add S _ hi, ite_eq_left rfl, add_zero,
                Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj).symm,
                Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi,
                Nat.cast_sub (discreteSymmInterval_nonempty m N).card_pos, Nat.cast_one]
          _ = ((S.card : ℝ) - 1) * A := by rw [← Finset.mul_sum]
      have hhalf : (1 / 2 : ℝ) ≤ ((S.card : ℝ) - 1) / (S.card : ℝ) := by
        rw [div_le_div_iff₀ zero_lt_two hcardS_pos]; linarith
      dsimp [yS, y]
      calc (1 / 2 : ℝ) * ((S.card : ℝ) ^ (α - 1) * A)
          ≤ (((S.card : ℝ) - 1) / (S.card : ℝ)) * ((S.card : ℝ) ^ (α - 1) * A) :=
            mul_le_mul_of_nonneg_right hhalf (by positivity)
        _ = (1 / (S.card : ℝ)) * ((((S.card : ℝ) - 1) * A) * (S.card : ℝ) ^ (α - 1)) := by ring
        _ = (1 / (S.card : ℝ)) *
              ∑ j ∈ S, ∑ i ∈ S.erase j, (ω i) ^ (-p') * (S.card : ℝ) ^ (α - 1) := by
            rw [← hdbl, Finset.sum_mul]; congr 1
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
        _ ≤ (1 / (S.card : ℝ)) *
              ∑ j ∈ S, ∑ i ∈ S.erase j, x i / ((j - i).natAbs : ℝ) ^ (1 - α) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
              Finset.sum_le_sum fun i hi ↦ ?_) (one_div_nonneg.mpr hcardS_pos.le)
            dsimp [x]
            rw [ite_eq_left (Finset.mem_erase.mp hi).2, div_eq_mul_inv,
              ← Real.rpow_neg (Nat.cast_nonneg _), neg_sub]
            exact mul_le_mul_of_nonneg_left (hpair_le j hj i hi)
              (Real.rpow_nonneg (hω.nonneg i) _)
        _ = (1 / (S.card : ℝ)) * ∑ j ∈ S, discreteIntRieszPotential α x j := by
            congr 1; exact Finset.sum_congr rfl fun j _ ↦
              (discreteIntRieszPotential_eq_sum_of_support hx_supp j).symm
    have hBS_bound : BS * (A / (S.card : ℝ)) ^ (1 / p') ≤ 4 * (1 + (t : ℝ)) * C := by
      have hA_split : A = A ^ (1 / p') * A ^ (1 / p) := by
        rw [← Real.rpow_add hA_pos, h1p, h1p', sub_add_cancel, Real.rpow_one]
      have hcard_inv : (S.card : ℝ) ^ (α - 1) = ((S.card : ℝ) ^ (1 / p'))⁻¹ := by
        rw [← Real.rpow_neg hcardS_pos.le, h1p', neg_sub]
      have hprod_eq : (BS * (A / (S.card : ℝ)) ^ (1 / p')) * A ^ (1 / p) =
          BS * ((S.card : ℝ) ^ (α - 1) * A) := by
        rw [Real.div_rpow hA_pos.le hcardS_pos.le, div_eq_mul_inv, ← hcard_inv]
        calc (BS * (A ^ (1 / p') * (S.card : ℝ) ^ (α - 1))) * A ^ (1 / p)
            = BS * ((S.card : ℝ) ^ (α - 1) * (A ^ (1 / p') * A ^ (1 / p))) := by ring
          _ = BS * ((S.card : ℝ) ^ (α - 1) * A) := by rw [← hA_split]
      have hmain : BS * ((S.card : ℝ) ^ (α - 1) * A) ≤
          (4 * (1 + (t : ℝ)) * C) * A ^ (1 / p) := by nlinarith
      rw [← hprod_eq] at hmain
      exact le_of_mul_le_mul_right hmain (Real.rpow_pos_of_pos hA_pos _)
    calc ω k * ((∑ i ∈ S, (ω i) ^ (-p')) / (S.card : ℝ)) ^ (1 / p')
        ≤ BS * (A / (S.card : ℝ)) ^ (1 / p') :=
          mul_le_mul_of_nonneg_right (Finset.le_sup' ω hk)
            (Real.rpow_nonneg (div_nonneg hA_pos.le hcardS_pos.le) _)
      _ ≤ 4 * (1 + (t : ℝ)) * C := hBS_bound
      _ ≤ max 1 (4 * (1 + (t : ℝ)) * C) := le_max_right _ _

/-! ### 2. Theorem 3.7: `ω ∈ A(p, ∞)` iff Weighted Discrete BMO Bound for `I_α` -/

/-- Characterization of discrete $\mathcal{A}(p, \infty)$ weights via weighted discrete mean
oscillation bounds for the discrete Riesz potential $I_\alpha$ at the endpoint $p = 1/\alpha$.

Source correspondence: Hu, Hao, Li, Theorem 3.7, eq. (3.9). -/
theorem theorem_3_7_discreteApInfty_iff_weighted_BMO {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp : p = 1 / α) {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) :
    IsDiscreteApInfty p ω ↔
      ∃ C > 0, ∀ (m : ℤ) (N : ℕ) (x : ℤ → ℝ),
        Summable (fun i ↦ |x i| ^ p * (ω i) ^ p) →
        (∀ k : ℤ, Summable (fun i : ℤ ↦
          if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α))) →
        (Finset.sup' (discreteSymmInterval m N) (discreteSymmInterval_nonempty m N) ω) *
          discreteMeanOscillation (discreteIntRieszPotential α x) m N ≤
            C * (∑' k : ℤ, |x k| ^ p * (ω k) ^ p) ^ (1 / p) := by
  constructor
  · exact theorem_3_7_weighted_BMO_of_discreteApInfty hα0 hα1 hp hω
  · rintro ⟨C, _, hbound⟩
    exact isDiscreteApInfty_of_weighted_BMO hα0 hα1 hp hω hbound

/-! ### 3. Corollary 3.8 Repair & Counterexamples to the Literal `‖ω‖_{ℓ^∞}⁻¹` Bound -/

/-- Sharp repair of Corollary 3.8: under `ω ∈ A(p, ∞)` and a uniform positive lower bound
`0 < c ≤ ω k` for all `k : ℤ` (so `sup_{k ∈ S_{m,N}} ω k ≥ c` on every symmetric interval), the
discrete Riesz potential `I_α x` lies in `BMO(ℤ)` with bound proportional to `c⁻¹`.

Source correspondence: Hu, Hao, Li, Corollary 3.8 (repaired lower bound). -/
theorem corollary_3_8_repair {α p c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp : p = 1 / α)
    {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (hApI : IsDiscreteApInfty p ω)
    (hc0 : 0 < c) (hc : ∀ k : ℤ, c ≤ ω k) :
    ∃ C > 0, ∀ (x : ℤ → ℝ),
      Summable (fun i ↦ |x i| ^ p * (ω i) ^ p) →
      (∀ k : ℤ, Summable (fun i : ℤ ↦
        if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α))) →
      discreteSymmBMOENorm (discreteIntRieszPotential α x) ≤
        ENNReal.ofReal (C * c⁻¹ * (∑' k : ℤ, |x k| ^ p * (ω k) ^ p) ^ (1 / p)) := by
  obtain ⟨C, hC0, hbound⟩ :=
    (theorem_3_7_discreteApInfty_iff_weighted_BMO hα0 hα1 hp hω).mp hApI
  refine ⟨C, hC0, fun x hx hI ↦ discreteSymmBMOENorm_le_of_meanOscillation_le fun m N ↦ ?_⟩
  have hc_le_sup : c ≤
      Finset.sup' (discreteSymmInterval m N) (discreteSymmInterval_nonempty m N) ω :=
    (hc m).trans (Finset.le_sup' ω (self_mem_discreteSymmInterval m N))
  have hmo_nonneg := discreteMeanOscillation_nonneg (discreteIntRieszPotential α x) m N
  have hmul : c * discreteMeanOscillation (discreteIntRieszPotential α x) m N ≤
      C * (∑' k : ℤ, |x k| ^ p * (ω k) ^ p) ^ (1 / p) :=
    (mul_le_mul_of_nonneg_right hc_le_sup hmo_nonneg).trans (hbound m N x hx hI)
  calc discreteMeanOscillation (discreteIntRieszPotential α x) m N
      = c⁻¹ * (c * discreteMeanOscillation (discreteIntRieszPotential α x) m N) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]
    _ ≤ c⁻¹ * (C * (∑' k : ℤ, |x k| ^ p * (ω k) ^ p) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc0.le)
    _ = C * c⁻¹ * (∑' k : ℤ, |x k| ^ p * (ω k) ^ p) ^ (1 / p) := by ring

private lemma isDiscreteApInfty_of_bounds {p c M : ℝ} (hp1 : 1 < p) (hc0 : 0 < c)
    {ω : ℤ → ℝ} (hlo : ∀ k : ℤ, c ≤ ω k) (hhi : ∀ k : ℤ, ω k ≤ M) :
    IsDiscreteApInfty p ω := by
  have hω : IsDiscreteWeight ω := fun k ↦ lt_of_lt_of_le hc0 (hlo k)
  have hpm1 : 0 < p - 1 := sub_pos.mpr hp1
  set p' : ℝ := p / (p - 1)
  have hp'0 : 0 < p' := div_pos (zero_lt_one.trans hp1) hpm1
  have hM0 : 0 < M := lt_of_lt_of_le hc0 ((hlo 0).trans (hhi 0))
  rw [isDiscreteApInfty_iff_symmInterval hp1 hω]
  refine ⟨M * c⁻¹, mul_pos hM0 (inv_pos.mpr hc0), fun m N k _ ↦ ?_⟩
  let S : Finset ℤ := discreteSymmInterval m N
  have hcardS_pos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos
  have havg_le : (∑ j ∈ S, (ω j) ^ (-p')) / (S.card : ℝ) ≤ c ^ (-p') := by
    rw [div_le_iff₀ hcardS_pos]
    calc ∑ j ∈ S, (ω j) ^ (-p')
        ≤ ∑ _ ∈ S, c ^ (-p') := Finset.sum_le_sum fun j _ ↦
          Real.rpow_le_rpow_of_nonpos hc0 (hlo j) (by linarith)
      _ = c ^ (-p') * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have havg_nonneg : 0 ≤ (∑ j ∈ S, (ω j) ^ (-p')) / (S.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hω.nonneg j) _) hcardS_pos.le
  have hrpow_le : ((∑ j ∈ S, (ω j) ^ (-p')) / (S.card : ℝ)) ^ (1 / p') ≤ c⁻¹ := by
    calc ((∑ j ∈ S, (ω j) ^ (-p')) / (S.card : ℝ)) ^ (1 / p')
        ≤ (c ^ (-p')) ^ (1 / p') :=
          Real.rpow_le_rpow havg_nonneg havg_le (one_div_nonneg.mpr hp'0.le)
      _ = c⁻¹ := by
          rw [← Real.rpow_mul hc0.le, neg_mul, mul_one_div_cancel hp'0.ne', Real.rpow_neg_one]
  exact mul_le_mul (hhi k) hrpow_le (Real.rpow_nonneg havg_nonneg _) hM0.le

private lemma single_zero_summable_props {α p : ℝ} (hp0 : 0 < p) (ω : ℤ → ℝ) :
    Summable (fun i : ℤ ↦ |(Pi.single 0 (1 : ℝ) : ℤ → ℝ) i| ^ p * (ω i) ^ p) ∧
    (∀ k : ℤ, Summable (fun i : ℤ ↦
      if i = k then (0 : ℝ) else |(Pi.single 0 (1 : ℝ) : ℤ → ℝ) i| /
        ((k - i).natAbs : ℝ) ^ (1 - α))) ∧
    (∑' k : ℤ, |(Pi.single 0 (1 : ℝ) : ℤ → ℝ) k| ^ p * (ω k) ^ p) = (ω 0) ^ p := by
  refine ⟨?_, ?_, ?_⟩
  · exact summable_of_ne_finset_zero (s := {0}) fun i hi ↦ by
      rw [Finset.mem_singleton] at hi; simp [hi, Real.zero_rpow hp0.ne']
  · intro k
    exact summable_of_ne_finset_zero (s := {0}) fun i hi ↦ by
      rw [Finset.mem_singleton] at hi; simp [hi]
  · rw [tsum_eq_single (0 : ℤ) fun i hi ↦ by simp [hi, Real.zero_rpow hp0.ne']]; simp

private lemma rieszPotential_single_zero_bmo_ge (α : ℝ) :
    ENNReal.ofReal (4 / 9) ≤
      discreteSymmBMOENorm (discreteIntRieszPotential α (Pi.single 0 1)) := by
  let x₀ : ℤ → ℝ := Pi.single 0 1
  let y : ℤ → ℝ := discreteIntRieszPotential α x₀
  have hsupp : ∀ i : ℤ, i ∉ ({0} : Finset ℤ) → x₀ i = 0 := fun i hi ↦
    Pi.single_eq_of_ne (fun h : i = 0 ↦ hi (Finset.mem_singleton.mpr h)) 1
  have hy0 : y 0 = 0 := by
    dsimp [y]; rw [discreteIntRieszPotential_eq_sum_of_support hsupp 0]; simp
  have hy1 : y 1 = 1 := by
    dsimp [y]; rw [discreteIntRieszPotential_eq_sum_of_support hsupp 1,
      Finset.erase_eq_of_notMem (by decide), Finset.sum_singleton]; simp [x₀]
  have hym1 : y (-1) = 1 := by
    dsimp [y]; rw [discreteIntRieszPotential_eq_sum_of_support hsupp (-1),
      Finset.erase_eq_of_notMem (by decide), Finset.sum_singleton]; simp [x₀]
  have hS01 : discreteSymmInterval 0 1 = {-1, 0, 1} := by decide
  have hmo : discreteMeanOscillation y 0 1 = 4 / 9 := by
    rw [discreteMeanOscillation_def, hS01]
    have hcardN : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
    rw [hcardN]
    simp only [Nat.cast_ofNat, Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)),
      Finset.sum_singleton, hym1, hy0, hy1]
    norm_num
  by_contra hnot
  push Not at hnot
  have hne_top : discreteSymmBMOENorm y ≠ ⊤ := ne_top_of_lt hnot
  have hle := (discreteSymmBMOENorm_le_iff).mp (ENNReal.ofReal_toReal hne_top).ge 0 1
  rw [← discreteMeanOscillation_eq_div, hmo] at hle
  have hlt_real : (discreteSymmBMOENorm y).toReal < 4 / 9 := by
    have h := (ENNReal.toReal_lt_toReal hne_top ENNReal.ofReal_ne_top).mpr hnot
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  have hle_real := (ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg)).mp hle
  linarith

/-- Counterexample to the literal inequality in Corollary 3.8 (`main.tex:438`) via large
`‖ω‖_{ℓ^∞}`: taking `ω(0) = 1` and `ω(k) = max 1 (3 C_α)` for `k ≠ 0` gives `ω ∈ A(p, ∞)`
and `‖ω‖_{ℓ^∞} ≥ 3 C_α`, whereas `x = δ_0` has `‖x‖_{ℓ^p_{ω^p}} = 1` and
`‖I_α x‖_{BMO} ≥ 4/9`.

Source correspondence: Hu, Hao, Li, Corollary 3.8 (counterexample to `‖ω‖_{ℓ^∞}⁻¹` factor). -/
theorem corollary_3_8_counterexample_inverted_bound {α p C_α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp : p = 1 / α) (hC0 : 0 < C_α) :
    ∃ (ω : ℤ → ℝ) (x : ℤ → ℝ),
      IsDiscreteWeight ω ∧ IsDiscreteApInfty p ω ∧ BddAbove (Set.range ω) ∧
      Summable (fun i ↦ |x i| ^ p * (ω i) ^ p) ∧
      (∀ k : ℤ, Summable (fun i : ℤ ↦
        if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α))) ∧
      ENNReal.ofReal (C_α * (sSup (Set.range ω))⁻¹ *
        (∑' k : ℤ, |x k| ^ p * (ω k) ^ p) ^ (1 / p)) <
          discreteSymmBMOENorm (discreteIntRieszPotential α x) := by
  have hp0 : 0 < p := hp ▸ one_div_pos.mpr hα0
  have hp1 : 1 < p := hp ▸ one_lt_one_div hα0 hα1
  set M : ℝ := max 1 (3 * C_α)
  have hM1 : 1 ≤ M := le_max_left 1 (3 * C_α)
  let ω : ℤ → ℝ := fun k ↦ if k = 0 then 1 else M
  let x : ℤ → ℝ := Pi.single 0 1
  have hlo : ∀ k : ℤ, 1 ≤ ω k := fun k ↦ by dsimp [ω]; split_ifs <;> linarith
  have hhi : ∀ k : ℤ, ω k ≤ M := fun k ↦ by dsimp [ω]; split_ifs <;> linarith
  have hω : IsDiscreteWeight ω := fun k ↦ lt_of_lt_of_le zero_lt_one (hlo k)
  have hApI : IsDiscreteApInfty p ω := isDiscreteApInfty_of_bounds hp1 zero_lt_one hlo hhi
  have hbdd : BddAbove (Set.range ω) := ⟨M, by rintro _ ⟨k, rfl⟩; exact hhi k⟩
  have hsup : sSup (Set.range ω) = M := by
    apply le_antisymm (csSup_le (Set.range_nonempty ω) (by rintro _ ⟨k, rfl⟩; exact hhi k))
    have h1 : ω 1 = M := by simp [ω]
    exact h1 ▸ le_csSup hbdd ⟨1, rfl⟩
  obtain ⟨hx_lp, hx_I, hx_sum⟩ := single_zero_summable_props (α := α) hp0 ω
  refine ⟨ω, x, hω, hApI, hbdd, hx_lp, hx_I, ?_⟩
  rw [hsup, hx_sum]
  simp only [ω, ↓reduceIte, Real.one_rpow, mul_one]
  have hle_third : C_α * M⁻¹ ≤ 1 / 3 := by
    have h3 : 3 * C_α ≤ M := le_max_right 1 (3 * C_α)
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith : 0 < M) (by norm_num)]
    linarith
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith) |>.trans_le
    (rieszPotential_single_zero_bmo_ge α)

/-- Second counterexample to the literal inequality in Corollary 3.8 (`main.tex:438`), even with
`‖ω‖_{ℓ^∞} = 1`: taking `ω(0) = min (1/2) (1 / (3 C_α))` and `ω(k) = 1` for `k ≠ 0` gives
`ω ∈ A(p, ∞)` and `‖ω‖_{ℓ^∞} = 1`, whereas `x = δ_0` has `‖x‖_{ℓ^p_{ω^p}} = ω(0) ≤ 1/(3 C_α)`
and `‖I_α x‖_{BMO} ≥ 4/9`.

Source correspondence: Hu, Hao, Li, Corollary 3.8 (counterexample at `‖ω‖_{ℓ^∞} = 1`). -/
theorem corollary_3_8_counterexample_unbounded_inv {α p C_α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp : p = 1 / α) (hC0 : 0 < C_α) :
    ∃ (ω : ℤ → ℝ) (x : ℤ → ℝ),
      IsDiscreteWeight ω ∧ IsDiscreteApInfty p ω ∧ sSup (Set.range ω) = 1 ∧
      Summable (fun i ↦ |x i| ^ p * (ω i) ^ p) ∧
      (∀ k : ℤ, Summable (fun i : ℤ ↦
        if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α))) ∧
      ENNReal.ofReal (C_α * (sSup (Set.range ω))⁻¹ *
        (∑' k : ℤ, |x k| ^ p * (ω k) ^ p) ^ (1 / p)) <
          discreteSymmBMOENorm (discreteIntRieszPotential α x) := by
  have hp0 : 0 < p := hp ▸ one_div_pos.mpr hα0
  have hp1 : 1 < p := hp ▸ one_lt_one_div hα0 hα1
  set c : ℝ := min (1 / 2) (1 / (3 * C_α))
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  have hc1 : c ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let ω : ℤ → ℝ := fun k ↦ if k = 0 then c else 1
  let x : ℤ → ℝ := Pi.single 0 1
  have hlo : ∀ k : ℤ, c ≤ ω k := fun k ↦ by dsimp [ω]; split_ifs <;> linarith
  have hhi : ∀ k : ℤ, ω k ≤ 1 := fun k ↦ by dsimp [ω]; split_ifs <;> linarith
  have hω : IsDiscreteWeight ω := fun k ↦ lt_of_lt_of_le hc0 (hlo k)
  have hApI : IsDiscreteApInfty p ω := isDiscreteApInfty_of_bounds hp1 hc0 hlo hhi
  have hbdd : BddAbove (Set.range ω) := ⟨1, by rintro _ ⟨k, rfl⟩; exact hhi k⟩
  have hsup : sSup (Set.range ω) = 1 := by
    apply le_antisymm (csSup_le (Set.range_nonempty ω) (by rintro _ ⟨k, rfl⟩; exact hhi k))
    have h1 : ω 1 = 1 := by simp [ω]
    exact h1 ▸ le_csSup hbdd ⟨1, rfl⟩
  obtain ⟨hx_lp, hx_I, hx_sum⟩ := single_zero_summable_props (α := α) hp0 ω
  refine ⟨ω, x, hω, hApI, hsup, hx_lp, hx_I, ?_⟩
  rw [hsup, inv_one, mul_one, hx_sum]
  simp only [ω, ↓reduceIte]
  rw [← Real.rpow_mul hc0.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hle_third : C_α * c ≤ 1 / 3 := by
    calc C_α * c ≤ C_α * (1 / (3 * C_α)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hC0.le
      _ = 1 / 3 := by field_simp [hC0.ne']
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith) |>.trans_le
    (rieszPotential_single_zero_bmo_ge α)

/-- Literal negation of Corollary 3.8 (`main.tex:435-440`): there is no constant
`C_α > 0` depending only on `α` for which `‖I_α x‖_{BMO(ℤ)} ≤ C_α ‖ω‖_{ℓ^∞}⁻¹ ‖x‖_{ℓ^p_{ω^p}}`
holds uniformly across all bounded `ω ∈ A(p, ∞)(ℤ)`. -/
theorem corollary_3_8_literal_false {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp : p = 1 / α) :
    ¬ ∃ C_α > 0, ∀ (ω : ℤ → ℝ),
      IsDiscreteWeight ω → IsDiscreteApInfty p ω → BddAbove (Set.range ω) →
      ∀ (x : ℤ → ℝ),
        Summable (fun i ↦ |x i| ^ p * (ω i) ^ p) →
        (∀ k : ℤ, Summable (fun i : ℤ ↦
          if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α))) →
        discreteSymmBMOENorm (discreteIntRieszPotential α x) ≤
          ENNReal.ofReal (C_α * (sSup (Set.range ω))⁻¹ *
            (∑' k : ℤ, |x k| ^ p * (ω k) ^ p) ^ (1 / p)) := by
  rintro ⟨C_α, hC0, hbound⟩
  obtain ⟨ω, x, hω, hApI, hbdd, hx_lp, hx_I, hlt⟩ :=
    corollary_3_8_counterexample_inverted_bound hα0 hα1 hp hC0
  exact absurd (hbound ω hω hApI hbdd x hx_lp hx_I) (not_le_of_gt hlt)

end

end Papers.arxiv_2412_19402
