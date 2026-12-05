module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyang Xun, David Zuckerman, "Near-Optimal
   Averaging Samplers and Matrix Samplers", arXiv:2411.10870, https://arxiv.org/abs/2411.10870.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10870.AveragingSamplers
import CslibFrontier.Probability.MinEntropy.Flat
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications to Randomness Extractors

This module proves Section 5.1 of `arXiv:2411.10870` (applications of strong averaging samplers to
strong randomness extractors):

- `padSeed_isStrongAveragingSampler` and `truncateToPowTwo_isStrongAveragingSampler`: seed padding
  and power-of-two sample truncation for strong averaging samplers.
- `sampler_implies_extractor` (`lem:sampler_implies_extractor`, Zuckerman 1997): a strong `(δ, ε)`
  averaging sampler with `2 ^ d` samples yields a strong
  `(n - log₂(1 / δ) + log₂(1 / ε), 2 ε)` extractor.
- `our_extractor` (`thm:our_extractor`, Main Theorem 5): strong `(k, ε)` extractor for `k ≥ β n`
  with output length `Ω(k) - log₂(1 / ε)` and near-optimal seed length
  `(1 + α) log₂(n - k) + (2 + α) log₂(1 / ε) + O(1)`.
- `our_optimal_extractor` (`thm:our_optimal_extractor`, Main Theorem 6): strong `(k, ε)` extractor
  for `k ≥ (1 - β / (log₂ n + log₂(1 / ε) + 1)) n` with output length `Ω(k) - (log₂(1 / ε))²` and
  optimal seed length `log₂(n - k) + 2 log₂(1 / ε) + O(1)`.
-/

public section

namespace Papers.arxiv_2411_10870

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ### Seed Padding and Power-of-Two Sample Truncation for Strong Samplers -/

/-- Padding a strong `(δ, ε)` averaging sampler from `n₀` to `n ≥ n₀` random bits by ignoring the
extra seed bits preserves the strong `(δ, ε)` averaging sampler guarantee. -/
theorem padSeed_isStrongAveragingSampler {n₀ n m t : ℕ} (hnn : n₀ ≤ n)
    {samp : BitString n₀ → Fin t → BitString m} {δ ε : ℝ}
    (hsamp : IsStrongAveragingSampler samp δ ε) :
    IsStrongAveragingSampler
      (fun (x : BitString n) => samp (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hnn⟩)) δ ε := by
  intro f hf
  have h1 := hsamp f hf
  refine h1.trans_eq ?_
  let e : BitString n ≃ BitString (n₀ + (n - n₀)) :=
    Equiv.piCongrLeft' (fun _ => Bool) (finCongr (Nat.add_sub_of_le hnn).symm)
  have hprob :
      uniformProb {x : BitString n |
          |avgReal (fun i => f i (samp (fun j => x ⟨j.val, lt_of_lt_of_le j.isLt hnn⟩) i) -
            expectUniform (f i))| ≤ ε} =
        uniformProb {y : BitString (n₀ + (n - n₀)) |
          |avgReal (fun i => f i (samp (fstBits y) i) - expectUniform (f i))| ≤ ε} := by
    classical
    rw [uniformProb_eq_card_div, uniformProb_eq_card_div]
    congr 1
    · norm_cast
      refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro x hx
        simp only [mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
        have hfst : fstBits (e x) = fun j : Fin n₀ => x ⟨j.val, lt_of_lt_of_le j.isLt hnn⟩ := by
          funext j
          change x _ = x _
          exact congrArg x (Fin.ext rfl)
        rwa [hfst]
      · intro y hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        simp only [mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
        have hfst : (fun j : Fin n₀ => e.symm y ⟨j.val, lt_of_lt_of_le j.isLt hnn⟩) =
          fstBits y := by
          funext j
          change y _ = y _
          exact congrArg y (Fin.ext rfl)
        rwa [hfst]
    · rw [Nat.add_sub_of_le hnn]
  rw [hprob, uniformProb_append_eq_avg]
  have hconst (x₁ : BitString n₀) :
      uniformProb {x₂ : BitString (n - n₀) |
          Fin.append x₁ x₂ ∈ {y : BitString (n₀ + (n - n₀)) |
            |avgReal (fun i => f i (samp (fstBits y) i) - expectUniform (f i))| ≤ ε}} =
        if |avgReal (fun i => f i (samp x₁ i) - expectUniform (f i))| ≤ ε then 1 else 0 := by
    simp only [Set.mem_ofPred_eq, fstBits_append]
    split_ifs with hgood
    · have : {x₂ : BitString (n - n₀) |
          |avgReal (fun i => f i (samp x₁ i) - expectUniform (f i))| ≤ ε} = Set.univ := by
        ext; simp [hgood]
      rw [this, uniformProb_univ]
    · have : {x₂ : BitString (n - n₀) |
          |avgReal (fun i => f i (samp x₁ i) - expectUniform (f i))| ≤ ε} = ∅ := by
        ext; simp [hgood]
      rw [this, uniformProb_empty]
  simp_rw [hconst]
  classical
  rw [uniformProb_eq_card_div]
  congr 1
  simp [Finset.sum_boole]

/-- Truncating a strong `(δ, ε)` averaging sampler with `t ≥ 1` samples to its first `2 ^ d`
samples (`d = ⌊log₂ t⌋`) yields a strong `(δ, 2 ε)` averaging sampler with `2 ^ d ≤ t` samples
and identical randomness complexity. -/
theorem truncateToPowTwo_isStrongAveragingSampler {n m t : ℕ} (ht : 1 ≤ t)
    {samp : BitString n → Fin t → BitString m} {δ ε : ℝ} (hε : 0 ≤ ε)
    (hsamp : IsStrongAveragingSampler samp δ ε) :
    ∃ (d : ℕ) (samp' : BitString n → Fin (2 ^ d) → BitString m),
      2 ^ d ≤ t ∧ IsStrongAveragingSampler samp' δ (2 * ε) := by
  set d : ℕ := Nat.log 2 t
  have h2d_le : 2 ^ d ≤ t := Nat.pow_log_le_self 2 (Nat.ne_of_gt ht)
  have ht_lt : t < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by omega) t
  let samp' : BitString n → Fin (2 ^ d) → BitString m :=
    fun x j => samp x ⟨j.val, lt_of_lt_of_le j.isLt h2d_le⟩
  refine ⟨d, samp', h2d_le, ?_⟩
  intro g hg
  let f : Fin t → BitString m → ℝ := fun i z =>
    if h : i.val < 2 ^ d then g ⟨i.val, h⟩ z else 0
  have hf : ∀ i z, 0 ≤ f i z ∧ f i z ≤ 1 := fun i z => by
    dsimp only [f]
    split_ifs with h
    · exact hg ⟨i.val, h⟩ z
    · exact ⟨le_rfl, zero_le_one⟩
  refine (hsamp f hf).trans (uniformProb_mono fun x hx => ?_)
  simp only [Set.mem_ofPred_eq] at hx ⊢
  have hsum_eq :
      ∑ i : Fin t, (f i (samp x i) - expectUniform (f i)) =
        ∑ j : Fin (2 ^ d), (g j (samp' x j) - expectUniform (g j)) := by
    let e : Fin (2 ^ d + (t - 2 ^ d)) ≃ Fin t := finCongr (Nat.add_sub_of_le h2d_le)
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    have hright :
        ∑ k : Fin (t - 2 ^ d),
            (f (e (Fin.natAdd (2 ^ d) k)) (samp x (e (Fin.natAdd (2 ^ d) k))) -
              expectUniform (f (e (Fin.natAdd (2 ^ d) k)))) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hge : ¬ (e (Fin.natAdd (2 ^ d) k)).val < 2 ^ d := by
        simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
      have hf0 : f (e (Fin.natAdd (2 ^ d) k)) = fun _ => 0 := by
        funext z; simp [f, hge]
      rw [hf0, expectUniform_const]; ring
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfg : f (e (Fin.castAdd (t - 2 ^ d) j)) = g j := by
      funext z; simp [f, e]
    have hidx : e (Fin.castAdd (t - 2 ^ d) j) = ⟨j.val, lt_of_lt_of_le j.isLt h2d_le⟩ := by
      ext; simp [e]
    rw [hfg, hidx]
  rw [avgReal_eq_sum_div] at hx ⊢
  rw [← hsum_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ))]
  rw [abs_div, abs_of_pos (by exact_mod_cast ht : (0 : ℝ) < (t : ℝ))] at hx
  have hratio : (t : ℝ) / ((2 ^ d : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : t ≤ 2 * 2 ^ d := by rw [pow_succ'] at ht_lt; omega
    exact_mod_cast this
  have h1 : |∑ i : Fin t, (f i (samp x i) - expectUniform (f i))| ≤ ε * (t : ℝ) :=
    (div_le_iff₀ (by exact_mod_cast ht)).mp hx
  rw [div_le_iff₀ (by positivity)]
  have h2 : (t : ℝ) ≤ 2 * ((2 ^ d : ℕ) : ℝ) := (div_le_iff₀ (by positivity)).mp hratio
  nlinarith

/-! ### Zuckerman's Sampler-to-Extractor Reduction (`lem:sampler_implies_extractor`) -/

/-- **Zuckerman's Sampler-to-Extractor Lemma (`lem:sampler_implies_extractor`)**: any strong
`(δ, ε)` averaging sampler `samp : BitString n → Fin (2 ^ d) → BitString m` (`δ > 0, ε > 0`)
induces a strong `(n - log₂(1 / δ) + log₂(1 / ε), 2 ε)` randomness extractor
`extractorOfSampler samp : BitString n → BitString d → BitString m`. -/
theorem sampler_implies_extractor {n m d : ℕ}
    {samp : BitString n → Fin (2 ^ d) → BitString m} {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hsamp : IsStrongAveragingSampler samp δ ε) :
    IsStrongExtractor (extractorOfSampler samp)
      ((n : ℝ) - Real.logb 2 (1 / δ) + Real.logb 2 (1 / ε)) (2 * ε) := by
  classical
  intro source hmin
  set k : ℝ := (n : ℝ) - Real.logb 2 (1 / δ) + Real.logb 2 (1 / ε)
  have hsrc_le (x : BitString n) : (source x).toReal ≤ (ε / δ) / (2 : ℝ) ^ n := by
    have h1 := (le_minEntropy_iff source).mp hmin x
    refine h1.trans_eq ?_
    have hneg : -k = Real.logb 2 (1 / δ) - Real.logb 2 (1 / ε) - (n : ℝ) := by
      dsimp only [k]; ring
    rw [hneg, Real.rpow_sub zero_lt_two, Real.rpow_sub zero_lt_two,
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast]
    field_simp [hδ.ne', hε.ne']
  let p : PMF (BitString d × BitString m) :=
    source.bind fun x => (PMF.uniformOfFintype (BitString d)).map fun s =>
      (s, extractorOfSampler samp x s)
  let q : PMF (BitString d × BitString m) := PMF.uniformOfFintype (BitString d × BitString m)
  rw [dist_eq_sum_filter_lt p q]
  let T : Finset (BitString d × BitString m) :=
    univ.filter fun a => (q a).toReal < (p a).toReal
  let f : Fin (2 ^ d) → BitString m → ℝ :=
    fun i y => if ((BitString.equivFin d).symm i, y) ∈ T then 1 else 0
  have hf : ∀ i y, 0 ≤ f i y ∧ f i y ≤ 1 := fun i y => by
    dsimp only [f]; split_ifs <;> norm_num
  have hp_apply (s : BitString d) (y : BitString m) :
      (p (s, y)).toReal =
        ∑ x : BitString n, (source x).toReal *
          (((2 : ℝ) ^ d)⁻¹ * if extractorOfSampler samp x s = y then 1 else 0) := by
    dsimp only [p]
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_mul]
    congr 1
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single s]
    · simp only [Prod.mk.injEq, true_and, PMF.uniformOfFintype_apply]
      by_cases hxy : extractorOfSampler samp x s = y
      · simp [hxy]
      · simp [hxy, Ne.symm hxy]
    · intro s' _ hs'
      have hne : (s, y) ≠ (s', extractorOfSampler samp x s') :=
        fun h => hs' (congrArg Prod.fst h).symm
      simp [hne]
    · intro hs; exact absurd (mem_univ s) hs
  have hsum_p :
      ∑ a ∈ T, (p a).toReal =
        ∑ x : BitString n, (source x).toReal * avgReal (fun i => f i (samp x i)) := by
    rw [Finset.sum_filter]
    have hrew :
        ∑ a : BitString d × BitString m,
            (if (q a).toReal < (p a).toReal then (p a).toReal else 0) =
          ∑ s : BitString d, ∑ y : BitString m, ∑ x : BitString n,
            (source x).toReal * (((2 : ℝ) ^ d)⁻¹ *
              (if (s, y) ∈ T ∧ extractorOfSampler samp x s = y then (1 : ℝ) else 0)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hmem : (s, y) ∈ T
      · have hlt : (q (s, y)).toReal < (p (s, y)).toReal := (mem_filter.mp hmem).2
        split_ifs
        rw [hp_apply]; simp only [hmem, true_and]
      · have hlt : ¬ (q (s, y)).toReal < (p (s, y)).toReal := by
          simpa [T] using hmem
        simp [hlt, hmem]
    rw [hrew]
    trans ∑ x : BitString n, ∑ s : BitString d, ∑ y : BitString m,
        (source x).toReal * (((2 : ℝ) ^ d)⁻¹ *
          (if (s, y) ∈ T ∧ extractorOfSampler samp x s = y then (1 : ℝ) else 0))
    · trans ∑ s : BitString d, ∑ x : BitString n, ∑ y : BitString m,
          (source x).toReal * (((2 : ℝ) ^ d)⁻¹ *
            (if (s, y) ∈ T ∧ extractorOfSampler samp x s = y then (1 : ℝ) else 0))
      · refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp_rw [← Finset.mul_sum]
      rw [avgReal_eq_sum_div, div_eq_inv_mul]
      push_cast
      congr 2
      have hinner (s : BitString d) :
          ∑ y : BitString m,
              (if (s, y) ∈ T ∧ extractorOfSampler samp x s = y then (1 : ℝ) else 0) =
            if (s, extractorOfSampler samp x s) ∈ T then 1 else 0 := by
        rw [Finset.sum_eq_single (extractorOfSampler samp x s)]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro h; exact absurd (mem_univ _) h
      simp_rw [hinner]
      rw [← Equiv.sum_comp (BitString.equivFin d).symm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [f, extractorOfSampler_equivFin_symm]
  have hsum_q :
      ∑ a ∈ T, (q a).toReal = avgReal (fun i => expectUniform (f i)) := by
    have hq_val (a : BitString d × BitString m) :
        (q a).toReal = ((2 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ m)⁻¹ := by
      simp [q, PMF.uniformOfFintype_apply, Fintype.card_prod]; ring
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hrew :
        ∑ s : BitString d, ∑ y : BitString m,
            (if (q (s, y)).toReal < (p (s, y)).toReal then (q (s, y)).toReal else 0) =
          ∑ s : BitString d, ((2 : ℝ) ^ d)⁻¹ *
            ((∑ y : BitString m, if (s, y) ∈ T then (1 : ℝ) else 0) / (2 : ℝ) ^ m) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hmem : (s, y) ∈ T
      · have hlt : (q (s, y)).toReal < (p (s, y)).toReal := (mem_filter.mp hmem).2
        split_ifs
        simp [hq_val]
      · have hlt : ¬ (q (s, y)).toReal < (p (s, y)).toReal := by simpa [T] using hmem
        simp [hlt, hmem]
    rw [hrew, ← Finset.mul_sum, avgReal_eq_sum_div, div_eq_inv_mul]
    push_cast
    congr 1
    rw [← Equiv.sum_comp (BitString.equivFin d).symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  have hdist_eq :
      ∑ a ∈ T, ((p a).toReal - (q a).toReal) =
        ∑ x : BitString n, (source x).toReal *
          avgReal (fun i => f i (samp x i) - expectUniform (f i)) := by
    rw [Finset.sum_sub_distrib, hsum_p, hsum_q]
    have hq_wt : avgReal (fun i => expectUniform (f i)) =
        ∑ x : BitString n, (source x).toReal * avgReal (fun i => expectUniform (f i)) := by
      rw [← Finset.sum_mul, sum_toReal, one_mul]
    rw [hq_wt, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_sub, avgReal_sub]
  rw [hdist_eq]
  -- Split `BitString n` into good and bad seeds for `f`.
  let bad : Set (BitString n) :=
    {x | ε < |avgReal (fun i => f i (samp x i) - expectUniform (f i))|}
  have hbad_prob : (#(univ.filter fun x : BitString n => x ∈ bad) : ℝ) / (2 : ℝ) ^ n ≤ δ := by
    have h1 := one_sub_le_uniformProb_iff.mp (hsamp f hf)
    rw [uniformProb_eq_card_div] at h1
    convert h1 using 2
    congr 2; ext x; simp [bad]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun x : BitString n => x ∈ bad)]
  have hgood_part :
      ∑ x ∈ univ.filter (fun x : BitString n => ¬ x ∈ bad),
          (source x).toReal * avgReal (fun i => f i (samp x i) - expectUniform (f i)) ≤ ε := by
    calc ∑ x ∈ univ.filter (fun x : BitString n => ¬ x ∈ bad),
            (source x).toReal * avgReal (fun i => f i (samp x i) - expectUniform (f i))
        ≤ ∑ x ∈ univ.filter (fun x : BitString n => ¬ x ∈ bad), (source x).toReal * ε := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hle : |avgReal (fun i => f i (samp x i) - expectUniform (f i))| ≤ ε :=
            not_lt.mp (mem_filter.mp hx).2
          exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hle) ENNReal.toReal_nonneg
      _ ≤ ∑ x : BitString n, (source x).toReal * ε :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => mul_nonneg ENNReal.toReal_nonneg hε.le
      _ = ε := by rw [← Finset.sum_mul, sum_toReal, one_mul]
  have hbad_part :
      ∑ x ∈ univ.filter (fun x : BitString n => x ∈ bad),
          (source x).toReal * avgReal (fun i => f i (samp x i) - expectUniform (f i)) ≤ ε := by
    have havg_le1 (x : BitString n) :
        avgReal (fun i => f i (samp x i) - expectUniform (f i)) ≤ 1 := by
      rw [avgReal_eq_sum_div, div_le_one (by positivity)]
      calc ∑ i : Fin (2 ^ d), (f i (samp x i) - expectUniform (f i))
          ≤ ∑ _i : Fin (2 ^ d), (1 : ℝ) := Finset.sum_le_sum fun i _ => by
              have h1 := (hf i (samp x i)).2
              have h2 := (expectUniform_mem_unit (hf i)).1
              linarith
        _ = ((2 ^ d : ℕ) : ℝ) := by simp
    calc ∑ x ∈ univ.filter (fun x : BitString n => x ∈ bad),
            (source x).toReal * avgReal (fun i => f i (samp x i) - expectUniform (f i))
        ≤ ∑ x ∈ univ.filter (fun x : BitString n => x ∈ bad), (source x).toReal * 1 :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (havg_le1 x) ENNReal.toReal_nonneg
      _ ≤ ∑ _x ∈ univ.filter (fun x : BitString n => x ∈ bad), (ε / δ) / (2 : ℝ) ^ n :=
          Finset.sum_le_sum fun x _ => by rw [mul_one]; exact hsrc_le x
      _ = ((#(univ.filter fun x : BitString n => x ∈ bad) : ℝ) / (2 : ℝ) ^ n) * (ε / δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ δ * (ε / δ) := mul_le_mul_of_nonneg_right hbad_prob (by positivity)
      _ = ε := mul_div_cancel₀ ε hδ.ne'
  linarith

/-! ### Main Theorem 5: Strong Extractors (`thm:our_extractor`) -/

/-- Helper: `log₂ (u + 3) ≤ c * u + K` for any `c > 0` and all `u ≥ 0`. -/
private lemma exists_logb_two_add_three_le {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 0 ≤ u → Real.logb 2 (u + 3) ≤ c * u + K := by
  let a : ℝ := c * Real.log 2
  have ha : 0 < a := mul_pos hc (Real.log_pos one_lt_two)
  refine ⟨max 1 (3 * c + Real.logb 2 (1 / a) + 1), by positivity, fun u hu => ?_⟩
  have hu3 : 0 < u + 3 := by linarith
  have hln : Real.log (a * (u + 3)) ≤ a * (u + 3) := by
    linarith [Real.log_le_sub_one_of_pos (mul_pos ha hu3)]
  have hsplit : Real.log (u + 3) = Real.log (a * (u + 3)) + Real.log (1 / a) := by
    rw [← Real.log_mul (mul_pos ha hu3).ne' (one_div_pos.mpr ha).ne']
    congr 1; field_simp [ha.ne']
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbd : Real.logb 2 (u + 3) ≤ c * (u + 3) + Real.logb 2 (1 / a) := by
    rw [Real.logb, Real.logb, hsplit, add_div]
    have h1 : Real.log (a * (u + 3)) / Real.log 2 ≤ c * (u + 3) := by
      rw [div_le_iff₀ hlog2]
      calc Real.log (a * (u + 3)) ≤ a * (u + 3) := hln
        _ = c * (u + 3) * Real.log 2 := by dsimp only [a]; ring
    linarith
  have hmax := le_max_right (1 : ℝ) (3 * c + Real.logb 2 (1 / a) + 1)
  linarith

/-- Trivial `0`-bit output strong extractor works for every min-entropy and error `ε ≥ 0`. -/
private lemma trivial_zero_output_extractor (n : ℕ) (k : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsStrongExtractor
      (fun (_ : BitString n) (_ : BitString 0) => (Fin.elim0 : BitString 0)) k ε := by
  intro source _
  have heq :
      (source.bind fun x => (PMF.uniformOfFintype (BitString 0)).map fun s =>
          (s, (Fin.elim0 : BitString 0))) =
        PMF.uniformOfFintype (BitString 0 × BitString 0) := by
    ext p
    have huniq : ∀ a b : BitString 0 × BitString 0, a = b := fun a b => Subsingleton.elim a b
    have hcard : Fintype.card (BitString 0 × BitString 0) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨p, fun y => huniq y p⟩
    have h1 : (source.bind fun x => (PMF.uniformOfFintype (BitString 0)).map fun s =>
        (s, (Fin.elim0 : BitString 0))) p = 1 := by
      have htsum := (source.bind fun x => (PMF.uniformOfFintype (BitString 0)).map fun s =>
        (s, (Fin.elim0 : BitString 0))).tsum_coe
      rw [tsum_fintype, Finset.sum_eq_single p] at htsum
      · exact htsum
      · intro b _ hb; exact absurd (huniq b p) hb
      · intro hp; exact absurd (mem_univ p) hp
    have h2 : PMF.uniformOfFintype (BitString 0 × BitString 0) p = 1 := by
      simp [PMF.uniformOfFintype_apply, hcard]
    rw [h1, h2]
  rw [heq, dist_self]; exact hε

/-- **Main Theorem 5 (`thm:our_extractor`)**: for every constant `α > 0`, there exist constants
`β ∈ (0, 1)` and `c_m, C_d > 0` such that for all `n ≥ 1`, `0 < ε < 1`, and `β * n ≤ k ≤ n`,
there exists a strong `(k, ε)` extractor `ext : BitString n → BitString d → BitString m` with
`m ≥ c_m * k - log₂(1 / ε) - 4` and `d ≤
  (1 + α) * log₂(max 1 (n - k)) + (2 + α) * log₂(1 / ε) + C_d`. -/
theorem our_extractor {α : ℝ} (hα : 0 < α) :
    ∃ (β c_m C_d : ℝ), 0 < β ∧ β < 1 ∧ 0 < c_m ∧ 0 < C_d ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {k ε : ℝ}, β * (n : ℝ) ≤ k → k ≤ (n : ℝ) → 0 < ε → ε < 1 →
        ∃ (d m : ℕ) (ext : BitString n → BitString d → BitString m),
          c_m * k - Real.logb 2 (1 / ε) - 4 ≤ (m : ℝ) ∧
          (d : ℝ) ≤ (1 + α) * Real.logb 2 (max 1 ((n : ℝ) - k)) +
            (2 + α) * Real.logb 2 (1 / ε) + C_d ∧
          IsStrongExtractor ext k ε := by
  set α' : ℝ := α / 4
  have hα' : 0 < α' := by positivity
  obtain ⟨Cr, Ct, hCr, hCt, hdom⟩ := domain_sampler hα'
  set lam : ℝ := max 2 Cr
  have hlam2 : 2 ≤ lam := le_max_left _ _
  have hlam_Cr : Cr ≤ lam := le_max_right _ _
  set β : ℝ := 1 - 1 / (2 * lam)
  have hβ_pos : 0 < β := by
    dsimp only [β]
    have : 1 / (2 * lam) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hβ_lt1 : β < 1 := by
    dsimp only [β]; linarith [show 0 < 1 / (2 * lam) by positivity]
  set c_m : ℝ := 1 / (2 * lam)
  obtain ⟨K_log, hK_log, hlog_lin⟩ :=
    exists_logb_two_add_three_le (c := (α / 2) / (1 + α')) (by positivity)
  set C_d : ℝ := max 1 (Real.logb 2 (max 1 Ct) + 4 * (1 + α') + (1 + α') * K_log + 1)
  refine ⟨β, c_m, C_d, hβ_pos, hβ_lt1, by positivity, by positivity, ?_⟩
  intro n hn k ε hkn hk_le hε hε1
  have hlog_ε_nn : 0 ≤ Real.logb 2 (1 / ε) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hε).mpr hε1.le)
  have hlog_Δ_nn : 0 ≤ Real.logb 2 (max 1 ((n : ℝ) - k)) :=
    Real.logb_nonneg (by norm_num) (le_max_left _ _)
  set Δ : ℝ := (n : ℝ) - k
  have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ]; linarith
  have hΔ_le : Δ ≤ (n : ℝ) / (2 * lam) := by
    dsimp only [Δ, β] at *
    have h1 : (1 - 1 / (2 * lam)) * (n : ℝ) = (n : ℝ) - (n : ℝ) / (2 * lam) := by ring
    linarith
  set m_real : ℝ := (n : ℝ) / lam - (Δ + Real.logb 2 (4 / ε) + 1)
  set m : ℕ := ⌊m_real⌋₊
  have hm_lb : c_m * k - Real.logb 2 (1 / ε) - 4 ≤ (m : ℝ) := by
    have hlog4 : Real.logb 2 (4 / ε) = Real.logb 2 (1 / ε) + 2 := by
      rw [show (4 : ℝ) / ε = 2 ^ (2 : ℕ) * (1 / ε) by ring,
        Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num; ring
    have hcm_k : c_m * k ≤ (n : ℝ) / (2 * lam) := by
      dsimp only [c_m]
      calc 1 / (2 * lam) * k ≤ 1 / (2 * lam) * (n : ℝ) := by gcongr
        _ = (n : ℝ) / (2 * lam) := by ring
    have hm_real_ge : c_m * k - Real.logb 2 (1 / ε) - 3 ≤ m_real := by
      dsimp only [m_real]; rw [hlog4]
      have hhalf : (n : ℝ) / lam - (n : ℝ) / (2 * lam) = (n : ℝ) / (2 * lam) := by ring
      linarith
    have hfl : m_real - 1 < (m : ℝ) := by
      have := Nat.lt_floor_add_one m_real
      linarith
    linarith
  by_cases hm0 : m = 0
  · refine ⟨0, 0, fun _ _ => Fin.elim0, ?_, ?_, trivial_zero_output_extractor n k hε.le⟩
    · rw [hm0] at hm_lb; exact hm_lb
    · push_cast; have : 0 ≤ C_d := by positivity
      nlinarith
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hm_real_nn : 0 ≤ m_real := by
      by_contra hneg; push Not at hneg
      have : m = 0 := Nat.floor_eq_zero.mpr (by linarith)
      exact hm0 this
    have hm_le_real : (m : ℝ) ≤ m_real := Nat.floor_le hm_real_nn
    set δ : ℝ := (ε / 4) * (2 : ℝ) ^ (-Δ)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_ε4 : δ ≤ ε / 4 := by
      dsimp only [δ]
      have h1 : (2 : ℝ) ^ (-Δ) ≤ (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_zero] at h1
      nlinarith
    have hlog_δ : Real.logb 2 (1 / δ) = Δ + Real.logb 2 (4 / ε) := by
      dsimp only [δ]
      have hrew : 1 / ((ε / 4) * (2 : ℝ) ^ (-Δ)) = (2 : ℝ) ^ Δ * (4 / ε) := by
        rw [Real.rpow_neg zero_le_two]
        field_simp [hε.ne', (Real.rpow_pos_of_pos zero_lt_two Δ).ne']
      rw [hrew, Real.logb_mul (by positivity) (by positivity),
        Real.logb_rpow (by norm_num) (by norm_num)]
    have hlog4_gt2 : 2 < Real.logb 2 (4 / ε) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
      norm_num; rw [lt_div_iff₀ hε]; linarith
    have hmax_δ : max 1 (Real.logb 2 (1 / δ)) = Δ + Real.logb 2 (4 / ε) := by
      rw [hlog_δ]; exact max_eq_right (by linarith)
    obtain ⟨n₀, t, samp0, ht1, ht_le, hn₀_le, hsamp0⟩ :=
      hdom hm1 hδ_pos hδ_le_ε4 (by linarith)
    have hn₀_le_n : n₀ ≤ n := by
      have h1 : (n₀ : ℝ) ≤ (n : ℝ) := by
        rw [hmax_δ] at hn₀_le
        have hm_pos : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hlam_m : (m : ℝ) ≤ lam * (m : ℝ) := by nlinarith
        have hlam_sum : lam * ((m : ℝ) + (Δ + Real.logb 2 (4 / ε))) ≤ (n : ℝ) := by
          have hle : (m : ℝ) + (Δ + Real.logb 2 (4 / ε)) ≤ (n : ℝ) / lam := by
            dsimp only [m_real] at hm_le_real; linarith
          calc lam * ((m : ℝ) + (Δ + Real.logb 2 (4 / ε))) ≤ lam * ((n : ℝ) / lam) :=
                mul_le_mul_of_nonneg_left hle (by positivity)
            _ = (n : ℝ) := mul_div_cancel₀ _ (by positivity)
        have hCr_le : Cr * (Δ + Real.logb 2 (4 / ε)) ≤ lam * (Δ + Real.logb 2 (4 / ε)) :=
          mul_le_mul_of_nonneg_right hlam_Cr (by linarith)
        linarith
      exact_mod_cast h1
    have hsamp1 := padSeed_isStrongAveragingSampler hn₀_le_n hsamp0
    obtain ⟨d, samp2, h2d_le, hsamp2⟩ :=
      truncateToPowTwo_isStrongAveragingSampler ht1 (by positivity) hsamp1
    have hε2 : 2 * (ε / 4) = ε / 2 := by ring
    rw [hε2] at hsamp2
    have hext0 := sampler_implies_extractor hδ_pos (show 0 < ε / 2 by positivity) hsamp2
    have hext : IsStrongExtractor (extractorOfSampler samp2) k ε := by
      refine hext0.mono ?_ (by linarith)
      rw [hlog_δ]
      have hlog4 : Real.logb 2 (4 / ε) = Real.logb 2 (1 / ε) + 2 := by
        rw [show (4 : ℝ) / ε = 2 ^ (2 : ℕ) * (1 / ε) by ring,
          Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]; norm_num; ring
      have hlog2 : Real.logb 2 (1 / (ε / 2)) = Real.logb 2 (1 / ε) + 1 := by
        rw [show (1 : ℝ) / (ε / 2) = 2 * (1 / ε) by ring,
          Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one (by norm_num)]
        ring
      rw [hlog4, hlog2]; dsimp only [Δ]; linarith
    refine ⟨d, m, extractorOfSampler samp2, hm_lb, ?_, hext⟩
    -- Seed length bound `d ≤ (1 + α) log₂(max 1 Δ) + (2 + α) log₂(1 / ε) + C_d`.
    rw [hmax_δ] at ht_le
    have h2d_bd : (2 : ℝ) ^ d ≤
      max 1 Ct * ((16 / ε ^ 2) * (Δ + Real.logb 2 (4 / ε))) ^ (1 + α') := by
      have h1 : (2 : ℝ) ^ d ≤ (t : ℝ) := by exact_mod_cast h2d_le
      have h16 : 1 / (ε / 4) ^ 2 = 16 / ε ^ 2 := by ring
      rw [h16] at ht_le
      have hct : Ct ≤ max 1 Ct := le_max_right _ _
      calc (2 : ℝ) ^ d ≤ (t : ℝ) := h1
        _ ≤ Ct * ((16 / ε ^ 2) * (Δ + Real.logb 2 (4 / ε))) ^ (1 + α') := ht_le
        _ ≤ max 1 Ct * ((16 / ε ^ 2) * (Δ + Real.logb 2 (4 / ε))) ^ (1 + α') := by gcongr
    have hlog_d := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ d) h2d_bd
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
      Real.logb_mul (by positivity) (by positivity)] at hlog_d
    have hlog16 : Real.logb 2 (16 / ε ^ 2) = 4 + 2 * Real.logb 2 (1 / ε) := by
      rw [show (16 : ℝ) / ε ^ 2 = 2 ^ (4 : ℕ) * (1 / ε) ^ (2 : ℕ) by ring,
        Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    have hlog_sum : Real.logb 2 (Δ + Real.logb 2 (4 / ε)) ≤
        Real.logb 2 (max 1 Δ) + Real.logb 2 (Real.logb 2 (1 / ε) + 3) := by
      have hlog4 : Real.logb 2 (4 / ε) = Real.logb 2 (1 / ε) + 2 := by
        rw [show (4 : ℝ) / ε = 2 ^ (2 : ℕ) * (1 / ε) by ring,
          Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]; norm_num; ring
      have hprod : Δ + Real.logb 2 (4 / ε) ≤ max 1 Δ * (Real.logb 2 (1 / ε) + 3) := by
        rw [hlog4]
        have h1 : 1 ≤ max 1 Δ := le_max_left _ _
        have h2 : Δ ≤ max 1 Δ := le_max_right _ _
        nlinarith
      rw [← Real.logb_mul (by positivity) (by positivity)]
      exact Real.logb_le_logb_of_le (by norm_num) (by linarith) hprod
    have hlin := hlog_lin (Real.logb 2 (1 / ε)) hlog_ε_nn
    have hmul_lin : (1 + α') * Real.logb 2 (Real.logb 2 (1 / ε) + 3) ≤
        (α / 2) * Real.logb 2 (1 / ε) + (1 + α') * K_log := by
      have h1 := mul_le_mul_of_nonneg_left hlin (show 0 ≤ 1 + α' by positivity)
      refine h1.trans_eq ?_
      have hne : (1 + α' : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    have hCd : Real.logb 2 (max 1 Ct) + 4 * (1 + α') + (1 + α') * K_log + 1 ≤ C_d :=
      le_max_right _ _
    rw [hlog16] at hlog_d
    have h1 : (1 + α') * (4 + 2 * Real.logb 2 (1 / ε) + Real.logb 2 (Δ + Real.logb 2 (4 / ε))) ≤
        4 * (1 + α') + 2 * (1 + α') * Real.logb 2 (1 / ε) +
          (1 + α') * Real.logb 2 (max 1 Δ) +
          (1 + α') * Real.logb 2 (Real.logb 2 (1 / ε) + 3) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_sum (show 0 ≤ 1 + α' by positivity)
      linarith only [hmul]
    have h2 : (1 + α') * Real.logb 2 (max 1 Δ) ≤ (1 + α) * Real.logb 2 (max 1 Δ) := by
      have hα' : α' ≤ α := by dsimp only [α']; linarith only [hα]
      have hlogΔ_nn : 0 ≤ Real.logb 2 (max 1 Δ) := Real.logb_nonneg (by norm_num) (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right (by linarith only [hα']) hlogΔ_nn
    have h3 : 2 * (1 + α') * Real.logb 2 (1 / ε) + (α / 2) * Real.logb 2 (1 / ε) =
        (2 + α) * Real.logb 2 (1 / ε) := by dsimp only [α']; ring
    linarith only [hlog_d, h1, h2, h3, hmul_lin, hCd]

/-! ### Probabilistic Strong Extractor Helper & Main Theorem 6 (`thm:our_optimal_extractor`) -/

/-- Scalar Bernoulli Hoeffding MGF bound: for `0 ≤ p ≤ 1` and `θ ∈ ℝ`,
`p * exp (θ * (1 - p)) + (1 - p) * exp (-θ * p) ≤ exp (θ ^ 2 / 8)`. -/
private lemma bernoulli_mgf_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (θ : ℝ) :
    p * Real.exp (θ * (1 - p)) + (1 - p) * Real.exp (-(θ * p)) ≤ Real.exp (θ ^ 2 / 8) := by
  -- Use `u = 2 p - 1 ∈ [-1, 1]` and `s = θ / 2`.
  rcases eq_or_lt_of_le hp0 with rfl | hp0_lt
  · simp only [sub_zero, mul_one, zero_mul, mul_zero, neg_zero, Real.exp_zero, zero_add,
      Real.one_le_exp_iff]
    positivity
  rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
  · simp only [sub_self, mul_zero, Real.exp_zero, mul_one, zero_mul, add_zero, Real.one_le_exp_iff]
    positivity
  let g : ℝ → ℝ := fun t => p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-(t * p))
  have hg_pos (t : ℝ) : 0 < g t := by dsimp only [g]; positivity
  -- Rewrite via `t ↦ log (g t) - t^2 / 8`: `φ'(t) = q(t) - p` where `q(t) ∈ (0, 1)`,
  -- and `φ''(t) = q(t) * (1 - q(t)) ≤ 1 / 4`.
  let h : ℝ → ℝ := fun t => p * Real.exp t + (1 - p)
  have hh_pos (t : ℝ) : 0 < h t := by dsimp only [h]; positivity
  have hg_eq (t : ℝ) : g t = Real.exp (-(t * p)) * h t := by
    dsimp only [g, h]
    rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-(t * p))) p, mul_assoc, ← Real.exp_add,
      mul_comm (Real.exp (-(t * p))) (1 - p), show -(t * p) + t = t * (1 - p) by ring]
  let φ : ℝ → ℝ := fun t => t ^ 2 / 8 - (Real.log (h t) - t * p)
  let φ' : ℝ → ℝ := fun t => t / 4 - (p * Real.exp t / h t - p)
  have hh_deriv (t : ℝ) : HasDerivAt h (p * Real.exp t) t :=
    ((Real.hasDerivAt_exp t).const_mul p).add_const (1 - p)
  have hφ_deriv (t : ℝ) : HasDerivAt φ (φ' t) t := by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (t / 4) t := by
      have := (hasDerivAt_pow 2 t).div_const (8 : ℝ)
      convert this using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => Real.log (h x) - x * p) (p * Real.exp t / h t - p) t := by
      have ha := (hh_deriv t).log (hh_pos t).ne'
      have hb : HasDerivAt (fun x : ℝ => x * p) p t := by simpa using (hasDerivAt_id t).mul_const p
      exact ha.sub hb
    exact h1.sub h2
  have hφ'_deriv (t : ℝ) :
      HasDerivAt φ' (1 / 4 - (p * Real.exp t) * (1 - p) / (h t) ^ 2) t := by
    have h1 : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) t := by
      simpa using (hasDerivAt_id t).div_const (4 : ℝ)
    have hnum : HasDerivAt (fun x : ℝ => p * Real.exp x) (p * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul p
    have hdiv := (hnum.div (hh_deriv t) (hh_pos t).ne').sub_const p
    have hnum_eq :
        p * Real.exp t * h t - p * Real.exp t * (p * Real.exp t) = p * Real.exp t * (1 - p) := by
      dsimp only [h]; ring
    rw [hnum_eq] at hdiv
    exact h1.sub hdiv
  have hφ'_mono : Monotone φ' := by
    refine monotone_of_deriv_nonneg (fun t => (hφ'_deriv t).differentiableAt) fun t => ?_
    rw [(hφ'_deriv t).deriv]
    have hsq : 4 * (p * Real.exp t * (1 - p)) ≤ (h t) ^ 2 := by
      have hdiff : (h t) ^ 2 - 4 * (p * Real.exp t * (1 - p)) = (p * Real.exp t - (1 - p)) ^ 2 := by
        dsimp only [h]; ring
      nlinarith [sq_nonneg (p * Real.exp t - (1 - p))]
    have hdiv : p * Real.exp t * (1 - p) / (h t) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (hh_pos t)) (by norm_num)]
      linarith
    linarith
  have hφ0 : φ 0 = 0 := by simp [φ, h]
  have hφ'0 : φ' 0 = 0 := by simp [φ', h]
  have hφ_nn : 0 ≤ φ θ := by
    rcases le_total 0 θ with hθ | hθ
    · have hmono : MonotoneOn φ (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hφ_deriv t).deriv]
            have : φ' 0 ≤ φ' t := hφ'_mono (le_of_lt (by simpa using ht))
            linarith)
      rw [← hφ0]; exact hmono (Set.mem_Ici.mpr le_rfl) hθ hθ
    · have hanti : AntitoneOn φ (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hφ_deriv t).deriv]
            have : φ' t ≤ φ' 0 := hφ'_mono (le_of_lt (by simpa using ht))
            linarith)
      rw [← hφ0]; exact hanti hθ (Set.mem_Iic.mpr le_rfl) hθ
  have hlog_le : Real.log (h θ) - θ * p ≤ θ ^ 2 / 8 := by dsimp only [φ] at hφ_nn; linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_sub, Real.exp_log (hh_pos θ), div_eq_inv_mul, ← Real.exp_neg, ← hg_eq θ] at hexp
  exact hexp

/-- Probabilistic-method existence of a strong extractor good on every flat source of support
size `2 ^ kInt` and every test set `T ⊆ BitString d × BitString m`. -/
private lemma exists_good_flat_extractor {n d m kInt : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hkInt_le_n : kInt ≤ n)
    (hD_ge : (((n - kInt : ℕ) : ℝ) + 2) / ε ^ 2 ≤ ((2 ^ d : ℕ) : ℝ))
    (hM_le : ((2 ^ m : ℕ) : ℝ) ≤ (ε ^ 2 / 2) * ((2 ^ kInt : ℕ) : ℝ)) :
    ∃ ext : BitString n × BitString d → BitString m,
      ∀ S ∈ Finset.powersetCard (2 ^ kInt) (univ : Finset (BitString n)),
        ∀ T : Finset (BitString d × BitString m),
          ∑ p : BitString n × BitString d,
            (if p.1 ∈ S then
              ((if (p.2, ext p) ∈ T then (1 : ℝ) else 0) -
                (#(univ.filter fun y : BitString m => (p.2, y) ∈ T) : ℝ) / ((2 ^ m : ℕ) : ℝ))
            else 0) ≤ ε * (((2 ^ kInt) * (2 ^ d) : ℕ) : ℝ) := by
  classical
  set K : ℕ := 2 ^ kInt
  set D : ℕ := 2 ^ d
  set M : ℕ := 2 ^ m
  have hK_pos : 0 < K := by positivity
  have hD_pos : 0 < D := by positivity
  have hM_pos : 0 < M := by positivity
  let flatSets : Finset (Finset (BitString n)) := Finset.powersetCard K univ
  let tests : Finset (Finset (BitString d × BitString m)) := univ
  let badPair (S : Finset (BitString n)) (T : Finset (BitString d × BitString m))
      (ext : BitString n × BitString d → BitString m) : Prop :=
    ε * ((K * D : ℕ) : ℝ) <
      ∑ p : BitString n × BitString d,
        if p.1 ∈ S then
          ((if (p.2, ext p) ∈ T then (1 : ℝ) else 0) -
            (#(univ.filter fun y : BitString m => (p.2, y) ∈ T) : ℝ) / (M : ℝ))
        else 0
  have hprob_pair (S : Finset (BitString n)) (hS : S ∈ flatSets)
      (T : Finset (BitString d × BitString m)) :
      (#(univ.filter fun ext : BitString n × BitString d → BitString m => badPair S T ext) : ℝ) /
          ((M : ℝ) ^ (2 ^ n * D)) ≤
        Real.exp (-(2 * ε ^ 2 * ((K * D : ℕ) : ℝ))) := by
    have hScard : #S = K := (Finset.mem_powersetCard.mp hS).2
    let Z : (BitString n × BitString d) → BitString m → ℝ := fun p y =>
      if p.1 ∈ S then
        ((if (p.2, y) ∈ T then (1 : ℝ) else 0) -
          (#(univ.filter fun y' : BitString m => (p.2, y') ∈ T) : ℝ) / (M : ℝ))
      else 0
    set θ : ℝ := 4 * ε
    have hθ_pos : 0 < θ := by positivity
    have hcoord (p : BitString n × BitString d) :
        (∑ y : BitString m, Real.exp (θ * Z p y)) / (M : ℝ) ≤
          if p.1 ∈ S then Real.exp (θ ^ 2 / 8) else 1 := by
      split_ifs with hpS
      · set ps : ℝ := (#(univ.filter fun y' : BitString m => (p.2, y') ∈ T) : ℝ) / (M : ℝ)
        have hps0 : 0 ≤ ps := by positivity
        have hps1 : ps ≤ 1 := by
          dsimp only [ps]; rw [div_le_one (by positivity)]
          have h1 : #(univ.filter fun y' : BitString m => (p.2, y') ∈ T) ≤ M := by
            have := Finset.card_le_univ (univ.filter fun y' : BitString m => (p.2, y') ∈ T)
            simpa [M] using this
          exact_mod_cast h1
        have hsum :
            ∑ y : BitString m, Real.exp (θ * Z p y) =
              (#(univ.filter fun y' : BitString m => (p.2, y') ∈ T) : ℝ) *
                Real.exp (θ * (1 - ps)) +
              ((M : ℝ) - (#(univ.filter fun y' : BitString m => (p.2, y') ∈ T) : ℝ)) *
                Real.exp (-(θ * ps)) := by
          rw [← Finset.sum_filter_add_sum_filter_not univ (fun y : BitString m => (p.2, y) ∈ T)]
          have h1 : ∑ y ∈ univ.filter (fun y : BitString m => (p.2, y) ∈ T),
              Real.exp (θ * Z p y) =
              (#(univ.filter fun y' : BitString m => (p.2, y') ∈ T) : ℝ) *
                Real.exp (θ * (1 - ps)) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun y hy => ?_
            simp [Z, hpS, (mem_filter.mp hy).2, ps]
          have h2 : ∑ y ∈ univ.filter (fun y : BitString m => ¬ (p.2, y) ∈ T),
              Real.exp (θ * Z p y) =
              ((M : ℝ) - (#(univ.filter fun y' : BitString m => (p.2, y') ∈ T) : ℝ)) *
                Real.exp (-(θ * ps)) := by
            have hcomp := Finset.card_filter_add_card_filter_not
              (s := (univ : Finset (BitString m))) (fun y : BitString m => (p.2, y) ∈ T)
            rw [Finset.card_univ, BitString.card] at hcomp
            have hcast :
                (#(univ.filter fun y : BitString m => ¬ (p.2, y) ∈ T) : ℝ) =
                  (M : ℝ) - (#(univ.filter fun y' : BitString m => (p.2, y') ∈ T) : ℝ) := by
              have hc : (#(univ.filter fun y' : BitString m => (p.2, y') ∈ T) : ℝ) +
                  (#(univ.filter fun y : BitString m => ¬ (p.2, y) ∈ T) : ℝ) = (M : ℝ) := by
                exact_mod_cast hcomp
              linarith only [hc]
            rw [← hcast, ← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun y hy => ?_
            simp [Z, hpS, (mem_filter.mp hy).2, ps]
          rw [h1, h2]
        rw [hsum, add_div, mul_div_right_comm, mul_div_right_comm, sub_div,
          div_self (by positivity : (M : ℝ) ≠ 0)]
        exact bernoulli_mgf_le hps0 hps1 θ
      · have hZ0 : ∀ y : BitString m, Real.exp (θ * Z p y) = 1 := fun y => by simp [Z, hpS]
        simp_rw [hZ0]
        rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul, mul_one]
        have hM_eq : ((2 ^ m : ℕ) : ℝ) = (M : ℝ) := rfl
        rw [hM_eq, div_self (by positivity)]
    have hprod_mgf :
        (∑ ext : BitString n × BitString d → BitString m,
            Real.exp (θ * ∑ p : BitString n × BitString d, Z p (ext p))) /
            ((M : ℝ) ^ (2 ^ n * D)) ≤
          Real.exp (((K * D : ℕ) : ℝ) * θ ^ 2 / 8) := by
      have hcard_dom : Fintype.card (BitString n × BitString d) = 2 ^ n * D := by
        simp [Fintype.card_prod, D]
      have hexp (ext : BitString n × BitString d → BitString m) :
          Real.exp (θ * ∑ p : BitString n × BitString d, Z p (ext p)) =
            ∏ p : BitString n × BitString d, Real.exp (θ * Z p (ext p)) := by
        rw [Finset.mul_sum, Real.exp_sum]
      simp_rw [hexp]
      rw [← Fintype.prod_sum (fun p y => Real.exp (θ * Z p y)), ← hcard_dom,
        ← Finset.card_univ (α := BitString n × BitString d), ← Finset.prod_const,
        ← Finset.prod_div_distrib]
      have hprod_le (s : Finset (BitString n × BitString d)) :
          ∏ p ∈ s, (∑ y : BitString m, Real.exp (θ * Z p y)) / (M : ℝ) ≤
            ∏ p ∈ s, (if p.1 ∈ S then Real.exp (θ ^ 2 / 8) else 1) := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert p s hp ih =>
          rw [Finset.prod_insert hp, Finset.prod_insert hp]
          exact mul_le_mul (hcoord p) ih
            (Finset.prod_nonneg fun _ _ => by positivity) (by split_ifs <;> positivity)
      calc ∏ p : BitString n × BitString d, (∑ y : BitString m, Real.exp (θ * Z p y)) / (M : ℝ)
          ≤ ∏ p : BitString n × BitString d, (if p.1 ∈ S then Real.exp (θ ^ 2 / 8) else 1) :=
            hprod_le univ
        _ = (Real.exp (θ ^ 2 / 8)) ^ (K * D) := by
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
            congr 1
            have hfilt : (univ.filter fun p : BitString n × BitString d => p.1 ∈ S) =
                S ×ˢ (univ : Finset (BitString d)) := by ext ⟨x, s⟩; simp
            rw [hfilt, Finset.card_product, hScard, Finset.card_univ, BitString.card]
        _ = Real.exp (((K * D : ℕ) : ℝ) * θ ^ 2 / 8) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hmarkov :
        (#(univ.filter fun ext : BitString n × BitString d → BitString m => badPair S T ext) : ℝ) *
            Real.exp (θ * ε * ((K * D : ℕ) : ℝ)) ≤
          ∑ ext : BitString n × BitString d → BitString m,
            Real.exp (θ * ∑ p : BitString n × BitString d, Z p (ext p)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine (Finset.sum_le_sum fun ext hext => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => (Real.exp_pos _).le)
      have hgt : ε * ((K * D : ℕ) : ℝ) < ∑ p : BitString n × BitString d, Z p (ext p) :=
        (mem_filter.mp hext).2
      exact Real.exp_le_exp.mpr
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hgt.le hθ_pos.le)
    have hdiv :
        (#(univ.filter fun ext : BitString n × BitString d → BitString m => badPair S T ext) : ℝ) /
            ((M : ℝ) ^ (2 ^ n * D)) ≤
          Real.exp (((K * D : ℕ) : ℝ) * θ ^ 2 / 8) / Real.exp (θ * ε * ((K * D : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (Real.exp_pos _), div_mul_eq_mul_div]
      exact (div_le_div_of_nonneg_right hmarkov (by positivity)).trans hprod_mgf
    refine hdiv.trans_eq ?_
    rw [← Real.exp_sub]; congr 1; dsimp only [θ]; ring
  have hchoose_bd : (#flatSets : ℝ) ≤ (Real.exp 1 * (2 : ℝ) ^ (n - kInt)) ^ K := by
    have hcard : #flatSets = Nat.choose (2 ^ n) K := by
      simp [flatSets, Finset.card_powersetCard]
    rw [hcard]
    have hfac : (K.factorial : ℝ) * (Nat.choose (2 ^ n) K : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) ^ K := by
      have h1 : K.factorial * Nat.choose (2 ^ n) K = Nat.descFactorial (2 ^ n) K :=
        (Nat.descFactorial_eq_factorial_mul_choose (2 ^ n) K).symm
      have h2 : Nat.descFactorial (2 ^ n) K ≤ (2 ^ n) ^ K := Nat.descFactorial_le_pow _ _
      exact_mod_cast h1.le.trans h2
    have hpow_fac : (K : ℝ) ^ K / (K.factorial : ℝ) ≤ Real.exp (K : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg K) (K + 1)
      have hsingle := Finset.single_le_sum (f := fun i => (K : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self K))
      exact hsingle.trans h
    have hdiv_pow : ((2 ^ n : ℕ) : ℝ) / (K : ℝ) = (2 : ℝ) ^ (n - kInt) := by
      dsimp only [K]; push_cast
      have hsplit : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - kInt) * (2 : ℝ) ^ kInt := by
        rw [← pow_add, Nat.sub_add_cancel hkInt_le_n]
      rw [hsplit]; field_simp [show (2 : ℝ) ^ kInt ≠ 0 by positivity]
    have hfac_pos : (0 : ℝ) < (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos K
    have h1 : (Nat.choose (2 ^ n) K : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) ^ K / (K.factorial : ℝ) :=
      (le_div_iff₀ hfac_pos).mpr (by linarith only [hfac])
    have h2 : ((2 ^ n : ℕ) : ℝ) ^ K / (K.factorial : ℝ) =
        (((2 ^ n : ℕ) : ℝ) / (K : ℝ)) ^ K * ((K : ℝ) ^ K / (K.factorial : ℝ)) := by
      rw [div_pow]; field_simp [hfac_pos.ne', show (K : ℝ) ≠ 0 by positivity]
    calc (Nat.choose (2 ^ n) K : ℝ) ≤ (((2 ^ n : ℕ) : ℝ) / (K : ℝ)) ^ K * Real.exp (K : ℝ) := by
          rw [h2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hpow_fac (by positivity))
      _ = (Real.exp 1 * (2 : ℝ) ^ (n - kInt)) ^ K := by
          rw [hdiv_pow, mul_pow, ← Real.exp_nat_mul, mul_one, mul_comm]
  have htests_card : (tests.card : ℝ) = (2 : ℝ) ^ (D * M) := by
    have h1 : Fintype.card (Finset (BitString d × BitString m)) = 2 ^ (D * M) := by
      rw [Fintype.card_finset, Fintype.card_prod, BitString.card, BitString.card]
    simpa [tests] using congrArg (Nat.cast (R := ℝ)) h1
  have hunion_lt :
      ((#flatSets : ℝ) * (tests.card : ℝ)) * Real.exp (-(2 * ε ^ 2 * ((K * D : ℕ) : ℝ))) < 1 := by
    have hflat_pos : (0 : ℝ) < (#flatSets : ℝ) := by
      have hK_le : K ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hkInt_le_n
      have hcard : #flatSets = Nat.choose (2 ^ n) K := by
        simp [flatSets, Finset.card_powersetCard]
      rw [hcard]; exact_mod_cast Nat.choose_pos hK_le
    have htests_pos : (0 : ℝ) < (tests.card : ℝ) := by rw [htests_card]; positivity
    have hln_lt :
        Real.log ((#flatSets : ℝ) * (tests.card : ℝ)) < 2 * ε ^ 2 * ((K * D : ℕ) : ℝ) := by
      have hln2_lt1 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
      have hlog_flat : Real.log (#flatSets : ℝ) < ε ^ 2 * ((K * D : ℕ) : ℝ) := by
        have h1 := Real.log_le_log hflat_pos hchoose_bd
        rw [Real.log_pow, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
          Real.log_pow] at h1
        have hnk_nn : 0 ≤ ((n - kInt : ℕ) : ℝ) := Nat.cast_nonneg _
        have h2 : 1 + ((n - kInt : ℕ) : ℝ) * Real.log 2 < ((n - kInt : ℕ) : ℝ) + 2 := by
          nlinarith only [hnk_nn, hln2_lt1]
        have h3 : (K : ℝ) * (((n - kInt : ℕ) : ℝ) + 2) ≤ ε ^ 2 * ((K * D : ℕ) : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hD_ge (show 0 ≤ ε ^ 2 * (K : ℝ) by positivity)
          have hL : ε ^ 2 * (K : ℝ) * ((((n - kInt : ℕ) : ℝ) + 2) / ε ^ 2) =
              (K : ℝ) * (((n - kInt : ℕ) : ℝ) + 2) := by field_simp [hε.ne']
          have hR : ε ^ 2 * (K : ℝ) * ((2 ^ d : ℕ) : ℝ) = ε ^ 2 * ((K * D : ℕ) : ℝ) := by
            push_cast [D]; ring
          linarith only [hmul, hL, hR]
        have h4 : (K : ℝ) * (1 + ((n - kInt : ℕ) : ℝ) * Real.log 2) <
            (K : ℝ) * (((n - kInt : ℕ) : ℝ) + 2) :=
          mul_lt_mul_of_pos_left h2 (by exact_mod_cast hK_pos)
        linarith only [h1, h3, h4]
      have hlog_tests : Real.log (tests.card : ℝ) < ε ^ 2 * ((K * D : ℕ) : ℝ) := by
        rw [htests_card, Real.log_pow]
        have hDM : ((D * M : ℕ) : ℝ) ≤ (ε ^ 2 / 2) * ((K * D : ℕ) : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg D)
          have hL : (D : ℝ) * ((2 ^ m : ℕ) : ℝ) = ((D * M : ℕ) : ℝ) := by push_cast [M]; ring
          have hR : (D : ℝ) * ((ε ^ 2 / 2) * ((2 ^ kInt : ℕ) : ℝ)) =
              (ε ^ 2 / 2) * ((K * D : ℕ) : ℝ) := by push_cast [K]; ring
          linarith only [hmul, hL, hR]
        have hpos : 0 < ε ^ 2 * ((K * D : ℕ) : ℝ) := by positivity
        have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        nlinarith only [hDM, hpos, hln2_lt1, hln2_pos]
      rw [Real.log_mul hflat_pos.ne' htests_pos.ne']
      linarith only [hlog_flat, hlog_tests]
    have hprod_pos : 0 < (#flatSets : ℝ) * (tests.card : ℝ) := mul_pos hflat_pos htests_pos
    have hexp_lt :
        (#flatSets : ℝ) * (tests.card : ℝ) < Real.exp (2 * ε ^ 2 * ((K * D : ℕ) : ℝ)) := by
      rw [← Real.exp_log hprod_pos]; exact Real.exp_lt_exp.mpr hln_lt
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact hexp_lt
  by_contra hall; push Not at hall
  have hsub : (univ : Finset (BitString n × BitString d → BitString m)) ⊆
      (flatSets ×ˢ tests).biUnion fun p => univ.filter fun ext => badPair p.1 p.2 ext := by
    intro ext _
    obtain ⟨S, hS, T, hbad⟩ := hall ext
    exact mem_biUnion.mpr ⟨(S, T), mem_product.mpr ⟨hS, mem_univ T⟩,
      mem_filter.mpr ⟨mem_univ ext, hbad⟩⟩
  have htot_card : Fintype.card (BitString n × BitString d → BitString m) = M ^ (2 ^ n * D) := by
    simp [Fintype.card_prod, M, D]
  have hcard_le : ((M : ℝ) ^ (2 ^ n * D)) ≤
      ∑ p ∈ flatSets ×ˢ tests,
        (#(univ.filter fun ext : BitString n × BitString d → BitString m =>
          badPair p.1 p.2 ext) : ℝ) := by
    have h1 : Fintype.card (BitString n × BitString d → BitString m) ≤
        ∑ p ∈ flatSets ×ˢ tests,
          #(univ.filter fun ext : BitString n × BitString d → BitString m =>
            badPair p.1 p.2 ext) :=
      ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans_eq rfl
    rw [htot_card] at h1
    exact_mod_cast h1
  have hden_pos : (0 : ℝ) < (M : ℝ) ^ (2 ^ n * D) := by positivity
  have h1_le : (1 : ℝ) ≤
      ((#flatSets : ℝ) * (tests.card : ℝ)) * Real.exp (-(2 * ε ^ 2 * ((K * D : ℕ) : ℝ))) := by
    calc (1 : ℝ) = ((M : ℝ) ^ (2 ^ n * D)) / ((M : ℝ) ^ (2 ^ n * D)) :=
            (div_self hden_pos.ne').symm
      _ ≤ (∑ p ∈ flatSets ×ˢ tests,
            (#(univ.filter fun ext => badPair p.1 p.2 ext) : ℝ)) / ((M : ℝ) ^ (2 ^ n * D)) :=
          div_le_div_of_nonneg_right hcard_le hden_pos.le
      _ = ∑ p ∈ flatSets ×ˢ tests,
            (#(univ.filter fun ext => badPair p.1 p.2 ext) : ℝ) / ((M : ℝ) ^ (2 ^ n * D)) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ _p ∈ flatSets ×ˢ tests, Real.exp (-(2 * ε ^ 2 * ((K * D : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun p hp => hprob_pair p.1 (mem_product.mp hp).1 p.2
      _ = ((#flatSets : ℝ) * (tests.card : ℝ)) *
            Real.exp (-(2 * ε ^ 2 * ((K * D : ℕ) : ℝ))) := by
          rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
  linarith only [h1_le, hunion_lt]

/-- A function `extPair : BitString n × BitString d → BitString m` satisfying the flat-source
discrepancy bound on all supports of size `2 ^ kInt` is a strong `(kInt, ε)` extractor. -/
private lemma isStrongExtractor_of_good_flat {n d m kInt : ℕ} {ε : ℝ}
    (extPair : BitString n × BitString d → BitString m)
    (hextPair :
      ∀ S ∈ Finset.powersetCard (2 ^ kInt) (univ : Finset (BitString n)),
        ∀ T : Finset (BitString d × BitString m),
          ∑ p : BitString n × BitString d,
            (if p.1 ∈ S then
              ((if (p.2, extPair p) ∈ T then (1 : ℝ) else 0) -
                (#(univ.filter fun y : BitString m => (p.2, y) ∈ T) : ℝ) / ((2 ^ m : ℕ) : ℝ))
            else 0) ≤ ε * (((2 ^ kInt) * (2 ^ d) : ℕ) : ℝ)) :
    IsStrongExtractor (fun x s => extPair (x, s)) (kInt : ℝ) ε := by
  classical
  set K : ℕ := 2 ^ kInt
  set D : ℕ := 2 ^ d
  set M : ℕ := 2 ^ m
  have hK_pos : 0 < K := by positivity
  have hD_pos : 0 < D := by positivity
  have hM_pos : 0 < M := by positivity
  let ext : BitString n → BitString d → BitString m := fun x s => extPair (x, s)
  intro source hmin_int
  obtain ⟨mix, hmix⟩ := exists_eq_bind_uniformOfFinset_of_le_minEntropy source hmin_int
  rw [hmix, PMF.bind_bind]
  refine dist_bind_left_le_of_le mix _ _ fun S _ => ?_
  have hS_flat : S.1 ∈ Finset.powersetCard (2 ^ kInt) (univ : Finset (BitString n)) :=
    Finset.mem_powersetCard.mpr ⟨subset_univ _, S.2⟩
  let flatS := uniformOfFinset S.1
    (Finset.card_ne_zero.mp (S.2.trans_ne (pow_ne_zero kInt two_ne_zero)))
  let pS := flatS.bind fun x => (PMF.uniformOfFintype (BitString d)).map fun s => (s, ext x s)
  let qU := PMF.uniformOfFintype (BitString d × BitString m)
  rw [dist_eq_sum_filter_lt pS qU]
  let T : Finset (BitString d × BitString m) := univ.filter fun a => (qU a).toReal < (pS a).toReal
  have hgood := hextPair S.1 hS_flat T
  have hsum_eq :
      ∑ a ∈ T, ((pS a).toReal - (qU a).toReal) =
        (∑ p : BitString n × BitString d,
          if p.1 ∈ S.1 then
            ((if (p.2, extPair p) ∈ T then (1 : ℝ) else 0) -
              (#(univ.filter fun y : BitString m => (p.2, y) ∈ T) : ℝ) / (M : ℝ))
          else 0) / ((K * D : ℕ) : ℝ) := by
    have hKD_pos : (0 : ℝ) < ((K * D : ℕ) : ℝ) := by positivity
    have hpS_sum :
        ∑ a ∈ T, (pS a).toReal =
          (∑ p : BitString n × BitString d,
            if p.1 ∈ S.1 then (if (p.2, extPair p) ∈ T then (1 : ℝ) else 0) else 0) /
            ((K * D : ℕ) : ℝ) := by
      have hpS_val (s : BitString d) (y : BitString m) :
          (pS (s, y)).toReal =
            ∑ x : BitString n,
              (if x ∈ S.1 then ((K : ℝ)⁻¹ * ((D : ℝ)⁻¹ * if ext x s =
                y then 1 else 0)) else 0) := by
        dsimp only [pS]
        rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ =>
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [ENNReal.toReal_mul]
        by_cases hx : x ∈ S.1
        · simp only [hx, ↓reduceIte, flatS, uniformOfFinset_apply, S.2, ENNReal.toReal_inv,
            ENNReal.toReal_natCast]
          congr 1
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single s]
          · simp only [Prod.mk.injEq, true_and, PMF.uniformOfFintype_apply]
            by_cases hxy : ext x s = y
            · simp [hxy, D]
            · simp [hxy, Ne.symm hxy]
          · intro s' _ hs'
            have hne : (s, y) ≠ (s', ext x s') := fun h => hs' (congrArg Prod.fst h).symm
            simp [hne]
          · intro hs; exact absurd (mem_univ s) hs
        · simp [flatS, uniformOfFinset_apply, hx]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      have hrew :
          ∑ s : BitString d, ∑ y : BitString m,
              (if (qU (s, y)).toReal < (pS (s, y)).toReal then (pS (s, y)).toReal else 0) =
            ∑ s : BitString d, ∑ y : BitString m, ∑ x : BitString n,
              ((K * D : ℕ) : ℝ)⁻¹ *
                (if x ∈ S.1 ∧ (s, y) ∈ T ∧ ext x s = y then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases hmem : (s, y) ∈ T
        · have hlt : (qU (s, y)).toReal < (pS (s, y)).toReal := (mem_filter.mp hmem).2
          split_ifs
          rw [hpS_val]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ S.1
          · by_cases hxy : ext x s = y
            · simp [hx, hmem, hxy]; ring
            · simp [hx, hmem, hxy]
          · simp [hx]
        · have hlt : ¬ (qU (s, y)).toReal < (pS (s, y)).toReal := by simpa [T] using hmem
          simp [hlt, hmem]
      rw [hrew]
      trans ∑ x : BitString n, ∑ s : BitString d, ∑ y : BitString m,
          ((K * D : ℕ) : ℝ)⁻¹ * (if x ∈ S.1 ∧ (s, y) ∈ T ∧ ext x s = y then (1 : ℝ) else 0)
      · trans ∑ s : BitString d, ∑ x : BitString n, ∑ y : BitString m,
            ((K * D : ℕ) : ℝ)⁻¹ * (if x ∈ S.1 ∧ (s, y) ∈ T ∧ ext x s = y then (1 : ℝ) else 0)
        · refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
        · exact Finset.sum_comm
      · rw [Fintype.sum_prod_type, div_eq_inv_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_eq_single (ext x s)]
        · by_cases hx : x ∈ S.1 <;> simp [hx, ext]
        · intro y _ hy; simp [Ne.symm hy]
        · intro h; exact absurd (mem_univ _) h
    have hqU_sum :
        ∑ a ∈ T, (qU a).toReal =
          (∑ p : BitString n × BitString d,
            if p.1 ∈ S.1 then (#(univ.filter fun y : BitString m => (p.2, y) ∈ T) : ℝ) / (M : ℝ)
            else 0) / ((K * D : ℕ) : ℝ) := by
      have hqU_val (a : BitString d × BitString m) : (qU a).toReal = ((D : ℝ) * (M : ℝ))⁻¹ := by
        simp [qU, PMF.uniformOfFintype_apply, Fintype.card_prod, D, M]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      have h1 :
          ∑ s : BitString d, ∑ y : BitString m,
              (if (qU (s, y)).toReal < (pS (s, y)).toReal then (qU (s, y)).toReal else 0) =
            (∑ s : BitString d, (#(univ.filter fun y : BitString m => (s, y) ∈ T) : ℝ) / (M : ℝ)) /
              (D : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hinner :
            ∑ y : BitString m,
                (if (qU (s, y)).toReal < (pS (s, y)).toReal then (qU (s, y)).toReal else 0) =
              (#(univ.filter fun y : BitString m => (s, y) ∈ T) : ℝ) * ((D : ℝ) * (M : ℝ))⁻¹ := by
          rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hmem : (s, y) ∈ T
          · have hlt : (qU (s, y)).toReal < (pS (s, y)).toReal := (mem_filter.mp hmem).2
            split_ifs
            simp [hqU_val]
          · have hlt : ¬ (qU (s, y)).toReal < (pS (s, y)).toReal := by simpa [T] using hmem
            simp [hlt, hmem]
        rw [hinner]; ring
      rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
      have hinner_x (s : BitString d) :
          ∑ x : BitString n,
              (if x ∈ S.1 then (#(univ.filter fun y : BitString m => (s, y) ∈ T) : ℝ) / (M : ℝ)
              else 0) =
            (K : ℝ) * ((#(univ.filter fun y : BitString m => (s, y) ∈ T) : ℝ) / (M : ℝ)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt : (univ.filter fun x : BitString n => x ∈ S.1) = S.1 := by ext; simp
        rw [hfilt, S.2]
      simp_rw [hinner_x, ← Finset.mul_sum]
      rw [Nat.cast_mul, mul_div_mul_left _ _ (show (K : ℝ) ≠ 0 by positivity)]
    rw [Finset.sum_sub_distrib, hpS_sum, hqU_sum, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
  rw [hsum_eq, div_le_iff₀ (by positivity)]
  exact hgood

/-- Existential (probabilistic-method) strong `(k, ε)` extractor with optimal seed length
`d ≤ log₂(max 1 (n - k)) + 2 log₂(1 / ε) + 6` and output length `m ≥ k - 2 log₂(1 / ε) - 4`. -/
private lemma probabilistic_strong_extractor {n : ℕ} {k ε : ℝ}
    (hk0 : 0 ≤ k) (hkn : k ≤ (n : ℝ)) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (d m : ℕ) (ext : BitString n → BitString d → BitString m),
      k - 2 * Real.logb 2 (1 / ε) - 4 ≤ (m : ℝ) ∧
      (d : ℝ) ≤ Real.logb 2 (max 1 ((n : ℝ) - k)) + 2 * Real.logb 2 (1 / ε) + 6 ∧
      IsStrongExtractor ext k ε := by
  classical
  set kInt : ℕ := ⌊k⌋₊
  have hkInt_le_k : (kInt : ℝ) ≤ k := Nat.floor_le hk0
  have hk_lt_succ : k < (kInt : ℝ) + 1 := Nat.lt_floor_add_one k
  have hkInt_le_n : kInt ≤ n := by
    have : (kInt : ℝ) ≤ (n : ℝ) := hkInt_le_k.trans hkn
    exact_mod_cast this
  set r : ℕ := Nat.clog 2 ⌈1 / ε ^ 2⌉₊ + 1
  have hr_le : (r : ℝ) ≤ 2 * Real.logb 2 (1 / ε) + 3 := by
    by_cases h1 : ⌈1 / ε ^ 2⌉₊ ≤ 1
    · have hc : Nat.clog 2 ⌈1 / ε ^ 2⌉₊ = 0 := by
        have hpos : 0 < ⌈1 / ε ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
        have : ⌈1 / ε ^ 2⌉₊ = 1 := by omega
        rw [this]; exact Nat.clog_one_right 2
      have hlog_nn : 0 ≤ Real.logb 2 (1 / ε) :=
        Real.logb_nonneg (by norm_num) ((one_le_div hε).mpr hε1.le)
      dsimp only [r]; rw [hc, zero_add]; push_cast; linarith only [hlog_nn]
    · push Not at h1
      have hpred : 2 ^ (Nat.clog 2 ⌈1 / ε ^ 2⌉₊ - 1) < ⌈1 / ε ^ 2⌉₊ :=
        Nat.pow_pred_clog_lt_self 2 h1
      have hclog1 : 1 ≤ Nat.clog 2 ⌈1 / ε ^ 2⌉₊ := by
        by_contra h0
        have hc0 : Nat.clog 2 ⌈1 / ε ^ 2⌉₊ = 0 := by omega
        have hle := Nat.le_pow_clog (by omega : 1 < 2) ⌈1 / ε ^ 2⌉₊
        rw [hc0] at hle; omega
      have h2c : (2 : ℝ) ^ (Nat.clog 2 ⌈1 / ε ^ 2⌉₊) ≤ 4 * (1 / ε ^ 2) := by
        have hpow : 2 ^ (Nat.clog 2 ⌈1 / ε ^ 2⌉₊) = 2 * 2 ^ (Nat.clog 2 ⌈1 / ε ^ 2⌉₊ - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hclog1]
        have hnat : 2 ^ (Nat.clog 2 ⌈1 / ε ^ 2⌉₊) ≤ 2 * ⌈1 / ε ^ 2⌉₊ := by rw [hpow]; omega
        have hceil_le : (⌈1 / ε ^ 2⌉₊ : ℝ) ≤ 1 / ε ^ 2 + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have hinv : (1 : ℝ) ≤ 1 / ε ^ 2 := by rw [one_le_div (by positivity)]; nlinarith
        have hreal : (2 : ℝ) ^ (Nat.clog 2 ⌈1 / ε ^ 2⌉₊) ≤ 2 * (⌈1 / ε ^ 2⌉₊ : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2c
      have hlog_rhs : Real.logb 2 (4 * (1 / ε ^ 2)) = 2 + 2 * Real.logb 2 (1 / ε) := by
        rw [show 4 * (1 / ε ^ 2) = (2 : ℝ) ^ (2 : ℕ) * (1 / ε) ^ (2 : ℕ) by ring,
          Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        norm_num
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, hlog_rhs] at hlog
      dsimp only [r]; push_cast; linarith only [hlog]
  by_cases hkr : kInt ≤ r
  · -- Output length `0` satisfies the lower bound cleanly!
    refine ⟨0, 0, fun _ _ => Fin.elim0, ?_, ?_, trivial_zero_output_extractor n k hε.le⟩
    · have hk_le_r : (kInt : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
      push_cast; linarith
    · have h1 : 0 ≤ Real.logb 2 (max 1 ((n : ℝ) - k)) :=
        Real.logb_nonneg (by norm_num) (le_max_left _ _)
      have h2 : 0 ≤ Real.logb 2 (1 / ε) :=
        Real.logb_nonneg (by norm_num) ((one_le_div hε).mpr hε1.le)
      push_cast; linarith
  push Not at hkr
  set m : ℕ := kInt - r
  set qd : ℕ := ⌈(((n - kInt : ℕ) : ℝ) + 2) / ε ^ 2⌉₊
  set d : ℕ := Nat.clog 2 qd
  set K : ℕ := 2 ^ kInt
  set D : ℕ := 2 ^ d
  set M : ℕ := 2 ^ m
  have hD_ge : (((n - kInt : ℕ) : ℝ) + 2) / ε ^ 2 ≤ (D : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_pow_clog (by omega : 1 < 2) qd))
  have h2r_ge : 2 / ε ^ 2 ≤ (2 : ℝ) ^ r := by
    have h1 : 1 / ε ^ 2 ≤ (2 : ℝ) ^ (Nat.clog 2 ⌈1 / ε ^ 2⌉₊) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) _)
    calc 2 / ε ^ 2 = (1 / ε ^ 2) * 2 := by ring
      _ ≤ (2 : ℝ) ^ (Nat.clog 2 ⌈1 / ε ^ 2⌉₊) * 2 :=
          mul_le_mul_of_nonneg_right h1 (by norm_num)
      _ = (2 : ℝ) ^ r := by dsimp only [r]; rw [pow_succ (2 : ℝ)]
  have hM_le : (M : ℝ) ≤ (ε ^ 2 / 2) * (K : ℝ) := by
    have hK_split : (K : ℝ) = (M : ℝ) * (2 : ℝ) ^ r := by
      dsimp only [K, M]; norm_cast; rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hK_split]
    have hmul := mul_le_mul_of_nonneg_left h2r_ge (show 0 ≤ (M : ℝ) * (ε ^ 2 / 2) by positivity)
    have hL : (M : ℝ) * (ε ^ 2 / 2) * (2 / ε ^ 2) = (M : ℝ) := by field_simp [hε.ne']
    linarith only [hmul, hL]
  have hm_lb : k - 2 * Real.logb 2 (1 / ε) - 4 ≤ (m : ℝ) := by
    have hm_cast : (m : ℝ) = (kInt : ℝ) - (r : ℝ) := by
      dsimp only [m]; rw [Nat.cast_sub (by omega)]
    linarith only [hm_cast, hr_le, hk_lt_succ]
  have hd_ub : (d : ℝ) ≤ Real.logb 2 (max 1 ((n : ℝ) - k)) + 2 * Real.logb 2 (1 / ε) + 6 := by
    have hqd_gt1 : 1 < qd := by
      have h1 : (2 : ℝ) < (((n - kInt : ℕ) : ℝ) + 2) / ε ^ 2 := by
        rw [lt_div_iff₀ (by positivity)]
        have : ε ^ 2 < 1 := by nlinarith
        have : (0 : ℝ) ≤ ((n - kInt : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have h2 : 2 < qd := Nat.cast_lt.mp (by push_cast; exact h1.trans_le (Nat.le_ceil _))
      omega
    have hpred : 2 ^ (d - 1) < qd := Nat.pow_pred_clog_lt_self 2 hqd_gt1
    have hd1 : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hle := Nat.le_pow_clog (by omega : 1 < 2) qd
      change qd ≤ 2 ^ d at hle; rw [hd0] at hle; omega
    have hD_le : (2 : ℝ) ^ d ≤ 16 * max 1 ((n : ℝ) - k) * (1 / ε) ^ 2 := by
      have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd1]
      have hnat : 2 ^ d ≤ 2 * qd := by rw [hpow]; omega
      have hqd_le : (qd : ℝ) ≤ (((n - kInt : ℕ) : ℝ) + 2) / ε ^ 2 + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hsub_le : ((n - kInt : ℕ) : ℝ) ≤ ((n : ℝ) - k) + 1 := by
        rw [Nat.cast_sub hkInt_le_n]; linarith
      have hmax1 : 1 ≤ max 1 ((n : ℝ) - k) := le_max_left _ _
      have hmax2 : (n : ℝ) - k ≤ max 1 ((n : ℝ) - k) := le_max_right _ _
      have hnum : ((n - kInt : ℕ) : ℝ) + 2 ≤ 4 * max 1 ((n : ℝ) - k) := by linarith
      have h1ε : (1 : ℝ) ≤ (1 / ε) ^ 2 := one_le_pow₀ ((one_le_div hε).mpr hε1.le)
      have hreal : (2 : ℝ) ^ d ≤ 2 * (qd : ℝ) := by exact_mod_cast hnat
      have hdiv_le : (((n - kInt : ℕ) : ℝ) + 2) / ε ^ 2 ≤
        4 * max 1 ((n : ℝ) - k) * (1 / ε) ^ 2 := by
        rw [show 4 * max 1 ((n : ℝ) - k) * (1 / ε) ^ 2 = (4 * max 1 ((n : ℝ) - k)) / ε ^ 2 by ring]
        exact div_le_div_of_nonneg_right hnum (by positivity)
      nlinarith
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hD_le
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by norm_num) (by positivity),
      show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), Real.logb_pow] at hlog
    push_cast at hlog; linarith
  obtain ⟨extPair, hextPair⟩ := exists_good_flat_extractor hε hkInt_le_n hD_ge hM_le
  exact ⟨d, m, fun x s => extPair (x, s), hm_lb, hd_ub,
    (isStrongExtractor_of_good_flat extPair hextPair).mono hkInt_le_k le_rfl⟩

/-- **Main Theorem 6 (`thm:our_optimal_extractor`)**: there exist universal constants
`β ∈ (0, 1)` and `c_m, C_m, C_d > 0` such that for all `n ≥ 1`, `0 < ε < 1`, and
`(1 - β / (log₂ n + log₂(1 / ε) + 1)) * n ≤ k ≤ n`, there exists a strong `(k, ε)` extractor
`ext : BitString n → BitString d → BitString m` with
`m ≥ c_m * k - (log₂(1 / ε)) ^ 2 - C_m` and `d ≤ log₂(max 1 (n - k)) + 2 * log₂(1 / ε) + C_d`. -/
theorem our_optimal_extractor :
    ∃ (β c_m C_m C_d : ℝ), 0 < β ∧ β < 1 ∧ 0 < c_m ∧ 0 < C_m ∧ 0 < C_d ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {k ε : ℝ},
        (1 - β / (Real.logb 2 (n : ℝ) + Real.logb 2 (1 / ε) + 1)) * (n : ℝ) ≤ k →
        k ≤ (n : ℝ) → 0 < ε → ε < 1 →
        ∃ (d m : ℕ) (ext : BitString n → BitString d → BitString m),
          c_m * k - (Real.logb 2 (1 / ε)) ^ 2 - C_m ≤ (m : ℝ) ∧
          (d : ℝ) ≤ Real.logb 2 (max 1 ((n : ℝ) - k)) + 2 * Real.logb 2 (1 / ε) + C_d ∧
          IsStrongExtractor ext k ε := by
  obtain ⟨Cr, Ct, hCr, hCt, hopt⟩ := optimal_sample_sampler
  set β : ℝ := 1 / (20 * max 1 Cr)
  have hβ_pos : 0 < β := by positivity
  have hβ_lt1 : β < 1 := by
    dsimp only [β]
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ max 1 Cr := le_max_left _ _
    linarith
  set C_d : ℝ := max 6 (Real.logb 2 (max 1 Ct) + 6)
  refine ⟨β, 1 / 2, 6, C_d, hβ_pos, hβ_lt1, by norm_num, by norm_num, by positivity, ?_⟩
  intro n hn k ε hk_lb hk_ub hε hε1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_n_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) hn1
  have hlog_ε_nn : 0 ≤ Real.logb 2 (1 / ε) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hε).mpr hε1.le)
  have hden_ge1 : 1 ≤ Real.logb 2 (n : ℝ) + Real.logb 2 (1 / ε) + 1 := by linarith
  have hk_nn : 0 ≤ k := by
    have h1 : 0 ≤ 1 - β / (Real.logb 2 (n : ℝ) + Real.logb 2 (1 / ε) + 1) := by
      have : β / (Real.logb 2 (n : ℝ) + Real.logb 2 (1 / ε) + 1) ≤ β :=
        div_le_self hβ_pos.le hden_ge1
      linarith
    nlinarith
  set Δ : ℝ := (n : ℝ) - k
  have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ]; linarith
  by_cases hreg : Real.logb 2 (4 / ε) ≤ Δ
  · -- Main regime `Δ ≥ log₂(4 / ε)`: use `optimal_sample_sampler` directly!
    set m : ℕ := ⌊(n : ℝ) / 2⌋₊
    have hm_lb : (1 / 2 : ℝ) * k - (Real.logb 2 (1 / ε)) ^ 2 - 6 ≤ (m : ℝ) := by
      have hfl : (n : ℝ) / 2 - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one ((n : ℝ) / 2)]
      nlinarith [sq_nonneg (Real.logb 2 (1 / ε))]
    by_cases hm0 : m = 0
    · refine ⟨0, 0, fun _ _ => Fin.elim0, ?_, ?_, trivial_zero_output_extractor n k hε.le⟩
      · rw [hm0] at hm_lb; exact hm_lb
      · have h1 : 0 ≤ Real.logb 2 (max 1 ((n : ℝ) - k)) :=
          Real.logb_nonneg (by norm_num) (le_max_left _ _)
        push_cast; linarith [show 0 < C_d by positivity]
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hm_le : (m : ℝ) ≤ (n : ℝ) / 2 := Nat.floor_le (by positivity)
    set δ : ℝ := (ε / 4) * (2 : ℝ) ^ (-Δ)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_ε4 : δ ≤ ε / 4 := by
      dsimp only [δ]
      have h1 : (2 : ℝ) ^ (-Δ) ≤ (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_zero] at h1; nlinarith
    have hlog_δ : Real.logb 2 (1 / δ) = Δ + Real.logb 2 (4 / ε) := by
      dsimp only [δ]
      have hrew : 1 / ((ε / 4) * (2 : ℝ) ^ (-Δ)) = (2 : ℝ) ^ Δ * (4 / ε) := by
        rw [Real.rpow_neg zero_le_two]
        field_simp [hε.ne', (Real.rpow_pos_of_pos zero_lt_two Δ).ne']
      rw [hrew, Real.logb_mul (by positivity) (by positivity),
        Real.logb_rpow (by norm_num) (by norm_num)]
    have hlog4_gt2 : 2 < Real.logb 2 (4 / ε) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
      norm_num; rw [lt_div_iff₀ hε]; linarith
    have hmax_δ : max 1 (Real.logb 2 (1 / δ)) = Δ + Real.logb 2 (4 / ε) := by
      rw [hlog_δ]; exact max_eq_right (by linarith)
    have hLδ_le : Δ + Real.logb 2 (4 / ε) ≤ 2 * Δ := by linarith
    obtain ⟨n₀, t, samp0, ht1, ht_le, hn₀_le, hsamp0⟩ :=
      hopt hm1 hδ_pos hδ_le_ε4 (by linarith)
    have hn₀_le_n : n₀ ≤ n := by
      have hΔ_ub : Δ ≤ β * (n : ℝ) / (Real.logb 2 (n : ℝ) + Real.logb 2 (1 / ε) + 1) := by
        dsimp only [Δ]
        have h1 : (1 - β / (Real.logb 2 (n : ℝ) + Real.logb 2 (1 / ε) + 1)) * (n : ℝ) =
            (n : ℝ) - β * (n : ℝ) / (Real.logb 2 (n : ℝ) + Real.logb 2 (1 / ε) + 1) := by ring
        linarith
      have hlog_log : Real.logb 2 (Real.logb 2 (1 / δ) + 2) ≤ Real.logb 2 (n : ℝ) + 2 := by
        rw [hlog_δ]
        have h1 : Δ + Real.logb 2 (4 / ε) + 2 ≤ 4 * (n : ℝ) := by
          have : Δ ≤ (n : ℝ) := by dsimp only [Δ]; linarith
          linarith
        calc Real.logb 2 (Δ + Real.logb 2 (4 / ε) + 2) ≤ Real.logb 2 (4 * (n : ℝ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by linarith) h1
          _ = 2 + Real.logb 2 (n : ℝ) := by
              rw [Real.logb_mul (by norm_num) (by positivity),
                show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
                Real.logb_self_eq_one (by norm_num)]; norm_num
          _ = Real.logb 2 (n : ℝ) + 2 := add_comm _ _
      have hlog_ε4 : Real.logb 2 (1 / (ε / 4)) = Real.logb 2 (1 / ε) + 2 := by
        rw [show (1 : ℝ) / (ε / 4) = 2 ^ (2 : ℕ) * (1 / ε) by ring,
          Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]; norm_num; ring
      have hbrack :
          Real.logb 2 (1 / (ε / 4)) + Real.logb 2 (Real.logb 2 (1 / δ) + 2) + 1 ≤
            5 * (Real.logb 2 (n : ℝ) + Real.logb 2 (1 / ε) + 1) := by
        rw [hlog_ε4]; linarith
      have hcr_bd : Cr * max 1 (Real.logb 2 (1 / δ)) *
            (Real.logb 2 (1 / (ε / 4)) + Real.logb 2 (Real.logb 2 (1 / δ) + 2) + 1) ≤
          (n : ℝ) / 2 := by
        have hbrack_nn :
            0 ≤ Real.logb 2 (1 / (ε / 4)) + Real.logb 2 (Real.logb 2 (1 / δ) + 2) + 1 := by
          rw [hlog_ε4]
          have hll : 0 ≤ Real.logb 2 (Real.logb 2 (1 / δ) + 2) :=
            Real.logb_nonneg (by norm_num) (by rw [hlog_δ]; linarith only [hΔ_nn, hlog4_gt2])
          linarith only [hlog_ε_nn, hll]
        rw [hmax_δ]
        calc Cr * (Δ + Real.logb 2 (4 / ε)) *
              (Real.logb 2 (1 / (ε / 4)) + Real.logb 2 (Real.logb 2 (1 / δ) + 2) + 1)
            ≤ Cr * (2 * Δ) * (5 * (Real.logb 2 (n : ℝ) + Real.logb 2 (1 / ε) + 1)) := by
              gcongr
          _ = 10 * Cr * (Δ * (Real.logb 2 (n : ℝ) + Real.logb 2 (1 / ε) + 1)) := by ring
          _ ≤ 10 * Cr * (β * (n : ℝ)) := by
              have hprod : Δ * (Real.logb 2 (n : ℝ) + Real.logb 2 (1 / ε) + 1) ≤ β * (n : ℝ) :=
                (le_div_iff₀ (by positivity)).mp hΔ_ub
              exact mul_le_mul_of_nonneg_left hprod (by positivity)
          _ ≤ (n : ℝ) / 2 := by
              have hCr_le : Cr ≤ max 1 Cr := le_max_right _ _
              have h10 : 10 * Cr * β ≤ 1 / 2 := by
                dsimp only [β]
                rw [show 10 * Cr * (1 / (20 * max 1 Cr)) = (10 * Cr) / (20 * max 1 Cr) by ring,
                  div_le_div_iff₀ (by positivity) (by norm_num)]
                linarith
              nlinarith
      have hreal : (n₀ : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast hreal
    have hsamp1 := padSeed_isStrongAveragingSampler hn₀_le_n hsamp0
    obtain ⟨d, samp2, h2d_le, hsamp2⟩ :=
      truncateToPowTwo_isStrongAveragingSampler ht1 (by positivity) hsamp1
    have hε2 : 2 * (ε / 4) = ε / 2 := by ring
    rw [hε2] at hsamp2
    have hext0 := sampler_implies_extractor hδ_pos (show 0 < ε / 2 by positivity) hsamp2
    have hext : IsStrongExtractor (extractorOfSampler samp2) k ε := by
      refine hext0.mono ?_ (by linarith)
      rw [hlog_δ]
      have hlog4 : Real.logb 2 (4 / ε) = Real.logb 2 (1 / ε) + 2 := by
        rw [show (4 : ℝ) / ε = 2 ^ (2 : ℕ) * (1 / ε) by ring,
          Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]; norm_num; ring
      have hlog2 : Real.logb 2 (1 / (ε / 2)) = Real.logb 2 (1 / ε) + 1 := by
        rw [show (1 : ℝ) / (ε / 2) = 2 * (1 / ε) by ring,
          Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one (by norm_num)]; ring
      rw [hlog4, hlog2]; dsimp only [Δ]; linarith
    refine ⟨d, m, extractorOfSampler samp2, hm_lb, ?_, hext⟩
    rw [hmax_δ] at ht_le
    have h2d_bd : (2 : ℝ) ^ d ≤ 32 * max 1 Ct * max 1 Δ * (1 / ε) ^ 2 := by
      have h1 : (2 : ℝ) ^ d ≤ (t : ℝ) := by exact_mod_cast h2d_le
      have h16 : 1 / (ε / 4) ^ 2 = 16 * (1 / ε) ^ 2 := by ring
      rw [h16] at ht_le
      have hct : Ct ≤ max 1 Ct := le_max_right _ _
      have hΔ_max : Δ ≤ max 1 Δ := le_max_right _ _
      calc (2 : ℝ) ^ d ≤ Ct * (16 * (1 / ε) ^ 2) * (Δ + Real.logb 2 (4 / ε)) := h1.trans ht_le
        _ ≤ max 1 Ct * (16 * (1 / ε) ^ 2) * (2 * max 1 Δ) := by
            have : Δ + Real.logb 2 (4 / ε) ≤ 2 * max 1 Δ := by linarith
            gcongr
        _ = 32 * max 1 Ct * max 1 Δ * (1 / ε) ^ 2 := by ring
    have hlog_d := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2d_bd
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by norm_num) (by positivity),
      show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), Real.logb_pow] at hlog_d
    have hCd : Real.logb 2 (max 1 Ct) + 6 ≤ C_d := le_max_right _ _
    push_cast at hlog_d
    linarith
  · -- Small-deficiency regime `Δ < log₂(4 / ε)`: use `probabilistic_strong_extractor`!
    obtain ⟨d, m, ext, hm_lb, hd_ub, hext⟩ :=
      probabilistic_strong_extractor hk_nn hk_ub hε hε1
    refine ⟨d, m, ext, ?_, ?_, hext⟩
    · have hsq : 2 * Real.logb 2 (1 / ε) ≤ (Real.logb 2 (1 / ε)) ^ 2 + 1 := by
        nlinarith [sq_nonneg (Real.logb 2 (1 / ε) - 1)]
      linarith
    · have hCd : 6 ≤ C_d := le_max_left _ _
      linarith


end Papers.arxiv_2411_10870
