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

public import Papers.arxiv_2411_10870.Defs
import CslibFrontier.Foundations.FieldTheory.Finite.Subfield
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.SmallBias
import CslibFrontier.Probability.SmallBias.Powering
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise Independence, Almost `ℓ`-wise Independence, and Scalar Concentration

This module proves the pseudorandom-generator and scalar concentration results of
`arXiv:2411.10870`:

- `pairwise_independence_sampler` (`lem:pairwise_independence`, Chor–Goldreich 1989):
  explicit affine-hash strong `(δ, ε)` averaging sampler with `O(1 / (δ ε²))` samples and
  `O(m + log(1/δ) + log(1/ε))` random bits.
- `bchParityCheck` and `exists_almost_l_wise_generator` (`lem:k_wise_complexity`,
  Alon–Goldreich–Håstad–Peralta 1992): binary BCH parity-check matrix composed with the AGHP92
  powering small-bias space (`CslibFrontier.Probability.SmallBias.Powering`), using
  `ℓ * m + 2 log₂(ℓ m + 2) + 2 log₂(log₂(t m + 2) + 2) + 2 log₂(1 / γ) + 6` random bits
  (i.e. `(2 + o(1)) (ℓ m / 2 + log₂ log₂ t) + 2 log₂(1 / γ)`).
- `marcinkiewicz_zygmund` (`prop:MZ_inequality`, Ren–Liang 2001): Marcinkiewicz–Zygmund moment
  inequality for all real `p ≥ 2` with explicit constant `(3 √2)^p * p^(p/2)` via symmetrization,
  Rademacher sub-Gaussian tails (`CslibFrontier.Probability.BitString.Rademacher.Tail`), and
  finite-range `intervalIntegral` layer-cake integration.
- `k_wise_concentration` (`lem:k_wise_concentration`): concentration of `γ`-almost `ℓ`-wise
  independent sequences for any `t` functions `f₁, ..., fₜ : {0,1}^m → [0, 1]`, with exact
  additive term `γ / ε^ℓ` via the unit-span product inequality.
- `general_ell_wise_sampler` (`lem:general_ell_wise_sampler`): strong averaging sampler on
  `BitString m` from almost `ℓ`-wise independence for any `2 ≤ s < 1 / δ`.
-/

public section

namespace Papers.arxiv_2411_10870

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators Matrix

/-! ### Pairwise-Independent Strong Averaging Sampler (`lem:pairwise_independence`) -/

/-- Explicit affine pairwise-independent strong averaging sampler over a finite field `F` of
size `2 ^ k` (`k ≥ m`, `t ≤ 2 ^ k`), taking seed `(a, b) ∈ F × F` and outputting the first `m`
bits of `a * x_i + b` for `t` distinct points `x_i ∈ F`. -/
private def affineBitSampler {F : Type*} [Field F] {k m t : ℕ}
    (hmk : m ≤ k) (htk : t ≤ 2 ^ k) (bits : F ≃+ BitString k) :
    F × F → Fin t → BitString m :=
  fun s i j =>
    let x : F := bits.symm ((BitString.equivFin k).symm ⟨i.val, lt_of_lt_of_le i.isLt htk⟩)
    bits (s.1 * x + s.2) ⟨j.val, lt_of_lt_of_le j.isLt hmk⟩

/-- Pairwise independence of `affineBitSampler`: each coordinate is uniform on `BitString m`, and
any two distinct coordinates `i ≠ j` are jointly uniform on `BitString m × BitString m`. -/
private lemma affineBitSampler_pairwise {F : Type*} [Field F] [Fintype F]
    {k m t : ℕ} (hF : Fintype.card F = 2 ^ k) (hmk : m ≤ k) (htk : t ≤ 2 ^ k)
    (bits : F ≃+ BitString k) :
    (∀ (i : Fin t) (g : BitString m → ℝ),
      (∑ s : F × F, g (affineBitSampler hmk htk bits s i)) / ((2 : ℝ) ^ k) ^ 2 =
        expectUniform g) ∧
    (∀ (i j : Fin t), i ≠ j → ∀ (g₁ g₂ : BitString m → ℝ),
      (∑ s : F × F, g₁ (affineBitSampler hmk htk bits s i) *
          g₂ (affineBitSampler hmk htk bits s j)) / ((2 : ℝ) ^ k) ^ 2 =
        expectUniform g₁ * expectUniform g₂) := by
  let trunc : BitString k → BitString m := fun u r => u ⟨r.val, lt_of_lt_of_le r.isLt hmk⟩
  have htrunc_sum (g : BitString m → ℝ) :
      ∑ u : BitString k, g (trunc u) = (2 : ℝ) ^ (k - m) * ∑ v : BitString m, g v := by
    let e : BitString m × BitString (k - m) ≃ BitString k :=
      { toFun := fun p => fun r =>
          if h : r.val < m then p.1 ⟨r.val, h⟩
          else p.2 ⟨r.val - m, by omega⟩
        invFun := fun u =>
          (trunc u, fun r => u ⟨m + r.val, by omega⟩)
        left_inv := fun ⟨p₁, p₂⟩ => by
          ext r
          · simp [trunc, r.isLt]
          · have hnot : ¬ (m + r.val < m) := by omega
            simp [hnot]
        right_inv := fun u => by
          ext r
          by_cases hr : r.val < m
          · simp [hr, trunc]
          · simp [hr, show m + (r.val - m) = r.val by omega] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hconst (v : BitString m) :
        ∑ w : BitString (k - m), g (trunc (e (v, w))) = (2 : ℝ) ^ (k - m) * g v := by
      have heq (w : BitString (k - m)) : trunc (e (v, w)) = v := by
        ext r; simp [trunc, e, r.isLt]
      simp_rw [heq]
      rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul]
      push_cast; rfl
    simp_rw [hconst, ← Finset.mul_sum]
  have hF_avg (g : BitString m → ℝ) :
      (∑ y : F, g (trunc (bits y))) / (2 : ℝ) ^ k = expectUniform g := by
    have hcomp : ∑ y : F, g (trunc (bits y)) = ∑ u : BitString k, g (trunc u) :=
      Equiv.sum_comp bits.toEquiv (fun u => g (trunc u))
    rw [hcomp, htrunc_sum, expectUniform_eq_sum_div]
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - m) * (2 : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmk]
    rw [hpow]
    have h1 : (2 : ℝ) ^ (k - m) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h1, h2]
  constructor
  · intro i g
    let x : F := bits.symm ((BitString.equivFin k).symm ⟨i.val, lt_of_lt_of_le i.isLt htk⟩)
    let e : F × F ≃ F × F :=
      { toFun := fun s => (s.1, s.1 * x + s.2)
        invFun := fun s => (s.1, s.2 - s.1 * x)
        left_inv := fun ⟨a, b⟩ => by ext <;> simp
        right_inv := fun ⟨a, b⟩ => by ext <;> simp }
    have hsum :
        ∑ s : F × F, g (affineBitSampler hmk htk bits s i) =
          (2 : ℝ) ^ k * ∑ y : F, g (trunc (bits y)) := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hinner (a : F) :
          ∑ b : F, g (affineBitSampler hmk htk bits (e.symm (a, b)) i) =
            ∑ y : F, g (trunc (bits y)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        have hval : a * x + (b - a * x) = b := by ring
        dsimp only [affineBitSampler, e, trunc]
        change g (fun r => bits (a * x + (b - a * x)) ⟨r.val, _⟩) =
          g (fun r => bits b ⟨r.val, _⟩)
        rw [hval]
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, hF, nsmul_eq_mul]
      push_cast; rfl
    rw [hsum, sq, mul_div_mul_left _ _ (by positivity)]
    exact hF_avg g
  · intro i j hij g₁ g₂
    let x₁ : F := bits.symm ((BitString.equivFin k).symm ⟨i.val, lt_of_lt_of_le i.isLt htk⟩)
    let x₂ : F := bits.symm ((BitString.equivFin k).symm ⟨j.val, lt_of_lt_of_le j.isLt htk⟩)
    have hx_ne : x₁ ≠ x₂ := by
      intro heq
      have h1 := bits.symm.injective heq
      have h2 := (BitString.equivFin k).symm.injective h1
      have hval : i.val = j.val := congrArg (fun z : Fin (2 ^ k) => z.val) h2
      exact hij (Fin.ext hval)
    have hsub_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx_ne
    let e : F × F ≃ F × F :=
      { toFun := fun s => (s.1 * x₁ + s.2, s.1 * x₂ + s.2)
        invFun := fun p =>
          let a := (p.1 - p.2) * (x₁ - x₂)⁻¹
          (a, p.1 - a * x₁)
        left_inv := fun ⟨a, b⟩ => by
          ext
          · dsimp; field_simp [hsub_ne]; ring
          · dsimp; field_simp [hsub_ne]; ring
        right_inv := fun ⟨y₁, y₂⟩ => by
          ext
          · dsimp; ring
          · dsimp; field_simp [hsub_ne]; ring }
    have hsum :
        ∑ s : F × F, g₁ (affineBitSampler hmk htk bits s i) *
            g₂ (affineBitSampler hmk htk bits s j) =
          (∑ y₁ : F, g₁ (trunc (bits y₁))) * (∑ y₂ : F, g₂ (trunc (bits y₂))) := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      have he := e.apply_symm_apply (y₁, y₂)
      have h1 : (e.symm (y₁, y₂)).1 * x₁ + (e.symm (y₁, y₂)).2 = y₁ := congrArg Prod.fst he
      have h2 : (e.symm (y₁, y₂)).1 * x₂ + (e.symm (y₁, y₂)).2 = y₂ := congrArg Prod.snd he
      change g₁ (fun r => bits ((e.symm (y₁, y₂)).1 * x₁ + (e.symm (y₁, y₂)).2) ⟨r.val, _⟩) *
          g₂ (fun r => bits ((e.symm (y₁, y₂)).1 * x₂ + (e.symm (y₁, y₂)).2) ⟨r.val, _⟩) =
        g₁ (fun r => bits y₁ ⟨r.val, _⟩) * g₂ (fun r => bits y₂ ⟨r.val, _⟩)
      rw [h1, h2]
    rw [hsum, sq, mul_div_mul_comm, hF_avg g₁, hF_avg g₂]

/-- **Pairwise-Independence Averaging Sampler (`lem:pairwise_independence`, Chor–Goldreich 1989)**:
for all `0 < δ, ε ≤ 1` and `m ≥ 1`, there exists a strong `(δ, ε)` averaging sampler for domain
`BitString m` with `t ≤ 1 / (4 δ ε²) + 1` samples (hence `O(1 / (δ ε²))`) and
`n ≤ 2 * m + 2 * log₂(1 / δ) + 4 * log₂(1 / ε) + 4` random bits. -/
theorem pairwise_independence_sampler {m : ℕ} (hm : 1 ≤ m) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (n t : ℕ) (samp : BitString n → Fin t → BitString m),
      1 ≤ t ∧
      (t : ℝ) ≤ 1 / (4 * δ * ε ^ 2) + 1 ∧
      (n : ℝ) ≤ 2 * (m : ℝ) + 2 * max 0 (Real.logb 2 (1 / (4 * δ * ε ^ 2) + 1)) + 2 ∧
      IsStrongAveragingSampler samp δ ε := by
  set t : ℕ := max 1 ⌈1 / (4 * δ * ε ^ 2)⌉₊
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have ht_ge : 1 / (4 * δ * ε ^ 2) ≤ (t : ℝ) := by
    have hle : ⌈1 / (4 * δ * ε ^ 2)⌉₊ ≤ t := le_max_right 1 _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have ht_le : (t : ℝ) ≤ 1 / (4 * δ * ε ^ 2) + 1 := by
    by_cases h : 1 ≤ ⌈1 / (4 * δ * ε ^ 2)⌉₊
    · have hmax : t = ⌈1 / (4 * δ * ε ^ 2)⌉₊ := max_eq_right h
      rw [hmax]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    · have hmax : t = 1 := max_eq_left (by omega)
      rw [hmax]
      have hpos : (0 : ℝ) ≤ 1 / (4 * δ * ε ^ 2) := by positivity
      push_cast; linarith
  set k : ℕ := max m (Nat.clog 2 t)
  have hmk : m ≤ k := le_max_left _ _
  have hk_pos : k ≠ 0 := by omega
  have htk : t ≤ 2 ^ k :=
    (Nat.le_pow_clog (by omega) t).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  obtain ⟨F, _, _, _, hF⟩ := exists_field_card_eq_two_pow hk_pos
  classical
  obtain ⟨bits⟩ := nonempty_addEquiv_bitString hF
  let eSeed : BitString (2 * k) ≃ F × F :=
    { toFun := fun x =>
        (bits.symm (fstBits (cast (by rw [two_mul]) x)),
         bits.symm (sndBits (cast (by rw [two_mul]) x)))
      invFun := fun p => cast (by rw [two_mul]) (Fin.append (bits p.1) (bits p.2))
      left_inv := fun x => by
        dsimp only
        have h1 : Fin.append (bits (bits.symm (fstBits (cast (by rw [two_mul]) x))))
            (bits (bits.symm (sndBits (cast (by rw [two_mul]) x)))) =
            cast (by rw [two_mul]) x := by
          simp [append_fstBits_sndBits]
        rw [h1, cast_cast, cast_eq]
      right_inv := fun ⟨a, b⟩ => by
        ext <;> simp [fstBits_append, sndBits_append] }
  let samp : BitString (2 * k) → Fin t → BitString m :=
    fun x => affineBitSampler hmk htk bits (eSeed x)
  have hpair := affineBitSampler_pairwise hF hmk htk bits
  refine ⟨2 * k, t, samp, ht1, ht_le, ?_, ?_⟩
  · -- Bound `2 * k ≤ 2 * m + 2 * max 0 (log₂(1/(4 δ ε²) + 1)) + 2`.
    have hclog_le : (Nat.clog 2 t : ℝ) ≤ max 0 (Real.logb 2 (1 / (4 * δ * ε ^ 2) + 1)) + 1 := by
      by_cases ht_eq : t ≤ 1
      · have : Nat.clog 2 t = 0 := by
          have : t = 1 := by omega
          rw [this]; exact Nat.clog_one_right 2
        rw [this]; push_cast
        linarith [le_max_left (0 : ℝ) (Real.logb 2 (1 / (4 * δ * ε ^ 2) + 1))]
      · push Not at ht_eq
        have hpow_lt : 2 ^ (Nat.clog 2 t - 1) < t :=
          Nat.pow_pred_clog_lt_self 2 ht_eq
        have hpow_ltR : (2 : ℝ) ^ (Nat.clog 2 t - 1) < (t : ℝ) := by exact_mod_cast hpow_lt
        have hlog : ((Nat.clog 2 t - 1 : ℕ) : ℝ) ≤ Real.logb 2 (t : ℝ) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) ht_pos, Real.rpow_natCast]
          exact hpow_ltR.le
        have hclog_pos : 1 ≤ Nat.clog 2 t := by
          by_contra h0
          have h0' : Nat.clog 2 t = 0 := by omega
          have hle := Nat.le_pow_clog (by omega : 1 < 2) t
          rw [h0'] at hle
          omega
        have hcast : ((Nat.clog 2 t - 1 : ℕ) : ℝ) = (Nat.clog 2 t : ℝ) - 1 := by
          simpa using (Nat.cast_sub hclog_pos : ((Nat.clog 2 t - 1 : ℕ) : ℝ) = _)
        rw [hcast] at hlog
        have hlog_mono : Real.logb 2 (t : ℝ) ≤ Real.logb 2 (1 / (4 * δ * ε ^ 2) + 1) :=
          Real.logb_le_logb_of_le (by norm_num) ht_pos ht_le
        have hmax := le_max_right (0 : ℝ) (Real.logb 2 (1 / (4 * δ * ε ^ 2) + 1))
        linarith
    have hk_le : (k : ℝ) ≤ (m : ℝ) + max 0 (Real.logb 2 (1 / (4 * δ * ε ^ 2) + 1)) + 1 := by
      dsimp only [k]
      rw [Nat.cast_max]
      exact max_le (by linarith [le_max_left (0 : ℝ) (Real.logb 2 (1 / (4 * δ * ε ^ 2) + 1))])
        (by linarith)
    push_cast
    linarith
  · -- Prove `IsStrongAveragingSampler samp δ ε` via Chebyshev's inequality.
    intro f hf
    rw [one_sub_le_uniformProb_iff, uniformProb_eq_card_div]
    let W : BitString (2 * k) → Fin t → ℝ := fun x i => f i (samp x i) - expectUniform (f i)
    -- Bound second moment `𝔼_x [(∑_i W x i)^2] ≤ t / 4`.
    have hvar :
        (∑ x : BitString (2 * k), (∑ i : Fin t, W x i) ^ 2) / (2 : ℝ) ^ (2 * k) ≤ (t : ℝ) / 4 := by
      have hpow2 : (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 := by rw [pow_mul']
      rw [hpow2]
      have hsum_eq :
          ∑ x : BitString (2 * k), (∑ i : Fin t, W x i) ^ 2 =
            ∑ i : Fin t, ∑ j : Fin t,
              ∑ s : F × F, (f i (affineBitSampler hmk htk bits s i) - expectUniform (f i)) *
                (f j (affineBitSampler hmk htk bits s j) - expectUniform (f j)) := by
        have h1 :
            ∑ x : BitString (2 * k), (∑ i : Fin t, W x i) ^ 2 =
              ∑ s : F × F, (∑ i : Fin t,
                (f i (affineBitSampler hmk htk bits s i) - expectUniform (f i))) ^ 2 :=
          Equiv.sum_comp eSeed
            (fun s => (∑ i : Fin t,
              (f i (affineBitSampler hmk htk bits s i) - expectUniform (f i))) ^ 2)
        rw [h1]
        simp_rw [sq, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
      rw [hsum_eq, Finset.sum_div]
      calc ∑ i : Fin t, (∑ j : Fin t, ∑ s : F × F,
              (f i (affineBitSampler hmk htk bits s i) - expectUniform (f i)) *
                (f j (affineBitSampler hmk htk bits s j) - expectUniform (f j))) / ((2 : ℝ) ^ k) ^ 2
          = ∑ i : Fin t,
              (∑ s : F × F, (f i (affineBitSampler hmk htk bits s i) - expectUniform (f i)) ^ 2) /
                ((2 : ℝ) ^ k) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_div, Finset.sum_eq_single i]
            · simp [sq]
            · intro j _ hji
              have hexp := hpair.2 i j hji.symm
                (fun z => f i z - expectUniform (f i))
                (fun z => f j z - expectUniform (f j))
              have hzero : expectUniform (fun z => f i z - expectUniform (f i)) = 0 :=
                expectUniform_sub_self (f i)
              rw [hexp, hzero, zero_mul]
            · intro hi; exact absurd (mem_univ i) hi
        _ ≤ ∑ _i : Fin t, (1 / 4 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [hpair.1 i (fun z => (f i z - expectUniform (f i)) ^ 2)]
            set μ := expectUniform (f i)
            have hμ : 0 ≤ μ ∧ μ ≤ 1 := expectUniform_mem_unit (hf i)
            have hle : expectUniform (fun z => (f i z - μ) ^ 2) ≤ μ * (1 - μ) := by
              have hpt (z : BitString m) : (f i z - μ) ^ 2 ≤ f i z - 2 * μ * f i z + μ ^ 2 := by
                have hfz := hf i z
                nlinarith
              calc expectUniform (fun z => (f i z - μ) ^ 2)
                  ≤ expectUniform (fun z => f i z - 2 * μ * f i z + μ ^ 2) :=
                    expectUniform_mono hpt
                _ = μ - 2 * μ * μ + μ ^ 2 := by
                    have : (fun z => f i z - 2 * μ * f i z + μ ^ 2) =
                        fun z => (1 - 2 * μ) * f i z + μ ^ 2 := by ext z; ring
                    rw [this, expectUniform_add, expectUniform_const_mul, expectUniform_const]
                    ring
                _ = μ * (1 - μ) := by ring
            nlinarith [sq_nonneg (μ - 1 / 2)]
        _ = (t : ℝ) / 4 := by simp [div_eq_mul_inv]
    -- Apply Markov's inequality on `|avgReal (W x)| > ε`.
    have hmarkov :
        (#(univ.filter fun x : BitString (2 * k) =>
          x ∈ {x | |avgReal (W x)| ≤ ε}ᶜ) : ℝ) * (t * ε) ^ 2 ≤
        ∑ x : BitString (2 * k), (∑ i : Fin t, W x i) ^ 2 := by
      calc (#(univ.filter fun x : BitString (2 * k) =>
            x ∈ {x | |avgReal (W x)| ≤ ε}ᶜ) : ℝ) * (t * ε) ^ 2
          = ∑ _x ∈ univ.filter (fun x : BitString (2 * k) => x ∈ {x | |avgReal (W x)| ≤ ε}ᶜ),
              (t * ε) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ univ.filter (fun x : BitString (2 * k) => x ∈ {x | |avgReal (W x)| ≤ ε}ᶜ),
              (∑ i : Fin t, W x i) ^ 2 := by
            refine Finset.sum_le_sum fun x hx => ?_
            simp only [mem_filter, mem_univ, true_and, Set.mem_compl_iff, Set.mem_ofPred_eq,
              not_le, avgReal_eq_sum_div, abs_div, abs_of_pos ht_pos] at hx
            have hlt : (t : ℝ) * ε < |∑ i : Fin t, W x i| := by
              rw [lt_div_iff₀ ht_pos] at hx; linarith
            rw [← sq_abs (∑ i : Fin t, W x i)]
            exact pow_le_pow_left₀ (by positivity) hlt.le 2
        _ ≤ ∑ x : BitString (2 * k), (∑ i : Fin t, W x i) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hte_pos : (0 : ℝ) < ((t : ℝ) * ε) ^ 2 := by positivity
    calc (#(univ.filter fun x : BitString (2 * k) => x ∈ {x | |avgReal (W x)| ≤ ε}ᶜ) : ℝ) /
            (2 : ℝ) ^ (2 * k)
        ≤ ((∑ x : BitString (2 * k), (∑ i : Fin t, W x i) ^ 2) / (2 : ℝ) ^ (2 * k)) /
            ((t : ℝ) * ε) ^ 2 := by
          rw [div_div, le_div_iff₀ (by positivity)]
          have h1 : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
          calc (#(univ.filter fun x : BitString (2 * k) =>
                  x ∈ {x | |avgReal (W x)| ≤ ε}ᶜ) : ℝ) / (2 : ℝ) ^ (2 * k) *
                ((2 : ℝ) ^ (2 * k) * ((t : ℝ) * ε) ^ 2)
              = (#(univ.filter fun x : BitString (2 * k) =>
                  x ∈ {x | |avgReal (W x)| ≤ ε}ᶜ) : ℝ) * ((t : ℝ) * ε) ^ 2 := by
                field_simp [h1]
            _ ≤ ∑ x : BitString (2 * k), (∑ i : Fin t, W x i) ^ 2 := hmarkov
      _ ≤ ((t : ℝ) / 4) / ((t : ℝ) * ε) ^ 2 := div_le_div_of_nonneg_right hvar hte_pos.le
      _ = 1 / (4 * (t : ℝ) * ε ^ 2) := by field_simp [ht_pos.ne', hε.ne']
      _ ≤ δ := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ (by positivity)] at ht_ge
          linarith

/-! ### Binary BCH Parity-Check Matrix and AGHP92 Generator (`lem:k_wise_complexity`) -/

/-- Binary BCH parity-check columns: for `N` distinct nonzero elements `α : Fin N → F` of a
characteristic-`2` field `F` with `bits : F ≃+ BitString b`, column `j` concatenates
`bits (α j ^ (2 * r + 1))` for `r = 0, ..., h - 1`. Every nonempty subset of at most `2 * h`
columns is linearly independent over `GF(2)`. -/
private def bchColumn {F : Type*} [Field F] {N b : ℕ} (h : ℕ) (bits : F ≃+ BitString b)
    (α : Fin N → F) (j : Fin N) : BitString (h * b) :=
  fun idx =>
    let p := finProdFinEquiv.symm idx
    bits (α j ^ (2 * p.1.val + 1)) p.2

/-- **BCH dual distance lemma**: for any nonempty subset `T ⊆ Fin N` of size `#T ≤ 2 * h`, the
sum of BCH columns `∑ j ∈ T, bchColumn h bits α j` is nonzero. -/
private lemma bchColumn_sum_ne_zero {F : Type*} [Field F] [CharP F 2] {N b : ℕ} (h : ℕ)
    (bits : F ≃+ BitString b) {α : Fin N → F}
    (hα_ne : ∀ j, α j ≠ 0) (hα_inj : Function.Injective α)
    {T : Finset (Fin N)} (hT_ne : T.Nonempty) (hT_le : #T ≤ 2 * h) :
    ∑ j ∈ T, bchColumn h bits α j ≠ 0 := by
  intro hzero
  -- Step 1: Every odd power `2 * r + 1` with `r < h` has `∑ j ∈ T, α j ^ (2 * r + 1) = 0`.
  have hodd (r : Fin h) : ∑ j ∈ T, α j ^ (2 * r.val + 1) = 0 := by
    apply bits.injective
    rw [map_sum, map_zero]
    ext u
    have hidx := congrFun hzero (finProdFinEquiv (r, u))
    simp only [Finset.sum_apply, bchColumn, Equiv.symm_apply_apply, Pi.zero_apply] at hidx
    simpa only [Finset.sum_apply, Pi.zero_apply] using hidx
  -- Step 2: By Frobenius squaring in characteristic 2, `∑ j ∈ T, α j ^ d = 0` for all `1 ≤ d ≤ 2 *
  -- h`.
  have hall : ∀ d : ℕ, 1 ≤ d → d ≤ 2 * h → ∑ j ∈ T, α j ^ d = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd1 hdh
      by_cases heven : 2 ∣ d
      · obtain ⟨d', rfl⟩ := heven
        have hd'_pos : 1 ≤ d' := by omega
        have hd'_lt : d' < 2 * d' := by omega
        have hd'_le : d' ≤ 2 * h := by omega
        have hprev := ih d' hd'_lt hd'_pos hd'_le
        have hsq : (∑ j ∈ T, α j ^ d') ^ 2 = ∑ j ∈ T, α j ^ (2 * d') := by
          have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
          have hadd (a b : F) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
            calc (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
              _ = a ^ 2 + b ^ 2 := by rw [h2, zero_mul, add_zero]
          have hsum_sq (S : Finset (Fin N)) (g : Fin N → F) :
              (∑ j ∈ S, g j) ^ 2 = ∑ j ∈ S, g j ^ 2 := by
            induction S using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hadd, ih]
          rw [hsum_sq]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← pow_mul, mul_comm]
        rw [← hsq, hprev, zero_pow two_ne_zero]
      · have hodd_eq : d = 2 * (d / 2) + 1 := by omega
        have hr_lt : d / 2 < h := by omega
        rw [hodd_eq]
        exact hodd ⟨d / 2, hr_lt⟩
  -- Step 3: Vandermonde matrix on `T` has nonzero determinant, contradicting `∑ j ∈ T, α j ^ d =
  -- 0`.
  let e : Fin #T ≃ T := T.equivFin.symm
  let v : Fin #T → F := fun i => α (e i).val
  have hv_inj : Function.Injective v := fun i₁ i₂ h => e.injective (Subtype.ext (hα_inj h))
  let M : Matrix (Fin #T) (Fin #T) F := Matrix.vandermonde v
  have hdet_ne : M.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr fun heq => hj.ne' (hv_inj heq)
  -- The vector `w i = v i` satisfies `Mᵀ *ᵥ w = 0` because `(Mᵀ *ᵥ w) d = ∑ i, v i ^ (d + 1) = 0`.
  let w : Fin #T → F := v
  have hMT_det : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hmul_zero : Mᵀ *ᵥ w = 0 := by
    ext d
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.vandermonde_apply,
      w, Pi.zero_apply]
    have hpow : ∑ i : Fin #T, v i ^ d.val * v i = ∑ j ∈ T, α j ^ (d.val + 1) := by
      simp_rw [← pow_succ]
      rw [← Finset.sum_attach T (fun j => α j ^ (d.val + 1))]
      exact Equiv.sum_comp e (fun j : T => α j.val ^ (d.val + 1))
    rw [hpow]
    exact hall (d.val + 1) (by omega) (by omega)
  have hw_zero : w = 0 := by
    have hinv := congrArg (Mᵀ⁻¹ *ᵥ ·) hmul_zero
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMT_det),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact hinv
  have hT_pos : 0 < #T := hT_ne.card_pos
  exact hα_ne (e ⟨0, hT_pos⟩).val (congrFun hw_zero ⟨0, hT_pos⟩)

/-- **AGHP92 Almost `ℓ`-wise Independence Generator (`lem:k_wise_complexity`, Alon–Goldreich–
Håstad–Peralta 1992)**: for all `t ≥ 1`, `m ≥ 1`, `ℓ ≥ 1`, and `0 < γ ≤ 1`, there exists an
explicit generator `G : BitString n → Fin t → BitString m` producing a `γ`-almost `ℓ`-wise
independent sequence using at most
`ℓ * m + 2 * log₂(ℓ * m + 2) + 2 * log₂(log₂(t * m + 2) + 2) + 2 * log₂(1 / γ) + 4`
random bits. -/
theorem exists_almost_l_wise_generator {t m ℓ : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ (n : ℕ) (G : BitString n → Fin t → BitString m),
      (n : ℝ) ≤ (ℓ * m : ℝ) + 2 * Real.logb 2 ((ℓ * m : ℝ) + 2) +
        2 * Real.logb 2 (Real.logb 2 ((t * m : ℝ) + 2) + 2) +
        2 * Real.logb 2 (1 / γ) + 4 ∧
      IsAlmostLWiseGenerator ℓ γ G := by
  set N : ℕ := t * m
  set k : ℕ := ℓ * m
  set h : ℕ := (k + 1) / 2
  set b : ℕ := max 1 (Nat.clog 2 (N + 1))
  have hb_pos : b ≠ 0 := by omega
  have hN_lt : N < 2 ^ b := by
    have h1 : N + 1 ≤ 2 ^ Nat.clog 2 (N + 1) := Nat.le_pow_clog (by omega) (N + 1)
    have h2 : 2 ^ Nat.clog 2 (N + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    omega
  obtain ⟨F, _, _, _, hF⟩ := exists_field_card_eq_two_pow hb_pos
  classical
  obtain ⟨bits⟩ := nonempty_addEquiv_bitString hF
  -- Pick `N` distinct nonzero elements of `F` using `bits.symm` on nonzero `BitString b` indices.
  let α : Fin N → F := fun j =>
    bits.symm ((BitString.equivFin b).symm ⟨j.val + 1, by omega⟩)
  have hα_ne : ∀ j : Fin N, α j ≠ 0 := by
    intro j h0
    have h1 := congrArg bits h0
    rw [AddEquiv.apply_symm_apply, map_zero] at h1
    change (BitString.equivFin b).symm ⟨j.val + 1, _⟩ = (fun _ => false) at h1
    have h2 := congrArg (fun x => (BitString.equivFin b x).val) h1
    rw [Equiv.apply_symm_apply, BitString.val_equivFin_false] at h2
    simp at h2
  have hα_inj : Function.Injective α := fun j₁ j₂ heq => by
    have h1 := bits.symm.injective heq
    have h2 := (BitString.equivFin b).symm.injective h1
    ext; have := congrArg Fin.val h2; dsimp at this; omega
  set r : ℕ := h * b
  have hk_pos : 1 ≤ k := Nat.mul_pos hℓ hm
  have hh_pos : 1 ≤ h := by omega
  have hr_pos : 1 ≤ r := Nat.mul_pos hh_pos (Nat.pos_of_ne_zero hb_pos)
  -- Choose powering parameter `q ≥ 1` so `2^(k/2) * (r - 1) / (2 * 2^q) ≤ γ`,
  -- i.e. `2^q ≥ 2^(k/2) * r / (2 * γ)`.
  set target : ℝ := (2 : ℝ) ^ ((k : ℝ) / 2) * (r : ℝ) / (2 * γ)
  have htarget_pos : 0 < target := by positivity
  set q : ℕ := max 1 ⌈Real.logb 2 target⌉₊
  have hq_pos : q ≠ 0 := by omega
  have h2q_ge : target ≤ (2 : ℝ) ^ q := by
    have h1 : Real.logb 2 target ≤ (q : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈Real.logb 2 target⌉₊)
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) htarget_pos).mp h1
  -- Build the small-bias generator on `2 * q` bits outputting `r` bits.
  obtain ⟨sb, hsb⟩ := exists_isSmallBias_uniformOfFintype_map r hq_pos
  -- Apply the BCH matrix `bchColumn h bits α` to get `N = t * m` bits, then reshape.
  let rawG : BitString (2 * q) → BitString N := fun s j => bchColumn h bits α j ⬝ᵥ sb s
  let G : BitString (2 * q) → Fin t → BitString m :=
    fun s i u => rawG s (finProdFinEquiv (i, u))
  -- Show `rawG` is `k`-wise `((r - 1) / 2 ^ q)`-biased!
  have hkwise : IsKWiseSmallBias k ((r - 1 : ℕ) / (2 : ℝ) ^ q)
      ((PMF.uniformOfFintype (BitString (2 * q))).map rawG) := by
    have hmap := hsb.isKWiseSmallBias_map_dotProduct (k := k) (c := bchColumn h bits α)
      (fun T hT_ne hT_le => bchColumn_sum_ne_zero h bits hα_ne hα_inj hT_ne (by omega))
    simpa [rawG, PMF.map_comp, Function.comp_def] using hmap
  refine ⟨2 * q, G, ?_, ?_⟩
  · -- Randomness bound `2 * q ≤ ℓ m + 2 log₂(ℓ m + 2) + 2 log₂(log₂(t m + 2) + 2) + ...`.
    have hlogtm_nn : 0 ≤ Real.logb 2 ((t * m : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [show (0 : ℝ) ≤ (t * m : ℝ) by positivity])
    have hb_le : (b : ℝ) ≤ Real.logb 2 ((t * m : ℝ) + 2) + 2 := by
      dsimp only [b]
      rw [Nat.cast_max]
      refine max_le ?_ ?_
      · push_cast; linarith
      · by_cases hN1 : N + 1 ≤ 1
        · have : Nat.clog 2 (N + 1) = 0 := by
            have : N + 1 = 1 := by omega
            rw [this]; exact Nat.clog_one_right 2
          rw [this]; push_cast; linarith
        · push Not at hN1
          have hlt := Nat.pow_pred_clog_lt_self 2 hN1
          have hltR : (2 : ℝ) ^ (Nat.clog 2 (N + 1) - 1) < ((N + 1 : ℕ) : ℝ) := by
            exact_mod_cast hlt
          have hclog_pos : 1 ≤ Nat.clog 2 (N + 1) := by
            by_contra h0
            have h0' : Nat.clog 2 (N + 1) = 0 := by omega
            have := Nat.le_pow_clog (by omega : 1 < 2) (N + 1)
            rw [h0'] at this; omega
          have hlog : (Nat.clog 2 (N + 1) : ℝ) - 1 ≤ Real.logb 2 ((t * m : ℝ) + 2) := by
            have hcast : ((Nat.clog 2 (N + 1) - 1 : ℕ) : ℝ) = (Nat.clog 2 (N + 1) : ℝ) - 1 := by
              simpa using (Nat.cast_sub hclog_pos : ((Nat.clog 2 (N + 1) - 1 : ℕ) : ℝ) = _)
            rw [← hcast, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
            have hle : ((N + 1 : ℕ) : ℝ) ≤ (t * m : ℝ) + 2 := by push_cast [N]; linarith
            exact hltR.le.trans hle
          linarith
    have hh_le : (h : ℝ) ≤ ((ℓ * m : ℝ) + 2) / 2 := by
      have : 2 * h ≤ k + 1 := Nat.mul_div_le (k + 1) 2
      have hR : (2 : ℝ) * (h : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast this
      push_cast [k] at hR
      linarith
    have hr_le : (r : ℝ) ≤ ((ℓ * m : ℝ) + 2) * (Real.logb 2 ((t * m : ℝ) + 2) + 2) := by
      have hrR : (r : ℝ) = (h : ℝ) * (b : ℝ) := by push_cast [r]; rfl
      rw [hrR]
      have hh2 : (h : ℝ) ≤ (ℓ * m : ℝ) + 2 := by linarith
      exact mul_le_mul hh2 hb_le (by positivity) (by positivity)
    have hlog_target :
        Real.logb 2 target ≤ (ℓ * m : ℝ) / 2 + Real.logb 2 ((ℓ * m : ℝ) + 2) +
          Real.logb 2 (Real.logb 2 ((t * m : ℝ) + 2) + 2) + Real.logb 2 (1 / γ) - 1 := by
      have h1 : Real.logb 2 target =
          (k : ℝ) / 2 + Real.logb 2 (r : ℝ) + Real.logb 2 (1 / γ) - 1 := by
        dsimp only [target]
        rw [show (2 : ℝ) ^ ((k : ℝ) / 2) * (r : ℝ) / (2 * γ) =
            ((2 : ℝ) ^ ((k : ℝ) / 2) * (r : ℝ) * (1 / γ)) / 2 by ring]
        rw [Real.logb_div (by positivity) two_ne_zero, Real.logb_self_eq_one (by norm_num),
          Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul (by positivity) (by positivity),
          Real.logb_rpow (by norm_num) (by norm_num)]
      rw [h1]
      have hlogr :
          Real.logb 2 (r : ℝ) ≤ Real.logb 2 ((ℓ * m : ℝ) + 2) +
            Real.logb 2 (Real.logb 2 ((t * m : ℝ) + 2) + 2) := by
        rw [← Real.logb_mul (by positivity) (by linarith)]
        exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hr_pos) hr_le
      push_cast [k]
      linarith
    have hq_le : (q : ℝ) ≤ max 1 (Real.logb 2 target + 1) := by
      dsimp only [q]
      rw [Nat.cast_max]
      refine max_le (by simp) ?_
      by_cases hneg : Real.logb 2 target ≤ 0
      · have : ⌈Real.logb 2 target⌉₊ = 0 := Nat.ceil_eq_zero.mpr hneg
        rw [this]; push_cast; exact (zero_le_one).trans (le_max_left _ _)
      · push Not at hneg
        exact (Nat.ceil_lt_add_one hneg.le).le.trans (le_max_right _ _)
    have hlog_inv_nonneg : 0 ≤ Real.logb 2 (1 / γ) :=
      Real.logb_nonneg (by norm_num) (one_le_div hγ |>.mpr hγ1)
    have hlog1_nonneg : 0 ≤ Real.logb 2 ((ℓ * m : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [show (0 : ℝ) ≤ (ℓ * m : ℝ) by positivity])
    have hlog2_nonneg : 0 ≤ Real.logb 2 (Real.logb 2 ((t * m : ℝ) + 2) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    have hq_bound : (q : ℝ) ≤ (ℓ * m : ℝ) / 2 + Real.logb 2 ((ℓ * m : ℝ) + 2) +
        Real.logb 2 (Real.logb 2 ((t * m : ℝ) + 2) + 2) + Real.logb 2 (1 / γ) + 2 := by
      refine hq_le.trans (max_le ?_ ?_)
      · linarith [show (0 : ℝ) ≤ (ℓ * m : ℝ) / 2 by positivity]
      · linarith
    push_cast
    linarith
  · -- Prove `IsAlmostLWiseGenerator ℓ γ G`.
    intro S hS
    -- Identify `S → BitString m` with `T → Bool` where `T = S ×ˢ univ ⊆ Fin N` has `#T = #S * m ≤
    -- k`.
    let T : Finset (Fin N) := (S ×ˢ (univ : Finset (Fin m))).image finProdFinEquiv
    have hT_card : #T = #S * m := by
      rw [Finset.card_image_of_injective _ finProdFinEquiv.injective, Finset.card_product,
        Finset.card_univ, Fintype.card_fin]
    have hT_le : #T ≤ k := by
      rw [hT_card]
      exact Nat.mul_le_mul_right m hS
    let eT : (T → Bool) ≃ (S → BitString m) :=
      { toFun := fun f i u =>
          f ⟨finProdFinEquiv (i.val, u), mem_image.mpr ⟨(i.val, u),
            mem_product.mpr ⟨i.property, mem_univ u⟩, rfl⟩⟩
        invFun := fun g j =>
          let p := finProdFinEquiv.symm j.val
          have hp : p.1 ∈ S := by
            obtain ⟨q', hq', hqeq⟩ := mem_image.mp j.property
            have : p = q' := by
              dsimp only [p]
              rw [← hqeq]
              exact Equiv.symm_apply_apply finProdFinEquiv q'
            rw [this]
            exact (mem_product.mp hq').1
          g ⟨p.1, hp⟩ p.2
        left_inv := fun f => by
          ext ⟨j, hj⟩
          dsimp only
          congr 1
          apply Subtype.ext
          exact Equiv.apply_symm_apply finProdFinEquiv j
        right_inv := fun g => by
          ext ⟨i, hi⟩ u
          simp only [Equiv.symm_apply_apply] }
    have hmap_eq :
        (((PMF.uniformOfFintype (BitString (2 * q))).map G).map S.restrict) =
          (((PMF.uniformOfFintype (BitString (2 * q))).map rawG).map T.restrict).map eT := by
      simp only [PMF.map_comp, Function.comp_def]
      rfl
    have hunif_eq :
        PMF.uniformOfFintype (S → BitString m) =
          (PMF.uniformOfFintype (T → Bool)).map eT :=
      (uniformOfFintype_map_equiv eT).symm
    rw [hmap_eq, hunif_eq]
    refine (dist_map_le _ _ eT).trans ?_
    have hdist := hkwise.dist_map_restrict_le hT_le
    refine hdist.trans ?_
    have hsqrt : Real.sqrt ((2 : ℝ) ^ #T - 1) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by
      have h1 : (2 : ℝ) ^ #T - 1 ≤ (2 : ℝ) ^ k := by
        have hpow : (2 : ℝ) ^ #T ≤ (2 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num) hT_le
        linarith
      calc Real.sqrt ((2 : ℝ) ^ #T - 1)
          ≤ Real.sqrt ((2 : ℝ) ^ k) := Real.sqrt_le_sqrt h1
        _ = (2 : ℝ) ^ ((k : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
            congr 1; ring
    have hr1_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
    calc Real.sqrt ((2 : ℝ) ^ #T - 1) * (((r - 1 : ℕ) : ℝ) / (2 : ℝ) ^ q) / 2
        ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * ((r : ℝ) / (2 : ℝ) ^ q) / 2 := by
          gcongr
      _ = (2 : ℝ) ^ ((k : ℝ) / 2) * (r : ℝ) / (2 * (2 : ℝ) ^ q) := by ring
      _ ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * (r : ℝ) / (2 * target) := by
          gcongr
      _ = γ := by
          dsimp only [target]
          field_simp [hγ.ne']


end Papers.arxiv_2411_10870
