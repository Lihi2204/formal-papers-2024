module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Zimand, "On one-way functions and
   the average time complexity of almost-optimal compression", arXiv:2412.03392,
   https://arxiv.org/abs/2412.03392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03392.OwfToCompression
public import Papers.arxiv_2412_03392.ImpagliazzoLevin
public import Papers.arxiv_2412_03392.UniversalCompression
import Papers.arxiv_2412_03392.CodingLemmas
import CslibFrontier.Computability.Kolmogorov.PrefixFree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Equivalence: One-Way Functions and Average-Case Almost-Optimal Compression

Completes the formalization of Theorem 1 (`t:main`, `main.tex:134-160`) and the power-slack
Remark (`main.tex:165`) of Marius Zimand, *On one-way functions and the average time complexity of
almost-optimal compression* (`arXiv:2412.03392`).

## Main results

* `Papers.arxiv_2412_03392.not_existsOWF_imp_exists_compressor`: if no uniform one-way function
  exists, then every P-samplable ensemble `D` admits a strict PPT compressor failing with
  probability at most `1 / 100` for infinitely many lengths `n` within additive slack
  `C * log₂² n`.
* `Papers.arxiv_2412_03392.compressionHardOnAverage_imp_existsOWF`: Direction (2) ⇒ (1) of
  Theorem 1 (`main.tex:193-210`).
* `Papers.arxiv_2412_03392.existsOWF_iff_compressionHardOnAverage`: **Theorem 1** (`t:main`,
  `main.tex:134-160`).
* `Papers.arxiv_2412_03392.existsOWF_iff_compressionHardOnAveragePower`: **Remark**
  (`main.tex:165`) for every `γ ∈ (0, 1)`.
* `Papers.arxiv_2412_03392.nonvacuity_witness`: unconditional non-degenerate joint witness on
  the intended domain.
-/

public section

namespace Papers.arxiv_2412_03392

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM Filter

/-! ### 1. Elementary logarithmic and complexity bounds -/

private theorem K_le_three_mul_length_add :
    ∃ c_sd : ℕ, ∀ x : List Bool, K x ≤ 3 * x.length + 1 + c_sd := by
  obtain ⟨c_sd, hcsd⟩ := exists_ecomplexity_universalPrefixBits_le_selfDelimiting
  refine ⟨c_sd, fun x => ?_⟩
  have h1 := hcsd x
  rw [← natCast_complexity_universalPrefixBits x] at h1
  have h2 : K x ≤ x.length + 2 * x.length.size + 1 + c_sd := by exact_mod_cast h1
  have hsz : x.length.size ≤ x.length := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

private theorem logb_two_le_clog_add_two {n : ℕ} (hn : 2 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (n + 2)) := by
    have h1 : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by decide) (n + 2)
    have h2 : n ≤ 2 ^ Nat.clog 2 (n + 2) := by omega
    exact_mod_cast h2
  calc Real.logb 2 (n : ℝ)
      ≤ Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 (n + 2))) :=
        Real.logb_le_logb_of_le one_lt_two hn_pos hpow
    _ = (Nat.clog 2 (n + 2) : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

private theorem logb_add_two_le_two_mul_logb {n : ℕ} (hn : 2 ≤ n) :
    Real.logb 2 ((n : ℝ) + 2) ≤ 2 * Real.logb 2 (n : ℝ) := by
  have hsq : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
    have h1 : n + 2 ≤ n * n := by nlinarith
    have h2 : ((n + 2 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    nlinarith
  calc Real.logb 2 ((n : ℝ) + 2)
      ≤ Real.logb 2 ((n : ℝ) ^ 2) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) hsq
    _ = 2 * Real.logb 2 (n : ℝ) := by rw [Real.logb_pow]; norm_num

private theorem clog_add_two_le_three_mul_logb {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 (n + 2) : ℝ) ≤ 3 * Real.logb 2 (n : ℝ) := by
  have hlogn_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le one_lt_two two_pos (by exact_mod_cast hn)
  have hclog_le : (Nat.clog 2 (n + 2) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) + 1 := by
    cases hc : Nat.clog 2 (n + 2) with
    | zero =>
      have : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
        Real.logb_nonneg one_lt_two (by linarith)
      simp; linarith
    | succ k =>
      have hlt : 2 ^ k < n + 2 :=
        (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega : k < Nat.clog 2 (n + 2))
      have hltR : (2 : ℝ) ^ k < (n : ℝ) + 2 := by exact_mod_cast hlt
      have hk : (k : ℝ) < Real.logb 2 ((n : ℝ) + 2) := by
        calc (k : ℝ) = Real.logb 2 ((2 : ℝ) ^ k) := by
              rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
          _ < Real.logb 2 ((n : ℝ) + 2) :=
              Real.logb_lt_logb one_lt_two (by positivity) hltR
      push_cast; linarith
  have h2 := logb_add_two_le_two_mul_logb hn
  linarith

private theorem logb_le_self {n : ℕ} (hn : 2 ≤ n) : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  calc Real.logb 2 (n : ℝ)
      ≤ Real.logb 2 ((2 : ℝ) ^ n) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) hpow
    _ = (n : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

private theorem logb_202_sq_le :
    (Real.logb 2 (1 / (((1 : ℚ) / 200 : ℚ) : ℝ) + 2)) ^ 2 ≤ 64 := by
  have heq : 1 / (((1 : ℚ) / 200 : ℚ) : ℝ) + 2 = 202 := by norm_num
  rw [heq]
  have hnonneg : 0 ≤ Real.logb 2 (202 : ℝ) := Real.logb_nonneg one_lt_two (by norm_num)
  have hle8 : Real.logb 2 (202 : ℝ) ≤ 8 := by
    calc Real.logb 2 (202 : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ 8) :=
          Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)
      _ = 8 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
  nlinarith

private theorem eventually_mul_logb_sq_le_rpow (C : ℝ) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop, C * (Real.logb 2 (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ γ := by
  have hγ0 : 0 < γ := hγ.1
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  let K : ℝ := (|C| + 1) * (64 / γ ^ 2) + 1
  have hK_pos : 0 < K := by positivity
  let N : ℕ := Nat.ceil (K ^ (2 / γ)) + 2
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_le : Real.log (n : ℝ) ≤ (4 / γ) * (n : ℝ) ^ (γ / 4) := by
    have hq : 0 < (n : ℝ) ^ (γ / 4) := Real.rpow_pos_of_pos hn_pos _
    have h1 := Real.log_le_sub_one_of_pos hq
    rw [Real.log_rpow hn_pos] at h1
    have h2 : (γ / 4) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (γ / 4) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 4 / γ by positivity)
    have hcancel : (4 / γ) * ((γ / 4) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
      field_simp [hγ0.ne']
    linarith
  have hlogb_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ n by omega))
  have hlogb_le : Real.logb 2 (n : ℝ) ≤ (8 / γ) * (n : ℝ) ^ (γ / 4) := by
    rw [Real.logb]
    calc Real.log (n : ℝ) / Real.log 2
        ≤ ((4 / γ) * (n : ℝ) ^ (γ / 4)) / (1 / 2) :=
          div_le_div₀ (by positivity) hlog_le (by norm_num) hlog2_ge
      _ = (8 / γ) * (n : ℝ) ^ (γ / 4) := by ring
  have hsq : (Real.logb 2 (n : ℝ)) ^ 2 ≤ (64 / γ ^ 2) * (n : ℝ) ^ (γ / 2) := by
    have h1 := pow_le_pow_left₀ hlogb_nn hlogb_le 2
    have hrpow : ((n : ℝ) ^ (γ / 4)) ^ 2 = (n : ℝ) ^ (γ / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      congr 1; ring
    calc (Real.logb 2 (n : ℝ)) ^ 2
        ≤ ((8 / γ) * (n : ℝ) ^ (γ / 4)) ^ 2 := h1
      _ = (64 / γ ^ 2) * ((n : ℝ) ^ (γ / 4)) ^ 2 := by ring
      _ = (64 / γ ^ 2) * (n : ℝ) ^ (γ / 2) := by rw [hrpow]
  have hge_pow : K ^ (2 / γ) ≤ (n : ℝ) := by
    have h1 : K ^ (2 / γ) ≤ Nat.ceil (K ^ (2 / γ)) := Nat.le_ceil _
    have h2 : (Nat.ceil (K ^ (2 / γ)) : ℝ) ≤ n := by
      exact_mod_cast (show Nat.ceil (K ^ (2 / γ)) ≤ n by omega)
    linarith
  have hK_le : K ≤ (n : ℝ) ^ (γ / 2) := by
    have h1 := Real.rpow_le_rpow (by positivity) hge_pow (show (0 : ℝ) ≤ γ / 2 by positivity)
    rw [← Real.rpow_mul hK_pos.le,
      show (2 / γ) * (γ / 2) = 1 by field_simp [hγ0.ne'], Real.rpow_one] at h1
    exact h1
  have hrpow_mul : (n : ℝ) ^ (γ / 2) * (n : ℝ) ^ (γ / 2) = (n : ℝ) ^ γ := by
    rw [← Real.rpow_add hn_pos]
    congr 1; ring
  have hc_le : C ≤ |C| + 1 := by linarith [le_abs_self C]
  have hhalf_pos : 0 ≤ (n : ℝ) ^ (γ / 2) := Real.rpow_nonneg hn_pos.le _
  calc C * (Real.logb 2 (n : ℝ)) ^ 2
      ≤ (|C| + 1) * (Real.logb 2 (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)
    _ ≤ (|C| + 1) * ((64 / γ ^ 2) * (n : ℝ) ^ (γ / 2)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ K * (n : ℝ) ^ (γ / 2) := by
        have : (|C| + 1) * (64 / γ ^ 2) ≤ K := by dsimp only [K]; linarith
        nlinarith
    _ ≤ (n : ℝ) ^ (γ / 2) * (n : ℝ) ^ (γ / 2) :=
        mul_le_mul_of_nonneg_right hK_le hhalf_pos
    _ = (n : ℝ) ^ γ := hrpow_mul

/-! ### 2. Direction (2) ⇒ (1) (`main.tex:193-210`) -/

/-- If no uniform one-way function exists, then every P-samplable ensemble `D` admits a strict
PPT compressor `comp` and a constant `C : ℝ` whose failure probability at slack `C * log₂² n` is
at most `1 / 100` for infinitely many lengths `n` (`main.tex:193-210`). -/
theorem not_existsOWF_imp_exists_compressor (hNoOWF : ¬ ExistsOWF)
    {D : ℕ → PMF (List Bool)} (hD : IsPSamplable D) :
    ∃ (comp : List Bool → ProbComp (List Bool)) (C : ℝ),
      IsPPTOn encBits encBits comp ∧
        ∃ᶠ n : ℕ in atTop,
          compressionFailureProb D comp (fun k => C * (Real.logb 2 (k : ℝ)) ^ 2) n ≤ 1 / 100 := by
  obtain ⟨c₁, hc₁⟩ := coding_two_sided_bound hD.isSamplable
  obtain ⟨A, c₂, hA_ppt, hc₂_gt1, hfreq_IL⟩ := impagliazzo_levin_approx hNoOWF hD 2
  obtain ⟨bzComp, c₃, hbz_ppt, hbz⟩ := bauwens_zimand_compress
  obtain ⟨c_sd, hcsd⟩ := K_le_three_mul_length_add
  let comp : List Bool → ProbComp (List Bool) := fun x => do
    let s ← A x
    bzComp (x, s + c₁ * Nat.clog 2 (x.length + 2) + 2, (1 : ℚ) / 200)
  have hcomp_ppt : IsPPTOn encBits encBits comp := by
    let prep : List Bool × ℕ → List Bool × (ℕ × ℚ) :=
      fun p => (p.1, p.2 + c₁ * Nat.clog 2 (p.1.length + 2) + 2, (1 : ℚ) / 200)
    have hprep : ComputableInPolyTime prep (encPair encBits encUnary)
        (encPair encBits (encPair encNat encRat)) := by
      have hx : ComputableInPolyTime (fun p : List Bool × ℕ => p.1)
          (encPair encBits encUnary) encBits := ComputableInPolyTime.fst encBits encUnary
      have hs : ComputableInPolyTime (fun p : List Bool × ℕ => p.2)
          (encPair encBits encUnary) encUnary := ComputableInPolyTime.snd encBits encUnary
      have hlen : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.length)
          (encPair encBits encUnary) encUnary := ComputableInPolyTime.length_bits.comp hx
      have hclog : ComputableInPolyTime (fun p : List Bool × ℕ => Nat.clog 2 (p.1.length + 2))
          (encPair encBits encUnary) encUnary :=
        (ComputableInPolyTime.unary_clog_const 2).comp
          (ComputableInPolyTime.unary_add' hlen (ComputableInPolyTime.const 2))
      have hm_u : ComputableInPolyTime
          (fun p : List Bool × ℕ => p.2 + c₁ * Nat.clog 2 (p.1.length + 2) + 2)
          (encPair encBits encUnary) encUnary :=
        ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' hs
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c₁) hclog))
          (ComputableInPolyTime.const 2)
      have hm_b : ComputableInPolyTime
          (fun p : List Bool × ℕ => p.2 + c₁ * Nat.clog 2 (p.1.length + 2) + 2)
          (encPair encBits encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp hm_u
      exact hx.prod (hm_b.prod (ComputableInPolyTime.const ((1 : ℚ) / 200)))
    exact hA_ppt.bind_with (hbz_ppt.preprocess hprep)
  let c₂_log : ℕ := Nat.ceil (Real.logb 2 c₂) + 1
  have hc₂_log : Real.logb 2 c₂ ≤ (c₂_log : ℝ) := by
    have h1 : Real.logb 2 c₂ ≤ Nat.ceil (Real.logb 2 c₂) := Nat.le_ceil _
    dsimp only [c₂_log]; push_cast; linarith
  let B_m : ℕ := 8 + c_sd + 4 * c₁ + c₂_log
  let C : ℝ := ((4 * c₁ + c₂_log + 3 + 132 * c₃ : ℕ) : ℝ)
  refine ⟨comp, C, hcomp_ppt, ?_⟩
  let slack : ℕ → ℝ := fun k => C * (Real.logb 2 (k : ℝ)) ^ 2
  have hN_ev : ∀ᶠ n : ℕ in atTop, max 400 B_m ≤ n :=
    eventually_atTop.mpr ⟨max 400 B_m, fun _ hn => hn⟩
  refine (hN_ev.and_frequently hfreq_IL).mono fun n ⟨hn_large, hn_IL⟩ => ?_
  have hn2 : 2 ≤ n := by omega
  have hn400 : 400 ≤ n := by omega
  have hnBm : B_m ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le one_lt_two two_pos (by exact_mod_cast hn2)
  have hcode := hc₁ n hn2
  let GoodCode : Set (List Bool) :=
    {x | Real.logb 2 (1 / (D n x).toReal) - (c₁ : ℝ) * Real.logb 2 (n : ℝ) ≤ (K x : ℝ) ∧
      (K x : ℝ) ≤ Real.logb 2 (1 / (D n x).toReal) + (c₁ : ℝ) * Real.logb 2 (n : ℝ)}
  let GoodIL : Set (List Bool × ℕ) :=
    {p | (D n p.1).toReal / c₂ ≤ (2 : ℝ)⁻¹ ^ p.2 ∧ (2 : ℝ)⁻¹ ^ p.2 ≤ (D n p.1).toReal}
  let GoodPair : Set (List Bool × ℕ) := {p | p.1 ∈ GoodCode ∧ p ∈ GoodIL}
  let J : PMF (List Bool × ℕ) := (D n).bind fun x => (ProbComp.eval (A x)).map fun s => (x, s)
  -- Pointwise inner failure bound on `GoodPair`.
  have hinner_good : ∀ (x : List Bool) (s : ℕ), (x, s) ∈ GoodPair →
      (ProbComp.eval (bzComp (x, s + c₁ * Nat.clog 2 (x.length + 2) + 2, (1 : ℚ) / 200))
        ).toOuterMeasure {z | CompressionFailsAt slack n x z} ≤
      ENNReal.ofReal (1 / 200) := by
    intro x s ⟨hxCode, hxIL⟩
    obtain ⟨hIL_lo, hIL_hi⟩ := hxIL
    have hDx_pos : 0 < (D n x).toReal := lt_of_lt_of_le (by positivity) hIL_hi
    have hx_supp : x ∈ (D n).support := by
      intro hzero
      rw [hzero, ENNReal.toReal_zero] at hDx_pos
      exact lt_irrefl 0 hDx_pos
    have hx_len : x.length = n := hD.1 n x hx_supp
    have hinv_le_pow : 1 / (D n x).toReal ≤ (2 : ℝ) ^ s := by
      have h1 : (2 : ℝ) ^ s * (2 : ℝ)⁻¹ ^ s = 1 := by rw [← mul_pow]; norm_num
      have h2 : (2 : ℝ) ^ s * (2 : ℝ)⁻¹ ^ s ≤ (2 : ℝ) ^ s * (D n x).toReal :=
        mul_le_mul_of_nonneg_left hIL_hi (by positivity)
      rw [div_le_iff₀ hDx_pos]
      linarith
    have hpow_le_c2 : (2 : ℝ) ^ s ≤ c₂ * (1 / (D n x).toReal) := by
      have h1 : (2 : ℝ) ^ s * ((D n x).toReal / c₂) ≤ (2 : ℝ) ^ s * (2 : ℝ)⁻¹ ^ s :=
        mul_le_mul_of_nonneg_left hIL_lo (by positivity)
      have h2 : (2 : ℝ) ^ s * (2 : ℝ)⁻¹ ^ s = 1 := by rw [← mul_pow]; norm_num
      have hc2_pos : 0 < c₂ := by linarith
      have h3 : (2 : ℝ) ^ s * (D n x).toReal ≤ c₂ := by
        have := mul_le_mul_of_nonneg_right (h1.trans_eq h2) hc2_pos.le
        have hEq : (2 : ℝ) ^ s * ((D n x).toReal / c₂) * c₂ = (2 : ℝ) ^ s * (D n x).toReal := by
          field_simp [hc2_pos.ne']
        linarith
      rw [mul_one_div, le_div_iff₀ hDx_pos]
      exact h3
    have hlogD_le_s : Real.logb 2 (1 / (D n x).toReal) ≤ (s : ℝ) := by
      calc Real.logb 2 (1 / (D n x).toReal)
          ≤ Real.logb 2 ((2 : ℝ) ^ s) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) hinv_le_pow
        _ = (s : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    have hs_le_logD : (s : ℝ) ≤ Real.logb 2 c₂ + Real.logb 2 (1 / (D n x).toReal) := by
      calc (s : ℝ)
          = Real.logb 2 ((2 : ℝ) ^ s) := by
              rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
        _ ≤ Real.logb 2 (c₂ * (1 / (D n x).toReal)) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) hpow_le_c2
        _ = Real.logb 2 c₂ + Real.logb 2 (1 / (D n x).toReal) :=
            Real.logb_mul (by linarith) (by positivity)
    set m : ℕ := s + c₁ * Nat.clog 2 (x.length + 2) + 2
    have hK_le_m : K x ≤ m := by
      have hlog_le_clog := logb_two_le_clog_add_two hn2
      have hK_real : (K x : ℝ) ≤ (m : ℝ) := by
        have hc1_nn : (0 : ℝ) ≤ (c₁ : ℝ) := by positivity
        have hmul : (c₁ : ℝ) * Real.logb 2 (n : ℝ) ≤ (c₁ : ℝ) * (Nat.clog 2 (n + 2) : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le_clog hc1_nn
        have hmR : (m : ℝ) = (s : ℝ) + (c₁ : ℝ) * (Nat.clog 2 (n + 2) : ℝ) + 2 := by
          dsimp only [m]; rw [hx_len]; push_cast; ring
        linarith [hxCode.2]
      exact_mod_cast hK_real
    have hm_le_K : (m : ℝ) ≤ (K x : ℝ) + ((4 * c₁ + c₂_log + 2 : ℕ) : ℝ) * Real.logb 2 (n : ℝ) := by
      have hclog3 := clog_add_two_le_three_mul_logb hn2
      have hmR : (m : ℝ) = (s : ℝ) + (c₁ : ℝ) * (Nat.clog 2 (n + 2) : ℝ) + 2 := by
        dsimp only [m]; rw [hx_len]; push_cast; ring
      have hc1_nn : (0 : ℝ) ≤ (c₁ : ℝ) := by positivity
      have hmul : (c₁ : ℝ) * (Nat.clog 2 (n + 2) : ℝ) ≤ (c₁ : ℝ) * (3 * Real.logb 2 (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hclog3 hc1_nn
      have hconst : (c₂_log : ℝ) + 2 ≤ ((c₂_log : ℝ) + 2) * Real.logb 2 (n : ℝ) := by
        nlinarith only [hlogn_ge1, Nat.cast_nonneg (α := ℝ) c₂_log]
      push_cast
      linarith only [hmR, hs_le_logD, hc₂_log, hxCode.1, hmul, hconst]
    have hm_add2_le_sq : (m : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
      have hK_sd : (K x : ℝ) ≤ 3 * (n : ℝ) + 1 + (c_sd : ℝ) := by
        have h := hcsd x; rw [hx_len] at h; exact_mod_cast h
      have hlog_le_n := logb_le_self hn2
      have hBm_real : ((8 + c_sd + 4 * c₁ + c₂_log : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnBm
      have hlin : (m : ℝ) + 2 ≤ ((8 + c_sd + 4 * c₁ + c₂_log : ℕ) : ℝ) * (n : ℝ) := by
        have h1 : ((4 * c₁ + c₂_log + 2 : ℕ) : ℝ) * Real.logb 2 (n : ℝ) ≤
            ((4 * c₁ + c₂_log + 2 : ℕ) : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le_n (by positivity)
        have h2 : 3 + (c_sd : ℝ) ≤ (3 + (c_sd : ℝ)) * (n : ℝ) := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
          nlinarith only [hn1, Nat.cast_nonneg (α := ℝ) c_sd]
        have hm_le_K' : (m : ℝ) ≤ (K x : ℝ) +
            (4 * (c₁ : ℝ) + (c₂_log : ℝ) + 2) * Real.logb 2 (n : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_mul] using hm_le_K
        push_cast at h1 ⊢
        linarith only [hm_le_K', hK_sd, h1, h2]
      nlinarith only [hlin, hBm_real, hn_pos]
    have hlogm_le : Real.logb 2 ((m : ℝ) + 2) ≤ 2 * Real.logb 2 (n : ℝ) := by
      calc Real.logb 2 ((m : ℝ) + 2)
          ≤ Real.logb 2 ((n : ℝ) ^ 2) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) hm_add2_le_sq
        _ = 2 * Real.logb 2 (n : ℝ) := by rw [Real.logb_pow]; norm_num
    obtain ⟨hbz_len, _, hbz_succ⟩ := hbz x m ((1 : ℚ) / 200) (by norm_num)
    have hsucc := hbz_succ hK_le_m
    have hlen_lt : ∀ z ∈ (ProbComp.eval (bzComp (x, m, (1 : ℚ) / 200))).support,
        (z.length : ℝ) < (K x : ℝ) + slack n := by
      intro z hz
      have hzl := hbz_len z hz
      rw [hx_len] at hzl
      have hlogx := logb_add_two_le_two_mul_logb hn2
      have h202 := logb_202_sq_le
      have h202' : (Real.logb 2 (1 / (((1 : ℚ) / 200 : ℚ) : ℝ) + 2)) ^ 2 ≤
          64 * Real.logb 2 (n : ℝ) := by nlinarith only [h202, hlogn_ge1]
      have hprod_le : Real.logb 2 ((m : ℝ) + 2) *
          (Real.logb 2 ((n : ℝ) + 2) +
            (Real.logb 2 (1 / (((1 : ℚ) / 200 : ℚ) : ℝ) + 2)) ^ 2) ≤
          132 * (Real.logb 2 (n : ℝ)) ^ 2 := by
        have h1 : Real.logb 2 ((n : ℝ) + 2) +
            (Real.logb 2 (1 / (((1 : ℚ) / 200 : ℚ) : ℝ) + 2)) ^ 2 ≤
            66 * Real.logb 2 (n : ℝ) := by linarith only [hlogx, h202']
        have h3 : 0 ≤ Real.logb 2 ((n : ℝ) + 2) +
            (Real.logb 2 (1 / (((1 : ℚ) / 200 : ℚ) : ℝ) + 2)) ^ 2 := by
          have hnn : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
            Real.logb_nonneg one_lt_two (by linarith only [hn_pos])
          positivity
        have hm1 := mul_le_mul hlogm_le h1 h3 (by linarith only [hlogn_ge1])
        have hring : (2 * Real.logb 2 (n : ℝ)) * (66 * Real.logb 2 (n : ℝ)) =
            132 * (Real.logb 2 (n : ℝ)) ^ 2 := by ring
        linarith only [hm1, hring]
      have hc3_mul : (c₃ : ℝ) * Real.logb 2 ((m : ℝ) + 2) *
          (Real.logb 2 ((n : ℝ) + 2) +
            (Real.logb 2 (1 / (((1 : ℚ) / 200 : ℚ) : ℝ) + 2)) ^ 2) ≤
          (132 * c₃ : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 := by
        rw [mul_assoc]
        have hmul := mul_le_mul_of_nonneg_left hprod_le (show (0 : ℝ) ≤ (c₃ : ℝ) by positivity)
        linarith only [hmul]
      have hlin_sq : ((4 * c₁ + c₂_log + 2 : ℕ) : ℝ) * Real.logb 2 (n : ℝ) ≤
          ((4 * c₁ + c₂_log + 2 : ℕ) : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 := by
        have hle_sq : Real.logb 2 (n : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ 2 := by
          nlinarith only [hlogn_ge1]
        exact mul_le_mul_of_nonneg_left hle_sq (by positivity)
      have hsq_pos : 0 < (Real.logb 2 (n : ℝ)) ^ 2 := by nlinarith only [hlogn_ge1]
      have hC_eq : slack n =
          ((4 * c₁ + c₂_log + 2 : ℕ) : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 +
            (132 * c₃ : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 +
            (Real.logb 2 (n : ℝ)) ^ 2 := by
        dsimp only [slack, C]; push_cast; ring
      linarith only [hzl, hm_le_K, hc3_mul, hlin_sq, hsq_pos, hC_eq]
    -- Convert `hsucc` + `hlen_lt` into an `ENNReal` upper bound `≤ ENNReal.ofReal (1 / 200)`.
    let Q := ProbComp.eval (bzComp (x, m, (1 : ℚ) / 200))
    have hfail_le : Q.toOuterMeasure {z | CompressionFailsAt slack n x z} ≤
        Q.toOuterMeasure {z | ¬ universalPrefixBits.Produces z x} := by
      have h1 : Q.toOuterMeasure ({z | CompressionFailsAt slack n x z} ∩ Q.support) =
          Q.toOuterMeasure {z | CompressionFailsAt slack n x z} := by
        simp only [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
        refine tsum_congr fun z => ?_
        by_cases hzs : z ∈ Q.support
        · by_cases hzf : CompressionFailsAt slack n x z
          · rw [Set.indicator_of_mem (s := {z | CompressionFailsAt slack n x z} ∩ Q.support)
              ⟨hzf, hzs⟩, Set.indicator_of_mem (s := {z | CompressionFailsAt slack n x z}) hzf]
          · rw [Set.indicator_of_notMem (s := {z | CompressionFailsAt slack n x z} ∩ Q.support)
              (fun h => hzf h.1),
              Set.indicator_of_notMem (s := {z | CompressionFailsAt slack n x z}) hzf]
        · have hz0 : Q z = 0 := (Q.apply_eq_zero_iff z).mpr hzs
          simp [hz0]
      rw [← h1]
      refine Q.toOuterMeasure.mono ?_
      rintro z ⟨hzf, hzs⟩ hprod
      exact hzf ⟨hprod, hlen_lt z hzs⟩
    have hcompl_real : (Q.toOuterMeasure {z | ¬ universalPrefixBits.Produces z x}).toReal ≤
        (1 : ℝ) / 200 := by
      have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl Q
        {z | universalPrefixBits.Produces z x}
      have heps : (((1 : ℚ) / 200 : ℚ) : ℝ) = (1 : ℝ) / 200 := by norm_num
      rw [heps] at hsucc
      change (Q.toOuterMeasure {z | universalPrefixBits.Produces z x}ᶜ).toReal ≤ (1 : ℝ) / 200
      linarith only [hsum, hsucc]
    have hcompl_enn : Q.toOuterMeasure {z | ¬ universalPrefixBits.Produces z x} ≤
        ENNReal.ofReal (1 / 200) := by
      rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top Q _)]
      exact ENNReal.ofReal_le_ofReal hcompl_real
    exact hfail_le.trans hcompl_enn
  -- Aggregate over `(x, s)` in `ENNReal`.
  have hcomp_enn :
      (compressJoint D comp n).toOuterMeasure {p | CompressionFailsAt slack n p.1 p.2} ≤
      J.toOuterMeasure GoodPairᶜ + ENNReal.ofReal (1 / 200) := by
    have h_lhs :
        (compressJoint D comp n).toOuterMeasure {p | CompressionFailsAt slack n p.1 p.2} =
        ∑' x : List Bool, D n x * ∑' s : ℕ, (ProbComp.eval (A x) s) *
          (ProbComp.eval (bzComp (x, s + c₁ * Nat.clog 2 (x.length + 2) + 2, (1 : ℚ) / 200))
            ).toOuterMeasure {z | CompressionFailsAt slack n x z} := by
      simp only [compressJoint_toOuterMeasure, comp, ProbComp.eval_bind,
        PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
      rfl
    have h_J : J.toOuterMeasure GoodPairᶜ =
        ∑' x : List Bool, D n x * ∑' s : ℕ, (ProbComp.eval (A x) s) *
          (if (x, s) ∈ GoodPair then (0 : ENNReal) else 1) := by
      simp only [J, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
      refine tsum_congr fun x => ?_
      congr 1
      rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_congr fun s => ?_
      by_cases h : (x, s) ∈ GoodPair <;> simp [h]
    rw [h_lhs, h_J]
    have hstep : ∀ x : List Bool,
        ∑' s : ℕ, (ProbComp.eval (A x) s) *
          (ProbComp.eval (bzComp (x, s + c₁ * Nat.clog 2 (x.length + 2) + 2, (1 : ℚ) / 200))
            ).toOuterMeasure {z | CompressionFailsAt slack n x z} ≤
        (∑' s : ℕ, (ProbComp.eval (A x) s) * (if (x, s) ∈ GoodPair then (0 : ENNReal) else 1)) +
          ENNReal.ofReal (1 / 200) := by
      intro x
      calc ∑' s : ℕ, (ProbComp.eval (A x) s) *
              (ProbComp.eval (bzComp (x, s + c₁ * Nat.clog 2 (x.length + 2) + 2, (1 : ℚ) / 200))
                ).toOuterMeasure {z | CompressionFailsAt slack n x z}
          ≤ ∑' s : ℕ, (ProbComp.eval (A x) s) *
              ((if (x, s) ∈ GoodPair then (0 : ENNReal) else 1) + ENNReal.ofReal (1 / 200)) := by
            refine tsum_le_tsum fun s => mul_le_mul_of_nonneg_left ?_ zero_le
            by_cases h : (x, s) ∈ GoodPair
            · simp only [h, ↓reduceIte, zero_add]
              exact hinner_good x s h
            · simp only [h, ↓reduceIte]
              exact (Cslib.Probability.PMF.toOuterMeasure_le_one _ _).trans le_self_add
        _ = (∑' s : ℕ, (ProbComp.eval (A x) s) * (if (x, s) ∈ GoodPair then (0 : ENNReal) else 1)) +
              (∑' s : ℕ, (ProbComp.eval (A x) s) * ENNReal.ofReal (1 / 200)) := by
            simp_rw [mul_add]
            exact Summable.tsum_add CompleteLattice.summable CompleteLattice.summable
        _ = (∑' s : ℕ, (ProbComp.eval (A x) s) * (if (x, s) ∈ GoodPair then (0 : ENNReal) else 1)) +
              ENNReal.ofReal (1 / 200) := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    calc ∑' x : List Bool, D n x * ∑' s : ℕ, (ProbComp.eval (A x) s) *
            (ProbComp.eval (bzComp (x, s + c₁ * Nat.clog 2 (x.length + 2) + 2, (1 : ℚ) / 200))
              ).toOuterMeasure {z | CompressionFailsAt slack n x z}
        ≤ ∑' x : List Bool, D n x *
            ((∑' s : ℕ, (ProbComp.eval (A x) s) *
              (if (x, s) ∈ GoodPair then (0 : ENNReal) else 1)) +
              ENNReal.ofReal (1 / 200)) :=
          tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (hstep x) zero_le
      _ = (∑' x : List Bool, D n x *
            ∑' s : ℕ, (ProbComp.eval (A x) s) *
              (if (x, s) ∈ GoodPair then (0 : ENNReal) else 1)) +
          (∑' x : List Bool, D n x * ENNReal.ofReal (1 / 200)) := by
          simp_rw [mul_add]
          exact Summable.tsum_add CompleteLattice.summable CompleteLattice.summable
      _ = (∑' x : List Bool, D n x *
            ∑' s : ℕ, (ProbComp.eval (A x) s) *
              (if (x, s) ∈ GoodPair then (0 : ENNReal) else 1)) +
          ENNReal.ofReal (1 / 200) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  -- Bound `J.toOuterMeasure GoodPairᶜ` via union bound from `hcode` and `hn_IL`.
  have hBad_real : (J.toOuterMeasure GoodPairᶜ).toReal ≤ (1 : ℝ) / n + (1 : ℝ) / (n : ℝ) ^ 2 := by
    have h1 : J.toOuterMeasure GoodPairᶜ ≤
        J.toOuterMeasure {p : List Bool × ℕ | p.1 ∈ GoodCodeᶜ} + J.toOuterMeasure GoodILᶜ := by
      simp only [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      rw [← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
      refine tsum_le_tsum fun p => ?_
      by_cases h1 : p.1 ∈ GoodCode <;> by_cases h2 : p ∈ GoodIL <;>
        simp [GoodPair, h1, h2]
    have hproj : J.toOuterMeasure {p : List Bool × ℕ | p.1 ∈ GoodCodeᶜ} =
        (D n).toOuterMeasure GoodCodeᶜ := by
      conv_lhs =>
        simp only [J, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
      rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ GoodCodeᶜ
      · have heq : (fun s : ℕ => (x, s)) ⁻¹' {p : List Bool × ℕ | p.1 ∈ GoodCodeᶜ} = Set.univ := by
          ext s; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact hx
        rw [heq, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
        simp [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, PMF.tsum_coe]
      · have heq : (fun s : ℕ => (x, s)) ⁻¹' {p : List Bool × ℕ | p.1 ∈ GoodCodeᶜ} = ∅ := by
          ext s; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact hx
        rw [heq, Set.indicator_of_notMem hx, mul_zero]
        simp
    rw [hproj] at h1
    have h1_real : (J.toOuterMeasure GoodPairᶜ).toReal ≤
        ((D n).toOuterMeasure GoodCodeᶜ).toReal + (J.toOuterMeasure GoodILᶜ).toReal := by
      have hfin : (D n).toOuterMeasure GoodCodeᶜ + J.toOuterMeasure GoodILᶜ ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩
      rw [← ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.toReal_mono hfin h1
    have hcode_c : ((D n).toOuterMeasure GoodCodeᶜ).toReal ≤ (1 : ℝ) / n := by
      have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (D n) GoodCode
      change 1 - (1 : ℝ) / n ≤ ((D n).toOuterMeasure GoodCode).toReal at hcode
      linarith only [hsum, hcode]
    have hIL_c : (J.toOuterMeasure GoodILᶜ).toReal ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
      have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl J GoodIL
      change 1 - (1 : ℝ) / (n : ℝ) ^ 2 ≤ (J.toOuterMeasure GoodIL).toReal at hn_IL
      linarith only [hsum, hn_IL]
    linarith only [h1_real, hcode_c, hIL_c]
  have hfail_real : compressionFailureProb D comp slack n ≤
      (J.toOuterMeasure GoodPairᶜ).toReal + (1 : ℝ) / 200 := by
    rw [compressionFailureProb_eq_toOuterMeasure]
    have hfin : J.toOuterMeasure GoodPairᶜ + ENNReal.ofReal (1 / 200) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, ENNReal.ofReal_ne_top⟩
    have hto := ENNReal.toReal_mono hfin hcomp_enn
    rw [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num)] at hto
    exact hto
  have h1n : (1 : ℝ) / n ≤ (1 : ℝ) / 400 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn400)
  have h1n2 : (1 : ℝ) / (n : ℝ) ^ 2 ≤ (1 : ℝ) / 400 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : 400 ≤ n * n := by nlinarith
    have h2 : (400 : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h2; nlinarith
  linarith

/-- **Theorem 1 (`t:main`), Direction (2) ⇒ (1)** (`main.tex:193-210`): if almost-optimal
compression with slack `c · log₂² n` is hard on average, then a uniform one-way function exists. -/
theorem compressionHardOnAverage_imp_existsOWF (hHard : CompressionHardOnAverage) : ExistsOWF := by
  by_contra hNoOWF
  obtain ⟨D, hD, hD_hard⟩ := hHard
  obtain ⟨comp, C, hcomp_ppt, hfreq⟩ := not_existsOWF_imp_exists_compressor hNoOWF hD
  obtain ⟨n, hgt, hle⟩ := ((hD_hard C comp hcomp_ppt).and_frequently hfreq).exists
  linarith

/-- **Remark (`main.tex:165`), Direction (2) ⇒ (1)** for power slack `n^γ`: for every
`γ ∈ (0, 1)`, average-case hardness of almost-optimal compression with additive slack `n^γ` implies
the existence of a uniform one-way function. -/
theorem compressionHardOnAveragePower_imp_existsOWF {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hHard : CompressionHardOnAveragePower γ) : ExistsOWF := by
  by_contra hNoOWF
  obtain ⟨D, hD, hD_hard⟩ := hHard
  obtain ⟨comp, C, hcomp_ppt, hfreq⟩ := not_existsOWF_imp_exists_compressor hNoOWF hD
  have hev := (hD_hard comp hcomp_ppt).and (eventually_mul_logb_sq_le_rpow C hγ)
  obtain ⟨n, ⟨hgt, hslack⟩, hle⟩ := (hev.and_frequently hfreq).exists
  have hmono := compressionFailureProb_antitone_slack (D := D) (comp := comp)
    (s₁ := fun k => C * (Real.logb 2 (k : ℝ)) ^ 2) (s₂ := fun k => (k : ℝ) ^ γ) hslack
  linarith

/-! ### 3. Theorem 1 (`t:main`, `main.tex:134-160`) and Remark (`main.tex:165`) -/

/-- **Theorem 1** (`t:main`, `main.tex:134-160`): a uniform one-way function exists if and only if
there exists a P-samplable ensemble relative to which almost-optimal prefix-free Kolmogorov
compression within additive slack `c · log₂² n` is hard on average. -/
theorem existsOWF_iff_compressionHardOnAverage : ExistsOWF ↔ CompressionHardOnAverage :=
  ⟨existsOWF_imp_compressionHardOnAverage, compressionHardOnAverage_imp_existsOWF⟩

/-- **Remark** (`main.tex:165`): for every `γ ∈ (0, 1)`, a uniform one-way function exists if and
only if there exists a P-samplable ensemble relative to which almost-optimal prefix-free
Kolmogorov compression within additive slack `n^γ` is hard on average. -/
theorem existsOWF_iff_compressionHardOnAveragePower {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ExistsOWF ↔ CompressionHardOnAveragePower γ :=
  ⟨existsOWF_imp_compressionHardOnAveragePower hγ,
    compressionHardOnAveragePower_imp_existsOWF hγ⟩

/-! ### 4. Joint non-vacuity witness on intended-domain objects -/

/-- Unconditional non-degenerate witness showing that the P-samplable ensemble carrier, the
universal compressor of Theorem 3, and the compression failure probability are jointly realized
on non-trivial intended-domain inputs (`n = 4`, `x = [true, false, true, false]`, `ε = 1 / 4`). -/
theorem nonvacuity_witness :
    IsPSamplable BitString.uniformList ∧
    BitString.uniformList 4 [true, false, true, false] ≠ 0 ∧
    (∃ (comp : List Bool × (ℕ × ℚ) → ProbComp (List Bool)),
      IsPPTOn (encPair encBits (encPair encNat encRat)) encBits comp ∧
      (3 : ℝ) / 4 ≤
        ((ProbComp.eval
            (comp ([true, false, true, false], K [true, false, true, false], 1 / 4))).toOuterMeasure
          {z | universalPrefixBits.Produces z [true, false, true, false]}).toReal) ∧
    (0 ≤ compressionFailureProb BitString.uniformList (fun _ => pure [])
      (fun k => (Real.logb 2 (k : ℝ)) ^ 2) 4 ∧
     compressionFailureProb BitString.uniformList (fun _ => pure [])
      (fun k => (Real.logb 2 (k : ℝ)) ^ 2) 4 ≤ 1) := by
  refine ⟨isPSamplable_uniform, ?_, ?_, ?_⟩
  · have h1 := BitString.uniformList_map_apply id 4 [true, false, true, false]
    simp only [PMF.map_id, id_eq] at h1
    rw [h1]
    have hpos : 0 < (Finset.univ.filter fun r : Fin 4 → Bool =>
        List.ofFn r = [true, false, true, false]).card := by
      refine Finset.card_pos.mpr ⟨BitString.ofList 4 [true, false, true, false], ?_⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, BitString.ofFn_ofList (by decide)⟩
    exact ENNReal.div_ne_zero.mpr ⟨by positivity, by simp⟩
  · obtain ⟨comp, _, hppt, hspec⟩ := bauwens_zimand_compress
    refine ⟨comp, hppt, ?_⟩
    have hsucc := (hspec [true, false, true, false] (K [true, false, true, false])
      ((1 : ℚ) / 4) (by norm_num)).2.2 le_rfl
    have hq : 1 - (((1 : ℚ) / 4 : ℚ) : ℝ) = (3 : ℝ) / 4 := by norm_num
    linarith
  · exact ⟨ENNReal.toReal_nonneg,
      Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _⟩

end Papers.arxiv_2412_03392
