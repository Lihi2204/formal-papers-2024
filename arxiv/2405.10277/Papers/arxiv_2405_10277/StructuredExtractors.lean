module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Golovnev, Zeyu Guo, Pooya Hatami,
   Satyajeet Nagargoje, Chao Yan, "Hilbert Functions and Low-Degree Randomness Extractors",
   arXiv:2405.10277, https://arxiv.org/abs/2405.10277. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2405_10277.Extractors
public import Papers.arxiv_2405_10277.InputReduction
public import Papers.arxiv_2405_10277.SourceCounting
public import Papers.arxiv_2405_10277.AffineComposition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Low-Degree Extractors for Structured Source Families

Formalizes Theorem 8.3 (`thm:extrForSources` / `thm:intro-extrForSources`) of Golovnev, Guo,
Hatami, Nagargoje, and Yan, *Hilbert Functions and Low-Degree Randomness Extractors*
(`arXiv:2405.10277`):

* `exists_bitExtractor_localSources`: `ℓ`-local sources (`k ≥ (2^ℓ n^3 log₂ n)^{2/d}`).
* `exists_bitExtractor_decisionForestSources`: depth-`ℓ` decision forest sources
  (`k ≥ (2^ℓ n^3 (log₂ n + ℓ))^{2/d}`).
* `exists_bitExtractor_degreeSources`: degree-`ℓ` polynomial sources (`d > 2ℓ`,
  `k ≥ (3^ℓ n)^{6/(d - 2ℓ)}`).
* `exists_bitExtractor_acPlusCircuitSources`: `n^ℓ`-size `AC[⊕]` circuit sources (`d > 4`,
  `k ≥ 3 n^{4(ℓ + 1)/(d - 4)}`).
-/

public section

namespace Papers.arxiv_2405_10277

open Finset
open scoped Cslib.Probability.PMF

/-! ### Theorem 8.3 (`thm:extrForSources`) -/

section StructuredSourceExtractors

/-- Helper: every distribution `X` over `𝔽_2^n` has `minEntropy X ≤ n`. -/
private theorem minEntropy_le_dim {n : ℕ} (X : PMF (Fin n → ZMod 2)) :
    Cslib.Probability.PMF.minEntropy X ≤ (n : ℝ) := by
  by_contra hgt
  push Not at hgt
  have hpt : ∀ x : Fin n →
    ZMod 2, (X x).toReal ≤ (2 : ℝ) ^ (-(Cslib.Probability.PMF.minEntropy X)) :=
    (Cslib.Probability.PMF.le_minEntropy_iff X).mp le_rfl
  have hstrict : (2 : ℝ) ^ (-(Cslib.Probability.PMF.minEntropy X)) < (2 : ℝ) ^ (-(n : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hsum1 : ∑ x : Fin n → ZMod 2, (X x).toReal = 1 := by
    rw [← ENNReal.toReal_one, ← X.tsum_coe, tsum_fintype,
      ENNReal.toReal_sum fun x _ => X.apply_ne_top x]
  have hlt1 : ∑ x : Fin n → ZMod 2, (X x).toReal < 1 := by
    calc ∑ x : Fin n → ZMod 2, (X x).toReal
        < ∑ _x : Fin n → ZMod 2, (2 : ℝ) ^ (-(n : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ =>
            lt_of_le_of_lt (hpt x) hstrict
      _ = (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ)) := by simp [ZMod.card]
      _ = 1 := by
          rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            add_neg_cancel, Real.rpow_zero]
  linarith

/-- Helper: if a source family `𝒳` is finite and `|𝒳| * exp(3n - 30 k^{d/2} / n^2) < 1`, then
`prob_isBitExtractor_convex_ge` yields an explicit `p ∈ F2Poly n d` extracting from `𝒴`. -/
private theorem exists_bitExtractor_of_prob_pos {n d k : ℕ} {𝒴 : Set (PMF (Fin n → ZMod 2))} {ε : ℝ}
    (hpos : 0 < ((Cslib.Probability.PMF.uniformOfFintype (F2Poly n d)).toOuterMeasure
      {p : F2Poly n d | IsBitExtractor (fun x => MvPolynomial.eval x p.1) 𝒴 k ε}).toReal) :
    ∃ p : F2Poly n d, IsBitExtractor (fun x => MvPolynomial.eval x p.1) 𝒴 k ε := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at hpos
  have hcard_pos : 0 < (Finset.univ.filter fun p : F2Poly n d =>
      p ∈ {p : F2Poly n d | IsBitExtractor (fun x => MvPolynomial.eval x p.1) 𝒴 k ε}).card := by
    by_contra h0
    have hzero : (Finset.univ.filter fun p : F2Poly n d =>
        p ∈ {p : F2Poly n d | IsBitExtractor (fun x => MvPolynomial.eval x p.1) 𝒴 k ε}).card =
        0 := by omega
    rw [hzero, Nat.cast_zero, zero_div] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
  exact ⟨p, (Finset.mem_filter.mp hp).2⟩

/-- When `n < k`, no distribution on `𝔽_2^n` has min-entropy `≥ k`, so `p = 0` is vacuously
a bit extractor for any family `𝒳`. -/
private theorem exists_bitExtractor_of_dim_lt {n d k : ℕ} {𝒳 : Set (PMF (Fin n → ZMod 2))}
    {ε : ℝ} (hkn : n < k) :
    ∃ p : F2Poly n d, IsBitExtractor (fun x => MvPolynomial.eval x p.1) 𝒳 k ε := by
  refine ⟨0, ?_⟩
  rw [isBitExtractor_iff]
  intro X _ hH
  have hle := minEntropy_le_dim X
  have hlt : (n : ℝ) < k := by exact_mod_cast hkn
  linarith

/-- Helper: if `c ≤ exp a` and `a + b < 0`, then `c * exp b < 1`. -/
private theorem mul_exp_lt_one_of_le_exp {c a b : ℝ} (hc : c ≤ Real.exp a) (hneg : a + b < 0) :
    c * Real.exp b < 1 := by
  calc c * Real.exp b ≤ Real.exp a * Real.exp b :=
        mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    _ = Real.exp (a + b) := (Real.exp_add a b).symm
    _ < Real.exp 0 := Real.exp_lt_exp.mpr hneg
    _ = 1 := Real.exp_zero

/-- Helper: monotonicity of `IsBitExtractor` in source family, min-entropy threshold, and error. -/
private theorem exists_bitExtractor_of_sub_le {n d : ℕ} {𝒳 𝒴 : Set (PMF (Fin n → ZMod 2))}
    {k k' ε ε' : ℝ}
    (hp : ∃ p : F2Poly n d, IsBitExtractor (fun x => MvPolynomial.eval x p.1) 𝒴 k' ε')
    (hsub : ∀ X ∈ 𝒳, k ≤ Cslib.Probability.PMF.minEntropy X → X ∈ 𝒴)
    (hk : k' ≤ k) (hε : ε' ≤ ε) :
    ∃ p : F2Poly n d, IsBitExtractor (fun x => MvPolynomial.eval x p.1) 𝒳 k ε := by
  obtain ⟨p, hp⟩ := hp
  refine ⟨p, ?_⟩
  rw [isBitExtractor_iff] at hp ⊢
  intro X hX hH
  have h1 := hp X (hsub X hX hH) (hk.trans hH)
  rw [isBitExtractorFor_iff] at h1 ⊢
  exact h1.trans hε

/-- **Theorem 8.3(1) (`thm:extrForSources`)**: for all `ℓ, d ≥ 1` and all sufficiently large `n`,
for any `k` with `k ≥ 5 log₂ n` and `k ≥ (2^ℓ n^3 log₂ n)^{2/d}`, there exists `p ∈ F2Poly n d`
that is a `2 (2d / k^{1/4})^d`-extractor for `ℓ`-local sources on `𝔽_2^n` of min-entropy `≥ k`. -/
theorem exists_bitExtractor_localSources {ℓ d : ℕ} (hℓ : 1 ≤ ℓ) (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, ∀ {n k : ℕ}, N₀ ≤ n →
      5 * Real.logb 2 n ≤ (k : ℝ) →
      ((2 : ℝ) ^ ℓ * (n : ℝ) ^ 3 * Real.logb 2 n) ^ ((2 : ℝ) / d) ≤ (k : ℝ) →
      ∃ p : F2Poly n d, IsBitExtractor (fun x => MvPolynomial.eval x p.1)
        {X : PMF (Fin n → ZMod 2) | IsLocalSource n ℓ X} k
        (2 * (2 * (d : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d) := by
  classical
  obtain ⟨N₁, hExtr⟩ := prob_isBitExtractor_convex_ge
  refine ⟨max N₁ 16, fun {n k} hn hk_log hk_lb => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hlog4 : (4 : ℝ) ≤ Real.logb 2 n := by
    have h1 : (2 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    simpa [Real.logb_pow] using h2
  by_cases hkn : n < k
  · exact exists_bitExtractor_of_dim_lt hkn
  push Not at hkn
  -- Note `k ≤ n` and `k ≥ (2^ℓ n^3 log₂ n)^{2/d}` force `d ≥ 7 ≥ 6`!
  have hd6 : 6 ≤ d := by
    by_contra hlt6
    push Not at hlt6
    have hpow : (2 : ℝ) ^ ℓ * (n : ℝ) ^ 3 * Real.logb 2 n ≤ (k : ℝ) ^ ((d : ℝ) / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hk_lb (show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity)
      rw [← Real.rpow_mul (by positivity)] at h1
      have hmul : (2 : ℝ) / d * ((d : ℝ) / 2) = 1 := by
        have : (0 : ℝ) < d := Nat.cast_pos.mpr hd; field_simp
      rwa [hmul, Real.rpow_one] at h1
    have hkd : (k : ℝ) ^ ((d : ℝ) / 2) ≤ (n : ℝ) ^ (3 : ℝ) := by
      calc (k : ℝ) ^ ((d : ℝ) / 2)
          ≤ (n : ℝ) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast hkn) (by positivity)
        _ ≤ (n : ℝ) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by
              have : (d : ℝ) ≤ 5 := by exact_mod_cast (by omega : d ≤ 5)
              linarith)
    have h2l : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hℓ
    rw [Real.rpow_ofNat] at hkd
    have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
    have h2n3 : 2 * (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ ℓ * (n : ℝ) ^ 3 := by nlinarith
    nlinarith
  -- Apply `thm:extr` with `ε' = 0`.
  obtain ⟨hfin, hcard⟩ := card_localSources_le (d := ℓ) hn1
  let 𝒳k : Finset (PMF (Fin n → ZMod 2)) :=
    hfin.toFinset.filter fun X => (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy X
  have hprob := hExtr (le_trans (le_max_left _ _) hn) hd6 hk_log 𝒳k
    (fun X hX => (Finset.mem_filter.mp hX).2) (𝒳k : Set _) (ε' := 0) (fun Y hY => by
      rw [isCloseToConvexComb_iff]
      refine ⟨Y, isConvexComb_iff.mpr ⟨Unit, inferInstance, PMF.pure (), fun _ => Y, ?_, ?_⟩,
        by simp⟩
      · intro _ _; exact hY
      · simp)
  have hkd_ge : (2 : ℝ) ^ ℓ * (n : ℝ) ^ 3 * Real.logb 2 n ≤ (k : ℝ) ^ ((d : ℝ) / 2) := by
    have h1 := Real.rpow_le_rpow (by positivity) hk_lb (show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity)
    rw [← Real.rpow_mul (by positivity)] at h1
    have hmul : (2 : ℝ) / d * ((d : ℝ) / 2) = 1 := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr hd; field_simp
    rwa [hmul, Real.rpow_one] at h1
  have hlt1 : (𝒳k.card : ℝ) *
      Real.exp (3 * n - 30 * (k : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) < 1 := by
    have h𝒳k_le : (𝒳k.card : ℝ) ≤
        (2 : ℝ) ^ ((2 ^ ℓ * n : ℝ) + 2 * ℓ * n * Real.logb 2 n) := by
      have h1 : (𝒳k.card : ℝ) ≤ ({X : PMF (Fin n → ZMod 2) | IsLocalSource n ℓ X}).ncard := by
        rw [Set.ncard_eq_toFinset_card _ hfin]
        exact_mod_cast Finset.card_filter_le _ _
      exact h1.trans hcard
    have h2pow : (2 : ℝ) ^ ((2 ^ ℓ * n : ℝ) + 2 * ℓ * n * Real.logb 2 n) =
        Real.exp (Real.log 2 * ((2 ^ ℓ * n : ℝ) + 2 * ℓ * n * Real.logb 2 n)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have h2ℓ_ge : 2 * (ℓ : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      have hnat : ∀ m : ℕ, 1 ≤ m → 2 * m ≤ 2 ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => decide
        | succ m hm ih =>
          rw [pow_succ']
          have : 2 ≤ 2 ^ m := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
          omega
      exact_mod_cast hnat ℓ hℓ
    have hlog2_lt1 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have hexp_neg : Real.log 2 * ((2 ^ ℓ * n : ℝ) + 2 * ℓ * n * Real.logb 2 n) +
        (3 * n - 30 * (k : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) < 0 := by
      have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hmul_lt : (Real.log 2 * ((2 ^ ℓ * n : ℝ) + 2 * ℓ * n * Real.logb 2 n) + 3 * n) *
          (n : ℝ) ^ 2 < 30 * (k : ℝ) ^ ((d : ℝ) / 2) := by
        have hsum_nn : 0 ≤ (2 ^ ℓ * n : ℝ) + 2 * ℓ * n * Real.logb 2 n := by positivity
        have h1 : Real.log 2 * ((2 ^ ℓ * n : ℝ) + 2 * ℓ * n * Real.logb 2 n) ≤
            (2 ^ ℓ * n : ℝ) + 2 * ℓ * n * Real.logb 2 n := by nlinarith
        have h2 : (2 * (ℓ : ℝ) * (n : ℝ) * Real.logb 2 n) * (n : ℝ) ^ 2 ≤
            (2 : ℝ) ^ ℓ * (n : ℝ) ^ 3 * Real.logb 2 n := by
          have : 0 ≤ (n : ℝ) ^ 3 * Real.logb 2 n := by positivity
          have heq : (2 * (ℓ : ℝ) * (n : ℝ) * Real.logb 2 n) * (n : ℝ) ^ 2 =
              (2 * (ℓ : ℝ)) * ((n : ℝ) ^ 3 * Real.logb 2 n) := by ring
          rw [heq]; nlinarith
        have h3 : (2 ^ ℓ * (n : ℝ)) * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ ℓ * (n : ℝ) ^ 3 * Real.logb 2 n := by
          have : 0 ≤ (2 : ℝ) ^ ℓ * (n : ℝ) ^ 3 := by positivity
          nlinarith
        have h4 : 3 * (n : ℝ) * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ ℓ * (n : ℝ) ^ 3 * Real.logb 2 n := by
          have h2l : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hℓ
          have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
          have h2n3 : 2 * (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ ℓ * (n : ℝ) ^ 3 := by nlinarith
          nlinarith
        have hpos_rhs : 0 < (2 : ℝ) ^ ℓ * (n : ℝ) ^ 3 * Real.logb 2 n := by positivity
        nlinarith
      have hdiv := (lt_div_iff₀ hn2_pos).mpr hmul_lt
      linarith
    exact mul_exp_lt_one_of_le_exp (h2pow ▸ h𝒳k_le) hexp_neg
  exact exists_bitExtractor_of_sub_le
    (exists_bitExtractor_of_prob_pos (lt_of_lt_of_le (by linarith) hprob))
    (fun X hX hH => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hX, hH⟩))
    le_rfl (by
      have : 0 ≤ (2 * (d : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d := by positivity
      linarith)

/-- **Theorem 8.3(2) (`thm:extrForSources`)**: for all `ℓ, d ≥ 1` and all sufficiently large `n`,
for any `k` with `k ≥ 5 log₂ n` and `k ≥ (2^ℓ n^3 (log₂ n + ℓ))^{2/d}`, there exists
`p ∈ F2Poly n d` that is a `2 (2d / k^{1/4})^d`-extractor for depth-`ℓ` decision forest sources
on `𝔽_2^n` of min-entropy `≥ k`. -/
theorem exists_bitExtractor_decisionForestSources {ℓ d : ℕ} (hℓ : 1 ≤ ℓ) (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, ∀ {n k : ℕ}, N₀ ≤ n →
      5 * Real.logb 2 n ≤ (k : ℝ) →
      ((2 : ℝ) ^ ℓ * (n : ℝ) ^ 3 * (Real.logb 2 n + ℓ)) ^ ((2 : ℝ) / d) ≤ (k : ℝ) →
      ∃ p : F2Poly n d, IsBitExtractor (fun x => MvPolynomial.eval x p.1)
        {X : PMF (Fin n → ZMod 2) | IsDecisionForestSource n ℓ X} k
        (2 * (2 * (d : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d) := by
  classical
  obtain ⟨N₁, hExtr⟩ := prob_isBitExtractor_convex_ge
  refine ⟨max N₁ 16, fun {n k} hn hk_log hk_lb => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hlog4 : (4 : ℝ) ≤ Real.logb 2 n := by
    have h1 : (2 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    simpa [Real.logb_pow] using h2
  by_cases hkn : n < k
  · exact exists_bitExtractor_of_dim_lt hkn
  push Not at hkn
  have hkd_ge : (2 : ℝ) ^ ℓ * (n : ℝ) ^ 3 * (Real.logb 2 n + ℓ) ≤ (k : ℝ) ^ ((d : ℝ) / 2) := by
    have h1 := Real.rpow_le_rpow (by positivity) hk_lb (show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity)
    rw [← Real.rpow_mul (by positivity)] at h1
    have hmul : (2 : ℝ) / d * ((d : ℝ) / 2) = 1 := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr hd; field_simp
    rwa [hmul, Real.rpow_one] at h1
  have hd6 : 6 ≤ d := by
    by_contra hlt6
    push Not at hlt6
    have hkd : (k : ℝ) ^ ((d : ℝ) / 2) ≤ (n : ℝ) ^ (3 : ℝ) := by
      calc (k : ℝ) ^ ((d : ℝ) / 2)
          ≤ (n : ℝ) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast hkn) (by positivity)
        _ ≤ (n : ℝ) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by
              have : (d : ℝ) ≤ 5 := by exact_mod_cast (by omega : d ≤ 5)
              linarith)
    have h2l : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hℓ
    rw [Real.rpow_ofNat] at hkd
    have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
    have h2n3 : 2 * (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ ℓ * (n : ℝ) ^ 3 := by nlinarith
    nlinarith [show (0 : ℝ) ≤ (ℓ : ℝ) by positivity]
  obtain ⟨hfin, hcard⟩ := card_decisionForestSources_le (d := ℓ) hn1 hℓ
  let 𝒳k : Finset (PMF (Fin n → ZMod 2)) :=
    hfin.toFinset.filter fun X => (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy X
  have hprob := hExtr (le_trans (le_max_left _ _) hn) hd6 hk_log 𝒳k
    (fun X hX => (Finset.mem_filter.mp hX).2) (𝒳k : Set _) (ε' := 0) (fun Y hY => by
      rw [isCloseToConvexComb_iff]
      refine ⟨Y, isConvexComb_iff.mpr ⟨Unit, inferInstance, PMF.pure (), fun _ => Y, ?_, ?_⟩,
        by simp⟩
      · intro _ _; exact hY
      · simp)
  have hlt1 : (𝒳k.card : ℝ) *
      Real.exp (3 * n - 30 * (k : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) < 1 := by
    have h𝒳k_le : (𝒳k.card : ℝ) ≤
        (2 : ℝ) ^ (((ℓ : ℝ) + Real.logb 2 n) * (2 : ℝ) ^ (ℓ + 1) * n) := by
      have h1 : (𝒳k.card : ℝ) ≤
          ({X : PMF (Fin n → ZMod 2) | IsDecisionForestSource n ℓ X}).ncard := by
        rw [Set.ncard_eq_toFinset_card _ hfin]
        exact_mod_cast Finset.card_filter_le _ _
      exact h1.trans hcard
    have h2pow : (2 : ℝ) ^ (((ℓ : ℝ) + Real.logb 2 n) * (2 : ℝ) ^ (ℓ + 1) * n) =
        Real.exp (Real.log 2 * (((ℓ : ℝ) + Real.logb 2 n) * (2 : ℝ) ^ (ℓ + 1) * n)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have hlog2_lt1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hexp_neg : Real.log 2 * (((ℓ : ℝ) + Real.logb 2 n) * (2 : ℝ) ^ (ℓ + 1) * n) +
        (3 * n - 30 * (k : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) < 0 := by
      have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hmul_lt : (Real.log 2 * (((ℓ : ℝ) + Real.logb 2 n) * (2 : ℝ) ^ (ℓ + 1) * n) + 3 * n) *
          (n : ℝ) ^ 2 < 30 * (k : ℝ) ^ ((d : ℝ) / 2) := by
        have h1 : Real.log 2 * (((ℓ : ℝ) + Real.logb 2 n) * (2 : ℝ) ^ (ℓ + 1) * n) ≤
            ((ℓ : ℝ) + Real.logb 2 n) * (2 : ℝ) ^ (ℓ + 1) * n := by
          have : 0 ≤ ((ℓ : ℝ) + Real.logb 2 n) * (2 : ℝ) ^ (ℓ + 1) * n := by positivity
          nlinarith
        have h2 : (((ℓ : ℝ) + Real.logb 2 n) * (2 : ℝ) ^ (ℓ + 1) * n) * (n : ℝ) ^ 2 =
            2 * ((2 : ℝ) ^ ℓ * (n : ℝ) ^ 3 * (Real.logb 2 n + ℓ)) := by rw [pow_succ]; ring
        have h3 : 3 * (n : ℝ) * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ ℓ * (n : ℝ) ^ 3 * (Real.logb 2 n + ℓ) := by
          have h2l : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hℓ
          have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
          have h2n3 : 2 * (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ ℓ * (n : ℝ) ^ 3 := by nlinarith
          nlinarith [show (0 : ℝ) ≤ (ℓ : ℝ) by positivity]
        have hpos_rhs : 0 < (2 : ℝ) ^ ℓ * (n : ℝ) ^ 3 * (Real.logb 2 n + ℓ) := by positivity
        nlinarith
      have hdiv := (lt_div_iff₀ hn2_pos).mpr hmul_lt
      linarith
    exact mul_exp_lt_one_of_le_exp (h2pow ▸ h𝒳k_le) hexp_neg
  exact exists_bitExtractor_of_sub_le
    (exists_bitExtractor_of_prob_pos (lt_of_lt_of_le (by linarith) hprob))
    (fun X hX hH => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hX, hH⟩))
    le_rfl (by
      have : 0 ≤ (2 * (d : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d := by positivity
      linarith)

/-- Helper: error comparison `(2d / (k - 1)^{1/4})^d + 2^{-k} ≤ 2 (2d / k^{1/4})^d` whenever
`2d < k^{1/4}` and `k ≥ 500`. -/
private theorem err_shift_le_two_mul {d k : ℕ} (hd : 1 ≤ d) (hk : 500 ≤ k)
    (h2d : 2 * (d : ℝ) < (k : ℝ) ^ ((1 : ℝ) / 4)) :
    (2 * (d : ℝ) / ((k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ d + (2 : ℝ) ^ (-(k : ℤ)) ≤
      2 * (2 * (d : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hkm1_pos : (0 : ℝ) < (k - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  -- Ratio `((k / (k - 1)) ^ (1/4)) ^ d ≤ 3 / 2`.
  have hratio : ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ ((d : ℝ) / 4) ≤ 3 / 2 := by
    have hk_q_le : (k : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) / 100 := by
      have hpow4 : (k : ℝ) ≤ ((k : ℝ) / 100) ^ 4 := by
        have hk500 : (500 : ℝ) ≤ k := by exact_mod_cast hk
        have : (500 : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hk500 3
        rw [div_pow, le_div_iff₀ (by norm_num : (0 : ℝ) < 100 ^ 4)]
        have : (k : ℝ) ^ 4 = (k : ℝ) * (k : ℝ) ^ 3 := by ring
        rw [this]
        nlinarith [show (500 : ℝ) ^ 3 = 125000000 by norm_num,
          show (100 : ℝ) ^ 4 = 100000000 by norm_num]
      have h4 := Real.rpow_le_rpow hk_pos.le hpow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hcancel : (((k : ℝ) / 100) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = (k : ℝ) / 100 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rwa [hcancel] at h4
    have h1 : (k : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((k - 1 : ℕ) : ℝ)) := by
      have heq : (k : ℝ) / ((k - 1 : ℕ) : ℝ) = 1 + 1 / ((k - 1 : ℕ) : ℝ) := by
        rw [hkm1_eq]; field_simp [(show (0 : ℝ) < (k : ℝ) - 1 by linarith).ne']; ring
      rw [heq]
      linarith [Real.add_one_le_exp (1 / ((k - 1 : ℕ) : ℝ))]
    have h2 : ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ ((d : ℝ) / 4) ≤
        Real.exp ((d : ℝ) / (4 * ((k - 1 : ℕ) : ℝ))) := by
      calc ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ ((d : ℝ) / 4)
          ≤ (Real.exp (1 / ((k - 1 : ℕ) : ℝ))) ^ ((d : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) h1 (by positivity)
        _ = Real.exp (1 / ((k - 1 : ℕ) : ℝ) * ((d : ℝ) / 4)) := (Real.exp_mul _ _).symm
        _ = Real.exp ((d : ℝ) / (4 * ((k - 1 : ℕ) : ℝ))) := by congr 1; ring
    have hexp_le : (d : ℝ) / (4 * ((k - 1 : ℕ) : ℝ)) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have hk500 : (500 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have he4 : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
      have h3 := Real.exp_one_lt_d9
      have hpow : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h32 : (Real.exp 1) < (3 / 2 : ℝ) ^ 4 := by norm_num; linarith
      nlinarith [Real.exp_pos (1 / 4 : ℝ), sq_nonneg (Real.exp (1 / 4 : ℝ) ^ 2),
        sq_nonneg (Real.exp (1 / 4 : ℝ) - 3 / 2)]
    exact h2.trans ((Real.exp_le_exp.mpr hexp_le).trans he4)
  have hshift : (2 * (d : ℝ) / ((k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ d ≤
      (3 / 2 : ℝ) * (2 * (d : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d := by
    have heq : (2 * (d : ℝ) / ((k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ d =
        ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ ((d : ℝ) / 4) *
          (2 * (d : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d := by
      rw [div_pow, div_pow, Real.div_rpow hk_pos.le hkm1_pos.le,
        ← Real.rpow_natCast ((k : ℝ) ^ ((1 : ℝ) / 4)) d,
        ← Real.rpow_natCast (((k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) d,
        ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul hkm1_pos.le]
      have h14 : (1 : ℝ) / 4 * (d : ℝ) = (d : ℝ) / 4 := by ring
      rw [h14]
      field_simp [(show (0 : ℝ) < (k : ℝ) ^ ((d : ℝ) / 4) by positivity).ne',
        (show (0 : ℝ) < ((k - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 4) by positivity).ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right hratio (by positivity)
  -- Bound `2^{-k} ≤ (1 / 2) * (2d / k^{1/4})^d`.
  have h2k : (2 : ℝ) ^ (-(k : ℤ)) ≤ (1 / 2 : ℝ) * (2 * (d : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d := by
    have h2d_ge2 : (2 : ℝ) ≤ 2 * (d : ℝ) := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hlb : (k : ℝ) ^ (-((d : ℝ) / 4)) ≤ (2 * (d : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d := by
      have h1 : ((1 : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d ≤
          (2 * (d : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d := by
        gcongr; linarith
      have h2 : ((1 : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d = (k : ℝ) ^ (-((d : ℝ) / 4)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le,
          ← Real.rpow_neg hk_pos.le]
        congr 1; ring
      rwa [h2] at h1
    have hpow_le : (k : ℝ) ^ ((d : ℝ) / 4) ≤ (2 : ℝ) ^ (k - 1 : ℕ) := by
      have hd_le_q : (d : ℝ) / 4 ≤ (k : ℝ) ^ ((1 : ℝ) / 4) / 8 := by linarith
      -- Show `(k : ℝ) ^ ((k : ℝ)^(1/4) / 8) ≤ 2 ^ (k - 1)` via `k ≤ 2 ^ (k^(1/2))`!
      have hk_le_2 : (k : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) ^ ((1 : ℝ) / 2)) := by
        -- For `k ≥ 500`, `k^(1/2) ≥ 22` and `k ≤ 2 ^ (k^(1/2))` since `x ≤ 2 ^ √x` for `x ≥ 16`:
        -- `log x ≤ √x / 2`? Wait: `(1/2) * √x ≤ √x * log 2` and `log x = 2 log(√x) ≤ 2 (√x / 4)`?
        -- Even simpler: `log k = 4 * log(k^(1/4)) ≤ 4 * (k^(1/4) - 1) ≤ 4 * k^(1/4) ≤ log 2 *
        -- k^(1/2)`!
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        conv_lhs => rw [← Real.exp_log hk_pos]
        rw [Real.exp_le_exp]
        have hlog4 : Real.log (k : ℝ) = 4 * Real.log ((k : ℝ) ^ ((1 : ℝ) / 4)) := by
          rw [Real.log_rpow hk_pos]; ring
        have hq2 : (k : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 4) = (k : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        have hq_ge4 : (4 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 4) := by
          have hk500 : (4 : ℝ) ^ (4 : ℕ) ≤ (k : ℝ) := by
            have : (500 : ℝ) ≤ k := by exact_mod_cast hk
            linarith [show (4 : ℝ) ^ (4 : ℕ) = 256 by norm_num]
          have h := Real.rpow_le_rpow (by positivity) hk500 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          have hcancel : ((4 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 4 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          rwa [hcancel] at h
        have hlog_half : Real.log ((k : ℝ) ^ ((1 : ℝ) / 4)) ≤ (k : ℝ) ^ ((1 : ℝ) / 4) / 2 := by
          have h := Real.log_le_sub_one_of_pos
            (show (0 : ℝ) < (k : ℝ) ^ ((1 : ℝ) / 4) / 2 by positivity)
          rw [Real.log_div (by positivity) (by norm_num)] at h
          have hlog2_lt : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
          linarith
        have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
        rw [hlog4, ← hq2]
        have h2le : (2 : ℝ) ≤ Real.log 2 * (k : ℝ) ^ ((1 : ℝ) / 4) := by nlinarith
        nlinarith [show (0 : ℝ) < (k : ℝ) ^ ((1 : ℝ) / 4) by positivity]
      have hexp_le : (k : ℝ) ^ ((1 : ℝ) / 2) * ((k : ℝ) ^ ((1 : ℝ) / 4) / 8) ≤
        ((k - 1 : ℕ) : ℝ) := by
        have h34 : (k : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ ((1 : ℝ) / 4) = (k : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        have h34_le : (k : ℝ) ^ ((3 : ℝ) / 4) ≤ (k : ℝ) := by
          conv_rhs => rw [← Real.rpow_one (k : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        rw [hkm1_eq]
        have hk500 : (500 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      calc (k : ℝ) ^ ((d : ℝ) / 4)
          ≤ (k : ℝ) ^ ((k : ℝ) ^ ((1 : ℝ) / 4) / 8) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hd_le_q
        _ ≤ ((2 : ℝ) ^ ((k : ℝ) ^ ((1 : ℝ) / 2))) ^ ((k : ℝ) ^ ((1 : ℝ) / 4) / 8) :=
            Real.rpow_le_rpow hk_pos.le hk_le_2 (by positivity)
        _ = (2 : ℝ) ^ ((k : ℝ) ^ ((1 : ℝ) / 2) * ((k : ℝ) ^ ((1 : ℝ) / 4) / 8)) := by
            rw [← Real.rpow_mul (by norm_num)]
        _ ≤ (2 : ℝ) ^ ((k - 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ = (2 : ℝ) ^ (k - 1 : ℕ) := Real.rpow_natCast 2 _
    have hinv : (2 : ℝ) ^ (-(k : ℤ)) ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (-((d : ℝ) / 4)) := by
      rw [zpow_neg, zpow_natCast, Real.rpow_neg hk_pos.le]
      have h2eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1 : ℕ) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
      rw [h2eq, mul_inv, one_div]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) hpow_le) (by norm_num)
    exact hinv.trans (mul_le_mul_of_nonneg_left hlb (by norm_num))
  linarith

/-- Helper: for `1 ≤ k` and `2 d < k^{1/4}`, we have `(1/2) * k^{d/2} ≤ (k - 1)^{d/2}`. -/
private theorem km1_rpow_half_ge {d k : ℕ} (hk : 1 ≤ k)
    (h2d : 2 * (d : ℝ) < (k : ℝ) ^ ((1 : ℝ) / 4)) :
    (1 / 2 : ℝ) * (k : ℝ) ^ ((d : ℝ) / 2) ≤ ((k - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  have hratio : ((k - 1 : ℕ) : ℝ) / (k : ℝ) = 1 - 1 / (k : ℝ) := by
    rw [hkm1_eq]; field_simp [hk_pos.ne']
  have hd_le_half : (d : ℝ) ≤ (k : ℝ) / 2 := by
    have hk_q_le : (k : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (k : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (by norm_num)
    linarith
  have h1 : (1 / 2 : ℝ) ≤ (1 - 1 / (k : ℝ)) ^ d := by
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / (k : ℝ)) by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr this
      linarith) d
    have hdk : (d : ℝ) * (1 / (k : ℝ)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hk_pos]; linarith
    have : 1 + -(1 / (k : ℝ)) = 1 - 1 / (k : ℝ) := by ring
    rw [this] at hbern
    linarith
  have h2 : (1 - 1 / (k : ℝ)) ^ d ≤ (1 - 1 / (k : ℝ)) ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    have hle1 : 1 - 1 / (k : ℝ) ≤ 1 := sub_le_self _ (by positivity)
    have hnn : 0 ≤ 1 - 1 / (k : ℝ) := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr this
      linarith
    exact Real.rpow_le_rpow_of_exponent_ge' hnn hle1 (by positivity) (by linarith)
  have h3 : (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ ((d : ℝ) / 2) =
      ((k - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) / (k : ℝ) ^ ((d : ℝ) / 2) :=
    Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) _
  have h12 : (1 / 2 : ℝ) ≤ (1 - 1 / (k : ℝ)) ^ ((d : ℝ) / 2) := h1.trans h2
  rw [← hratio, h3, le_div_iff₀ (by positivity)] at h12
  exact h12

/-- **Theorem 8.3(3) (`thm:extrForSources`, repaired with `d > 2ℓ`)**: for all `ℓ ≥ 1`, `d > 2ℓ`,
and all sufficiently large `n`, for any `k` with `k ≥ 5 log₂ n` and `k ≥ (3^ℓ n)^{6/(d - 2ℓ)}`,
there exists `p ∈ F2Poly n d` that is a `2 (2d / k^{1/4})^d`-extractor for degree-`ℓ` polynomial
sources on `𝔽_2^n` of min-entropy `≥ k`. -/
theorem exists_bitExtractor_degreeSources {ℓ d : ℕ} (hℓ : 1 ≤ ℓ) (hd : 2 * ℓ < d) :
    ∃ N₀ : ℕ, ∀ {n k : ℕ}, N₀ ≤ n →
      5 * Real.logb 2 n ≤ (k : ℝ) →
      ((3 : ℝ) ^ ℓ * n) ^ ((6 : ℝ) / ((d - 2 * ℓ : ℕ) : ℝ)) ≤ (k : ℝ) →
      ∃ p : F2Poly n d, IsBitExtractor (fun x => MvPolynomial.eval x p.1)
        {X : PMF (Fin n → ZMod 2) | IsDegreeSource n ℓ X} k
        (2 * (2 * (d : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d) := by
  classical
  obtain ⟨N₁, hExtr⟩ := prob_isBitExtractor_convex_ge
  refine ⟨max N₁ (2 ^ (d * d + 100 * d)), fun {n k} hn hk_log hk_lb => ?_⟩
  have hn_pow : 2 ^ (d * d + 100 * d) ≤ n := le_trans (le_max_right _ _) hn
  have hd_pos : 1 ≤ d := by omega
  have hn100 : 2 ^ 100 ≤ n :=
    le_trans (Nat.pow_le_pow_right (by decide) (by nlinarith : 100 ≤ d * d + 100 * d)) hn_pow
  have hn1 : 1 ≤ n := by omega
  -- If `n < k`, vacuous!
  by_cases hkn : n < k
  · exact exists_bitExtractor_of_dim_lt hkn
  push Not at hkn
  -- Note `k ≤ n` and `k ≥ (3^ℓ n)^{6/(d - 2ℓ)}` force `d - 2ℓ > 6`, hence `d ≥ 9 ≥ 6`!
  have hd_sub_gt6 : 6 < d - 2 * ℓ := by
    by_contra hle6
    push Not at hle6
    have hexp_ge1 : (1 : ℝ) ≤ (6 : ℝ) / ((d - 2 * ℓ : ℕ) : ℝ) := by
      rw [one_le_div (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast hle6
    have hge_base : (3 : ℝ) ^ ℓ * n ≤ ((3 : ℝ) ^ ℓ * n) ^ ((6 : ℝ) / ((d - 2 * ℓ : ℕ) : ℝ)) := by
      conv_lhs => rw [← Real.rpow_one ((3 : ℝ) ^ ℓ * n)]
      exact Real.rpow_le_rpow_of_exponent_le (by
        have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ ℓ := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hℓ
        have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        nlinarith) hexp_ge1
    have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ ℓ := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hℓ
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    nlinarith
  have hd6 : 6 ≤ d := by omega
  -- If `k^(1/4) ≤ 2d`, then `2 * (2d / k^(1/4))^d ≥ 2 > 1/2`, so `p = 0` works trivially!
  by_cases h2d : (k : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 * (d : ℝ)
  · refine ⟨0, ?_⟩
    rw [isBitExtractor_iff]
    intro X _ _
    rw [isBitExtractorFor_iff]
    have hge1 : (1 : ℝ) ≤ (2 * (d : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d :=
      one_le_pow₀ ((one_le_div (by
        have hlog100 : (100 : ℝ) ≤ Real.logb 2 n := by
          have h1 : (2 : ℝ) ^ (100 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn100
          have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
          simpa [Real.logb_pow] using h2
        have : (0 : ℝ) < k := by linarith
        positivity)).mpr h2d)
    have h0 : 0 ≤ (((X.map fun x => MvPolynomial.eval x (0 : F2Poly n d).1) 1).toReal) :=
      ENNReal.toReal_nonneg
    have h1 : (((X.map fun x => MvPolynomial.eval x (0 : F2Poly n d).1) 1).toReal) ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top
        (PMF.coe_le_one (X.map fun x => MvPolynomial.eval x (0 : F2Poly n d).1) 1)).trans_eq
        ENNReal.toReal_one
    rw [abs_le]; constructor <;> linarith
  push Not at h2d
  -- Show `5 log₂ n ≤ k - 1` and `k ≥ 500`.
  have hlog100 : (100 : ℝ) ≤ Real.logb 2 n := by
    have h1 : (2 : ℝ) ^ (100 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn100
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    simpa [Real.logb_pow] using h2
  have hk_ge500 : 500 ≤ k := by
    have : (500 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hkm1_log : 5 * Real.logb 2 n ≤ ((k - 1 : ℕ) : ℝ) := by
    have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hkm1_eq]
    have hlog_ge : ((d * d + 100 * d : ℕ) : ℝ) ≤ Real.logb 2 n := by
      have h1 : (2 : ℝ) ^ (d * d + 100 * d : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn_pow
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
      simpa [Real.logb_pow] using h2
    have hexp_ge : (6 : ℝ) / d ≤ (6 : ℝ) / ((d - 2 * ℓ : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (by omega))
        (by exact_mod_cast Nat.sub_le d (2 * ℓ))
    have hk_exp : (2 : ℝ) ^ ((6 : ℝ) / d * Real.logb 2 n) ≤ (k : ℝ) := by
      have h3ge1 : (n : ℝ) ≤ (3 : ℝ) ^ ℓ * n := by
        have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
        nlinarith [show (0 : ℝ) < n by positivity]
      have h1 : (n : ℝ) ^ ((6 : ℝ) / d) ≤ ((3 : ℝ) ^ ℓ * n) ^ ((6 : ℝ) / ((d - 2 * ℓ : ℕ) : ℝ)) :=
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hexp_ge).trans
          (Real.rpow_le_rpow (Nat.cast_nonneg n) h3ge1 (by positivity))
      have h2 : (n : ℝ) ^ ((6 : ℝ) / d) = (2 : ℝ) ^ ((6 : ℝ) / d * Real.logb 2 n) := by
        conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num)
          (Nat.cast_pos.mpr hn1)]
        rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      linarith
    set y : ℝ := (6 : ℝ) / d * Real.logb 2 n
    have hy_ge : 6 * (d : ℝ) + 600 ≤ y := by
      have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      dsimp only [y]
      rw [div_mul_eq_mul_div, le_div_iff₀ hd_rpos]
      push_cast at hlog_ge
      nlinarith
    have h2_lin : ∀ t : ℝ, 0 ≤ t → 1 + t / 2 ≤ (2 : ℝ) ^ t := by
      intro t ht
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      calc 1 + t / 2 ≤ 1 + Real.log 2 * t := by nlinarith
        _ ≤ Real.exp (Real.log 2 * t) := by linarith [Real.add_one_le_exp (Real.log 2 * t)]
    have hsplit : (2 : ℝ) ^ y = (2 : ℝ) ^ (y / 2) * (2 : ℝ) ^ (y / 2) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    have hpart1 : 3 * (d : ℝ) / 2 ≤ (2 : ℝ) ^ (y / 2) := by
      have := h2_lin (y / 2) (by linarith)
      linarith
    have hpart2 : y / 4 ≤ (2 : ℝ) ^ (y / 2) := by
      have := h2_lin (y / 2) (by linarith)
      linarith
    have hprod : (3 * (d : ℝ) / 2) * (y / 4) ≤ (2 : ℝ) ^ y := by
      rw [hsplit]
      exact mul_le_mul hpart1 hpart2 (by linarith) (by positivity)
    -- Wait: `(3/2 * d) * (y/4) = (3/8) d y`, whereas `5 log₂ n = (5/6) d y`, so use `y/2 + y/2`
    -- via `h2_lin (y/2) ≥ 1 + y/4` and `2^(y/2) ≥ 2^(3d) ≥ 1 + 3d/2` → even stronger:
    -- `y ≥ 6 d + 600` implies `2^(y/2) = 2^(y/4) * 2^(y/4)` so `2^y = (2^(y/4))^4`!
    -- Even easier: `2^(y/2) ≥ 2^(3d) * 2^(300) ≥ 4 * d` (since `2^(y/2) ≥ 1 + (3d + 300)/2`, wait
    -- `2^(y/2) = 2^(y/2 - 10) * 2^10 ≥ (1 + (y/2 - 10)/2) * 1024 ≥ 1000 * d`!)!
    have hpart1' : 100 * (d : ℝ) ≤ (2 : ℝ) ^ (y / 2) := by
      have h10 : (2 : ℝ) ^ (y / 2) = (2 : ℝ) ^ (y / 2 - 10) * (2 : ℝ) ^ (10 : ℕ) := by
        rw [← Real.rpow_natCast (2 : ℝ) 10, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have hlin := h2_lin (y / 2 - 10) (by linarith)
      rw [h10]
      nlinarith [show (2 : ℝ) ^ (10 : ℕ) = 1024 by norm_num]
    have hprod' : (100 * (d : ℝ)) * (y / 4) ≤ (2 : ℝ) ^ y := by
      rw [hsplit]
      exact mul_le_mul hpart1' hpart2 (by linarith) (by positivity)
    have hlog_eq : Real.logb 2 n = (d : ℝ) * y / 6 := by
      have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      dsimp only [y]; field_simp [hd_rpos.ne']
    rw [hlog_eq]
    have hd_r : (6 : ℝ) ≤ d := by exact_mod_cast hd6
    nlinarith
  -- Now apply `inputReduction_extractors` + `isDegreeMap_comp_affine` + `thm:extr`!
  set r := 11 * k
  let 𝒳r_set : Set (PMF (Fin n → ZMod 2)) :=
    (fun f => (Cslib.Probability.PMF.uniformOfFintype (Fin r → ZMod 2)).map f) ''
      {f : (Fin r → ZMod 2) → (Fin n → ZMod 2) | IsDegreeMap ℓ f}
  have h𝒳r_fin : 𝒳r_set.Finite := (Set.toFinite _).image _
  have h𝒳r_card : 𝒳r_set.ncard ≤ 2 ^ (n * chooseLe r ℓ) :=
    (Set.ncard_image_le (Set.toFinite _)).trans (card_degreeMaps_le r n ℓ)
  let 𝒳k : Finset (PMF (Fin n → ZMod 2)) :=
    h𝒳r_fin.toFinset.filter fun X => ((k - 1 : ℕ) : ℝ) ≤ Cslib.Probability.PMF.minEntropy X
  let 𝒴k : Set (PMF (Fin n → ZMod 2)) :=
    {Y | IsDegreeSource n ℓ Y ∧ (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy Y}
  have h𝒴k_close : ∀ Y ∈ 𝒴k, IsCloseToConvexComb (𝒳k : Set _) ((2 : ℝ) ^ (-(k : ℤ))) Y := by
    rintro Y ⟨hYdeg, hYH⟩
    obtain ⟨m, f, hf, rfl⟩ := isDegreeSource_iff.mp hYdeg
    have hred := inputReduction_extractors (by omega : 1 ≤ k) f hYH
    obtain ⟨Z, hZconv, hdist⟩ := isCloseToConvexComb_iff.mp hred
    obtain ⟨ι, hfin, w, X, hX, rfl⟩ := isConvexComb_iff.mp hZconv
    rw [isCloseToConvexComb_iff]
    refine ⟨w.bind X, isConvexComb_iff.mpr ⟨ι, hfin, w, X, fun i hi => ?_, rfl⟩, hdist⟩
    obtain ⟨L, hEq, hEnt⟩ := hX i hi
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨h𝒳r_fin.mem_toFinset.mpr ?_, ?_⟩)
    · exact ⟨f ∘ applyAff L, isDegreeMap_comp_affine hf L, hEq.symm⟩
    · rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hprob := hExtr (le_trans (le_max_left _ _) hn) hd6 hkm1_log 𝒳k
    (fun X hX => (Finset.mem_filter.mp hX).2) 𝒴k h𝒴k_close
  -- Exponent check: `|𝒳k| * exp(3n - 30 (k - 1)^{d/2} / n^2) < 1`.
  have hkd_ge : (27 : ℝ) ^ ℓ * (n : ℝ) ^ 3 * (k : ℝ) ^ ℓ ≤ (k : ℝ) ^ ((d : ℝ) / 2) := by
    have hdl_pos : (0 : ℝ) < ((d - 2 * ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := Real.rpow_le_rpow (by positivity) hk_lb
      (show (0 : ℝ) ≤ ((d - 2 * ℓ : ℕ) : ℝ) / 2 by positivity)
    rw [← Real.rpow_mul (by positivity)] at h1
    have hmul : (6 : ℝ) / ((d - 2 * ℓ : ℕ) : ℝ) * (((d - 2 * ℓ : ℕ) : ℝ) / 2) = 3 := by
      field_simp [hdl_pos.ne']; ring
    rw [hmul, Real.rpow_ofNat, mul_pow, ← pow_mul, mul_comm ℓ 3, pow_mul] at h1
    have h27 : ((3 : ℝ) ^ 3) ^ ℓ = (27 : ℝ) ^ ℓ := by norm_num
    rw [h27] at h1
    have hsplit : (k : ℝ) ^ ((d : ℝ) / 2) =
        (k : ℝ) ^ ℓ * (k : ℝ) ^ (((d - 2 * ℓ : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_natCast (k : ℝ) ℓ, ← Real.rpow_add (by positivity : (0 : ℝ) < k)]
      congr 1
      have : (ℓ : ℝ) + ((d - 2 * ℓ : ℕ) : ℝ) / 2 = (d : ℝ) / 2 := by
        rw [Nat.cast_sub (by omega : 2 * ℓ ≤ d)]; push_cast; ring
      exact this.symm
    rw [hsplit]
    have hmul2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (k : ℝ) ^ ℓ by positivity)
    linarith
  have hkm1_half : (1 / 2 : ℝ) * (k : ℝ) ^ ((d : ℝ) / 2) ≤ ((k - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) :=
    km1_rpow_half_ge (by omega : 1 ≤ k) h2d
  have hlt1 : (𝒳k.card : ℝ) *
      Real.exp (3 * n - 30 * ((k - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) < 1 := by
    have h𝒳k_le : (𝒳k.card : ℝ) ≤ (2 : ℝ) ^ ((n * chooseLe r ℓ : ℕ) : ℝ) := by
      have h1 : 𝒳k.card ≤ 2 ^ (n * chooseLe r ℓ) :=
        ((Finset.card_filter_le _ _).trans_eq (Set.ncard_eq_toFinset_card _ h𝒳r_fin).symm).trans
          h𝒳r_card
      calc (𝒳k.card : ℝ) ≤ ((2 ^ (n * chooseLe r ℓ) : ℕ) : ℝ) := by exact_mod_cast h1
        _ = (2 : ℝ) ^ ((n * chooseLe r ℓ : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    have h2pow : (2 : ℝ) ^ ((n * chooseLe r ℓ : ℕ) : ℝ) =
        Real.exp (Real.log 2 * ((n * chooseLe r ℓ : ℕ) : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have hlog2_lt1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hexp_neg : Real.log 2 * ((n * chooseLe r ℓ : ℕ) : ℝ) +
        (3 * n - 30 * ((k - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) < 0 := by
      have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hch : (chooseLe r ℓ : ℝ) ≤ (r : ℝ) ^ ℓ + 1 := by
        exact_mod_cast chooseLe_le_pow_add_one (by omega : 2 ≤ r) hℓ
      have h11 : (r : ℝ) ^ ℓ = (11 : ℝ) ^ ℓ * (k : ℝ) ^ ℓ := by
        dsimp only [r]; push_cast; rw [mul_pow]
      have h11_le : (11 : ℝ) ^ ℓ ≤ (27 : ℝ) ^ ℓ :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) ℓ
      have h1_le : (1 : ℝ) ≤ (27 : ℝ) ^ ℓ * (k : ℝ) ^ ℓ := by
        have h1 : (1 : ℝ) ≤ (27 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℝ) ≤ (k : ℝ) ^ ℓ := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
        nlinarith
      have hmul_lt : (Real.log 2 * ((n * chooseLe r ℓ : ℕ) : ℝ) + 3 * n) * (n : ℝ) ^ 2 <
          30 * ((k - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) := by
        have h1 : Real.log 2 * ((n * chooseLe r ℓ : ℕ) : ℝ) ≤ (n : ℝ) * (chooseLe r ℓ : ℝ) := by
          push_cast; nlinarith [show (0 : ℝ) ≤ (n : ℝ) * (chooseLe r ℓ : ℝ) by positivity]
        have h1' : (Real.log 2 * ((n * chooseLe r ℓ : ℕ) : ℝ) + 3 * n) * (n : ℝ) ^ 2 ≤
            ((n : ℝ) * (chooseLe r ℓ : ℝ) + 3 * n) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) hn2_pos.le
        have h2 : ((n : ℝ) * (chooseLe r ℓ : ℝ) + 3 * n) * (n : ℝ) ^ 2 ≤
            5 * ((27 : ℝ) ^ ℓ * (n : ℝ) ^ 3 * (k : ℝ) ^ ℓ) := by
          have hn3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
          have hch2 : (chooseLe r ℓ : ℝ) ≤ 2 * ((27 : ℝ) ^ ℓ * (k : ℝ) ^ ℓ) := by
            have : (11 : ℝ) ^ ℓ * (k : ℝ) ^ ℓ ≤ (27 : ℝ) ^ ℓ * (k : ℝ) ^ ℓ :=
              mul_le_mul_of_nonneg_right h11_le (by positivity)
            linarith
          have hmul3 : (chooseLe r ℓ : ℝ) + 3 ≤ 5 * ((27 : ℝ) ^ ℓ * (k : ℝ) ^ ℓ) := by linarith
          calc ((n : ℝ) * (chooseLe r ℓ : ℝ) + 3 * n) * (n : ℝ) ^ 2
              = ((chooseLe r ℓ : ℝ) + 3) * (n : ℝ) ^ 3 := by ring
            _ ≤ (5 * ((27 : ℝ) ^ ℓ * (k : ℝ) ^ ℓ)) * (n : ℝ) ^ 3 :=
                mul_le_mul_of_nonneg_right hmul3 hn3
            _ = 5 * ((27 : ℝ) ^ ℓ * (n : ℝ) ^ 3 * (k : ℝ) ^ ℓ) := by ring
        have hpos_rhs : 0 < (27 : ℝ) ^ ℓ * (n : ℝ) ^ 3 * (k : ℝ) ^ ℓ := by positivity
        linarith
      have hdiv := (lt_div_iff₀ hn2_pos).mpr hmul_lt
      linarith
    exact mul_exp_lt_one_of_le_exp (h2pow ▸ h𝒳k_le) hexp_neg
  exact exists_bitExtractor_of_sub_le
    (exists_bitExtractor_of_prob_pos (lt_of_lt_of_le (by linarith) hprob))
    (fun _ hX hH => ⟨hX, hH⟩) (by exact_mod_cast Nat.sub_le k 1)
    (err_shift_le_two_mul hd_pos hk_ge500 h2d)

/-- **Theorem 8.3(4) (`thm:extrForSources`, repaired with `d > 4`)**: for all `ℓ ≥ 1`, `d > 4`,
and all sufficiently large `n`, for any `k` with `k ≥ 5 log₂ n` and
`k ≥ 3 n^{4(ℓ + 1)/(d - 4)}`, there exists `p ∈ F2Poly n d` that is a
`2 (2d / k^{1/4})^d`-extractor for `n^ℓ`-size `AC[⊕]` circuit sources on `𝔽_2^n` of
min-entropy `≥ k`. -/
theorem exists_bitExtractor_acPlusCircuitSources {ℓ d : ℕ} (hℓ : 1 ≤ ℓ) (hd : 4 < d) :
    ∃ N₀ : ℕ, ∀ {n k : ℕ}, N₀ ≤ n →
      5 * Real.logb 2 n ≤ (k : ℝ) →
      3 * (n : ℝ) ^ ((4 * ((ℓ + 1 : ℕ) : ℝ)) / ((d - 4 : ℕ) : ℝ)) ≤ (k : ℝ) →
      ∃ p : F2Poly n d, IsBitExtractor (fun x => MvPolynomial.eval x p.1)
        {X : PMF (Fin n → ZMod 2) | IsACPlusCircuitSource n (n ^ ℓ) X} k
        (2 * (2 * (d : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d) := by
  classical
  obtain ⟨N₁, hExtr⟩ := prob_isBitExtractor_convex_ge
  refine ⟨max N₁ (2 ^ (d * d + 100 * d)), fun {n k} hn hk_log hk_lb => ?_⟩
  have hn_pow : 2 ^ (d * d + 100 * d) ≤ n := le_trans (le_max_right _ _) hn
  have hd_pos : 1 ≤ d := by omega
  have hn100 : 2 ^ 100 ≤ n :=
    le_trans (Nat.pow_le_pow_right (by decide) (by nlinarith : 100 ≤ d * d + 100 * d)) hn_pow
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  by_cases hkn : n < k
  · exact exists_bitExtractor_of_dim_lt hkn
  push Not at hkn
  -- Note `k ≤ n` and `k ≥ 3 n^{4(ℓ+1)/(d-4)}` force `4(ℓ+1) < d - 4`, hence `d ≥ 13`!
  have hd13 : 13 ≤ d := by
    by_contra hlt13
    push Not at hlt13
    have hexp_ge1 : (1 : ℝ) ≤ (4 * ((ℓ + 1 : ℕ) : ℝ)) / ((d - 4 : ℕ) : ℝ) := by
      rw [one_le_div (Nat.cast_pos.mpr (by omega))]
      have : d - 4 ≤ 8 := by omega
      have : 8 ≤ 4 * (ℓ + 1) := by omega
      exact_mod_cast (by omega : d - 4 ≤ 4 * (ℓ + 1))
    have hge_n : (n : ℝ) ≤ (n : ℝ) ^ ((4 * ((ℓ + 1 : ℕ) : ℝ)) / ((d - 4 : ℕ) : ℝ)) := by
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hexp_ge1
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    nlinarith
  have hd6 : 6 ≤ d := by omega
  by_cases h2d : (k : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 * (d : ℝ)
  · refine ⟨0, ?_⟩
    rw [isBitExtractor_iff]
    intro X _ _
    rw [isBitExtractorFor_iff]
    have hge1 : (1 : ℝ) ≤ (2 * (d : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d :=
      one_le_pow₀ ((one_le_div (by
        have hlog100 : (100 : ℝ) ≤ Real.logb 2 n := by
          have h1 : (2 : ℝ) ^ (100 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn100
          have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
          simpa [Real.logb_pow] using h2
        have : (0 : ℝ) < k := by linarith
        positivity)).mpr h2d)
    have h0 : 0 ≤ (((X.map fun x => MvPolynomial.eval x (0 : F2Poly n d).1) 1).toReal) :=
      ENNReal.toReal_nonneg
    have h1 : (((X.map fun x => MvPolynomial.eval x (0 : F2Poly n d).1) 1).toReal) ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top
        (PMF.coe_le_one (X.map fun x => MvPolynomial.eval x (0 : F2Poly n d).1) 1)).trans_eq
        ENNReal.toReal_one
    rw [abs_le]; constructor <;> linarith
  push Not at h2d
  have hlog100 : (100 : ℝ) ≤ Real.logb 2 n := by
    have h1 : (2 : ℝ) ^ (100 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn100
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    simpa [Real.logb_pow] using h2
  have hk_ge500 : 500 ≤ k := by
    have : (500 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  -- Show `5 log₂ n ≤ k - 1` from `k ≥ 3 * n^{8 / d}` and `n ≥ 2^{d^2 + 100d}`!
  have hkm1_log : 5 * Real.logb 2 n ≤ ((k - 1 : ℕ) : ℝ) := by
    have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hkm1_eq]
    have hlog_ge : ((d * d + 100 * d : ℕ) : ℝ) ≤ Real.logb 2 n := by
      have h1 : (2 : ℝ) ^ (d * d + 100 * d : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn_pow
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
      simpa [Real.logb_pow] using h2
    -- Exponent `4(ℓ+1)/(d-4) ≥ 8 / d`, so `k ≥ 3 * 2^{(8/d) * log₂ n}`!
    have hexp_ge : (8 : ℝ) / d ≤ (4 * ((ℓ + 1 : ℕ) : ℝ)) / ((d - 4 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr (by omega))]
      have hnat : 8 * (d - 4) ≤ 4 * (ℓ + 1) * d := by
        have h1 : 8 * (d - 4) ≤ 8 * d := by omega
        have h2 : 8 * d ≤ 4 * (ℓ + 1) * d := by
          have : 8 ≤ 4 * (ℓ + 1) := by omega
          exact Nat.mul_le_mul_right d this
        exact h1.trans h2
      exact_mod_cast hnat
    have hk_exp : 3 * (2 : ℝ) ^ ((8 : ℝ) / d * Real.logb 2 n) ≤ (k : ℝ) := by
      have h1 : (n : ℝ) ^ ((8 : ℝ) / d) ≤
          (n : ℝ) ^ ((4 * ((ℓ + 1 : ℕ) : ℝ)) / ((d - 4 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hexp_ge
      have h2 : (n : ℝ) ^ ((8 : ℝ) / d) = (2 : ℝ) ^ ((8 : ℝ) / d * Real.logb 2 n) := by
        conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num)
          (Nat.cast_pos.mpr hn1)]
        rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      linarith
    set y : ℝ := (8 : ℝ) / d * Real.logb 2 n
    have hy_ge : 8 * (d : ℝ) + 800 ≤ y := by
      have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      dsimp only [y]
      rw [div_mul_eq_mul_div, le_div_iff₀ hd_rpos]
      push_cast at hlog_ge
      nlinarith
    have h2_lin : ∀ t : ℝ, 0 ≤ t → 1 + t / 2 ≤ (2 : ℝ) ^ t := by
      intro t ht
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      calc 1 + t / 2 ≤ 1 + Real.log 2 * t := by nlinarith
        _ ≤ Real.exp (Real.log 2 * t) := by linarith [Real.add_one_le_exp (Real.log 2 * t)]
    have hsplit : (2 : ℝ) ^ y = (2 : ℝ) ^ (y / 2) * (2 : ℝ) ^ (y / 2) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    have hpart1 : 2 * (d : ℝ) ≤ (2 : ℝ) ^ (y / 2) := by
      have := h2_lin (y / 2) (by linarith)
      linarith
    have hpart2 : y / 4 ≤ (2 : ℝ) ^ (y / 2) := by
      have := h2_lin (y / 2) (by linarith)
      linarith
    have hprod : (2 * (d : ℝ)) * (y / 4) ≤ (2 : ℝ) ^ y := by
      rw [hsplit]
      exact mul_le_mul hpart1 hpart2 (by linarith) (by positivity)
    have hlog_eq : Real.logb 2 n = (d : ℝ) * y / 8 := by
      have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      dsimp only [y]; field_simp [hd_rpos.ne']
    rw [hlog_eq]
    have hd_r : (13 : ℝ) ≤ d := by exact_mod_cast hd13
    nlinarith
  -- Apply `inputReduction_extractors` + `isACPlusCircuitMap_comp_affine` + `thm:extr`.
  set r := 11 * k
  set s' := 2 + (r + 1) * n ^ ℓ + n
  let 𝒳r_set : Set (PMF (Fin n → ZMod 2)) :=
    (fun f => (Cslib.Probability.PMF.uniformOfFintype (Fin r → ZMod 2)).map f) ''
      {f : (Fin r → ZMod 2) → (Fin n → ZMod 2) | IsACPlusCircuitMap s' f}
  have h𝒳r_fin : 𝒳r_set.Finite := (Set.toFinite _).image _
  have h𝒳r_card : 𝒳r_set.ncard ≤ 2 ^ (4 * s' * (s' + r)) :=
    (Set.ncard_image_le (Set.toFinite _)).trans
      (card_acPlusCircuitMaps_le (by omega : 1 ≤ r) (by omega : n ≤ s'))
  let 𝒳k : Finset (PMF (Fin n → ZMod 2)) :=
    h𝒳r_fin.toFinset.filter fun X => ((k - 1 : ℕ) : ℝ) ≤ Cslib.Probability.PMF.minEntropy X
  let 𝒴k : Set (PMF (Fin n → ZMod 2)) :=
    {Y | IsACPlusCircuitSource n (n ^ ℓ) Y ∧ (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy Y}
  have h𝒴k_close : ∀ Y ∈ 𝒴k, IsCloseToConvexComb (𝒳k : Set _) ((2 : ℝ) ^ (-(k : ℤ))) Y := by
    rintro Y ⟨hYckt, hYH⟩
    obtain ⟨m, f, hf, rfl⟩ := isACPlusCircuitSource_iff.mp hYckt
    have hred := inputReduction_extractors (by omega : 1 ≤ k) f hYH
    obtain ⟨Z, hZconv, hdist⟩ := isCloseToConvexComb_iff.mp hred
    obtain ⟨ι, hfin, w, X, hX, rfl⟩ := isConvexComb_iff.mp hZconv
    rw [isCloseToConvexComb_iff]
    refine ⟨w.bind X, isConvexComb_iff.mpr ⟨ι, hfin, w, X, fun i hi => ?_, rfl⟩, hdist⟩
    obtain ⟨L, hEq, hEnt⟩ := hX i hi
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨h𝒳r_fin.mem_toFinset.mpr ?_, ?_⟩)
    · exact ⟨f ∘ applyAff L, isACPlusCircuitMap_comp_affine hf L, hEq.symm⟩
    · rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hprob := hExtr (le_trans (le_max_left _ _) hn) hd6 hkm1_log 𝒳k
    (fun X hX => (Finset.mem_filter.mp hX).2) 𝒴k h𝒴k_close
  -- Size bound `4 * s' * (s' + r) ≤ (27 * k)^2 * n^(2 * ℓ)`.
  have h4s_le : 4 * s' * (s' + r) ≤ (27 * k) ^ 2 * n ^ (2 * ℓ) := by
    have hn_le_pow : n ≤ n ^ ℓ := Nat.le_self_pow (by omega : ℓ ≠ 0) n
    have h4_le_pow : 4 ≤ n ^ ℓ := hn4.trans hn_le_pow
    have h2s : 2 * s' ≤ (22 * k + 5) * n ^ ℓ := by dsimp only [s', r]; nlinarith
    have h4sr : 4 * (s' + r) ≤ (55 * k + 10) * n ^ ℓ := by dsimp only [s', r]; nlinarith
    have hmul : 8 * (4 * s' * (s' + r)) ≤ 8 * ((27 * k) ^ 2 * n ^ (2 * ℓ)) := by
      have hpow2 : n ^ (2 * ℓ) = n ^ ℓ * n ^ ℓ := by rw [two_mul, pow_add]
      rw [hpow2]
      have h1 : 4 * (2 * s') * (4 * (s' + r)) ≤
          4 * ((22 * k + 5) * n ^ ℓ) * ((55 * k + 10) * n ^ ℓ) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 h2s) h4sr
      have h2 : 4 * (22 * k + 5) * (55 * k + 10) ≤ 8 * (27 * k) ^ 2 := by nlinarith
      calc 8 * (4 * s' * (s' + r))
          = 4 * (2 * s') * (4 * (s' + r)) := by ring
        _ ≤ 4 * ((22 * k + 5) * n ^ ℓ) * ((55 * k + 10) * n ^ ℓ) := h1
        _ = (4 * (22 * k + 5) * (55 * k + 10)) * (n ^ ℓ * n ^ ℓ) := by ring
        _ ≤ (8 * (27 * k) ^ 2) * (n ^ ℓ * n ^ ℓ) := Nat.mul_le_mul_right _ h2
        _ = 8 * ((27 * k) ^ 2 * (n ^ ℓ * n ^ ℓ)) := by ring
    omega
  -- `k^{d/2} ≥ 81 * k^2 * n^{2ℓ + 2}` since `d ≥ 13 → (d - 4)/2 ≥ 4.5 > 4`.
  have hkd_ge : (81 : ℝ) * (k : ℝ) ^ 2 * (n : ℝ) ^ (2 * ℓ + 2) ≤ (k : ℝ) ^ ((d : ℝ) / 2) := by
    have hd4_pos : (0 : ℝ) < ((d - 4 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := Real.rpow_le_rpow (by positivity) hk_lb
      (show (0 : ℝ) ≤ ((d - 4 : ℕ) : ℝ) / 2 by positivity)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity)] at h1
    have hmul : (4 * ((ℓ + 1 : ℕ) : ℝ)) / ((d - 4 : ℕ) : ℝ) * (((d - 4 : ℕ) : ℝ) / 2) =
        ((2 * ℓ + 2 : ℕ) : ℝ) := by
      field_simp [hd4_pos.ne']; push_cast; ring
    rw [hmul, Real.rpow_natCast] at h1
    have h3_81 : (81 : ℝ) ≤ (3 : ℝ) ^ (((d - 4 : ℕ) : ℝ) / 2) := by
      calc (81 : ℝ) = (3 : ℝ) ^ (4 : ℝ) := by norm_num
        _ ≤ (3 : ℝ) ^ (((d - 4 : ℕ) : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              have : (9 : ℝ) ≤ ((d - 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 9 ≤ d - 4)
              linarith)
    have hsplit : (k : ℝ) ^ ((d : ℝ) / 2) =
        (k : ℝ) ^ 2 * (k : ℝ) ^ (((d - 4 : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_add (by positivity : (0 : ℝ) < k)]
      congr 1
      rw [Nat.cast_sub (by omega : 4 ≤ d)]; push_cast; ring
    rw [hsplit]
    have hmid : (81 : ℝ) * (n : ℝ) ^ (2 * ℓ + 2) ≤ (k : ℝ) ^ (((d - 4 : ℕ) : ℝ) / 2) :=
      (mul_le_mul_of_nonneg_right h3_81 (by positivity)).trans h1
    have hmul2 := mul_le_mul_of_nonneg_left hmid (show (0 : ℝ) ≤ (k : ℝ) ^ 2 by positivity)
    linarith
  have hkm1_half : (1 / 2 : ℝ) * (k : ℝ) ^ ((d : ℝ) / 2) ≤ ((k - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) :=
    km1_rpow_half_ge (by omega : 1 ≤ k) h2d
  have hlt1 : (𝒳k.card : ℝ) *
      Real.exp (3 * n - 30 * ((k - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) < 1 := by
    have h𝒳k_le : (𝒳k.card : ℝ) ≤ (2 : ℝ) ^ ((4 * s' * (s' + r) : ℕ) : ℝ) := by
      have h1 : 𝒳k.card ≤ 2 ^ (4 * s' * (s' + r)) :=
        ((Finset.card_filter_le _ _).trans_eq (Set.ncard_eq_toFinset_card _ h𝒳r_fin).symm).trans
          h𝒳r_card
      calc (𝒳k.card : ℝ) ≤ ((2 ^ (4 * s' * (s' + r)) : ℕ) : ℝ) := by exact_mod_cast h1
        _ = (2 : ℝ) ^ ((4 * s' * (s' + r) : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    have h2pow : (2 : ℝ) ^ ((4 * s' * (s' + r) : ℕ) : ℝ) =
        Real.exp (Real.log 2 * ((4 * s' * (s' + r) : ℕ) : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have hlog2_lt1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hexp_neg : Real.log 2 * ((4 * s' * (s' + r) : ℕ) : ℝ) +
        (3 * n - 30 * ((k - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) < 0 := by
      have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have h4s_r : ((4 * s' * (s' + r) : ℕ) : ℝ) ≤ (729 : ℝ) * (k : ℝ) ^ 2 * (n : ℝ) ^ (2 * ℓ) := by
        have h : ((4 * s' * (s' + r) : ℕ) : ℝ) ≤ (27 * (k : ℝ)) ^ 2 * (n : ℝ) ^ (2 * ℓ) := by
          exact_mod_cast h4s_le
        linarith [show (27 * (k : ℝ)) ^ 2 = 729 * (k : ℝ) ^ 2 by ring]
      have hmul_lt : (Real.log 2 * ((4 * s' * (s' + r) : ℕ) : ℝ) + 3 * n) * (n : ℝ) ^ 2 <
          30 * ((k - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) := by
        have h1 : Real.log 2 * ((4 * s' * (s' + r) : ℕ) : ℝ) ≤
            (729 : ℝ) * (k : ℝ) ^ 2 * (n : ℝ) ^ (2 * ℓ) := by
          have hnn : 0 ≤ ((4 * s' * (s' + r) : ℕ) : ℝ) := Nat.cast_nonneg _
          exact (mul_le_of_le_one_left hnn hlog2_lt1.le).trans h4s_r
        have hpow_split : (n : ℝ) ^ (2 * ℓ + 2) = (n : ℝ) ^ (2 * ℓ) * (n : ℝ) ^ 2 := by
          rw [pow_add]
        have h1' : (Real.log 2 * ((4 * s' * (s' + r) : ℕ) : ℝ)) * (n : ℝ) ^ 2 ≤
            (729 : ℝ) * (k : ℝ) ^ 2 * (n : ℝ) ^ (2 * ℓ + 2) := by
          calc (Real.log 2 * ((4 * s' * (s' + r) : ℕ) : ℝ)) * (n : ℝ) ^ 2
              ≤ ((729 : ℝ) * (k : ℝ) ^ 2 * (n : ℝ) ^ (2 * ℓ)) * (n : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right h1 hn2_pos.le
            _ = (729 : ℝ) * (k : ℝ) ^ 2 * (n : ℝ) ^ (2 * ℓ + 2) := by rw [hpow_split]; ring
        have h3n : 3 * (n : ℝ) * (n : ℝ) ^ 2 ≤ 3 * (k : ℝ) ^ 2 * (n : ℝ) ^ (2 * ℓ + 2) := by
          have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
          have hn2l : (n : ℝ) ≤ (n : ℝ) ^ (2 * ℓ) := by
            have : n ≤ n ^ (2 * ℓ) := Nat.le_self_pow (by omega : 2 * ℓ ≠ 0) n
            exact_mod_cast this
          have hkn2 : (n : ℝ) ≤ (k : ℝ) ^ 2 * (n : ℝ) ^ (2 * ℓ) :=
            hn2l.trans (le_mul_of_one_le_left (by positivity) hk2)
          calc 3 * (n : ℝ) * (n : ℝ) ^ 2
              ≤ 3 * ((k : ℝ) ^ 2 * (n : ℝ) ^ (2 * ℓ)) * (n : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkn2 (by norm_num)) hn2_pos.le
            _ = 3 * (k : ℝ) ^ 2 * (n : ℝ) ^ (2 * ℓ + 2) := by rw [hpow_split]; ring
        have hpos_rhs : 0 < (k : ℝ) ^ 2 * (n : ℝ) ^ (2 * ℓ + 2) := by positivity
        linarith
      have hdiv := (lt_div_iff₀ hn2_pos).mpr hmul_lt
      linarith
    exact mul_exp_lt_one_of_le_exp (h2pow ▸ h𝒳k_le) hexp_neg
  exact exists_bitExtractor_of_sub_le
    (exists_bitExtractor_of_prob_pos (lt_of_lt_of_le (by linarith) hprob))
    (fun _ hX hH => ⟨hX, hH⟩) (by exact_mod_cast Nat.sub_le k 1)
    (err_shift_le_two_mul hd_pos hk_ge500 h2d)

end StructuredSourceExtractors

end Papers.arxiv_2405_10277
