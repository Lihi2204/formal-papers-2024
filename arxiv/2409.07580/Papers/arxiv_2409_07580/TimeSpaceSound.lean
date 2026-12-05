module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Ghentiyala, Venkatesan Guruswami,
   "New constructions of pseudorandom codes", arXiv:2409.07580,
   https://arxiv.org/abs/2409.07580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07580.TimeSpaceRobust
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Space Resilient PRC (`SSR`): Soundness and `δ = 0` Counterexample (Section 6.3)

This module formalizes Lemma 6.8 (`lem: decoding_partial_key`, `time-space.tex:112-119`) and the
soundness lemma (`time-space.tex:121-134`) together with a compiling Case-1 counterexample at
`δ = 0` (`counterexample_timeSpace_sound_delta_zero`), from Ghentiyala and Guruswami,
*New constructions of pseudorandom codes* (`arXiv:2409.07580`).

## Main results

* `decoding_partial_key` (`lem: decoding_partial_key`, `time-space.tex:112-119`): for every
  `1 / n^{0.4}`-biased `a` and `b ∈ Bool`, `Pr_{s ← S_{ℓ, n}}[a · s = b] ≤ 1 / 2 + negl(n)`.
* `counterexample_timeSpace_sound_delta_zero` & `timeSpace_sound` (`time-space.tex:121-134`):
  refutation of `δ = 0` soundness (`Pr[Decode = 1] = 1 / 16` for every `n = 2 m`) and full proof
  of soundness for all `0 < δ`.
-/

public section

namespace Papers.arxiv_2409_07580

open Cslib Cslib.Crypto MeasureTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

private theorem toOuterMeasure_ne_top_ssr {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top <| (p.toOuterMeasure.mono (Set.subset_univ _)).trans_eq <|
    by
      change p.toOuterMeasure Set.univ = 1
      rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]

/-! ### Lemma 6.8 (`lem: decoding_partial_key`), `δ = 0` counterexample, and repaired soundness -/

/-- **Lemma 6.8 (`lem: decoding_partial_key`, `time-space.tex:112-119`)**:
for any `ℓ(n) = Θ(log n)` (`c₁ log n ≤ ℓ(n) ≤ c₂ log n` eventually), there exists a negligible
function `η : ℕ → ℝ≥0` such that for every `n`, every `1 / n^{0.4}`-biased `a ∈ {0, 1}^n`, and
every `b ∈ Bool`, `Pr_{s ← S_{ℓ(n), n}}[a · s = b] ≤ 1 / 2 + η(n)`. -/
theorem decoding_partial_key {ℓ : ℕ → ℕ} (hℓ : ∀ n, ℓ n ≤ n)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hℓ_lo : ∀ᶠ n : ℕ in Filter.atTop, c₁ * Real.log (n : ℝ) ≤ (ℓ n : ℝ))
    (hℓ_hi : ∀ᶠ n : ℕ in Filter.atTop, (ℓ n : ℝ) ≤ c₂ * Real.log (n : ℝ)) :
    ∃ η : ℕ → ℝ≥0, Negligible η ∧
      ∀ (n : ℕ) (a : Fin n → Bool) (b : Bool),
        IsDeltaBiased (1 / (n : ℝ) ^ (0.4 : ℝ)) a →
        (((Cslib.Probability.PMF.uniformOfFinset (hammingSphere (ℓ n) n)
          (hammingSphere_nonempty (hℓ n))).map fun s => decide (boolInnerProd a s =
            b)) true).toReal ≤
          1 / 2 + (η n : ℝ) := by
  -- Define explicit uniform upper bound `η n = 1 / 2` for small `n` and `exp (-0.2 * c₁ * (log
  -- n)^2)` for large `n`.
  have hlog_div : Filter.Tendsto (fun n : ℕ => c₂ * Real.log (n : ℝ) / (n : ℝ) ^ (0.2 : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.2)).tendsto_div_nhds_zero
    have h1 := ((tendsto_const_nhds (x := c₂)).mul h0).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, mul_div_assoc] using h1
  have hsmall_log : ∀ᶠ n : ℕ in Filter.atTop, c₂ * Real.log (n : ℝ) / (n : ℝ) ^ (0.2 : ℝ) ≤ 1 :=
    hlog_div.eventually (Iic_mem_nhds (by norm_num))
  have hpow_ge4 : ∀ᶠ n : ℕ in Filter.atTop, (4 : ℝ) ≤ (n : ℝ) ^ (0.1 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.1)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  have hlog_div_n : Filter.Tendsto (fun n : ℕ => c₂ * Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have h1 := ((tendsto_const_nhds (x := c₂)).mul h0).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, Real.rpow_one, mul_div_assoc] using h1
  have hhalf_n : ∀ᶠ n : ℕ in Filter.atTop, c₂ * Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 2 :=
    hlog_div_n.eventually (Iic_mem_nhds (by norm_num))
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      2 ≤ n ∧ c₁ * Real.log (n : ℝ) ≤ (ℓ n : ℝ) ∧ (ℓ n : ℝ) ≤ c₂ * Real.log (n : ℝ) ∧
      c₂ * Real.log (n : ℝ) / (n : ℝ) ^ (0.2 : ℝ) ≤ 1 ∧ (4 : ℝ) ≤ (n : ℝ) ^ (0.1 : ℝ) ∧
      c₂ * Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 2 := by
    refine (((((Filter.eventually_ge_atTop 2).and hℓ_lo).and hℓ_hi).and hsmall_log).and
      (hpow_ge4.and hhalf_n)).mono fun n ⟨⟨⟨⟨hn2, hlo⟩, hhi⟩, hsl⟩, ⟨hp4, hhn⟩⟩ =>
      ⟨hn2, hlo, hhi, hsl, hp4, hhn⟩
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N₀, hN₀⟩
  let η : ℕ → ℝ≥0 := fun n =>
    if N₀ ≤ n then Real.toNNReal (Real.exp (-0.3 * c₁ * (Real.log (n : ℝ)) ^ 2)) else 1
  refine ⟨η, ?_, ?_⟩
  · rw [negligible_iff_coe]
    intro deg
    have hlog_atTop : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hlog_big : ∀ᶠ n : ℕ in Filter.atTop, ((deg : ℝ) + 1) / (0.3 * c₁) ≤ Real.log (n : ℝ) :=
      hlog_atTop.eventually_ge_atTop _
    have hinv_zero : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds.div_atTop Filter.tendsto_id).comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hinv_zero
    refine ((Filter.eventually_ge_atTop (max N₀ 2)).and hlog_big).mono fun n ⟨hn, hlb⟩ => ?_
    have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    dsimp only [η]
    simp only [hnN, ↓reduceIte, Real.coe_toNNReal _ (Real.exp_pos _).le]
    have hexp_le : Real.exp (-0.3 * c₁ * (Real.log (n : ℝ)) ^ 2) ≤ 1 / ((n : ℝ) ^ (deg + 1)) := by
      rw [show 1 / ((n : ℝ) ^ (deg + 1)) = Real.exp (-((deg : ℝ) + 1) * Real.log (n : ℝ)) by
        rw [one_div, neg_mul, Real.exp_neg, ← Nat.cast_add_one, Real.exp_nat_mul,
          Real.exp_log hn_pos]]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (deg : ℝ) + 1 ≤ Real.log (n : ℝ) * (0.3 * c₁) :=
        (div_le_iff₀ (by positivity)).mp hlb
      nlinarith [sq (Real.log (n : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hn_pos.le deg)
    refine hmul.trans (le_of_eq ?_)
    rw [pow_succ]; field_simp
  · intro n a b ha
    by_cases hn : N₀ ≤ n
    · obtain ⟨hn2, hlo, hhi, hsl, hp4, hhn⟩ := hN₀ n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      dsimp only [η]
      simp only [hn, ↓reduceIte, Real.coe_toNNReal _ (Real.exp_pos _).le]
      -- Compute `Pr[a · s = b]` in terms of `hypergeometricParityBias n |a| (ℓ n)`.
      have hprob_eq : (((Cslib.Probability.PMF.uniformOfFinset (hammingSphere (ℓ n) n)
            (hammingSphere_nonempty (hℓ n))).map fun s => decide (boolInnerProd a s =
              b)) true).toReal =
          (1 + paritySign b * hypergeometricParityBias n (hammingWeight a) (ℓ n)) / 2 := by
        have hS := hypergeometricSphere_parity_prob (hℓ n)
          (Finset.univ.filter fun i : Fin n => a i = true)
        have hcard : (Finset.univ.filter fun i : Fin n => a i = true).card = hammingWeight a :=
          (hammingWeight_eq_card_filter a).symm
        rw [hcard, hypergeometricParityBias_symm (hℓ n) (hammingWeight_le a)] at hS
        have hfalse_eq : (((Cslib.Probability.PMF.uniformOfFinset (hammingSphere (ℓ n) n)
            (hammingSphere_nonempty (hℓ n))).map (boolInnerProd a)) false).toReal =
            (1 + hypergeometricParityBias n (hammingWeight a) (ℓ n)) / 2 := hS
        have hsum1 := Cslib.Probability.PMF.toReal_true_add_toReal_false
          ((Cslib.Probability.PMF.uniformOfFinset (hammingSphere (ℓ n) n)
            (hammingSphere_nonempty (hℓ n))).map (boolInnerProd a))
        cases b
        · have hmap : ((Cslib.Probability.PMF.uniformOfFinset (hammingSphere (ℓ n) n)
              (hammingSphere_nonempty (hℓ n))).map fun s => decide (boolInnerProd a s =
                false)) true =
              ((Cslib.Probability.PMF.uniformOfFinset (hammingSphere (ℓ n) n)
                (hammingSphere_nonempty (hℓ n))).map (boolInnerProd a)) false := by
            rw [PMF.map_apply, PMF.map_apply]
            refine tsum_congr fun s => ?_
            cases boolInnerProd a s <;> simp
          rw [hmap, hfalse_eq]; simp
        · have hmap : ((Cslib.Probability.PMF.uniformOfFinset (hammingSphere (ℓ n) n)
              (hammingSphere_nonempty (hℓ n))).map fun s => decide (boolInnerProd a s =
                true)) true =
              ((Cslib.Probability.PMF.uniformOfFinset (hammingSphere (ℓ n) n)
                (hammingSphere_nonempty (hℓ n))).map (boolInnerProd a)) true := by
            rw [PMF.map_apply, PMF.map_apply]
            refine tsum_congr fun s => ?_
            cases boolInnerProd a s <;> simp
          rw [hmap]; simp only [paritySign_true]; linarith
      rw [hprob_eq]
      have habs_le : (1 + paritySign b * hypergeometricParityBias n (hammingWeight a) (ℓ n)) / 2 ≤
          1 / 2 + |hypergeometricParityBias n (hammingWeight a) (ℓ n)| := by
        have hps : |paritySign b| = 1 := abs_paritySign b
        have h1 : paritySign b * hypergeometricParityBias n (hammingWeight a) (ℓ n) ≤
            |hypergeometricParityBias n (hammingWeight a) (ℓ n)| := by
          calc _ ≤ |paritySign b * hypergeometricParityBias n (hammingWeight a) (ℓ n)| :=
            le_abs_self _
            _ = |hypergeometricParityBias n (hammingWeight a) (ℓ n)| := by
              rw [abs_mul, hps, one_mul]
        linarith [abs_nonneg (hypergeometricParityBias n (hammingWeight a) (ℓ n))]
      refine habs_le.trans (add_le_add le_rfl ?_)
      have hℓ_lt_n : ℓ n < n := by
        have h1 : c₂ * Real.log (n : ℝ) ≤ (n : ℝ) / 2 := by
          have := (div_le_iff₀ hn_pos).mp hhn; linarith
        have h2 : (ℓ n : ℝ) < (n : ℝ) := by linarith
        exact_mod_cast h2
      have hkr := hypergeometric_parity_bias_abs_le (hammingWeight_le a) hℓ_lt_n
      refine hkr.trans ?_
      have hdiff_le : |(n : ℝ) - 2 * (hammingWeight a : ℝ)| ≤ (n : ℝ) ^ (0.6 : ℝ) := by
        have h1 := isDeltaBiased_iff_hammingWeight.mp ha
        have h2 : 1 / (n : ℝ) ^ (0.4 : ℝ) * (n : ℝ) = (n : ℝ) ^ (0.6 : ℝ) := by
          calc 1 / (n : ℝ) ^ (0.4 : ℝ) * (n : ℝ) = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (0.4 : ℝ) := by
                rw [Real.rpow_one]; ring
            _ = (n : ℝ) ^ (1 - 0.4 : ℝ) := (Real.rpow_sub hn_pos 1 0.4).symm
            _ = (n : ℝ) ^ (0.6 : ℝ) := by norm_num
        linarith
      have hsqrt_le : Real.sqrt ((ℓ n : ℝ) * ((min (hammingWeight a) (n -
        hammingWeight a) : ℕ) : ℝ)) ≤
          (n : ℝ) ^ (0.6 : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        have hmin_le : ((min (hammingWeight a) (n - hammingWeight a) : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (min_le_left _ _).trans (hammingWeight_le a)
        have hℓ_n02 : (ℓ n : ℝ) ≤ (n : ℝ) ^ (0.2 : ℝ) :=
          hhi.trans ((div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hsl |> fun h => by linarith)
        calc (ℓ n : ℝ) * ((min (hammingWeight a) (n - hammingWeight a) : ℕ) : ℝ)
            ≤ (n : ℝ) ^ (0.2 : ℝ) * (n : ℝ) :=
              mul_le_mul hℓ_n02 hmin_le (Nat.cast_nonneg _) (by positivity)
          _ = (n : ℝ) ^ (1.2 : ℝ) := by
              rw [show (n : ℝ) ^ (0.2 : ℝ) * (n : ℝ) = (n : ℝ) ^ (0.2 : ℝ) * (n : ℝ) ^ (1 : ℝ) by
                rw [Real.rpow_one], ← Real.rpow_add hn_pos]; norm_num
          _ = ((n : ℝ) ^ (0.6 : ℝ)) ^ 2 := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ (0.6 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
      have hden_ge : (n : ℝ) / 2 ≤ ((n - ℓ n : ℕ) : ℝ) := by
        rw [Nat.cast_sub (hℓ n)]
        have h1 : c₂ * Real.log (n : ℝ) ≤ (n : ℝ) / 2 := by
          have := (div_le_iff₀ hn_pos).mp hhn; linarith
        linarith
      have hbase_le : (|(n : ℝ) - 2 * (hammingWeight a : ℝ)| +
            Real.sqrt ((ℓ n : ℝ) * ((min (hammingWeight a) (n - hammingWeight a) : ℕ) : ℝ))) /
          ((n - ℓ n : ℕ) : ℝ) ≤ (n : ℝ) ^ (-(0.3 : ℝ)) := by
        calc _ ≤ (2 * (n : ℝ) ^ (0.6 : ℝ)) / ((n : ℝ) / 2) :=
              div_le_div₀ (by positivity) (by linarith) (by positivity) hden_ge
          _ = 4 / (n : ℝ) ^ (0.4 : ℝ) := by
              have hsub : (n : ℝ) ^ (0.6 : ℝ) / (n : ℝ) = 1 / (n : ℝ) ^ (0.4 : ℝ) := by
                calc (n : ℝ) ^ (0.6 : ℝ) / (n : ℝ) = (n : ℝ) ^ (0.6 : ℝ) / (n : ℝ) ^ (1 : ℝ) := by
                      rw [Real.rpow_one]
                  _ = (n : ℝ) ^ (0.6 - 1 : ℝ) := (Real.rpow_sub hn_pos 0.6 1).symm
                  _ = (n : ℝ) ^ (-(0.4 : ℝ)) := by norm_num
                  _ = 1 / (n : ℝ) ^ (0.4 : ℝ) := by rw [Real.rpow_neg hn_pos.le, one_div]
              calc 2 * (n : ℝ) ^ (0.6 : ℝ) / ((n : ℝ) / 2) =
                4 * ((n : ℝ) ^ (0.6 : ℝ) / (n : ℝ)) := by ring
                _ = 4 / (n : ℝ) ^ (0.4 : ℝ) := by rw [hsub]; ring
          _ ≤ (n : ℝ) ^ (0.1 : ℝ) / (n : ℝ) ^ (0.4 : ℝ) :=
              div_le_div_of_nonneg_right hp4 (by positivity)
          _ = (n : ℝ) ^ (-(0.3 : ℝ)) := by rw [← Real.rpow_sub hn_pos]; norm_num
      calc ((|(n : ℝ) - 2 * (hammingWeight a : ℝ)| +
              Real.sqrt ((ℓ n : ℝ) * ((min (hammingWeight a) (n - hammingWeight a) : ℕ) : ℝ))) /
            ((n - ℓ n : ℕ) : ℝ)) ^ (ℓ n)
          ≤ ((n : ℝ) ^ (-(0.3 : ℝ))) ^ (ℓ n) := pow_le_pow_left₀ (by positivity) hbase_le (ℓ n)
        _ = Real.exp (-(0.3 : ℝ) * (ℓ n : ℝ) * Real.log (n : ℝ)) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ _) (ℓ n), ← Real.rpow_mul hn_pos.le,
              Real.rpow_def_of_pos hn_pos]; congr 1; ring
        _ ≤ Real.exp (-0.3 * c₁ * (Real.log (n : ℝ)) ^ 2) := by
            refine Real.exp_le_exp.mpr ?_
            nlinarith [sq (Real.log (n : ℝ))]
    · dsimp only [η]
      simp only [hn, ↓reduceIte, NNReal.coe_one]
      have h1 : (((Cslib.Probability.PMF.uniformOfFinset (hammingSphere (ℓ n) n)
          (hammingSphere_nonempty (hℓ n))).map fun s => decide (boolInnerProd a s =
            b)) true).toReal ≤ 1 := by
        have := Cslib.Probability.PMF.toReal_true_add_toReal_false
          ((Cslib.Probability.PMF.uniformOfFinset (hammingSphere (ℓ n) n)
            (hammingSphere_nonempty (hℓ n))).map fun s => decide (boolInnerProd a s = b))
        have hnn : 0 ≤ (((Cslib.Probability.PMF.uniformOfFinset (hammingSphere (ℓ n) n)
            (hammingSphere_nonempty (hℓ n))).map fun s => decide (boolInnerProd a s = b))
            false).toReal := ENNReal.toReal_nonneg
        linarith
      linarith

/-- **Case-1 counterexample to `δ = 0` soundness (`time-space.tex:121-124`)**:
at `δ = 0`, `k' = 4`, `ℓ = 1`, and any even block length `n = 2 * m` (`m ≥ 1`), the balanced word
`x = a || 0^4` (where `a` has exact Hamming weight `m`) is accepted by `ssrScheme` with probability
**exactly `1 / 16`**, independent of `m`, refuting `Pr[Decode(sk, x) = ⊥] ≥ 1 - negl(n)`. -/
theorem counterexample_timeSpace_sound_delta_zero (m : ℕ) (hm : 1 ≤ m) :
    let n := 2 * m
    ∃ x : Fin (n + 4) → Bool,
      ((ssrScheme (fun k => min 1 k) (fun _ => 4) (fun _ => min_le_right _ _)
        (fun _ => 0) (fun _ => by norm_num) 0).keyGen n |>.bind fun sk =>
        (ssrScheme (fun k => min 1 k) (fun _ => 4) (fun _ => min_le_right _ _)
          (fun _ => 0) (fun _ => by norm_num) 0).decode n sk x) true = (16 : ℝ≥0∞)⁻¹ := by
  classical
  intro n
  let a : Fin n → Bool := fun i => decide (i.val < m)
  let x : Fin (n + 4) → Bool := ssrJoin a (fun _ => false)
  refine ⟨x, ?_⟩
  have h1n : min 1 n = 1 := min_eq_left (by omega)
  have ha_wt : hammingWeight a = m := by
    rw [hammingWeight_eq_card_filter]
    have hbij : (Finset.univ.filter fun i : Fin n => a i = true).card = Fintype.card (Fin m) := by
      refine Finset.card_bij (fun i hi => ⟨i.val, by simpa [a] using hi⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h)) ?_
      intro j _
      exact ⟨⟨j.val, by omega⟩, by simp [a, j.isLt], rfl⟩
    rw [hbij, Fintype.card_fin]
  have ha_bal : IsDeltaBiased (1 / (2 * (n : ℝ) ^ (0.4 : ℝ))) a := by
    rw [isDeltaBiased_iff_hammingWeight, ha_wt]
    have h0 : (n : ℝ) - 2 * (m : ℝ) = 0 := by dsimp only [n]; push_cast; ring
    rw [h0, abs_zero]; positivity
  have hthresh : (4 : ℝ) / 2 + (n : ℝ) ^ (0 : ℝ) * Real.sqrt (4 : ℝ) = 4 := by
    rw [Real.rpow_zero, one_mul, show Real.sqrt (4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    norm_num
  -- For `s ∈ S_{1, 2 m}`, `a · s = false` iff the unique `1`-coordinate of `s` has `i ≥ m` (prob
  -- `1/2`).
  have hsingle : ((Cslib.Probability.PMF.uniformOfFinset (hammingSphere (min 1 n) n)
        (hammingSphere_nonempty (min_le_right 1 n))).map (boolInnerProd a)) false =
          (2 : ℝ≥0∞)⁻¹ := by
    have hprob := hypergeometricSphere_parity_prob (min_le_right 1 n)
      (Finset.univ.filter fun i : Fin n => a i = true)
    have hcard : (Finset.univ.filter fun i : Fin n => a i = true).card = m :=
      (hammingWeight_eq_card_filter a).symm.trans ha_wt
    have hbias0 : hypergeometricParityBias n (min 1 n) m = 0 := by
      rw [h1n, hypergeometricParityBias_symm (by omega : 1 ≤ n) (by omega : m ≤ n),
        hypergeometricParityBias_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [hypergeometricWeight_of_le (by omega : 0 ≤ 1),
        hypergeometricWeight_of_le (by omega : 1 ≤ 1),
        Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero, Nat.sub_self,
        pow_zero, pow_one, ENNReal.toReal_div, ENNReal.toReal_natCast,
        Nat.cast_one, one_mul, mul_one]
      have hnm : ((n - m : ℕ) : ℝ) = (m : ℝ) := by
        rw [Nat.cast_sub (by omega)]; dsimp only [n]; push_cast; ring
      rw [hnm]; ring
    rw [hcard, hbias0] at hprob
    have htr : (((Cslib.Probability.PMF.uniformOfFinset (hammingSphere (min 1 n) n)
        (hammingSphere_nonempty (min_le_right 1 n))).map (boolInnerProd a)) false).toReal =
          1 / 2 := by
      simpa [boolInnerProd_eq_subsetParity] using hprob
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), htr,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    simp [one_div]
  -- Now evaluate `decode` directly: at `δ = 0`, `decode = true` iff all 4 keys satisfy `a · sk j =
  -- false`.
  let U1 := Cslib.Probability.PMF.uniformOfFinset (hammingSphere (min 1 n) n)
    (hammingSphere_nonempty (min_le_right 1 n))
  have hdec_iff : ∀ sk : Fin 4 → Fin n → Bool,
      ((ssrScheme (fun k => min 1 k) (fun _ => 4) (fun _ => min_le_right _ _)
        (fun _ => 0) (fun _ => by norm_num) 0).decode n sk x) true =
        if ∀ j : Fin 4, boolInnerProd a (sk j) = false then 1 else 0 := fun sk => by
    simp only [ssrScheme_decode, x, ssrHead_ssrJoin, ssrTail_ssrJoin, Nat.cast_ofNat, hthresh,
      PMF.pure_apply, ha_bal, true_and]
    have hiff : (4 : ℝ) ≤ ((Finset.univ.filter fun j : Fin 4 => boolInnerProd a (sk j) =
      false).card : ℝ) ↔
        ∀ j : Fin 4, boolInnerProd a (sk j) = false := by
      constructor
      · intro hge j
        have h4 : 4 ≤ (Finset.univ.filter fun j : Fin 4 => boolInnerProd a (sk j) =
          false).card := by
          exact_mod_cast hge
        have hall : (Finset.univ.filter fun j : Fin 4 => boolInnerProd a (sk j) = false) =
          Finset.univ :=
          Finset.eq_univ_of_card _
            (le_antisymm ((Finset.card_filter_le _ _).trans (by simp)) h4)
        have hj : j ∈ Finset.univ.filter (fun j : Fin 4 => boolInnerProd a (sk j) = false) := by
          rw [hall]; exact Finset.mem_univ j
        exact (Finset.mem_filter.mp hj).2
      · intro hall
        have hfull : (Finset.univ.filter fun j : Fin 4 => boolInnerProd a (sk j) = false) =
          Finset.univ := by
          ext j; simp [hall j]
        rw [hfull, Finset.card_univ, Fintype.card_fin]; norm_num
    by_cases h : ∀ j : Fin 4, boolInnerProd a (sk j) = false
    · simp [h]
    · simp [h, mt hiff.mp h]
  change ((Cslib.Probability.PMF.pi fun _ : Fin 4 => U1).bind fun sk =>
    (ssrScheme (fun k => min 1 k) (fun _ => 4) (fun _ => min_le_right _ _)
      (fun _ => 0) (fun _ => by norm_num) 0).decode n sk x) true = _
  rw [PMF.bind_apply, tsum_fintype]
  simp_rw [hdec_iff]
  have hprod : (∑ sk : Fin 4 → Fin n → Bool,
        (Cslib.Probability.PMF.pi fun _ : Fin 4 => U1) sk *
          (if ∀ j : Fin 4, boolInnerProd a (sk j) = false then (1 : ℝ≥0∞) else 0)) =
      ∏ _j : Fin 4, ∑ s : Fin n → Bool, if false = boolInnerProd a s then U1 s else 0 := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun sk _ => ?_
    rw [Cslib.Probability.PMF.pi_apply]
    by_cases hall : ∀ j : Fin 4, boolInnerProd a (sk j) = false
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hall), mul_one]
      refine Finset.prod_congr rfl fun j _ => by simp [hall j]
    · simp only [hall, ↓reduceIte, mul_zero]
      push Not at hall
      rcases hall with ⟨j, hj⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Ne.symm hj])).symm
  rw [hprod]
  have hsum_eq : (∑ s : Fin n →
    Bool, if false = boolInnerProd a s then U1 s else 0) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← hsingle, PMF.map_apply, tsum_fintype]
    exact Finset.sum_congr rfl fun s _ => by
      by_cases h : false = boolInnerProd a s <;> simp only [h, ↓reduceIte]; rfl
  simp_rw [hsum_eq]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow]
  norm_num

/-- **Repaired Soundness Lemma (`time-space.tex:121-134`, `0 < δ`)**:
for any constant `δ > 0`, `ℓ(n) = Θ(log n)`, `k'` polynomially bounded with `n^δ ≤ k'(n)`
eventually, `ssrScheme ℓ k' hℓ ε hε δ` is sound (`Pr[Decode(sk, x) = 1] ≤ negl(n)` uniformly over
all fixed `x`). -/
theorem timeSpace_sound {ℓ k' : ℕ → ℕ} (hℓ : ∀ n, ℓ n ≤ n)
    {ε : ℕ → ℝ≥0} (hε : ∀ n, ε n ≤ 1 / 2) {δ c₁ c₂ : ℝ} (hδ : 0 < δ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hℓ_lo : ∀ᶠ n : ℕ in Filter.atTop, c₁ * Real.log (n : ℝ) ≤ (ℓ n : ℝ))
    (hℓ_hi : ∀ᶠ n : ℕ in Filter.atTop, (ℓ n : ℝ) ≤ c₂ * Real.log (n : ℝ))
    (hk'_poly : Cslib.PolynomiallyBounded k')
    (hk'_lo : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ δ ≤ (k' n : ℝ)) :
    (ssrScheme ℓ k' hℓ ε hε δ).IsSound := by
  classical
  obtain ⟨η, hη_neg, hη_bound⟩ := decoding_partial_key hℓ hc₁ hc₂ hℓ_lo hℓ_hi
  have hη_k_zero : Filter.Tendsto (fun n : ℕ => (η n : ℝ) * (k' n : ℝ)) Filter.atTop (nhds 0) := by
    have hmul := hη_neg.polynomiallyBounded_mul hk'_poly
    rw [negligible_iff_coe] at hmul
    simpa [mul_comm] using hmul 0
  have hη_small : ∀ᶠ n : ℕ in Filter.atTop, (η n : ℝ) * (k' n : ℝ) ≤ 1 / 2 :=
    hη_k_zero.eventually (Iic_mem_nhds (by norm_num))
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ n ∧ (n : ℝ) ^ δ ≤ (k' n : ℝ) ∧ (η n : ℝ) * (k' n : ℝ) ≤ 1 / 2 :=
    ((Filter.eventually_ge_atTop 1).and hk'_lo).and hη_small |>.mono fun n ⟨⟨h1, h2⟩, h3⟩ =>
      ⟨h1, h2, h3⟩
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N₀, hN₀⟩
  let bound : ℕ → ℝ≥0 := fun n =>
    if N₀ ≤ n then Real.toNNReal (Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (2 * δ))) else 1
  refine ⟨bound, ?_, ?_⟩
  · have hneg := negligible_exp_neg_rpow (c := 1 / 2) (α := 2 * δ) (by norm_num) (by positivity)
    rw [negligible_iff_coe] at hneg ⊢
    intro deg
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ (hneg deg)
    refine (Filter.eventually_ge_atTop N₀).mono fun n hn => ?_
    simp only [bound, hn, ↓reduceIte, le_refl]
  · intro n x
    by_cases hn : N₀ ≤ n
    · obtain ⟨hn1, hklo, hηs⟩ := hN₀ n hn
      dsimp only [bound]; simp only [hn, ↓reduceIte]
      rw [← NNReal.coe_le_coe, Game.coe_succProbability, Real.coe_toNNReal _ (Real.exp_pos _).le]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hnd_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast hn1) hδ.le
      have hk'_pos_r : (0 : ℝ) < k' n := by linarith
      have hk'_ge1 : (1 : ℝ) ≤ (k' n : ℝ) := by linarith
      have hrt_ge1 : (1 : ℝ) ≤ Real.sqrt (k' n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
      by_cases hbal : IsDeltaBiased (1 / (2 * (n : ℝ) ^ (0.4 : ℝ))) (ssrHead x)
      · have hbal1 : IsDeltaBiased (1 / (n : ℝ) ^ (0.4 : ℝ)) (ssrHead x) := by
          rw [isDeltaBiased_iff_hammingWeight] at hbal ⊢
          have h1 : 1 / (2 * (n : ℝ) ^ (0.4 : ℝ)) ≤ 1 / (n : ℝ) ^ (0.4 : ℝ) :=
            one_div_le_one_div_of_le (by positivity)
              (by linarith [Real.rpow_pos_of_pos hn_pos (0.4 : ℝ)])
          exact hbal.trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n))
        -- Under `keyGen n`, `w_j = decide (a · sk j = b j)` are independent across `j : Fin (k'
        -- n)`!
        let U := Cslib.Probability.PMF.uniformOfFinset (hammingSphere (ℓ n) n)
          (hammingSphere_nonempty (hℓ n))
        let q_j : Fin (k' n) → PMF Bool := fun j =>
          U.map fun s => decide (boolInnerProd (ssrHead x) s = ssrTail x j)
        have hlaw : (((ssrScheme ℓ k' hℓ ε hε δ).keyGen n).bind fun sk =>
              (ssrScheme ℓ k' hℓ ε hε δ).decode n sk x) =
            (Cslib.Probability.PMF.pi q_j).map fun w =>
              @decide ((k' n : ℝ) / 2 + (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ) ≤ (hammingWeight w : ℝ))
                (Classical.propDecidable _) := by
          have hpi : ((Cslib.Probability.PMF.pi fun _ : Fin (k' n) => U).map fun sk j =>
                decide (boolInnerProd (ssrHead x) (sk j) = ssrTail x j)) =
              Cslib.Probability.PMF.pi q_j := by
            ext w
            rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.pi_apply]
            have hfac : ∀ j : Fin (k' n), q_j j (w j) =
                ∑ s : Fin n → Bool, if w j = decide (boolInnerProd (ssrHead x) s = ssrTail x j) then
                  U s else 0 := fun j => by
              rw [PMF.map_apply, tsum_fintype]
              exact Finset.sum_congr rfl fun s _ => by
                by_cases h : w j = decide (boolInnerProd (ssrHead x) s = ssrTail x j) <;> simp [h]
            simp_rw [hfac, Fintype.prod_sum]
            refine Finset.sum_congr rfl fun sk _ => ?_
            by_cases hw : w = fun j => decide (boolInnerProd (ssrHead x) (sk j) = ssrTail x j)
            · subst hw; simp [Cslib.Probability.PMF.pi_apply]
            · simp only [hw, ↓reduceIte]
              have ⟨j, hj⟩ : ∃ j, w j ≠ decide (boolInnerProd (ssrHead x) (sk j) =
                ssrTail x j) := by
                by_contra hall; push Not at hall; exact hw (funext hall)
              exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
          rw [← hpi, PMF.map_comp]
          change ((Cslib.Probability.PMF.pi fun _ : Fin (k' n) => U).bind fun sk =>
              (ssrScheme ℓ k' hℓ ε hε δ).decode n sk x) =
            (Cslib.Probability.PMF.pi fun _ : Fin (k' n) => U).bind fun sk =>
              PMF.pure (@decide ((k' n : ℝ) / 2 + (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ) ≤
                (hammingWeight (fun j =>
                  decide (boolInnerProd (ssrHead x) (sk j) = ssrTail x j)) : ℝ))
                (Classical.propDecidable _))
          congr 1; funext sk
          rw [ssrScheme_decode ℓ k' hℓ ε hε δ n sk x]
          simp only [hbal, true_and, hammingWeight_eq_card_filter, decide_eq_true_eq]
        rw [hlaw]
        have htrue_eq : (((Cslib.Probability.PMF.pi q_j).map fun w =>
              @decide ((k' n : ℝ) / 2 + (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ) ≤ (hammingWeight w : ℝ))
                (Classical.propDecidable _)) true).toReal =
            ((Cslib.Probability.PMF.pi q_j).toOuterMeasure
              {w | (k' n : ℝ) / 2 + (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ) ≤
                (hammingWeight w : ℝ)}).toReal := by
          rw [PMF.map_apply, PMF.toOuterMeasure_apply]
          congr 1; refine tsum_congr fun w => ?_
          by_cases hw : (k' n : ℝ) / 2 + (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ) ≤ (hammingWeight w : ℝ)
          · rw [Set.indicator_of_mem
              (show w ∈ {w' | (k' n : ℝ) / 2 + (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ) ≤
                (hammingWeight w' : ℝ)} from hw)]
            simp [hw]
          · rw [Set.indicator_of_notMem
              (show w ∉ {w' | (k' n : ℝ) / 2 + (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ) ≤
                (hammingWeight w' : ℝ)} from hw)]
            simp [hw]
        rw [htrue_eq]
        let score : Fin (k' n) → Bool → ℝ := fun _ b => if b then 1 else 0
        have hscore : ∀ j b, b ∈ (q_j j).support → score j b ∈ Set.Icc (0 : ℝ) 1 := by
          intro _ b _; cases b <;> simp [score]
        have hmean_le : ∑ j : Fin (k' n), ∑ b : Bool, (q_j j b).toReal * score j b ≤
            (k' n : ℝ) / 2 + (η n : ℝ) * (k' n : ℝ) := by
          have h1 : ∀ j : Fin (k' n), ∑ b : Bool, (q_j j b).toReal * score j b ≤
            1 / 2 + (η n : ℝ) := fun j => by
            rw [Fintype.sum_bool]
            simpa [score, q_j, U] using hη_bound n (ssrHead x) (ssrTail x j) hbal1
          calc _ ≤ ∑ _j : Fin (k' n), (1 / 2 + (η n : ℝ)) := Finset.sum_le_sum fun j _ => h1 j
            _ = (k' n : ℝ) / 2 + (η n : ℝ) * (k' n : ℝ) := by simp; ring
        set μ := ∑ j : Fin (k' n), ∑ b : Bool, (q_j j b).toReal * score j b
        set gap : ℝ := (k' n : ℝ) / 2 + (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ) - μ
        have hgap_ge : (1 / 2 : ℝ) * (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ) ≤ gap := by
          have h1 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ) := by nlinarith
          dsimp only [gap]; linarith
        have hgap0 : 0 ≤ gap := by
          linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ) by positivity]
        have hsub : {w : Fin (k' n) → Bool | (k' n : ℝ) / 2 + (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ) ≤
              (hammingWeight w : ℝ)} ⊆
            {w | μ + gap ≤ ∑ j : Fin (k' n), score j (w j)} := by
          intro w hw
          simp only [Set.mem_ofPred_eq] at hw ⊢
          rw [show ∑ j : Fin (k' n), score j (w j) =
            (hammingWeight w : ℝ) from (hammingWeight_eq_sum w).symm]
          dsimp only [gap]; linarith
        have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add q_j score (bound := 1) (ε := gap)
          (by norm_num) hscore hgap0
        have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top_ssr _ _)
          ((Cslib.Probability.PMF.pi q_j).toOuterMeasure.mono hsub)
        refine hmono.trans (hhoeff.trans (Real.exp_le_exp.mpr ?_))
        rw [Fintype.card_fin]
        have hsq : ((1 / 2 : ℝ) * (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ)) ^ 2 ≤ gap ^ 2 :=
          pow_le_pow_left₀ (by positivity) hgap_ge 2
        have hL : ((1 / 2 : ℝ) * (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ)) ^ 2 =
            (1 / 4 : ℝ) * (n : ℝ) ^ (2 * δ) * (k' n : ℝ) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
            ← Real.rpow_natCast ((n : ℝ) ^ δ) 2, ← Real.rpow_mul hn_pos.le]
          ring_nf
        have hdiv : -2 * gap ^ 2 / ((k' n : ℝ) * 1 ^ 2) ≤ -(1 / 2 : ℝ) * (n : ℝ) ^ (2 * δ) := by
          rw [show -2 * gap ^ 2 / ((k' n : ℝ) * 1 ^ 2) = -2 * gap ^ 2 / (k' n : ℝ) by ring,
            div_le_iff₀ hk'_pos_r]
          linarith
        exact hdiv
      · have hzero : (((ssrScheme ℓ k' hℓ ε hε δ).keyGen n).bind fun sk =>
            (ssrScheme ℓ k' hℓ ε hε δ).decode n sk x) true = 0 := by
          rw [PMF.bind_apply]
          exact tsum_eq_zero_iff.mpr fun sk => by
            rw [ssrScheme_decode ℓ k' hℓ ε hε δ n sk x]
            simp only [PMF.pure_apply, hbal, false_and, decide_false,
              Bool.true_eq_false, ↓reduceIte, mul_zero]
        rw [hzero, ENNReal.toReal_zero]; exact (Real.exp_pos _).le
    · dsimp only [bound]; simp only [hn, ↓reduceIte]
      exact Game.succProbability_le_one _

end Papers.arxiv_2409_07580
