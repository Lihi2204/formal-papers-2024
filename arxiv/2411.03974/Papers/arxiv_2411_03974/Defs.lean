module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonjun Lee, Hyukjoon Kwon, Gil Young Cho,
   "Fast pseudothermalization", arXiv:2411.03974, https://arxiv.org/abs/2411.03974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for "Fast pseudothermalization" (`arXiv:2411.03974`)

This module defines the mathematical objects of Wonjun Lee, Hyukjoon Kwon, and Gil Young Cho,
*Fast pseudothermalization* (`arXiv:2411.03974`):

* Asymptotic predicates `SuperLog`, `SuperLogReal`, and bridges to `Cslib.Crypto.Negligible` and
  `Cslib.PolynomiallyBounded`.
* Random subset phase states `subsetPhaseState`, their `t`-copy ensemble density matrix
  `subsetPhaseEnsembleDensity`, the Haar-random `t`-copy density matrix `haarEnsembleDensity`
  defined via `MeasureTheory.Measure.toSphere`, and the stochastic subset map
  `stochasticSubsetMap` (`\Phi_{t \leftarrow 2^k}`).
* Genuine unitary multi-controlled NOT (`signedMCXGate`) and multi-controlled Z (`signedMCZGate`)
  gates on `Cslib.Quantum.Qubits n`, layered parallel circuits `LayeredCircuit n` with exact
  depth and gate counts, the initial subset state `initialSubsetState`, and the `\mathbb{F}_2`
  control-activation matrix `activationMatrix` connecting random MCX/MCZ circuits directly to
  linear algebra over `ZMod 2`.
-/

public section

namespace Papers.arxiv_2411_03974

open Matrix Finset Filter
open scoped NNReal ENNReal BigOperators ComplexOrder

/-! ### Asymptotics and Negligibility -/

/-- A real-valued sequence `f : ℕ → ℝ` is super-logarithmic (`f(n) = ω(log n)`) if for every
constant `C : ℝ`, eventually `C * Real.log n ≤ f n`. -/
def SuperLogReal (f : ℕ → ℝ) : Prop :=
  ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, C * Real.log (n : ℝ) ≤ f n

/-- A natural-number sequence `f : ℕ → ℕ` is super-logarithmic (`f(n) = ω(log n)`). -/
def SuperLog (f : ℕ → ℕ) : Prop :=
  SuperLogReal (fun n => (f n : ℝ))

/-- Extract the eventual `C * log n ≤ f n` bound from `SuperLogReal f`. -/
theorem SuperLogReal.eventually_mul_log_le {f : ℕ → ℝ} (hf : SuperLogReal f) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log (n : ℝ) ≤ f n :=
  hf C

/-- Coerce `SuperLog f` to `SuperLogReal (fun n => (f n : ℝ))`. -/
theorem SuperLog.toSuperLogReal {f : ℕ → ℕ} (hf : SuperLog f) :
    SuperLogReal (fun n => (f n : ℝ)) :=
  hf

/-- Extract the eventual `C * log n ≤ (f n : ℝ)` bound from `SuperLog f`. -/
theorem SuperLog.eventually_mul_log_le {f : ℕ → ℕ} (hf : SuperLog f) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log (n : ℝ) ≤ (f n : ℝ) :=
  hf C

/-- Construct `SuperLog f` from `SuperLogReal (fun n => (f n : ℝ))`. -/
theorem superLog_of_superLogReal {f : ℕ → ℕ} (hf : SuperLogReal (fun n => (f n : ℝ))) :
    SuperLog f :=
  hf

/-- The identity sequence `n ↦ n` is super-logarithmic (`n = ω(log n)`). -/
theorem SuperLog.id : SuperLog (fun n => n) := by
  intro C
  let M : ℝ := max C 1
  have hM : 1 ≤ M := le_max_right C 1
  filter_upwards [eventually_ge_atTop (⌈(2 * M) ^ 2⌉₊ + 1)] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq : (2 * M) ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(2 * M) ^ 2⌉₊ ≤ n))
  have hsqrt : 2 * M ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * M)]
    exact Real.sqrt_le_sqrt hsq
  have hlog_sqrt : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt hn0.le, Real.log_pow]
      norm_num
    have h2 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn0)
    linarith
  have hCM : C * Real.log (n : ℝ) ≤ M * (2 * Real.sqrt (n : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h1 : C * Real.log (n : ℝ) ≤ M * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left C 1) hlog_nn
    have h2 : M * Real.log (n : ℝ) ≤ M * (2 * Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_sqrt (by linarith)
    linarith
  have hsq_eq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
  have hprod : (2 * M) * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
    mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
  linarith

/-- Characterization of `SuperLogReal` via divergence of `f n / Real.log n` to `+∞`. -/
theorem superLogReal_iff_tendsto (f : ℕ → ℝ) :
    SuperLogReal f ↔ Tendsto (fun n : ℕ => f n / Real.log (n : ℝ)) atTop atTop := by
  constructor
  · intro hf
    rw [Filter.tendsto_atTop_atTop]
    intro C
    have hev : ∀ᶠ n : ℕ in atTop, C * Real.log (n : ℝ) ≤ f n ∧ 1 < n :=
      (hf C).and (eventually_gt_atTop 1)
    rcases eventually_atTop.mp hev with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rcases hN n hn with ⟨hC, h1⟩
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast h1)
    exact (le_div_iff₀ hlog).mpr hC
  · intro ht C
    rw [Filter.tendsto_atTop_atTop] at ht
    rcases ht C with ⟨N, hN⟩
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 1] with n hn h1
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast h1)
    exact (le_div_iff₀ hlog).mp (hN n hn)

/-- Any `SuperLogReal` sequence tends to `+∞`. -/
theorem SuperLogReal.tendsto_atTop {f : ℕ → ℝ} (hf : SuperLogReal f) :
    Tendsto f atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  have hlog : ∀ᶠ n : ℕ in atTop, M ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M
  rcases eventually_atTop.mp ((hf 1).and hlog) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨h1, h2⟩
  linarith

/-- Any `SuperLog` sequence tends to `+∞` in `ℕ`. -/
theorem SuperLog.tendsto_atTop {f : ℕ → ℕ} (hf : SuperLog f) :
    Tendsto f atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  rcases eventually_atTop.mp ((SuperLogReal.tendsto_atTop hf).eventually_ge_atTop (M : ℝ)) with
    ⟨N, hN⟩
  exact ⟨N, fun n hn => by exact_mod_cast hN n hn⟩

/-- Scaling a `SuperLogReal` sequence by a positive constant preserves `SuperLogReal`. -/
theorem SuperLogReal.const_mul {f : ℕ → ℝ} (hf : SuperLogReal f) {c : ℝ} (hc : 0 < c) :
    SuperLogReal (fun n => c * f n) := by
  intro C
  filter_upwards [hf (C / c)] with n hn
  have hmul := mul_le_mul_of_nonneg_left hn hc.le
  rwa [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at hmul

/-- A sequence bounded below eventually by a `SuperLogReal` sequence is `SuperLogReal`. -/
theorem SuperLogReal.mono {f g : ℕ → ℝ} (hf : SuperLogReal f)
    (hfg : ∀ᶠ n in atTop, f n ≤ g n) : SuperLogReal g := by
  intro C
  filter_upwards [hf C, hfg] with n h1 h2
  exact h1.trans h2

/-- A natural-valued sequence bounded below eventually by a `SuperLog` sequence is `SuperLog`. -/
theorem SuperLog.mono {f g : ℕ → ℕ} (hf : SuperLog f)
    (hfg : ∀ᶠ n in atTop, f n ≤ g n) : SuperLog g :=
  SuperLogReal.mono hf (hfg.mono fun _ h => by exact_mod_cast h)

/-- Pointwise minimum of two `SuperLogReal` sequences is `SuperLogReal`. -/
theorem SuperLogReal.min {f g : ℕ → ℝ} (hf : SuperLogReal f) (hg : SuperLogReal g) :
    SuperLogReal (fun n => Min.min (f n) (g n)) := by
  intro C
  filter_upwards [hf C, hg C] with n h1 h2
  exact le_min h1 h2

/-- If `f(n) = ω(log n)`, then `n ↦ exp(-f(n))` is `Cslib.Crypto.Negligible`. -/
theorem negligible_exp_neg_of_superLogReal {f : ℕ → ℝ} (hf : SuperLogReal f) :
    Cslib.Crypto.Negligible (fun n => Real.toNNReal (Real.exp (-f n))) := by
  rw [Cslib.Crypto.negligible_iff]
  intro k δ hδ
  have hδpos : (0 : ℝ) < (δ : ℝ) := hδ
  have hC : ∀ᶠ n : ℕ in atTop,
      ((k : ℝ) + 1) * Real.log (n : ℝ) ≤ f n ∧ (1 : ℝ) / (n : ℝ) < (δ : ℝ) ∧ 1 ≤ n := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    exact (hf ((k : ℝ) + 1)).and ((hinv.eventually (gt_mem_nhds hδpos)).and (eventually_ge_atTop 1))
  rcases eventually_atTop.mp hC with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨hlog, hinv, hn1⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h1 : Real.exp (-f n) ≤ Real.exp (-(((k : ℝ) + 1) * Real.log (n : ℝ))) :=
    Real.exp_le_exp.mpr (neg_le_neg hlog)
  have hpow : Real.exp (-(((k : ℝ) + 1) * Real.log (n : ℝ))) = ((n : ℝ) ^ (k + 1))⁻¹ := by
    rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log hn_pos,
      show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hpow] at h1
  have hcoe : ((n : ℝ≥0) ^ k * Real.toNNReal (Real.exp (-f n)) : ℝ) < (δ : ℝ) := by
    push_cast
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
    calc
      (n : ℝ) ^ k * Real.exp (-f n) ≤ (n : ℝ) ^ k * ((n : ℝ) ^ (k + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / (n : ℝ) := by
        rw [pow_succ]
        field_simp
      _ < (δ : ℝ) := hinv
  exact_mod_cast hcoe

/-- If `f(n) = ω(log n)`, then `n ↦ 2^(-f(n))` is `Cslib.Crypto.Negligible`. -/
theorem negligible_two_pow_neg_of_superLog {f : ℕ → ℕ} (hf : SuperLog f) :
    Cslib.Crypto.Negligible (fun n => ((2 : ℝ≥0) ^ f n)⁻¹) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hneg := negligible_exp_neg_of_superLogReal (hf.const_mul hlog2)
  refine hneg.congr' (Eventually.of_forall fun n => ?_)
  apply NNReal.coe_injective
  simp only [NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat,
    Real.coe_toNNReal _ (Real.exp_pos _).le]
  rw [Real.exp_neg, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    Real.rpow_natCast]

/-- A real-valued sequence eventually bounded between `0` and a negligible `ℝ≥0` function yields a
negligible `toNNReal` sequence. -/
theorem negligible_toNNReal_of_eventually_le {f : ℕ → ℝ} {g : ℕ → ℝ≥0}
    (hg : Cslib.Crypto.Negligible g) (hle : ∀ᶠ n in atTop, f n ≤ (g n : ℝ)) :
    Cslib.Crypto.Negligible (fun n => Real.toNNReal (f n)) := by
  refine Cslib.Crypto.negligible_of_eventually_le hg ?_
  filter_upwards [hle] with n hn
  exact Real.toNNReal_le_iff_le_coe.mpr hn

/-- A nonnegative `ℝ`-valued sequence dominated by `c * exp(-f(n))` for `f = ω(log n)` is
negligible. -/
theorem negligible_of_le_const_mul_exp_neg {ε f : ℕ → ℝ} (c : ℝ≥0)
    (hf : SuperLogReal f) (hle : ∀ᶠ n in atTop, ε n ≤ (c : ℝ) * Real.exp (-f n)) :
    Cslib.Crypto.Negligible (fun n => Real.toNNReal (ε n)) := by
  have hbase := negligible_exp_neg_of_superLogReal hf
  have hconst : Cslib.Crypto.Negligible (fun n => c * Real.toNNReal (Real.exp (-f n))) := by
    have hpoly : Cslib.PolynomiallyBounded (fun _ => ⌈(c : ℝ)⌉₊) := by
      rw [Cslib.polynomiallyBounded_iff_le]
      exact ⟨⌈(c : ℝ)⌉₊, 0, fun _ => by simp⟩
    refine Cslib.Crypto.negligible_of_le (hbase.polynomiallyBounded_mul hpoly) fun n => ?_
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil (c : ℝ)) (by positivity)
  refine negligible_toNNReal_of_eventually_le hconst ?_
  filter_upwards [hle] with n hn
  simpa [Real.coe_toNNReal _ (Real.exp_pos _).le] using hn

/-- If `t` is polynomially bounded and `f` is `SuperLogReal`, then `t(n) * exp(-f(n))` is
negligible. -/
theorem negligible_poly_mul_exp_neg {t : ℕ → ℕ} {f : ℕ → ℝ}
    (ht : Cslib.PolynomiallyBounded t) (hf : SuperLogReal f) :
    Cslib.Crypto.Negligible (fun n => (t n : ℝ≥0) * Real.toNNReal (Real.exp (-f n))) :=
  (negligible_exp_neg_of_superLogReal hf).polynomiallyBounded_mul ht

/-- `PolynomiallyBounded` implies `Nat.clog 2 (t n)` grows at most logarithmically in `n`. -/
theorem eventually_clog_two_le_mul_log {t : ℕ → ℕ} (ht : Cslib.PolynomiallyBounded t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (Nat.clog 2 (t n) : ℝ) ≤ C * Real.log (n : ℝ) := by
  rw [Cslib.polynomiallyBounded_iff_le] at ht
  rcases ht with ⟨c, d, hcd⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨((d : ℝ) + 2) / Real.log 2 + 2, by positivity, ?_⟩
  have hpow : ∀ᶠ n : ℕ in atTop,
      (c : ℝ) * ((n : ℝ) + 1) ^ d ≤ (n : ℝ) ^ (d + 1) ∧ 2 ≤ n := by
    have h1 : ∀ᶠ n : ℕ in atTop, (c : ℝ) * 2 ^ d ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop ((c : ℝ) * 2 ^ d)
    filter_upwards [h1, eventually_ge_atTop 2] with n hn h2
    refine ⟨?_, h2⟩
    have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    calc
      (c : ℝ) * ((n : ℝ) + 1) ^ d ≤ (c : ℝ) * (2 * (n : ℝ)) ^ d := by
        gcongr
      _ = ((c : ℝ) * 2 ^ d) * (n : ℝ) ^ d := by rw [mul_pow]; ring
      _ ≤ (n : ℝ) * (n : ℝ) ^ d := by gcongr
      _ = (n : ℝ) ^ (d + 1) := by rw [pow_succ']
  filter_upwards [hpow] with n ⟨hbound, h2⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast h2)
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlogn
  by_cases ht1 : t n ≤ 1
  · have hclog0 : Nat.clog 2 (t n) = 0 := by
      interval_cases h : t n <;> simp
    rw [hclog0, Nat.cast_zero]
    positivity
  · have ht_gt1 : 1 < t n := by omega
    have hclog_pos : 1 ≤ Nat.clog 2 (t n) := Nat.clog_pos (by norm_num) ht_gt1
    have hlt : 2 ^ (Nat.clog 2 (t n) - 1) < t n :=
      Nat.pow_pred_clog_lt_self (b := 2) ht_gt1
    have hle_real : (2 : ℝ) ^ (Nat.clog 2 (t n) - 1) ≤ (n : ℝ) ^ (d + 1) := by
      calc
        (2 : ℝ) ^ (Nat.clog 2 (t n) - 1) ≤ (t n : ℝ) := by exact_mod_cast hlt.le
        _ ≤ (c : ℝ) * ((n : ℝ) + 1) ^ d := by exact_mod_cast hcd n
        _ ≤ (n : ℝ) ^ (d + 1) := hbound
    have hlog_ineq : ((Nat.clog 2 (t n) - 1 : ℕ) : ℝ) * Real.log 2 ≤
        ((d + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
      have h := Real.log_le_log (by positivity) hle_real
      rwa [Real.log_pow, Real.log_pow] at h
    have hcast : ((Nat.clog 2 (t n) - 1 : ℕ) : ℝ) = (Nat.clog 2 (t n) : ℝ) - 1 := by
      rw [Nat.cast_sub hclog_pos, Nat.cast_one]
    rw [hcast] at hlog_ineq
    have hdiv : (Nat.clog 2 (t n) : ℝ) - 1 ≤ ((d : ℝ) + 1) * Real.log (n : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      push_cast at hlog_ineq
      linarith
    have h1_le : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
      (one_le_div hlog2).mpr hlogn
    have hsum : (Nat.clog 2 (t n) : ℝ) ≤
        (((d : ℝ) + 2) / Real.log 2) * Real.log (n : ℝ) := by
      have : ((d : ℝ) + 1) * Real.log (n : ℝ) / Real.log 2 + 1 ≤
          ((d : ℝ) + 2) / Real.log 2 * Real.log (n : ℝ) := by
        have h' : ((d : ℝ) + 2) / Real.log 2 * Real.log (n : ℝ) =
            ((d : ℝ) + 1) * Real.log (n : ℝ) / Real.log 2 + Real.log (n : ℝ) / Real.log 2 := by
          ring
        linarith
      linarith
    have hnonneg : (0 : ℝ) ≤ 2 * Real.log (n : ℝ) := by positivity
    linarith

/-! ### Section II: Random Subset Phase States and Ensembles -/

/-- The finite set `\mathcal{S}_K` of all `K`-element subsets of `{0,1}^n`. -/
abbrev SubsetSet (n K : ℕ) := { S : Finset (Fin n → Bool) // S.card = K }

/-- The cardinality of `\mathcal{S}_K` is `\binom{2^n}{K}`. -/
theorem card_subsetSet (n K : ℕ) :
    Fintype.card (SubsetSet n K) = Nat.choose (2 ^ n) K := by
  classical
  have h1 : Fintype.card (SubsetSet n K) =
      (Finset.powersetCard K (Finset.univ : Finset (Fin n → Bool))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-- Sign factor `(-1)^b ∈ ℂ` for a Boolean `b`. -/
def boolSign (b : Bool) : ℂ :=
  if b then -1 else 1

@[simp] theorem boolSign_false : boolSign false = 1 := by rfl
@[simp] theorem boolSign_true : boolSign true = -1 := by rfl

@[simp] theorem star_boolSign (b : Bool) : star (boolSign b) = boolSign b := by
  cases b <;> simp [boolSign]

@[simp] theorem boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp [boolSign]

@[simp] theorem boolSign_xor (a b : Bool) : boolSign (a ^^ b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> simp [boolSign]

@[simp] theorem norm_boolSign (b : Bool) : ‖boolSign b‖ = 1 := by
  cases b <;> simp [boolSign]

/-- The **subset phase state**
`|\psi_{S, f}\rangle = |S|^{-1/2} \sum_{x \in S} (-1)^{f(x)} |x\rangle`
(Equation (1) of `arXiv:2411.03974`). -/
noncomputable def subsetPhaseState {n : ℕ} (S : Finset (Fin n → Bool))
    (f : (Fin n → Bool) → Bool) : Cslib.Quantum.Qubits n :=
  WithLp.toLp 2 fun x =>
    if x ∈ S then (((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) : ℂ) * boolSign (f x) else 0

@[simp] theorem subsetPhaseState_apply {n : ℕ} (S : Finset (Fin n → Bool))
    (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    (subsetPhaseState S f).ofLp x =
      if x ∈ S then (((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) : ℂ) * boolSign (f x) else 0 := by
  rfl

/-- Expansion of `subsetPhaseState` as a linear combination of computational basis kets. -/
theorem subsetPhaseState_eq_sum_ket {n : ℕ} (S : Finset (Fin n → Bool))
    (f : (Fin n → Bool) → Bool) :
    subsetPhaseState S f =
      (((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ x ∈ S, boolSign (f x) • Cslib.Quantum.ket x := by
  ext y
  simp only [subsetPhaseState_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply, Cslib.Quantum.ket_apply]
  have hrew : ∀ x : Fin n → Bool,
      boolSign (f x) * (if y = x then (1 : ℂ) else 0) =
        if x = y then boolSign (f x) else 0 := fun x => by
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hrew, Finset.sum_ite_eq']
  by_cases hy : y ∈ S <;> simp [hy]

/-- Every subset phase state on a nonempty subset is a unit vector. -/
theorem norm_subsetPhaseState {n : ℕ} {S : Finset (Fin n → Bool)} (hS : S.Nonempty)
    (f : (Fin n → Bool) → Bool) : ‖subsetPhaseState S f‖ = 1 := by
  have hpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hsq : ‖subsetPhaseState S f‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Fin n → Bool,
        ‖(subsetPhaseState S f).ofLp x‖ ^ 2 = if x ∈ S then (S.card : ℝ)⁻¹ else 0 := by
      intro x
      by_cases hx : x ∈ S
      · simp only [subsetPhaseState_apply, hx, ↓reduceIte, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          norm_boolSign, mul_one, inv_pow, Real.sq_sqrt hpos.le]
      · simp [hx]
    simp only [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hpos.ne']
  nlinarith [norm_nonneg (subsetPhaseState S f)]

/-- The `t`-fold tensor power state `|\psi\rangle^{\otimes t}`. -/
noncomputable def tensorPowerState {ι : Type*} (t : ℕ)
    (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (Fin t → ι) :=
  WithLp.toLp 2 fun x => ∏ r : Fin t, ψ.ofLp (x r)

@[simp] theorem tensorPowerState_apply {ι : Type*} (t : ℕ)
    (ψ : EuclideanSpace ℂ ι) (x : Fin t → ι) :
    (tensorPowerState t ψ).ofLp x = ∏ r : Fin t, ψ.ofLp (x r) := by
  rfl

/-- Norm of a `t`-fold tensor power state is `‖ψ‖ ^ t`. -/
theorem norm_tensorPowerState {ι : Type*} [Fintype ι] (t : ℕ) (ψ : EuclideanSpace ℂ ι) :
    ‖tensorPowerState t ψ‖ = ‖ψ‖ ^ t := by
  have hsq : ‖tensorPowerState t ψ‖ ^ 2 = (‖ψ‖ ^ t) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← pow_mul, mul_comm t 2, pow_mul, EuclideanSpace.norm_sq_eq]
    have hprod : (∑ x : Fin t → ι, ‖(tensorPowerState t ψ).ofLp x‖ ^ 2) =
        ∑ x : Fin t → ι, ∏ r : Fin t, ‖ψ.ofLp (x r)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [tensorPowerState_apply, norm_prod, Finset.prod_pow]
    rw [hprod, ← Fintype.prod_sum (fun (_ : Fin t) (i : ι) => ‖ψ.ofLp i‖ ^ 2)]
    simp [Finset.prod_const]
  nlinarith [norm_nonneg (tensorPowerState t ψ), pow_nonneg (norm_nonneg ψ) t]

/-- The `t`-copy pure-state density matrix `|\psi\rangle\langle\psi|^{\otimes t}`. -/
noncomputable def tensorPowerPureState {ι : Type*} (t : ℕ)
    (ψ : EuclideanSpace ℂ ι) : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  Cslib.Quantum.pureState (tensorPowerState t ψ)

@[simp] theorem tensorPowerPureState_apply {ι : Type*} (t : ℕ)
    (ψ : EuclideanSpace ℂ ι) (x y : Fin t → ι) :
    tensorPowerPureState t ψ x y = ∏ r : Fin t, (ψ.ofLp (x r) * star (ψ.ofLp (y r))) := by
  simp only [tensorPowerPureState, Cslib.Quantum.pureState_apply, tensorPowerState_apply,
    star_prod, Finset.prod_mul_distrib]

/-- For a unit vector `ψ`, `|\psi\rangle\langle\psi|^{\otimes t}` is a density matrix. -/
theorem isDensityMatrix_tensorPowerPureState {ι : Type*} [Fintype ι] (t : ℕ)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    Cslib.Quantum.IsDensityMatrix (tensorPowerPureState t ψ) :=
  Cslib.Quantum.isDensityMatrix_pureState (by rw [norm_tensorPowerState, hψ, one_pow])

/-- The `t`-copy **random subset phase state ensemble density matrix** `\sigma` for system size `n`
and subset size `2^k`: uniform average over all `S ∈ \mathcal{S}_{2^k}` and all
`f : {0,1}^n → {0,1}` of `|\psi_{S, f}\rangle\langle\psi_{S, f}|^{\otimes t}`. -/
noncomputable def subsetPhaseEnsembleDensity (n k t : ℕ) :
    Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ :=
  ((Fintype.card (SubsetSet n (2 ^ k)) * Fintype.card ((Fin n → Bool) → Bool) : ℕ) : ℂ)⁻¹ •
    ∑ S : SubsetSet n (2 ^ k), ∑ f : (Fin n → Bool) → Bool,
      tensorPowerPureState t (subsetPhaseState S.1 f)

/-- Entrywise expansion of `subsetPhaseEnsembleDensity`. -/
theorem subsetPhaseEnsembleDensity_apply (n k t : ℕ) (x y : Fin t → Fin n → Bool) :
    subsetPhaseEnsembleDensity n k t x y =
      ((Fintype.card (SubsetSet n (2 ^ k)) * Fintype.card ((Fin n → Bool) → Bool) : ℕ) : ℂ)⁻¹ *
        ∑ S : SubsetSet n (2 ^ k), ∑ f : (Fin n → Bool) → Bool,
          tensorPowerPureState t (subsetPhaseState S.1 f) x y := by
  simp only [subsetPhaseEnsembleDensity, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-- Convex-mixture expansion of `subsetPhaseEnsembleDensity` over pairs `(S, f)`. -/
theorem subsetPhaseEnsembleDensity_eq_sum_prod (n k t : ℕ) :
    subsetPhaseEnsembleDensity n k t =
      ∑ p : SubsetSet n (2 ^ k) × ((Fin n → Bool) → Bool),
        (((Fintype.card (SubsetSet n (2 ^ k)) * Fintype.card ((Fin n → Bool) → Bool) : ℕ) :
          ℝ)⁻¹ : ℂ) • tensorPowerPureState t (subsetPhaseState p.1.1 p.2) := by
  unfold subsetPhaseEnsembleDensity
  rw [Fintype.sum_prod_type]
  simp only [← Finset.smul_sum, Complex.ofReal_natCast]

/-- A convex combination of density matrices is a density matrix. -/
theorem isDensityMatrix_sum_smul {ι α : Type*} [Fintype ι] (s : Finset α) (p : α → ℝ)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hsum : ∑ a ∈ s, p a = 1) (ρ : α → Matrix ι ι ℂ)
    (hρ : ∀ a ∈ s, Cslib.Quantum.IsDensityMatrix (ρ a)) :
    Cslib.Quantum.IsDensityMatrix (∑ a ∈ s, (p a : ℂ) • ρ a) := by
  refine ⟨?_, ?_⟩
  · have hpos : ∀ a ∈ s, ((p a : ℂ) • ρ a).PosSemidef := fun a ha =>
      (hρ a ha).posSemidef.smul (by exact_mod_cast hp a ha)
    classical
    revert hpos
    refine Finset.induction_on s ?_ ?_
    · intro _
      simp only [Finset.sum_empty]
      exact Matrix.PosSemidef.zero
    · intro a s ha ih hpos
      rw [Finset.sum_insert ha]
      exact (hpos a (Finset.mem_insert_self a s)).add
        (ih (fun b hb => hpos b (Finset.mem_insert_of_mem hb)))
  · rw [Matrix.trace_sum]
    calc
      ∑ a ∈ s, ((p a : ℂ) • ρ a).trace = ∑ a ∈ s, (p a : ℂ) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Matrix.trace_smul, smul_eq_mul, (hρ a ha).trace_eq_one, mul_one]
      _ = ((∑ a ∈ s, p a : ℝ) : ℂ) := by push_cast; rfl
      _ = 1 := by rw [hsum]; norm_num

/-- The normalized **Haar (uniform spherical) probability measure** on the unit sphere of
`Cslib.Quantum.Qubits n`, constructed as the normalized surface measure
`((volume).toSphere Set.univ)⁻¹ • (volume).toSphere` via `MeasureTheory.Measure.toSphere`. -/
noncomputable def haarStateMeasure (n : ℕ) :
    MeasureTheory.Measure (Metric.sphere (0 : Cslib.Quantum.Qubits n) 1) :=
  ((MeasureTheory.volume : MeasureTheory.Measure (Cslib.Quantum.Qubits n)).toSphere Set.univ)⁻¹ •
    (MeasureTheory.volume : MeasureTheory.Measure (Cslib.Quantum.Qubits n)).toSphere

/-- Evaluation of `haarStateMeasure` on a subset of the unit sphere. -/
theorem haarStateMeasure_apply (n : ℕ)
    (s : Set (Metric.sphere (0 : Cslib.Quantum.Qubits n) 1)) :
    haarStateMeasure n s =
      ((MeasureTheory.volume :
          MeasureTheory.Measure (Cslib.Quantum.Qubits n)).toSphere Set.univ)⁻¹ *
        (MeasureTheory.volume : MeasureTheory.Measure (Cslib.Quantum.Qubits n)).toSphere s := by
  simp only [haarStateMeasure, smul_apply, smul_eq_mul]

/-- The `t`-copy **Haar random state ensemble density matrix**
`\rho_{\mathrm{Haar}} = \int d\psi_{\mathrm{Haar}}\, |\psi\rangle\langle\psi|^{\otimes t}`. -/
noncomputable def haarEnsembleDensity (n t : ℕ) :
    Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ :=
  Matrix.of fun x y =>
    ∫ ψ : Metric.sphere (0 : Cslib.Quantum.Qubits n) 1,
      tensorPowerPureState t ψ.1 x y ∂(haarStateMeasure n)

/-- Entrywise integral formula for `haarEnsembleDensity`. -/
theorem haarEnsembleDensity_apply (n t : ℕ) (x y : Fin t → Fin n → Bool) :
    haarEnsembleDensity n t x y =
      ∫ ψ : Metric.sphere (0 : Cslib.Quantum.Qubits n) 1,
        tensorPowerPureState t ψ.1 x y ∂(haarStateMeasure n) := by
  rfl

/-- The **stochastic subset map** `\Phi_{t \leftarrow 2^k}[\tilde{\pi}](S')`
(Equation (2) of `arXiv:2411.03974`):
`\binom{2^k}{t}^{-1} \sum_{S \in \mathcal{S}_{2^k}, S' \subseteq S} \tilde{\pi}(S)`. -/
noncomputable def stochasticSubsetMap (n k t : ℕ) (π : PMF (SubsetSet n (2 ^ k)))
    (S' : SubsetSet n t) : ℝ≥0∞ :=
  ((Nat.choose (2 ^ k) t : ℝ≥0∞))⁻¹ *
    ∑ S : SubsetSet n (2 ^ k), if S'.1 ⊆ S.1 then π S else 0

/-- For `t ≤ 2^k`, `\Phi_{t \leftarrow 2^k}[\tilde{\pi}]` sums to `1` over `\mathcal{S}_t`,
making it a valid probability distribution (`PMF`). -/
theorem tsum_stochasticSubsetMap {n k t : ℕ} (ht : t ≤ 2 ^ k)
    (π : PMF (SubsetSet n (2 ^ k))) :
    ∑' S' : SubsetSet n t, stochasticSubsetMap n k t π S' = 1 := by
  classical
  rw [tsum_fintype]
  simp only [stochasticSubsetMap, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcount : ∀ S : SubsetSet n (2 ^ k),
      (∑ S' : SubsetSet n t, if S'.1 ⊆ S.1 then π S else 0) =
        (Nat.choose (2 ^ k) t : ℝ≥0∞) * π S := by
    intro S
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter fun S' : SubsetSet n t => S'.1 ⊆ S.1).card =
        (Finset.powersetCard t S.1).card := by
      refine Finset.card_bij (fun S' _ => S'.1) ?_ ?_ ?_
      · intro S' hS'
        exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hS').2, S'.2⟩
      · intro a _ b _ hab
        exact Subtype.ext hab
      · intro A hA
        rcases Finset.mem_powersetCard.mp hA with ⟨hsub, hcard⟩
        exact ⟨⟨A, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩, rfl⟩
    rw [hcard, Finset.card_powersetCard, S.2]
  simp_rw [hcount, ← Finset.mul_sum]
  have hch_ne : (Nat.choose (2 ^ k) t : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos ht).ne'
  have hch_top : (Nat.choose (2 ^ k) t : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← mul_assoc, ENNReal.inv_mul_cancel hch_ne hch_top, one_mul,
    ← tsum_fintype (L := SummationFilter.unconditional _), π.tsum_coe]

/-- `\Phi_{t \leftarrow 2^k}[\tilde{\pi}]` bundled as a `PMF` on `\mathcal{S}_t`. -/
noncomputable def stochasticSubsetPMF {n k t : ℕ} (ht : t ≤ 2 ^ k)
    (π : PMF (SubsetSet n (2 ^ k))) : PMF (SubsetSet n t) :=
  ⟨stochasticSubsetMap n k t π, by
    have h : HasSum (stochasticSubsetMap n k t π)
        (∑ S' : SubsetSet n t, stochasticSubsetMap n k t π S') := hasSum_fintype _
    have hsum : ∑ S' : SubsetSet n t, stochasticSubsetMap n k t π S' = 1 := by
      rw [← tsum_fintype (L := SummationFilter.unconditional _)]
      exact tsum_stochasticSubsetMap ht π
    rwa [hsum] at h⟩

theorem stochasticSubsetPMF_apply {n k t : ℕ} (ht : t ≤ 2 ^ k)
    (π : PMF (SubsetSet n (2 ^ k))) (S' : SubsetSet n t) :
    stochasticSubsetPMF ht π S' =
      ((Nat.choose (2 ^ k) t : ℝ≥0∞))⁻¹ *
        ∑ S : SubsetSet n (2 ^ k), if S'.1 ⊆ S.1 then π S else 0 := by
  rfl

/-! ### Multi-Controlled Gates (MCX and MCZ) and Layered Circuits -/

/-- The **signed `m`-controlled NOT gate** (`m`-MCX) on `m + 1` qubits: flips the last qubit
(wire `m`) if and only if the first `m` qubits equal `pat : Fin m → Bool`. For `m = 2` and
`pat = fun _ => true`, this is the Toffoli (CCX) gate. -/
noncomputable def signedMCXGate (m : ℕ) (pat : Fin m → Bool) : Cslib.Quantum.Gate (m + 1) :=
  Cslib.Quantum.Gate.ofInvolutive
    (fun x => Function.update x (Fin.last m)
      (x (Fin.last m) ^^ decide (∀ i : Fin m, x i.castSucc = pat i)))
    (by
      intro x
      funext j
      by_cases hj : j = Fin.last m
      · subst hj
        have hcond : (∀ i : Fin m,
            Function.update x (Fin.last m)
              (x (Fin.last m) ^^ decide (∀ i : Fin m, x i.castSucc = pat i)) i.castSucc = pat i) ↔
            (∀ i : Fin m, x i.castSucc = pat i) := by
          refine forall_congr' fun i => ?_
          rw [Function.update_of_ne (Fin.castSucc_ne_last i)]
        simp only [Function.update_self, hcond, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · simp [Function.update_of_ne hj])

/-- The **signed `m`-controlled Z gate** (`m`-MCZ) on `m` qubits: diagonal unitary multiplying
`|x\rangle` by `-1` if `x = pat` and by `+1` otherwise. -/
noncomputable def signedMCZGate (m : ℕ) (pat : Fin m → Bool) : Cslib.Quantum.Gate m :=
  ⟨Matrix.diagonal (fun x : Fin m → Bool => if x = pat then (-1 : ℂ) else 1), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    by_cases hyx : y = x
    · subst hyx
      rw [Finset.sum_eq_single y]
      · by_cases hp : y = pat <;> simp [hp]
      · intro z _ hzy; simp [Ne.symm hzy]
      · intro h; exact absurd (Finset.mem_univ y) h
    · rw [Finset.sum_eq_zero]
      · simp [hyx]
      · intro z _
        by_cases hyz : y = z
        · subst hyz; simp [Ne.symm hyx]
        · simp [hyz]⟩

@[simp] theorem signedMCZGate_apply (m : ℕ) (pat : Fin m → Bool) (y x : Fin m → Bool) :
    (signedMCZGate m pat : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) y x =
      if y = x then (if y = pat then -1 else 1) else 0 := by
  simp [signedMCZGate, Matrix.diagonal_apply]

/-- A **control condition** on `n` qubits with `m` distinct control wires and a target pattern
`pat : Fin m → Bool`. -/
@[ext] structure ControlCond (n m : ℕ) where
  /-- Distinct control wire indices in `Fin n`. -/
  wires : Fin m ↪ Fin n
  /-- Required Boolean values on the control wires. -/
  pat : Fin m → Bool

/-- Whether computational basis string `x` satisfies the control condition `c`. -/
def ControlCond.matches {n m : ℕ} (c : ControlCond n m) (x : Fin n → Bool) : Bool :=
  decide (∀ i : Fin m, x (c.wires i) = c.pat i)

theorem ControlCond.matches_eq_true_iff {n m : ℕ} (c : ControlCond n m) (x : Fin n → Bool) :
    c.matches x = true ↔ ∀ i : Fin m, x (c.wires i) = c.pat i := by
  simp [ControlCond.matches]

/-- The `t × M` binary **activation matrix** `X` over `\mathbb{F}_2 = \mathrm{ZMod}\, 2` whose
`(p, q)` entry is `1` iff basis string `xs p` satisfies control condition `cs q`. -/
def activationMatrix {n m t M : ℕ} (xs : Fin t → Fin n → Bool)
    (cs : Fin M → ControlCond n m) : Matrix (Fin t) (Fin M) (ZMod 2) :=
  Matrix.of fun p q => if (cs q).matches (xs p) then 1 else 0

@[simp] theorem activationMatrix_apply {n m t M : ℕ} (xs : Fin t → Fin n → Bool)
    (cs : Fin M → ControlCond n m) (p : Fin t) (q : Fin M) :
    activationMatrix xs cs p q = if (cs q).matches (xs p) then 1 else 0 := by
  rfl

/-- Extending a control embedding `Fin m ↪ Fin n` by a disjoint target qubit `target : Fin n` to
an embedding `Fin (m + 1) ↪ Fin n`. -/
def ControlCond.extendWithTarget {n m : ℕ} (c : ControlCond n m) (target : Fin n)
    (ht : ∀ i : Fin m, c.wires i ≠ target) : Fin (m + 1) ↪ Fin n :=
  ⟨Fin.snoc (α := fun _ => Fin n) c.wires target, by
    intro a b hab
    revert hab
    refine Fin.lastCases ?_ (fun i => ?_) a
    · refine Fin.lastCases ?_ (fun j => ?_) b
      · intro _; rfl
      · intro hab
        rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd hab.symm (ht j)
    · refine Fin.lastCases ?_ (fun j => ?_) b
      · intro hab
        rw [Fin.snoc_castSucc, Fin.snoc_last] at hab
        exact absurd hab (ht i)
      · intro hab
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (c.wires.injective hab)⟩

/-- Placed signed `m`-MCX gate on `n` qubits with control condition `c` and disjoint `target`. -/
noncomputable def placedMCX {n m : ℕ} (c : ControlCond n m) (target : Fin n)
    (ht : ∀ i : Fin m, c.wires i ≠ target) : Cslib.Quantum.PlacedGate n :=
  ⟨m + 1, signedMCXGate m c.pat, c.extendWithTarget target ht⟩

@[simp] theorem placedMCX_arity {n m : ℕ} (c : ControlCond n m) (target : Fin n)
    (ht : ∀ i : Fin m, c.wires i ≠ target) : (placedMCX c target ht).arity = m + 1 := by
  rfl

/-- Placed signed `m`-MCZ gate on `n` qubits with control condition `c`. -/
noncomputable def placedMCZ {n m : ℕ} (c : ControlCond n m) : Cslib.Quantum.PlacedGate n :=
  ⟨m, signedMCZGate m c.pat, c.wires⟩

@[simp] theorem placedMCZ_arity {n m : ℕ} (c : ControlCond n m) :
    (placedMCZ c).arity = m := by
  rfl

/-- Exact basis-state action of `placedMCX`: flips `target` iff `c.matches x`. -/
theorem placedMCX_eval_ket {n m : ℕ} (c : ControlCond n m) (target : Fin n)
    (ht : ∀ i : Fin m, c.wires i ≠ target) (x : Fin n → Bool) :
    (placedMCX c target ht).eval (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (Function.update x target (x target ^^ c.matches x)) := by
  unfold placedMCX signedMCXGate Cslib.Quantum.Gate.ofInvolutive
  rw [Cslib.Quantum.PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  have hlast : c.extendWithTarget target ht (Fin.last m) = target := by
    change Fin.snoc (α := fun _ => Fin n) c.wires target (Fin.last m) = target
    exact Fin.snoc_last _ _
  have hcast : ∀ i : Fin m, c.extendWithTarget target ht i.castSucc = c.wires i := fun i => by
    change Fin.snoc (α := fun _ => Fin n) c.wires target i.castSucc = c.wires i
    exact Fin.snoc_castSucc _ _ _
  by_cases hj : ∃ a : Fin (m + 1), c.extendWithTarget target ht a = j
  · rcases hj with ⟨a, rfl⟩
    rw [Cslib.Quantum.splitEquiv_symm_apply_wire]
    change Function.update (x ∘ c.extendWithTarget target ht) (Fin.last m)
      ((x ∘ c.extendWithTarget target ht) (Fin.last m) ^^
        decide (∀ i : Fin m, (x ∘ c.extendWithTarget target ht) i.castSucc = c.pat i)) a =
      Function.update x target (x target ^^ c.matches x) (c.extendWithTarget target ht a)
    refine Fin.lastCases ?_ (fun i => ?_) a
    · simp only [Function.update_self, Function.comp_apply, hlast, hcast, ControlCond.matches]
    · simp only [Function.update_of_ne (Fin.castSucc_ne_last i), Function.comp_apply, hcast,
        Function.update_of_ne (ht i)]
  · rw [Cslib.Quantum.splitEquiv_symm_apply_of_not _ _ _ j hj]
    have hj_ne : j ≠ target := by
      intro heq
      apply hj
      exact ⟨Fin.last m, by rw [hlast, heq]⟩
    simp [Cslib.Quantum.splitEquiv_apply_snd, Function.update_of_ne hj_ne]

/-- Exact basis-state action of `placedMCZ`: multiplies `|x\rangle` by `(-1)^{c.matches x}`. -/
theorem placedMCZ_eval_ket {n m : ℕ} (c : ControlCond n m) (x : Fin n → Bool) :
    (placedMCZ c).eval (Cslib.Quantum.ket x) =
      boolSign (c.matches x) • Cslib.Quantum.ket x := by
  ext y
  rw [Cslib.Quantum.PlacedGate.eval_ket_apply, placedMCZ, Cslib.Quantum.PlacedGate.matrix_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply, signedMCZGate_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, mul_one, ControlCond.matches, boolSign]
    have heq : (y ∘ c.wires = c.pat) ↔ (∀ i : Fin m, y (c.wires i) = c.pat i) := funext_iff
    by_cases h : ∀ i : Fin m, y (c.wires i) = c.pat i
    · simp [heq.mpr h, h]
    · simp [mt heq.mp h, h]
  · simp only [hyx, ↓reduceIte, mul_zero]
    split_ifs with hoff hcomp
    · exfalso
      apply hyx
      funext j
      by_cases hj : ∃ i : Fin m, c.wires i = j
      · rcases hj with ⟨i, rfl⟩
        exact congrFun hcomp i
      · exact hoff j hj
    · exfalso
      apply hyx
      funext j
      by_cases hj : ∃ i : Fin m, c.wires i = j
      · rcases hj with ⟨i, rfl⟩
        exact congrFun hcomp i
      · exact hoff j hj
    · rfl
    · rfl

/-- The wire set touched by a placed gate. -/
def placedGateWires {n : ℕ} (g : Cslib.Quantum.PlacedGate n) : Finset (Fin n) :=
  Finset.univ.image g.wires

theorem mem_placedGateWires_placedMCX {n m : ℕ} (c : ControlCond n m) (target : Fin n)
    (ht : ∀ i : Fin m, c.wires i ≠ target) (q : Fin n) :
    q ∈ placedGateWires (placedMCX c target ht) ↔ (∃ i : Fin m, c.wires i = q) ∨ q = target := by
  have hlast : c.extendWithTarget target ht (Fin.last m) = target := by
    change Fin.snoc (α := fun _ => Fin n) c.wires target (Fin.last m) = target
    exact Fin.snoc_last _ _
  have hcast : ∀ i : Fin m, c.extendWithTarget target ht i.castSucc = c.wires i := fun i => by
    change Fin.snoc (α := fun _ => Fin n) c.wires target i.castSucc = c.wires i
    exact Fin.snoc_castSucc _ _ _
  simp only [placedGateWires, placedMCX, Finset.mem_image]
  constructor
  · rintro ⟨a, _, rfl⟩
    refine Fin.lastCases ?_ (fun i => ?_) a
    · right; exact hlast
    · left; exact ⟨i, (hcast i).symm⟩
  · rintro (⟨i, rfl⟩ | rfl)
    · exact ⟨i.castSucc, Finset.mem_univ _, hcast i⟩
    · exact ⟨Fin.last m, Finset.mem_univ _, hlast⟩

theorem mem_placedGateWires_placedMCZ {n m : ℕ} (c : ControlCond n m) (q : Fin n) :
    q ∈ placedGateWires (placedMCZ c) ↔ ∃ i : Fin m, c.wires i = q := by
  simp only [placedGateWires, placedMCZ, Finset.mem_image]
  exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, Finset.mem_univ _, hi⟩⟩

/-- A **parallel layer** on `n` qubits: a list of placed gates acting on pairwise disjoint wire
sets, so all gates in the layer can execute simultaneously in depth `1`. -/
structure DisjointLayer (n : ℕ) where
  /-- Gates in this parallel layer. -/
  gates : List (Cslib.Quantum.PlacedGate n)
  /-- All gates in the layer act on pairwise disjoint qubit sets. -/
  pairwise_disjoint : gates.Pairwise fun g₁ g₂ =>
    Disjoint (placedGateWires g₁) (placedGateWires g₂)

/-- A **layered quantum circuit** on `n` qubits: a sequence of parallel disjoint layers. -/
abbrev LayeredCircuit (n : ℕ) := List (DisjointLayer n)

/-- Parallel gate depth of a layered circuit (number of layers). -/
def LayeredCircuit.depth {n : ℕ} (C : LayeredCircuit n) : ℕ :=
  C.length

theorem LayeredCircuit.depth_eq_length {n : ℕ} (C : LayeredCircuit n) :
    C.depth = C.length := by
  rfl

@[simp] theorem LayeredCircuit.depth_nil (n : ℕ) :
    LayeredCircuit.depth ([] : LayeredCircuit n) = 0 := by
  rfl

@[simp] theorem LayeredCircuit.depth_cons {n : ℕ} (L : DisjointLayer n) (C : LayeredCircuit n) :
    LayeredCircuit.depth (L :: C) = C.depth + 1 := by
  rfl

@[simp] theorem LayeredCircuit.depth_append {n : ℕ} (C D : LayeredCircuit n) :
    LayeredCircuit.depth (C ++ D) = C.depth + D.depth := by
  exact List.length_append

/-- Flattening a layered circuit into a `Cslib.Quantum.Circuit n`. -/
def LayeredCircuit.toCircuit {n : ℕ} (C : LayeredCircuit n) : Cslib.Quantum.Circuit n :=
  C.flatMap DisjointLayer.gates

theorem LayeredCircuit.toCircuit_eq_flatMap {n : ℕ} (C : LayeredCircuit n) :
    C.toCircuit = C.flatMap DisjointLayer.gates := by
  rfl

@[simp] theorem LayeredCircuit.toCircuit_nil (n : ℕ) :
    LayeredCircuit.toCircuit ([] : LayeredCircuit n) = [] := by
  rfl

@[simp] theorem LayeredCircuit.toCircuit_cons {n : ℕ} (L : DisjointLayer n)
    (C : LayeredCircuit n) :
    LayeredCircuit.toCircuit (L :: C) = L.gates ++ C.toCircuit := by
  rfl

@[simp] theorem LayeredCircuit.toCircuit_append {n : ℕ} (C D : LayeredCircuit n) :
    LayeredCircuit.toCircuit (C ++ D) = C.toCircuit ++ D.toCircuit := by
  exact List.flatMap_append

/-- Total number of multi-controlled gates in a layered circuit. -/
def LayeredCircuit.gateCount {n : ℕ} (C : LayeredCircuit n) : ℕ :=
  C.toCircuit.length

theorem LayeredCircuit.gateCount_eq_length {n : ℕ} (C : LayeredCircuit n) :
    C.gateCount = C.toCircuit.length := by
  rfl

@[simp] theorem LayeredCircuit.gateCount_nil (n : ℕ) :
    LayeredCircuit.gateCount ([] : LayeredCircuit n) = 0 := by
  rfl

@[simp] theorem LayeredCircuit.gateCount_append {n : ℕ} (C D : LayeredCircuit n) :
    LayeredCircuit.gateCount (C ++ D) = C.gateCount + D.gateCount := by
  simp [LayeredCircuit.gateCount]

/-- CCX-decomposed depth of a layered circuit, where each gate of arity `a` decomposes into
`max 1 (a - 2)` sequential CCX layers (Barenco et al. 1995: an `m`-MCX of arity `m + 1` has
CCX depth `O(m)`, and a CCX gate of arity `3` has depth `1`). -/
def LayeredCircuit.ccxDepth {n : ℕ} (C : LayeredCircuit n) : ℕ :=
  (C.map fun L => (L.gates.map fun g => max 1 (g.arity - 2)).foldr max 0).sum

theorem LayeredCircuit.ccxDepth_eq_sum {n : ℕ} (C : LayeredCircuit n) :
    C.ccxDepth = (C.map fun L => (L.gates.map fun g => max 1 (g.arity - 2)).foldr max 0).sum := by
  rfl

@[simp] theorem LayeredCircuit.ccxDepth_nil (n : ℕ) :
    LayeredCircuit.ccxDepth ([] : LayeredCircuit n) = 0 := by
  rfl

@[simp] theorem LayeredCircuit.ccxDepth_cons {n : ℕ} (L : DisjointLayer n) (C : LayeredCircuit n) :
    LayeredCircuit.ccxDepth (L :: C) =
      (L.gates.map fun g => max 1 (g.arity - 2)).foldr max 0 + C.ccxDepth := by
  rfl

@[simp] theorem LayeredCircuit.ccxDepth_append {n : ℕ} (C D : LayeredCircuit n) :
    LayeredCircuit.ccxDepth (C ++ D) = C.ccxDepth + D.ccxDepth := by
  simp [LayeredCircuit.ccxDepth]

/-- CCX-decomposed gate count of a layered circuit, where each gate of arity `a` uses
`max 1 (a - 2)` elementary CCX gates. -/
def LayeredCircuit.ccxGateCount {n : ℕ} (C : LayeredCircuit n) : ℕ :=
  (C.toCircuit.map fun g => max 1 (g.arity - 2)).sum

theorem LayeredCircuit.ccxGateCount_eq_sum {n : ℕ} (C : LayeredCircuit n) :
    C.ccxGateCount = (C.toCircuit.map fun g => max 1 (g.arity - 2)).sum := by
  rfl

@[simp] theorem LayeredCircuit.ccxGateCount_nil (n : ℕ) :
    LayeredCircuit.ccxGateCount ([] : LayeredCircuit n) = 0 := by
  rfl

@[simp] theorem LayeredCircuit.ccxGateCount_append {n : ℕ} (C D : LayeredCircuit n) :
    LayeredCircuit.ccxGateCount (C ++ D) = C.ccxGateCount + D.ccxGateCount := by
  simp [LayeredCircuit.ccxGateCount]

/-- The initial subset `{0,1}^k × {0}^{n-k} ⊆ {0,1}^n`. -/
def initialSubset (n k : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => ∀ j : Fin n, k ≤ j.val → x j = false

theorem mem_initialSubset_iff {n k : ℕ} (x : Fin n → Bool) :
    x ∈ initialSubset n k ↔ ∀ j : Fin n, k ≤ j.val → x j = false := by
  simp [initialSubset]

/-- Cardinality of `initialSubset n k` is `2^k` when `k ≤ n`. -/
theorem card_initialSubset {n k : ℕ} (hk : k ≤ n) :
    (initialSubset n k).card = 2 ^ k := by
  have heq : (initialSubset n k).card = Fintype.card (Fin k → Bool) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x i => x.1 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
        invFun := fun y =>
          ⟨fun j => if h : j.val < k then y ⟨j.val, h⟩ else false,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => by
              simp [Nat.not_lt.mpr hj]⟩⟩
        left_inv := fun x => by
          apply Subtype.ext
          funext j
          by_cases h : j.val < k
          · simp [h]
          · simp [h, (Finset.mem_filter.mp x.2).2 j (Nat.le_of_not_lt h)]
        right_inv := fun y => by
          funext i
          simp [i.isLt] }
  rw [heq, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The initial quantum state `|+\rangle^{\otimes k} |0\rangle^{\otimes (n-k)}`, equal to the
uniform superposition over `initialSubset n k`. -/
noncomputable def initialSubsetState (n k : ℕ) : Cslib.Quantum.Qubits n :=
  subsetPhaseState (initialSubset n k) (fun _ => false)

theorem initialSubsetState_eq (n k : ℕ) :
    initialSubsetState n k = subsetPhaseState (initialSubset n k) (fun _ => false) := by
  rfl

/-- Conversion between `Bool` and `ZMod 2`. -/
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

@[simp] theorem boolToZMod2_false : boolToZMod2 false = 0 := by rfl
@[simp] theorem boolToZMod2_true : boolToZMod2 true = 1 := by rfl

/-- Conversion from `ZMod 2` to `Bool`. -/
def zmod2ToBool (z : ZMod 2) : Bool :=
  decide (z = 1)

@[simp] theorem zmod2ToBool_zero : zmod2ToBool 0 = false := by decide
@[simp] theorem zmod2ToBool_one : zmod2ToBool 1 = true := by decide

@[simp] theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> simp [boolToZMod2, zmod2ToBool]

@[simp] theorem boolToZMod2_zmod2ToBool (z : ZMod 2) : boolToZMod2 (zmod2ToBool z) = z := by
  fin_cases z
  · change boolToZMod2 (zmod2ToBool 0) = 0; simp [boolToZMod2, zmod2ToBool]
  · change boolToZMod2 (zmod2ToBool 1) = 1; simp [boolToZMod2, zmod2ToBool]

@[simp] theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (a ^^ b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b
  · simp [boolToZMod2]
  · simp [boolToZMod2]
  · simp [boolToZMod2]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [boolToZMod2, h11]

@[simp] theorem zmod2ToBool_add (a b : ZMod 2) :
    zmod2ToBool (a + b) = (zmod2ToBool a ^^ zmod2ToBool b) := by
  fin_cases a <;> fin_cases b
  · change zmod2ToBool (0 + 0) = (zmod2ToBool 0 ^^ zmod2ToBool 0); simp [zmod2ToBool]
  · change zmod2ToBool (0 + 1) = (zmod2ToBool 0 ^^ zmod2ToBool 1); simp [zmod2ToBool]
  · change zmod2ToBool (1 + 0) = (zmod2ToBool 1 ^^ zmod2ToBool 0); simp [zmod2ToBool]
  · change zmod2ToBool (1 + 1) = (zmod2ToBool 1 ^^ zmod2ToBool 1)
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h11, zmod2ToBool]

/-- Equivalence between `Bool` and `ZMod 2`. -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun := boolToZMod2
  invFun := zmod2ToBool
  left_inv := zmod2ToBool_boolToZMod2
  right_inv := boolToZMod2_zmod2ToBool

/-- Equivalence between `Fin n → Bool` and `Fin n → ZMod 2`. -/
def bitStringEquivZMod2 (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  Equiv.arrowCongr (Equiv.refl (Fin n)) boolEquivZMod2

end Papers.arxiv_2411_03974

end
