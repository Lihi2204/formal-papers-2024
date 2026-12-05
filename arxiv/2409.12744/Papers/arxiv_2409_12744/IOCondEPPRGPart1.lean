module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Zhenjian Lu, Mikito
   Nanashima, "Optimal Coding for Randomized Kolmogorov Complexity and Its Applications",
   arXiv:2409.12744, https://arxiv.org/abs/2409.12744. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Probabilistic.LinearHash
public import CslibFrontier.Computability.Probabilistic.Sampling
public import CslibFrontier.Crypto.Computational.OneWay.CondEPPRG
public import Papers.arxiv_2409_12744.IOPRG
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Primitives.PRG.NextBit
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT

/-!
# Infinitely-Often Conditional Entropy-Preserving PRGs (Part 1)

This module defines infinitely-often conditional entropy-preserving pseudorandom generators
(`IOCondEPPRG`) and adapts Part 1 of `CslibFrontier.Crypto.Computational.OneWay.CondEPPRG`
from one-way functions (`OneWay`) to infinitely-often one-way functions (`IOOneWayAt`), reusing
the public regularity-bucket and leftover-hash primitives from `CondEPPRG` and the
infinitely-often normalization/negligibility lemmas from `IOPRG.lean`.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.BitString Filter
  Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Definition of infinitely-often conditional entropy-preserving PRG -/

/-- Infinitely-often `(μ, γ)`-conditional entropy-preserving pseudorandom generator on an
infinite set `I ⊆ ℕ` with entropy-loss constant `α`. -/
@[expose] def IOCondEPPRG (G : List Bool → List Bool) (I : Set ℕ) (μ : ℕ → ℝ)
    (γ α : ℕ) : Prop :=
  I.Infinite ∧
  ComputableInPolyTime G encBits encBits ∧
  (∀ z : List Bool, (G z).length = z.length + γ * Nat.log 2 z.length) ∧
  ∃ (E : ∀ n, Finset (BitString n)) (hE : ∀ n, (E n).Nonempty),
    (∀ adversary : Distinguisher, IsPPT encBool adversary →
      ∀ᶠ n : ℕ in atTop, n ∈ I →
        (Game.advantage
          ((((PMF.uniformOfFinset (E n) (hE n)).map List.ofFn).map G).bind
            fun y => ProbComp.eval (adversary n y))
          ((BitString.uniformList (n + γ * Nat.log 2 n)).bind
            fun y => ProbComp.eval (adversary n y)) : ℝ) ≤ μ n) ∧
    (∀ᶠ n : ℕ in atTop, n ∈ I →
      (n : ℝ) - (α : ℝ) * (Nat.log 2 n : ℝ) ≤
        PMF.entropy ((PMF.uniformOfFinset (E n) (hE n)).map fun x =>
          BitString.ofList (n + γ * Nat.log 2 n) (G (List.ofFn x))))

/-! ### Shared arithmetic, uniform expectations, and regularity gap on `I` -/

theorem ioUniformOfFintype_bitString_toReal (k : ℕ) (x : BitString k) :
    (PMF.uniformOfFintype (BitString k) x).toReal = ((2 : ℝ) ^ k)⁻¹ := by
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

theorem ioSum_uniformOfFinset_le_mul_uniformOfFintype {n : ℕ}
    (S : Finset (BitString n)) (hS : S.Nonempty) (hdense : 2 ^ n ≤ (n + 1) * S.card)
    (G : BitString n → ℝ) (hG : ∀ x, 0 ≤ G x) :
    ∑ x : BitString n, (PMF.uniformOfFinset S hS x).toReal * G x ≤
      (n + 1 : ℝ) * ∑ x : BitString n, (PMF.uniformOfFintype (BitString n) x).toReal * G x := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hG x)
    rw [PMF.uniformOfFinset_apply, ioUniformOfFintype_bitString_toReal]
    split_ifs
    · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_eq_one_div, inv_eq_one_div, mul_one_div,
        div_le_div_iff₀ (Nat.cast_pos.mpr hS.card_pos) (by positivity)]
      have : (2 : ℝ) ^ n ≤ (n + 1 : ℝ) * S.card := by exact_mod_cast hdense
      linarith
    · rw [ENNReal.toReal_zero]; positivity

private noncomputable def ioTrivialInverter : Inverter := fun k _ => BitString.sampleList k

private theorem isPPT_ioTrivialInverter : IsPPT encBits ioTrivialInverter :=
  (ComputableInPolyTime.fst encUnary encBits).sampleList

theorem ioUniformOfFintype_bool_toReal (b : Bool) :
    (PMF.uniformOfFintype Bool b).toReal = 1 / 2 := by
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, one_div]

/-- Finite bitstring view `BitString k → BitString (imgLen k)` of a length-preserving map `g`. -/
noncomputable abbrev ioFiniteFn (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (k : ℕ) : BitString k → BitString (imgLen k) :=
  fun x => ofList (imgLen k) (g (List.ofFn x))

theorem ioFiniteFn_ofFn {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (himgLen : ∀ x, (g x).length = imgLen x.length) {k : ℕ} (x : BitString k) :
    List.ofFn (ioFiniteFn g imgLen k x) = g (List.ofFn x) :=
  ofFn_ofList (by simp only [himgLen, List.length_ofFn])

private theorem ioTrivialInverter_succ_ge {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (himgLen : ∀ x, (g x).length = imgLen x.length) (k : ℕ) (r : Fin (k + 1))
    (hdense : 2 ^ k ≤ (k + 1) * (regularityBucket (ioFiniteFn g imgLen k) r).card) :
    ((2 : ℝ) ^ r.val) / ((k + 1 : ℝ) * (2 : ℝ) ^ k) ≤
      (Game.succProbability (ProbComp.eval (inversionGame g ioTrivialInverter k)) : ℝ) := by
  classical
  let f := ioFiniteFn g imgLen k
  let S := regularityBucket f r
  have hfeq (x x' : BitString k) : (g (List.ofFn x') == g (List.ofFn x)) = decide (f x' = f x) := by
    rw [beq_eq_decide]
    refine decide_eq_decide.mpr ⟨fun h => by simp only [f, ioFiniteFn, h], fun h => ?_⟩
    simpa only [f, ioFiniteFn_ofFn himgLen] using congrArg List.ofFn h
  have heval : (Game.succProbability (ProbComp.eval (inversionGame g ioTrivialInverter k)) : ℝ) =
      ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ *
        ∑ x : BitString k, (Nat.card {x' : BitString k // f x' = f x} : ℝ) := by
    rw [Game.coe_succProbability]
    simp only [pmf_norm, inversionGame, inversionExperiment, ioTrivialInverter,
      BitString.eval_sampleList, BitString.uniformList, bind_apply_toReal, PMF.pure_apply,
      ioUniformOfFintype_bitString_toReal, hfeq, ← Finset.mul_sum, mul_assoc]
    congr 2; refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, apply_ite ENNReal.toReal,
      ENNReal.toReal_one, ENNReal.toReal_zero, eq_comm (a := true), decide_eq_true_eq,
      Finset.sum_boole]
  have hsum : (S.card : ℝ) * (2 : ℝ) ^ r.val ≤
      ∑ x : BitString k, (Nat.card {x' : BitString k // f x' = f x} : ℝ) := by
    calc (S.card : ℝ) * (2 : ℝ) ^ r.val
        = ∑ _x ∈ S, (2 : ℝ) ^ r.val := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, (Nat.card {x' : BitString k // f x' = f x} : ℝ) :=
          Finset.sum_le_sum fun x hx => by
            exact_mod_cast (card_fiber_of_mem_regularityBucket f r hx).1
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ =>
          Nat.cast_nonneg _
  have hdense_r : (2 : ℝ) ^ k ≤ (k + 1 : ℝ) * S.card := by exact_mod_cast hdense
  have hstep : (2 : ℝ) ^ r.val / ((k + 1 : ℝ) * (2 : ℝ) ^ k) ≤
      (2 : ℝ) ^ r.val * S.card / ((2 : ℝ) ^ k * (2 : ℝ) ^ k) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ r.val * (2 : ℝ) ^ k by positivity]
  rw [heval]
  refine (hstep.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hsum (by positivity))

theorem ioTwo_pow_mul_log_le_pow (A : ℕ) {k : ℕ} (hk : 0 < k) :
    2 ^ (A * Nat.log 2 k) ≤ k ^ A := by
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hk.ne') A

/-- Regularity gap on `I : Set ℕ` for an `IOOneWayAt g I` function. -/
theorem ioEventually_regularity_gap {g : List Bool → List Bool} {I : Set ℕ}
    (hg : IOOneWayAt g I) {imgLen : ℕ → ℕ}
    (himgLen : ∀ x, (g x).length = imgLen x.length) (r : ∀ k, Fin (k + 1))
    (hdense : ∀ k, 2 ^ k ≤ (k + 1) *
      (regularityBucket (fun x : BitString k => ofList (imgLen k) (g (List.ofFn x))) (r k)).card)
    (D : ℕ) :
    ∀ᶠ k : ℕ in atTop, k ∈ I → (r k).val + D * Nat.log 2 k ≤ k := by
  have hneg := (hg.hard ioTrivialInverter isPPT_ioTrivialInverter).eventually_le_inv_polynomial
    (p := fun k => (k + 1) ^ (D + 1)) (by fun_prop) (fun k => by positivity)
  filter_upwards [hneg, eventually_ge_atTop 2] with k hk hk2 hkI
  have hk' : (Game.succProbability (ProbComp.eval (inversionGame g ioTrivialInverter k)) : ℝ) ≤
      1 / ((k + 1 : ℝ) ^ (D + 1)) := by
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hk hkI
  have hcomb : ((2 : ℝ) ^ (r k).val) / ((k + 1 : ℝ) * (2 : ℝ) ^ k) ≤
      1 / ((k + 1 : ℝ) ^ (D + 1)) :=
    (ioTrivialInverter_succ_ge himgLen k (r k) (hdense k)).trans hk'
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ', mul_left_comm] at hcomb
  have hle : (2 : ℝ) ^ (r k).val * (k + 1 : ℝ) ^ D ≤ (2 : ℝ) ^ k :=
    le_of_mul_le_mul_left hcomb (by positivity)
  have hpow_nat : 2 ^ ((r k).val + D * Nat.log 2 k) ≤ 2 ^ k := by
    rw [pow_add]
    exact le_trans (Nat.mul_le_mul_left _
      ((ioTwo_pow_mul_log_le_pow D (by omega)).trans (Nat.pow_le_pow_left (by omega : k ≤
        k + 1) D)))
      (by exact_mod_cast hle)
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hpow_nat

/-! ### Generator parameters and deterministic construction -/

/-- Bit width `log₂ k + 1` of the regularity-index register for core block length `k`. -/
@[expose] def ioRegWidth (k : ℕ) : ℕ := Nat.log 2 k + 1

/-- Semantic equation for `ioRegWidth`. -/
theorem ioRegWidth_eq (k : ℕ) : ioRegWidth k = Nat.log 2 k + 1 := rfl

theorem ioLt_two_pow_regWidth {k r : ℕ} (hr : r ≤ k) : r < 2 ^ ioRegWidth k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp only [ioRegWidth, Nat.log_zero_right, zero_add, pow_one]; omega
  · exact lt_of_le_of_lt hr (Nat.lt_pow_succ_log_self Nat.one_lt_two k)

/-- Upper bound on the excess coin budget parameter `m_max(d, γ_core, k)`. -/
@[expose] def ioMMax (d γ_core k : ℕ) : ℕ :=
  2 * (d * Nat.log 2 k) + γ_core * Nat.log 2 k + Nat.log 2 k + 1

/-- Semantic equation for `ioMMax`. -/
theorem ioMMax_eq (d γ_core k : ℕ) :
    ioMMax d γ_core k = 2 * (d * Nat.log 2 k) + γ_core * Nat.log 2 k + Nat.log 2 k + 1 := rfl

/-- Number of rows `k + ioMMax d γ_core k` in the second hash matrix `h₂`. -/
@[expose] def ioH2Rows (d γ_core k : ℕ) : ℕ := k + ioMMax d γ_core k

/-- Semantic equation for `ioH2Rows`. -/
theorem ioH2Rows_eq (d γ_core k : ℕ) : ioH2Rows d γ_core k = k + ioMMax d γ_core k := rfl

/-- Core seed length consumed by the regularity register, preimage `x`, and hashes `h₁, h₂`. -/
@[expose] def ioCoreSeedLen (imgLen : ℕ → ℕ) (d γ_core k : ℕ) : ℕ :=
  ioRegWidth k + k + k * imgLen k + ioH2Rows d γ_core k * k

/-- Semantic equation for `ioCoreSeedLen`. -/
theorem ioCoreSeedLen_eq (imgLen : ℕ → ℕ) (d γ_core k : ℕ) :
    ioCoreSeedLen imgLen d γ_core k =
      ioRegWidth k + k + k * imgLen k + ioH2Rows d γ_core k * k := rfl

/-- Actual excess output bits `m_actual(d, γ, k, n)` appended beyond the LHL prefix. -/
@[expose] def ioMActual (d γ k n : ℕ) : ℕ :=
  2 * (d * Nat.log 2 k) + Nat.log 2 k + 1 + γ * Nat.log 2 n

/-- Semantic equation for `ioMActual`. -/
theorem ioMActual_eq (d γ k n : ℕ) :
    ioMActual d γ k n = 2 * (d * Nat.log 2 k) + Nat.log 2 k + 1 + γ * Nat.log 2 n := rfl

/-- Output hash length `l₂(d, k, r)` of the second hash matrix `h₂` before adding `m_actual`. -/
@[expose] def ioL2Val (d k r : ℕ) : ℕ := min (r - d * Nat.log 2 k) (k - 2 * (d * Nat.log 2 k))

/-- Output hash length `l₁(d, k, r)` of the first hash matrix `h₁` applied to `g(x)`. -/
@[expose] def ioL1Val (d k r : ℕ) : ℕ := (k - 2 * (d * Nat.log 2 k)) - ioL2Val d k r

/-- Prefix length `n - (2 * d * log₂ k + log₂ k + 1)` that is close to uniform by LHL. -/
@[expose] def ioLhlPrefixLen (d k n : ℕ) : ℕ := n - (2 * (d * Nat.log 2 k) + Nat.log 2 k + 1)

/-- Semantic equation for `ioLhlPrefixLen`. -/
theorem ioLhlPrefixLen_eq (d k n : ℕ) :
    ioLhlPrefixLen d k n = n - (2 * (d * Nat.log 2 k) + Nat.log 2 k + 1) := rfl

theorem ioL1Val_add_ioL2Val (d k r : ℕ) :
    ioL1Val d k r + ioL2Val d k r = k - 2 * (d * Nat.log 2 k) := by
  unfold ioL1Val ioL2Val; omega
theorem ioL1Val_le (d k r : ℕ) : ioL1Val d k r ≤ k := by unfold ioL1Val; omega
theorem ioL2Val_le (d k r : ℕ) : ioL2Val d k r ≤ k := by unfold ioL2Val; omega
theorem ioL2Val_eq_of_gap {d k r : ℕ} (hgap : r + d * Nat.log 2 k ≤ k) :
    ioL2Val d k r = r - d * Nat.log 2 k := by unfold ioL2Val; omega
theorem ioL1Val_add_le_of_gap {d k r : ℕ} (hgap : r + d * Nat.log 2 k ≤ k) :
    ioL1Val d k r + d * Nat.log 2 k ≤ k - r := by
  have hsum := ioL1Val_add_ioL2Val d k r; have hl2 := ioL2Val_eq_of_gap hgap; omega
theorem ioMActual_le_ioMMax {d γ γ_core k n : ℕ}
    (hlog : γ * Nat.log 2 n ≤ γ_core * Nat.log 2 k) :
    ioMActual d γ k n ≤ ioMMax d γ_core k := by unfold ioMActual ioMMax; omega
theorem ioLhlPrefixLen_add_ioMActual {d γ k n : ℕ}
    (hle : 2 * (d * Nat.log 2 k) + Nat.log 2 k + 1 ≤ n) :
    ioLhlPrefixLen d k n + ioMActual d γ k n = n + γ * Nat.log 2 n := by
  unfold ioLhlPrefixLen ioMActual; omega
theorem ioCoreSeedLen_ge_succ (imgLen : ℕ → ℕ) (d γ_core k : ℕ) :
    k + 1 ≤ ioCoreSeedLen imgLen d γ_core k := by unfold ioCoreSeedLen ioRegWidth; omega

theorem strictMono_ioCoreSeedLen {imgLen : ℕ → ℕ} (hmono : Monotone imgLen)
    (d γ_core : ℕ) : StrictMono (ioCoreSeedLen imgLen d γ_core) := by
  intro a b hab
  have hlog : Nat.log 2 a ≤ Nat.log 2 b := Nat.log_mono_right hab.le
  have hrw : ioRegWidth a ≤ ioRegWidth b := by unfold ioRegWidth; omega
  have hh2 : ioH2Rows d γ_core a ≤ ioH2Rows d γ_core b := by
    unfold ioH2Rows ioMMax; gcongr
  have hmul1 : a * imgLen a ≤ b * imgLen b :=
    Nat.mul_le_mul hab.le (hmono hab.le)
  have hmul2 : ioH2Rows d γ_core a * a ≤ ioH2Rows d γ_core b * b :=
    Nat.mul_le_mul hh2 hab.le
  unfold ioCoreSeedLen
  omega

@[local fun_prop]
theorem computableInPolyTime_ioRegWidth {α : Type} {encode : α ↪ List Bool}
    {k : α → ℕ} (hk : ComputableInPolyTime k encode encUnary) :
    ComputableInPolyTime (fun a => ioRegWidth (k a)) encode encUnary := by
  unfold ioRegWidth; fun_prop

@[local fun_prop]
theorem computableInPolyTime_ioMMax {α : Type} {encode : α ↪ List Bool}
    (d γ_core : ℕ) {k : α → ℕ} (hk : ComputableInPolyTime k encode encUnary) :
    ComputableInPolyTime (fun a => ioMMax d γ_core (k a)) encode encUnary := by
  unfold ioMMax; fun_prop

@[local fun_prop]
theorem computableInPolyTime_ioH2Rows {α : Type} {encode : α ↪ List Bool}
    (d γ_core : ℕ) {k : α → ℕ} (hk : ComputableInPolyTime k encode encUnary) :
    ComputableInPolyTime (fun a => ioH2Rows d γ_core (k a)) encode encUnary := by
  unfold ioH2Rows; fun_prop

@[local fun_prop]
theorem computableInPolyTime_ioCoreSeedLen {α : Type} {encode : α ↪ List Bool}
    {imgLen : ℕ → ℕ} (himgLen : ComputableInPolyTime imgLen encUnary encUnary)
    (d γ_core : ℕ) {k : α → ℕ} (hk : ComputableInPolyTime k encode encUnary) :
    ComputableInPolyTime (fun a => ioCoreSeedLen imgLen d γ_core (k a)) encode encUnary := by
  unfold ioCoreSeedLen; fun_prop

@[local fun_prop]
theorem computableInPolyTime_ioMActual {α : Type} {encode : α ↪ List Bool}
    (d γ : ℕ) {k n : α → ℕ}
    (hk : ComputableInPolyTime k encode encUnary) (hn : ComputableInPolyTime n encode encUnary) :
    ComputableInPolyTime (fun a => ioMActual d γ (k a) (n a)) encode encUnary := by
  unfold ioMActual; fun_prop

@[local fun_prop]
theorem computableInPolyTime_ioL2Val {α : Type} {encode : α ↪ List Bool}
    (d : ℕ) {k r : α → ℕ}
    (hk : ComputableInPolyTime k encode encUnary) (hr : ComputableInPolyTime r encode encUnary) :
    ComputableInPolyTime (fun a => ioL2Val d (k a) (r a)) encode encUnary := by
  unfold ioL2Val; fun_prop

@[local fun_prop]
theorem computableInPolyTime_ioL1Val {α : Type} {encode : α ↪ List Bool}
    (d : ℕ) {k r : α → ℕ}
    (hk : ComputableInPolyTime k encode encUnary) (hr : ComputableInPolyTime r encode encUnary) :
    ComputableInPolyTime (fun a => ioL1Val d (k a) (r a)) encode encUnary := by
  unfold ioL1Val; fun_prop

private def ioRawGen (g : List Bool → List Bool) (imgLen : ℕ → ℕ) (d γ_core γ : ℕ)
    (z : List Bool) : List Bool :=
  let n := z.length
  let k := GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n
  let w := ioRegWidth k
  let r := boundedBinaryValue k (z.take w)
  let l1 := ioL1Val d k r
  let l2 := ioL2Val d k r
  let x := (z.drop w).take k
  let h1 := (z.drop (w + k)).take (k * imgLen k)
  let h2 := (z.drop (w + k + k * imgLen k)).take (ioH2Rows d γ_core k * k)
  let pad := z.drop (ioCoreSeedLen imgLen d γ_core k)
  pad ++ h1 ++ LinearHash.wordHash l1 h1 (g x) ++
    h2 ++ LinearHash.wordHash (l2 + ioMActual d γ k n) h2 x

/-- Full conditional entropy-preserving PRG `G^ext(z)` truncated/padded to
`|z| + γ log₂ |z|` bits. -/
def ioFullGen (g : List Bool → List Bool) (imgLen : ℕ → ℕ) (d γ_core γ : ℕ)
    (z : List Bool) : List Bool :=
  let targetLen := z.length + γ * Nat.log 2 z.length
  (ioRawGen g imgLen d γ_core γ z ++ List.replicate targetLen false).take targetLen

@[simp]
theorem length_ioFullGen (g : List Bool → List Bool) (imgLen : ℕ → ℕ) (d γ_core γ : ℕ)
    (z : List Bool) :
    (ioFullGen g imgLen d γ_core γ z).length = z.length + γ * Nat.log 2 z.length := by
  simp only [ioFullGen, List.length_take, List.length_append, List.length_replicate,
    min_eq_left (Nat.le_add_left _ _)]

private theorem ioFullGen_eq_ioRawGen {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    {d γ_core γ : ℕ} {z : List Bool}
    (hfits : ioCoreSeedLen imgLen d γ_core
      (GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) z.length) ≤ z.length)
    (hk : 2 * (d * Nat.log 2
      (GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) z.length)) ≤
        GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) z.length) :
    ioFullGen g imgLen d γ_core γ z = ioRawGen g imgLen d γ_core γ z := by
  refine List.take_left' ?_
  have := ioL1Val_add_ioL2Val d
    (GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) z.length)
    (boundedBinaryValue (GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) z.length)
      (z.take (ioRegWidth (GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) z.length))))
  simp only [ioRawGen, ioCoreSeedLen, ioRegWidth, ioMActual, List.length_append,
    List.length_drop, List.length_take, LinearHash.length_wordHash] at hfits this ⊢
  omega

@[local fun_prop]
private theorem computableInPolyTime_ioRawGen {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary)
    (d γ_core γ : ℕ) :
    ComputableInPolyTime (ioRawGen g imgLen d γ_core γ) encBits encBits := by
  have hk : ComputableInPolyTime
      (fun z : List Bool => GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) z.length)
      encBits encUnary :=
    GeneratorReindex.isPolyTime_parameter
      (computableInPolyTime_ioCoreSeedLen himgLen d γ_core (.id' (encIn := encUnary)))
      .length_bits
  have hw := computableInPolyTime_ioRegWidth hk
  have hid := ComputableInPolyTime.id' (encIn := encBits)
  have hr := ComputableInPolyTime.bitsBoundedBinaryValueWithInput hk (.bitsTakeWithInput hid hw)
  have hx := ComputableInPolyTime.bitsTakeWithInput (.bitsDropWithInput hid hw) hk
  have hh1Size := ComputableInPolyTime.unary_mul' hk (himgLen.comp hk)
  have hh1 := ComputableInPolyTime.bitsTakeWithInput
    (.bitsDropWithInput hid (.unary_add' hw hk)) hh1Size
  have hh2 := ComputableInPolyTime.bitsTakeWithInput
    (.bitsDropWithInput hid (.unary_add' (.unary_add' hw hk) hh1Size))
    (.unary_mul' (computableInPolyTime_ioH2Rows d γ_core hk) hk)
  have hpad := ComputableInPolyTime.bitsDropWithInput hid
    (computableInPolyTime_ioCoreSeedLen himgLen d γ_core hk)
  have hd1 := LinearHash.computableInPolyTime_wordHash
    (computableInPolyTime_ioL1Val d hk hr) hh1 (hg.comp hx)
  have hd2 := LinearHash.computableInPolyTime_wordHash
    (.unary_add' (computableInPolyTime_ioL2Val d hk hr)
      (computableInPolyTime_ioMActual d γ hk .length_bits)) hh2 hx
  exact .bitsAppend (.bitsAppend (.bitsAppend (.bitsAppend hpad hh1) hd1) hh2) hd2

theorem computableInPolyTime_ioFullGen {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary)
    (d γ_core γ : ℕ) :
    ComputableInPolyTime (ioFullGen g imgLen d γ_core γ) encBits encBits :=
  let hn := ComputableInPolyTime.length_bits
  let htarget := ComputableInPolyTime.unary_add' hn
    (.unary_mul' (.const γ) (ComputableInPolyTime.unary_log_two.comp hn))
  .bitsTakeWithInput (.bitsAppend (computableInPolyTime_ioRawGen hg himgLen d γ_core γ)
    ((ComputableInPolyTime.bitsReplicate false).comp htarget)) htarget

/-! ### Seed packing and conditioning events `E_n` -/

private theorem ioUniformOfFinset_map {α β : Type*} [Finite α]
    (s : Finset α) (hs : s.Nonempty) (e : α ↪ β) :
    PMF.uniformOfFinset (s.map e) (Finset.map_nonempty.mpr hs) =
      (PMF.uniformOfFinset s hs).map e := by
  classical
  let := Fintype.ofFinite α
  ext b
  rw [PMF.uniformOfFinset_apply, Finset.card_map]
  by_cases hb : b ∈ s.map e
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    rw [ite_eq_left (Finset.mem_map_of_mem e ha), map_apply_of_injective _ e.injective,
      PMF.uniformOfFinset_apply, ite_eq_left ha]
  · rw [ite_eq_right hb, PMF.map_apply, tsum_fintype]
    exact (Finset.sum_eq_zero fun a _ => by
      by_cases ha : a ∈ s
      · exact ite_eq_right fun h : b = e a => hb (h ▸ Finset.mem_map_of_mem e ha)
      · simp only [PMF.uniformOfFinset_apply, ha, ↓reduceIte, ite_self]).symm

private theorem ioUniformOfFinset_product_univ {α β : Type*} [Fintype β] [Nonempty β]
    (s : Finset α) (hs : s.Nonempty) :
    PMF.uniformOfFinset (s ×ˢ (Finset.univ : Finset β)) (hs.product Finset.univ_nonempty) =
      (PMF.uniformOfFinset s hs).bind fun a =>
        (PMF.uniformOfFintype β).map fun b => (a, b) := by
  classical
  ext ⟨a, b⟩
  rw [bind_map_prodMk_apply]
  by_cases ha : a ∈ s
  · simp only [PMF.uniformOfFinset_apply, PMF.uniformOfFintype_apply, Finset.mem_product,
      Finset.mem_univ, and_true, ha, ↓reduceIte, Finset.card_product, Finset.card_univ,
      Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hs.card_pos.ne'))
        (Or.inl (ENNReal.natCast_ne_top _))]
  · simp only [PMF.uniformOfFinset_apply, Finset.mem_product, ha, false_and, ↓reduceIte,
      zero_mul]

/-- Auxiliary seed components `(h₁, h₂, pad)` remaining after fixing the regularity index `r` and
input `x`. -/
abbrev IORestTuple (imgLen : ℕ → ℕ) (d γ_core k n : ℕ) : Type :=
  BitString (k * imgLen k) × BitString (ioH2Rows d γ_core k * k) ×
    BitString (n - ioCoreSeedLen imgLen d γ_core k)

/-- Full decomposed seed tuple `(x, (h₁, h₂, pad))` of total length `n`. -/
abbrev IOSeedTuple (imgLen : ℕ → ℕ) (d γ_core k n : ℕ) : Type :=
  BitString k × IORestTuple imgLen d γ_core k n

/-- Pack a regularity index `r` and structured tuple `t` into a seed bit-string of length `n`. -/
@[expose] def ioPackSeedWords {imgLen : ℕ → ℕ} {d γ_core k n : ℕ} (r : ℕ)
    (t : IOSeedTuple imgLen d γ_core k n) : List Bool :=
  binaryWord (ioRegWidth k) r ++ List.ofFn t.1 ++ List.ofFn t.2.1 ++
    List.ofFn t.2.2.1 ++ List.ofFn t.2.2.2

theorem length_ioPackSeedWords {imgLen : ℕ → ℕ} {d γ_core k n r : ℕ}
    (hr : r ≤ k) (hfits : ioCoreSeedLen imgLen d γ_core k ≤ n)
    (t : IOSeedTuple imgLen d γ_core k n) :
    (ioPackSeedWords r t).length = n := by
  have hrw : (binaryWord (ioRegWidth k) r).length = ioRegWidth k :=
    length_binaryWord (ioLt_two_pow_regWidth hr)
  have hcs : ioCoreSeedLen imgLen d γ_core k =
      ioRegWidth k + k + k * imgLen k + ioH2Rows d γ_core k * k := rfl
  simp only [ioPackSeedWords, List.length_append, List.length_ofFn, hrw]
  omega

private theorem ioPackSeedWords_injective {imgLen : ℕ → ℕ} {d γ_core k n r : ℕ} :
    Function.Injective (ioPackSeedWords (imgLen := imgLen) (d := d) (γ_core := γ_core)
      (k := k) (n := n) r) := by
  rintro ⟨x, h1, h2, pad⟩ ⟨x', h1', h2', pad'⟩ h
  dsimp only [ioPackSeedWords] at h
  have h4 := List.append_inj h (by simp only [List.length_append, List.length_ofFn])
  have h3 := List.append_inj h4.1 (by simp only [List.length_append, List.length_ofFn])
  have h2_eq := List.append_inj h3.1 (by simp only [List.length_append, List.length_ofFn])
  have h1_eq := List.append_inj h2_eq.1 rfl
  simp only [List.ofFn_inj] at h1_eq h2_eq h3 h4
  exact Prod.ext h1_eq.2 (Prod.ext h2_eq.2 (Prod.ext h3.2 h4.2))

private def ioPackSeedEmb {imgLen : ℕ → ℕ} {d γ_core k n r : ℕ}
    (hr : r ≤ k) (hfits : ioCoreSeedLen imgLen d γ_core k ≤ n) :
    IOSeedTuple imgLen d γ_core k n ↪ BitString n :=
  ⟨fun t => ofList n (ioPackSeedWords r t), fun t t' h => by
    have h1 := congrArg List.ofFn h
    rw [ofFn_ofList (length_ioPackSeedWords hr hfits t),
      ofFn_ofList (length_ioPackSeedWords hr hfits t')] at h1
    exact ioPackSeedWords_injective h1⟩

@[simp]
private theorem ofFn_ioPackSeedEmb {imgLen : ℕ → ℕ} {d γ_core k n r : ℕ}
    (hr : r ≤ k) (hfits : ioCoreSeedLen imgLen d γ_core k ≤ n)
    (t : IOSeedTuple imgLen d γ_core k n) :
    List.ofFn (ioPackSeedEmb hr hfits t) = ioPackSeedWords r t :=
  (congrArg List.ofFn (congrFun (Function.Embedding.coeFn_mk _ _) t)).trans
    (ofFn_ofList (length_ioPackSeedWords hr hfits t))

theorem ioFullGen_ioPackSeedWords (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (d γ_core γ n r : ℕ)
    (hr : r ≤ GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n)
    (hfits : ioCoreSeedLen imgLen d γ_core
      (GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n) ≤ n)
    (hk_2d : 2 * (d * Nat.log 2
      (GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n)) ≤
        GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n)
    (t : IOSeedTuple imgLen d γ_core
      (GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n) n) :
    let k := GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n
    ioFullGen g imgLen d γ_core γ (ioPackSeedWords r t) =
      List.ofFn t.2.2.2 ++ List.ofFn t.2.1 ++
        LinearHash.wordHash (ioL1Val d k r) (List.ofFn t.2.1) (g (List.ofFn t.1)) ++
        List.ofFn t.2.2.1 ++
        LinearHash.wordHash (ioL2Val d k r + ioMActual d γ k n)
          (List.ofFn t.2.2.1) (List.ofFn t.1) := by
  intro k
  have hu0 : (binaryWord (ioRegWidth k) r).length = ioRegWidth k :=
    length_binaryWord (ioLt_two_pow_regWidth hr)
  have hlen : (ioPackSeedWords r t).length = n := length_ioPackSeedWords hr hfits t
  have hpack : ioPackSeedWords r t = binaryWord (ioRegWidth k) r ++
      (List.ofFn t.1 ++ (List.ofFn t.2.1 ++ (List.ofFn t.2.2.1 ++ List.ofFn t.2.2.2))) := by
    simp only [ioPackSeedWords, k, List.append_assoc]
  have hdrop0 : (ioPackSeedWords r t).drop (ioRegWidth k) =
      List.ofFn t.1 ++ (List.ofFn t.2.1 ++ (List.ofFn t.2.2.1 ++ List.ofFn t.2.2.2)) := by
    rw [hpack, List.drop_left' hu0]
  have hdrop1 : (ioPackSeedWords r t).drop (ioRegWidth k + k) =
      List.ofFn t.2.1 ++ (List.ofFn t.2.2.1 ++ List.ofFn t.2.2.2) := by
    rw [← List.drop_drop, hdrop0, List.drop_left' List.length_ofFn]
  have hdrop2 : (ioPackSeedWords r t).drop (ioRegWidth k + k + k * imgLen k) =
      List.ofFn t.2.2.1 ++ List.ofFn t.2.2.2 := by
    rw [← List.drop_drop, hdrop1, List.drop_left' List.length_ofFn]
  have hdrop3 :
      (ioPackSeedWords r t).drop (ioCoreSeedLen imgLen d γ_core k) = List.ofFn t.2.2.2 := by
    change (ioPackSeedWords r t).drop
      (ioRegWidth k + k + k * imgLen k + ioH2Rows d γ_core k * k) = _
    rw [← List.drop_drop, hdrop2, List.drop_left' List.length_ofFn]
  rw [ioFullGen_eq_ioRawGen (by rwa [hlen]) (by rwa [hlen])]
  unfold ioRawGen
  dsimp only
  rw [hlen, show (ioPackSeedWords r t).take (ioRegWidth k) = binaryWord (ioRegWidth k) r by
      rw [hpack, List.take_left' hu0],
    boundedBinaryValue_eq, binaryValue_binaryWord, Nat.min_eq_right hr,
    hdrop0, hdrop1, hdrop2, hdrop3,
    List.take_left' (List.length_ofFn (f := t.1)),
    List.take_left' (List.length_ofFn (f := t.2.1)),
    List.take_left' (List.length_ofFn (f := t.2.2.1))]

/-- Conditioning event `E_n ⊆ {0,1}^n` of seeds whose core block lies in `S k` with fixed
regularity index `r k`. -/
noncomputable def ioCondSeedSet (imgLen : ℕ → ℕ) (d γ_core : ℕ)
    (S : ∀ k, Finset (BitString k)) (r : ∀ k, Fin (k + 1)) (n : ℕ) :
    Finset (BitString n) := by
  classical
  let k := GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n
  exact if hfits : ioCoreSeedLen imgLen d γ_core k ≤ n then
    (S k ×ˢ (Finset.univ : Finset (IORestTuple imgLen d γ_core k n))).map
      (ioPackSeedEmb (Nat.le_of_lt_succ (r k).isLt) hfits)
  else Finset.univ

theorem ioCondSeedSet_nonempty (imgLen : ℕ → ℕ) (d γ_core : ℕ)
    (S : ∀ k, Finset (BitString k)) (hS : ∀ k, (S k).Nonempty)
    (r : ∀ k, Fin (k + 1)) (n : ℕ) :
    (ioCondSeedSet imgLen d γ_core S r n).Nonempty := by
  unfold ioCondSeedSet
  dsimp only
  split_ifs
  · exact Finset.map_nonempty.mpr ((hS _).product Finset.univ_nonempty)
  · exact Finset.univ_nonempty

theorem uniformOfFinset_ioCondSeedSet_map_ofFn (imgLen : ℕ → ℕ) (d γ_core : ℕ)
    (S : ∀ k, Finset (BitString k)) (hS : ∀ k, (S k).Nonempty)
    (r : ∀ k, Fin (k + 1)) {n k : ℕ}
    (hk : k = GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n)
    (hfits : ioCoreSeedLen imgLen d γ_core k ≤ n)
    {S' : Finset (BitString k)} (hS' : S'.Nonempty) (hS_eq : S k = S') :
    (PMF.uniformOfFinset (ioCondSeedSet imgLen d γ_core S r n)
      (ioCondSeedSet_nonempty imgLen d γ_core S hS r n)).map List.ofFn =
      (PMF.uniformOfFinset S' hS').bind fun x =>
        (PMF.uniformOfFintype (BitString (k * imgLen k))).bind fun h1 =>
          (PMF.uniformOfFintype (BitString (ioH2Rows d γ_core k * k))).bind fun h2 =>
            (PMF.uniformOfFintype (BitString (n - ioCoreSeedLen imgLen d γ_core k))).map
              fun pad => ioPackSeedWords (r k).val (x, h1, h2, pad) := by
  classical
  subst hS_eq hk
  let k0 := GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n
  have hpmf : PMF.uniformOfFinset (ioCondSeedSet imgLen d γ_core S r n)
      (ioCondSeedSet_nonempty imgLen d γ_core S hS r n) =
      (PMF.uniformOfFinset (S k0 ×ˢ (Finset.univ : Finset (IORestTuple imgLen d γ_core k0 n)))
        ((hS k0).product Finset.univ_nonempty)).map
          (ioPackSeedEmb (Nat.le_of_lt_succ (r k0).isLt) hfits) := by
    rw [← ioUniformOfFinset_map]
    congr 1
    unfold ioCondSeedSet
    exact dite_eq_left hfits
  rw [hpmf, PMF.map_comp, ioUniformOfFinset_product_univ (hs := hS k0)]
  simp only [pmf_norm, IORestTuple, ← PMF.uniformOfFintype_prod, ofFn_ioPackSeedEmb]
  rfl

/-! ### Leftover hash statistical distance and conditional entropy preservation -/

private theorem ioIsTwoUniversal_block_prefix {n m count : ℕ} (h : m ≤ count) :
    IsTwoUniversal (PMF.uniformOfFintype (BitString (count * n)))
      (fun matrix => LinearHash.hash (block matrix ∘ Fin.castLE h)) := by
  refine IsUniversalHash.precompose_seed _ (blocksEquiv (m := count) (k := n))
    (hash := fun rows => LinearHash.hash (rows ∘ Fin.castLE h)) ?_
  rw [uniformOfFintype_map_equiv]
  exact LinearHash.isTwoUniversal_prefix h

private theorem dist_seededHash_regularityBucket_fiber_le_io {k m2 c2 : ℕ} {Image : Type*}
    [DecidableEq Image] (f : BitString k → Image) (r : Fin (k + 1))
    (hS : (regularityBucket f r).Nonempty) (hm2 : m2 ≤ c2) :
    have (x₀ : BitString k) : Nonempty {x : BitString k // f x = f x₀} := ⟨⟨x₀, rfl⟩⟩
    let side := PMF.uniformOfFinset (regularityBucket f r) hS
    let source (x₀ : BitString k) :=
      (PMF.uniformOfFintype {x : BitString k // f x = f x₀}).map Subtype.val
    let seed2 := PMF.uniformOfFintype (BitString (c2 * k))
    let hash2 (h2 : BitString (c2 * k)) (x : BitString k) : BitString m2 :=
      LinearHash.hash (block h2 ∘ Fin.castLE hm2) x
    dist (side.bind fun x₀ => (seededHash seed2 (source x₀) hash2).map (x₀, ·))
      (side.bind fun x₀ =>
        (seed2.bind fun h2 => (PMF.uniformOfFintype (BitString m2)).map (h2, ·)).map (x₀, ·)) ≤
      if m2 = 0 then 0 else Real.sqrt ((2 : ℝ) ^ m2 / (2 : ℝ) ^ r.val) / 2 := by
  intro _ side source seed2 hash2
  split_ifs with hm2_zero
  · subst m2
    have : Subsingleton (BitString 0) := ⟨fun _ _ => funext fun i => i.elim0⟩
    simp only [seededHash_eq_uniform_of_subsingleton, dist_self, le_rfl]
  · refine ((ioIsTwoUniversal_block_prefix hm2).leftover_hash_conditional side source).trans
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num))
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun x₀ _ => ?_).trans_eq
      (by rw [← Finset.sum_mul, PMF.sum_toReal side, one_mul])) (by positivity)
    by_cases hx₀ : x₀ ∈ regularityBucket f r
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [collisionProbability_map_of_injective _ _ Subtype.val_injective,
        collisionProbability_uniform, ← Nat.card_eq_fintype_card, inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (card_fiber_of_mem_regularityBucket f r hx₀).1)
    · simp [side, PMF.uniformOfFinset_apply, hx₀]

theorem ioWordHash_take {a count : ℕ} (h : a ≤ count) (seed input : List Bool) :
    (LinearHash.wordHash count seed input).take a = LinearHash.wordHash a seed input := by
  simp only [LinearHash.wordHash, listRows, ← List.map_take, List.take_range,
    Nat.min_eq_left h]

private theorem ioWordHash_ofFn_prefix {k m count : ℕ} (hm : m ≤ count)
    (matrix : BitString (count * k)) (x : BitString k) :
    LinearHash.wordHash m (List.ofFn matrix) (List.ofFn x) =
      List.ofFn (LinearHash.hash (block matrix ∘ Fin.castLE hm) x) := by
  rw [LinearHash.wordHash_eq_ofFn, block_ofList_prefix hm, ofList_ofFn]

theorem ioL2Val_le_ioH2Rows (d γ_core k r : ℕ) :
    ioL2Val d k r ≤ ioH2Rows d γ_core k :=
  (ioL2Val_le d k r).trans (Nat.le_add_right k _)

theorem ioLhlPrefixLen_split (imgLen : ℕ → ℕ) (d γ_core : ℕ) {k n : ℕ} (r : ℕ)
    (hfits : ioCoreSeedLen imgLen d γ_core k ≤ n) (hk : 2 * (d * Nat.log 2 k) ≤ k) :
    (n - ioCoreSeedLen imgLen d γ_core k) + k * imgLen k + ioL1Val d k r +
      ioH2Rows d γ_core k * k + ioL2Val d k r = ioLhlPrefixLen d k n := by
  have hl12 := ioL1Val_add_ioL2Val d k r
  have hcs : ioCoreSeedLen imgLen d γ_core k =
      (Nat.log 2 k + 1) + k + k * imgLen k + ioH2Rows d γ_core k * k := rfl
  unfold ioLhlPrefixLen
  omega

/-- Joint leftover-hash-lemma distribution `(h₁, H₁(f x)), (h₂, H₂(x))` on the regularity bucket
`regularityBucket f r`. -/
@[expose] noncomputable def ioCoreLHLDist {k imgLen_k m1 m2 c2 : ℕ}
    (f : BitString k → BitString imgLen_k) (r : Fin (k + 1))
    (hS : (regularityBucket f r).Nonempty) (hm1 : m1 ≤ k) (hm2 : m2 ≤ c2) :
    PMF ((BitString (k * imgLen_k) × BitString m1) × (BitString (c2 * k) × BitString m2)) := do
  let x ← PMF.uniformOfFinset (regularityBucket f r) hS
  let h1 ← PMF.uniformOfFintype (BitString (k * imgLen_k))
  (PMF.uniformOfFintype (BitString (c2 * k))).map fun h2 =>
    ((h1, LinearHash.hash (block h1 ∘ Fin.castLE hm1) (f x)),
      (h2, LinearHash.hash (block h2 ∘ Fin.castLE hm2) x))

/-- Semantic equation for `ioCoreLHLDist`. -/
theorem ioCoreLHLDist_eq {k imgLen_k m1 m2 c2 : ℕ}
    (f : BitString k → BitString imgLen_k) (r : Fin (k + 1))
    (hS : (regularityBucket f r).Nonempty) (hm1 : m1 ≤ k) (hm2 : m2 ≤ c2) :
    ioCoreLHLDist f r hS hm1 hm2 = (do
      let x ← PMF.uniformOfFinset (regularityBucket f r) hS
      let h1 ← PMF.uniformOfFintype (BitString (k * imgLen_k))
      (PMF.uniformOfFintype (BitString (c2 * k))).map fun h2 =>
        ((h1, LinearHash.hash (block h1 ∘ Fin.castLE hm1) (f x)),
          (h2, LinearHash.hash (block h2 ∘ Fin.castLE hm2) x))) := rfl

/-- Ideal uniform target distribution matching the shape of `ioCoreLHLDist`. -/
@[expose] noncomputable def ioUnifCoreDist (k imgLen_k m1 m2 c2 : ℕ) :
    PMF ((BitString (k * imgLen_k) × BitString m1) × (BitString (c2 * k) × BitString m2)) := do
  let p1 ← do
    let h1 ← PMF.uniformOfFintype (BitString (k * imgLen_k))
    (PMF.uniformOfFintype (BitString m1)).map (h1, ·)
  let h2 ← PMF.uniformOfFintype (BitString (c2 * k))
  (PMF.uniformOfFintype (BitString m2)).map fun d2 => (p1, (h2, d2))

private theorem dist_ioCoreLHLDist_ioUnifCoreDist_le {k imgLen_k m1 m2 c2 : ℕ}
    (f : BitString k → BitString imgLen_k) (r : Fin (k + 1))
    (hS : (regularityBucket f r).Nonempty)
    (hdense : 2 ^ k ≤ (k + 1) * (regularityBucket f r).card)
    (hm1 : m1 ≤ k) (hm2 : m2 ≤ c2) :
    dist (ioCoreLHLDist f r hS hm1 hm2) (ioUnifCoreDist k imgLen_k m1 m2 c2) ≤
      (if m2 = 0 then 0 else Real.sqrt ((2 : ℝ) ^ m2 / (2 : ℝ) ^ r.val) / 2) +
        Real.sqrt ((2 : ℝ) ^ m1 * ((2 * (k + 1 : ℝ) * (2 : ℝ) ^ r.val) / (2 : ℝ) ^ k)) / 2 := by
  have (x₀ : BitString k) : Nonempty {x : BitString k // f x = f x₀} := ⟨⟨x₀, rfl⟩⟩
  let side := PMF.uniformOfFinset (regularityBucket f r) hS
  let seed1 := PMF.uniformOfFintype (BitString (k * imgLen_k))
  let seed2 := PMF.uniformOfFintype (BitString (c2 * k))
  let unif2 := seed2.bind fun h2 => (PMF.uniformOfFintype (BitString m2)).map (h2, ·)
  let stepF (xhd2 : BitString k × (BitString (c2 * k) × BitString m2)) :=
    seed1.map fun h1 => ((h1, LinearHash.hash (block h1 ∘ Fin.castLE hm1) (f xhd2.1)), xhd2.2)
  let midCore := (side.bind fun x₀ => unif2.map (x₀, ·)).bind stepF
  refine (dist_triangle _ midCore _).trans (add_le_add ?_ ?_)
  · have hcore_eq : ioCoreLHLDist f r hS hm1 hm2 =
        (side.bind fun x₀ => (seededHash seed2
          ((PMF.uniformOfFintype {x : BitString k // f x = f x₀}).map Subtype.val)
          (fun h2 x => LinearHash.hash (block h2 ∘ Fin.castLE hm2) x)).map (x₀, ·)).bind
          stepF := by
      conv_lhs => unfold ioCoreLHLDist
      rw [← bind_regularityBucket_fiber_eq f r hS]
      simp only [pmf_norm, side, seededHash, stepF]
      congr 1; funext x₀; pmf_swap with h2 x h1; simp only [x.property]
    rw [hcore_eq]
    exact (PMF.dist_bind_le _ _ stepF).trans
      (dist_seededHash_regularityBucket_fiber_le_io f r hS hm2)
  · have hmid : midCore =
        (seededHash seed1 (side.map f)
          (fun h1 y => LinearHash.hash (block h1 ∘ Fin.castLE hm1) y)).bind fun p1 =>
            unif2.map (p1, ·) := by
      simp only [pmf_norm, midCore, stepF, seededHash]; pmf_swap
    have hunif : ioUnifCoreDist k imgLen_k m1 m2 c2 =
        (seed1.bind fun h1 => (PMF.uniformOfFintype (BitString m1)).map (h1, ·)).bind fun p1 =>
          unif2.map (p1, ·) := by
      simp only [ioUnifCoreDist, seed1, seed2, unif2, pmf_norm]
    rw [hmid, hunif]
    refine (PMF.dist_bind_le _ _ _).trans ?_
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat] using (ioIsTwoUniversal_block_prefix hm1).leftover_hash_of_mass_le
        (side.map f) (mass_map_regularityBucket_le f r hS hdense)

theorem ioSqrt_l2Val_fiber_le {d k r : ℕ} {D c : ℝ} (hc : 0 ≤ c)
    (hgap : r + d * Nat.log 2 k ≤ k) (hD : (2 : ℝ) ^ r ≤ D) :
    (if ioL2Val d k r = 0 then 0 else c * Real.sqrt ((2 : ℝ) ^ (ioL2Val d k r) / D)) ≤
      c * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) := by
  split_ifs with hm2
  · positivity
  · have hl2 := ioL2Val_eq_of_gap hgap
    have hpow : (2 : ℝ) ^ r = (2 : ℝ) ^ (ioL2Val d k r) * (2 : ℝ) ^ (d * Nat.log 2 k) := by
      rw [← pow_add]; congr 1; omega
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hc
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hD).trans_eq
      (by rw [hpow, div_mul_eq_div_div, div_self (by positivity)])

theorem dist_ioCoreLHLDist_ioUnifCoreDist_le_of_gap {k imgLen_k d γ_core : ℕ}
    (f : BitString k → BitString imgLen_k) (r : Fin (k + 1))
    (hS : (regularityBucket f r).Nonempty)
    (hdense : 2 ^ k ≤ (k + 1) * (regularityBucket f r).card)
    (hgap : r.val + d * Nat.log 2 k ≤ k) :
    dist (ioCoreLHLDist f r hS (ioL1Val_le d k r.val) (ioL2Val_le_ioH2Rows d γ_core k r.val))
      (ioUnifCoreDist k imgLen_k (ioL1Val d k r.val) (ioL2Val d k r.val)
        (ioH2Rows d γ_core k)) ≤
      Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) := by
  have hbase := dist_ioCoreLHLDist_ioUnifCoreDist_le f r hS hdense (ioL1Val_le d k r.val)
    (ioL2Val_le_ioH2Rows d γ_core k r.val)
  have hterm1 :
      (if ioL2Val d k r.val = 0 then 0
        else Real.sqrt ((2 : ℝ) ^ (ioL2Val d k r.val) / (2 : ℝ) ^ r.val) / 2) ≤
        Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) / 2 := by
    have h := ioSqrt_l2Val_fiber_le (c := 1 / 2) (by norm_num) hgap (le_rfl (a := (2 : ℝ) ^ r.val))
    have hmono : Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) ≤
        Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (by positivity))
    split_ifs at h ⊢ <;> linarith
  have hterm2 :
      Real.sqrt ((2 : ℝ) ^ (ioL1Val d k r.val) *
        ((2 * (k + 1 : ℝ) * (2 : ℝ) ^ r.val) / (2 : ℝ) ^ k)) / 2 ≤
        Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) / 2 := by
    have hl1_le : ioL1Val d k r.val + r.val + d * Nat.log 2 k ≤ k := by
      have := ioL1Val_add_le_of_gap hgap; omega
    have hpow : (2 : ℝ) ^ (ioL1Val d k r.val) * (2 : ℝ) ^ r.val * (2 : ℝ) ^ (d * Nat.log 2 k) ≤
        (2 : ℝ) ^ k := by
      simpa only [pow_add] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hl1_le
    refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) ≤ 2 * (k + 1 : ℝ) by positivity]
  linarith [hbase, hterm1, hterm2]

private theorem ioBind_uniformOfFintype_append (a b : ℕ) :
    ((uniformList a).bind fun u =>
      (PMF.uniformOfFintype (BitString b)).map fun v => u ++ List.ofFn v) =
      uniformList (a + b) := by
  rw [uniformList_add]
  simp only [uniformList, PMF.bind_map, PMF.map_comp, Function.comp_def]

private theorem ioUniformOfFintype_five_append (n0 n1 n2 n3 n4 : ℕ) :
    ((PMF.uniformOfFintype (BitString n0)).bind fun u0 =>
      (PMF.uniformOfFintype (BitString n1)).bind fun u1 =>
        (PMF.uniformOfFintype (BitString n2)).bind fun u2 =>
          (PMF.uniformOfFintype (BitString n3)).bind fun u3 =>
            (PMF.uniformOfFintype (BitString n4)).map fun u4 =>
              List.ofFn u0 ++ List.ofFn u1 ++ List.ofFn u2 ++ List.ofFn u3 ++ List.ofFn u4) =
      uniformList (n0 + n1 + n2 + n3 + n4) := by
  have h0 : (PMF.uniformOfFintype (BitString n0)).map List.ofFn = uniformList n0 := rfl
  rw [← ioBind_uniformOfFintype_append, ← ioBind_uniformOfFintype_append,
    ← ioBind_uniformOfFintype_append, ← ioBind_uniformOfFintype_append, ← h0]
  simp only [pmf_norm]

theorem ioUnifCoreDist_bind_pad_append (k imgLen_k m1 m2 c2 padLen : ℕ) :
    ((ioUnifCoreDist k imgLen_k m1 m2 c2).bind fun c =>
      (PMF.uniformOfFintype (BitString padLen)).map fun pad =>
        List.ofFn pad ++ List.ofFn c.1.1 ++ List.ofFn c.1.2 ++
          List.ofFn c.2.1 ++ List.ofFn c.2.2) =
      uniformList (padLen + k * imgLen_k + m1 + c2 * k + m2) := by
  rw [← ioUniformOfFintype_five_append]
  simp only [pmf_norm, ioUnifCoreDist]
  pmf_swap

theorem entropy_ioFullGen_ioCondSeedSet_ge (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (d γ_core γ : ℕ) (S : ∀ k, Finset (BitString k)) (hS : ∀ k, (S k).Nonempty)
    (r : ∀ k, Fin (k + 1)) {n k : ℕ}
    (hk : k = GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n)
    (hfits : ioCoreSeedLen imgLen d γ_core k ≤ n)
    (hk_2d : 2 * (d * Nat.log 2 k) ≤ k)
    (hg_len : ∀ x : BitString k, (g (List.ofFn x)).length = imgLen k)
    (hS_eq : S k = regularityBucket
      (fun x : BitString k => ofList (imgLen k) (g (List.ofFn x))) (r k))
    (hdist : dist
      (ioCoreLHLDist (fun x : BitString k => ofList (imgLen k) (g (List.ofFn x))) (r k)
        (hS_eq ▸ hS k) (ioL1Val_le d k (r k).val) (ioL2Val_le_ioH2Rows d γ_core k (r k).val))
      (ioUnifCoreDist k (imgLen k) (ioL1Val d k (r k).val) (ioL2Val d k (r k).val)
        (ioH2Rows d γ_core k)) ≤ 1 / (ioLhlPrefixLen d k n : ℝ) ^ 2) :
    ((ioLhlPrefixLen d k n : ℝ) - 2) ≤
      PMF.entropy ((PMF.uniformOfFinset (ioCondSeedSet imgLen d γ_core S r n)
        (ioCondSeedSet_nonempty imgLen d γ_core S hS r n)).map fun x =>
          ofList (n + γ * Nat.log 2 n) (ioFullGen g imgLen d γ_core γ (List.ofFn x))) := by
  subst hk
  set k := GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n
  let f (x : BitString k) : BitString (imgLen k) := ofList (imgLen k) (g (List.ofFn x))
  have hS_reg : (regularityBucket f (r k)).Nonempty := hS_eq ▸ hS k
  let m_lhl := ioLhlPrefixLen d k n
  let padLen := n - ioCoreSeedLen imgLen d γ_core k
  let m1 := ioL1Val d k (r k).val
  let m2 := ioL2Val d k (r k).val
  let c2 := ioH2Rows d γ_core k
  let D_lhl := ((PMF.uniformOfFinset (ioCondSeedSet imgLen d γ_core S r n)
    (ioCondSeedSet_nonempty imgLen d γ_core S hS r n)).map List.ofFn).map fun z =>
      ofList m_lhl ((ioFullGen g imgLen d γ_core γ z).take m_lhl)
  let packLHL
      (c : (BitString (k * imgLen k) × BitString m1) × (BitString (c2 * k) × BitString m2)) :=
    (PMF.uniformOfFintype (BitString padLen)).map fun pad =>
      ofList m_lhl (List.ofFn pad ++ List.ofFn c.1.1 ++ List.ofFn c.1.2 ++
        List.ofFn c.2.1 ++ List.ofFn c.2.2)
  have hlen := ioLhlPrefixLen_split imgLen d γ_core (r k).val hfits hk_2d
  have hreal_lhl : D_lhl = (ioCoreLHLDist f (r k) hS_reg (ioL1Val_le d k (r k).val)
      (ioL2Val_le_ioH2Rows d γ_core k (r k).val)).bind packLHL := by
    dsimp only [D_lhl, ioCoreLHLDist, packLHL]
    rw [uniformOfFinset_ioCondSeedSet_map_ofFn imgLen d γ_core S hS r rfl hfits hS_reg hS_eq]
    simp only [pmf_norm]
    congr 1; funext x; congr 1; funext h1; congr 1; funext h2; congr 1; funext pad; congr 1
    rw [ioFullGen_ioPackSeedWords g imgLen d γ_core γ n (r k).val
      (Nat.le_of_lt_succ (r k).isLt) hfits hk_2d (x, h1, h2, pad)]
    set u := List.ofFn pad ++ List.ofFn h1 ++
      LinearHash.wordHash m1 (List.ofFn h1) (g (List.ofFn x)) ++ List.ofFn h2
    have hu : m_lhl = u.length + m2 := by
      simp only [u, List.length_append, List.length_ofFn, LinearHash.length_wordHash]
      exact hlen.symm
    rw [hu, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, ioWordHash_take (Nat.le_add_right m2 _),
      ioWordHash_ofFn_prefix (ioL2Val_le_ioH2Rows d γ_core k (r k).val)]
    dsimp only [u]
    rw [show g (List.ofFn x) = List.ofFn (f x) from (ofFn_ofList (hg_len x)).symm,
      ioWordHash_ofFn_prefix (ioL1Val_le d k (r k).val)]
    rfl
  have hunif_lhl : (ioUnifCoreDist k (imgLen k) m1 m2 c2).bind packLHL =
      PMF.uniformOfFintype (BitString m_lhl) := by
    have h : (ioUnifCoreDist k (imgLen k) m1 m2 c2).bind packLHL =
        ((ioUnifCoreDist k (imgLen k) m1 m2 c2).bind fun c =>
          (PMF.uniformOfFintype (BitString padLen)).map fun pad =>
            List.ofFn pad ++ List.ofFn c.1.1 ++ List.ofFn c.1.2 ++
              List.ofFn c.2.1 ++ List.ofFn c.2.2).map (ofList m_lhl) := by
      simp only [packLHL, pmf_norm]
    rw [h, ioUnifCoreDist_bind_pad_append, hlen, Cslib.BitString.uniformList_ofList]
  refine (entropy_ge_of_dist_uniform_le D_lhl (by
    rw [hreal_lhl, ← hunif_lhl]
    exact (PMF.dist_bind_le _ _ packLHL).trans hdist)).trans ?_
  have hmap : D_lhl = ((PMF.uniformOfFinset (ioCondSeedSet imgLen d γ_core S r n)
      (ioCondSeedSet_nonempty imgLen d γ_core S hS r n)).map fun x =>
        ofList (n + γ * Nat.log 2 n) (ioFullGen g imgLen d γ_core γ (List.ofFn x))).map
          fun y => ofList m_lhl (List.ofFn y) := by
    simp only [D_lhl, PMF.map_comp, Function.comp_def]
    congr 1; funext x
    rw [ofFn_ofList (by simp only [length_ioFullGen, List.length_ofFn]), BitString.ofList_take]
  rw [hmap]
  exact PMF.entropy_map_le _ _

/-! ### Goldreich–Levin hybrid reduction definitions and evaluator -/

/-- Replace row `idx` (of width `k`) in matrix word `h2` with `query`. -/
@[expose] def ioSpliceMatrixWord (k idx : ℕ) (h2 query : List Bool) : List Bool :=
  h2.take (idx * k) ++ query ++ h2.drop ((idx + 1) * k)

/-- Semantic equation for `ioSpliceMatrixWord`. -/
theorem ioSpliceMatrixWord_eq (k idx : ℕ) (h2 query : List Bool) :
    ioSpliceMatrixWord k idx h2 query =
      h2.take (idx * k) ++ query ++ h2.drop ((idx + 1) * k) := rfl

@[local fun_prop]
theorem computableInPolyTime_ioSpliceMatrixWord {α : Type} {encode : α ↪ List Bool}
    {k idx : α → ℕ} {h2 query : α → List Bool}
    (hk : ComputableInPolyTime k encode encUnary)
    (hidx : ComputableInPolyTime idx encode encUnary)
    (hh2 : ComputableInPolyTime h2 encode encBits)
    (hquery : ComputableInPolyTime query encode encBits) :
    ComputableInPolyTime
      (fun a => ioSpliceMatrixWord (k a) (idx a) (h2 a) (query a)) encode encBits :=
  .bitsAppend (.bitsAppend (.bitsTakeWithInput hh2 (.unary_mul' hidx hk)) hquery)
    (.bitsDropWithInput hh2 (.unary_mul' (.unary_add' hidx (.const 1)) hk))

/-- Assemble the distinguisher challenge string from prefix blocks and spliced query row. -/
@[expose] def ioWordChallenge (k m1 idx : ℕ)
    (pad h1 image h2 digest r_word z_tail query : List Bool) : List Bool :=
  pad ++ h1 ++ LinearHash.wordHash m1 h1 image ++
    ioSpliceMatrixWord k idx h2 query ++ digest ++ r_word ++ z_tail

/-- Semantic equation for `ioWordChallenge`. -/
theorem ioWordChallenge_eq (k m1 idx : ℕ)
    (pad h1 image h2 digest r_word z_tail query : List Bool) :
    ioWordChallenge k m1 idx pad h1 image h2 digest r_word z_tail query =
      pad ++ h1 ++ LinearHash.wordHash m1 h1 image ++
        ioSpliceMatrixWord k idx h2 query ++ digest ++ r_word ++ z_tail := rfl

@[local fun_prop]
theorem computableInPolyTime_ioWordChallenge {α : Type} {encode : α ↪ List Bool}
    {k m1 idx : α → ℕ} {pad h1 image h2 digest r_word z_tail query : α → List Bool}
    (hk : ComputableInPolyTime k encode encUnary)
    (hm1 : ComputableInPolyTime m1 encode encUnary)
    (hidx : ComputableInPolyTime idx encode encUnary)
    (hpad : ComputableInPolyTime pad encode encBits)
    (hh1 : ComputableInPolyTime h1 encode encBits)
    (himage : ComputableInPolyTime image encode encBits)
    (hh2 : ComputableInPolyTime h2 encode encBits)
    (hdigest : ComputableInPolyTime digest encode encBits)
    (hr_word : ComputableInPolyTime r_word encode encBits)
    (hz_tail : ComputableInPolyTime z_tail encode encBits)
    (hquery : ComputableInPolyTime query encode encBits) :
    ComputableInPolyTime
      (fun a => ioWordChallenge (k a) (m1 a) (idx a) (pad a) (h1 a) (image a)
        (h2 a) (digest a) (r_word a) (z_tail a) (query a)) encode encBits :=
  .bitsAppend (.bitsAppend (.bitsAppend (.bitsAppend (.bitsAppend (.bitsAppend hpad hh1)
    (LinearHash.computableInPolyTime_wordHash hm1 hh1 himage))
    (computableInPolyTime_ioSpliceMatrixWord hk hidx hh2 hquery)) hdigest) hr_word) hz_tail

/-- Inner-product bit predictor derived from distinguisher `evaluate` at hybrid step `idx`. -/
@[expose] def ioWordStepPredictor (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (n k m1 idx : ℕ)
    (pad h1 image h2 digest r_word pol_word z_tail coins query : List Bool) : Bool :=
  let r_bit := r_word.headD false
  let pol := pol_word.headD false
  (if evaluate (n, ioWordChallenge k m1 idx pad h1 image h2 digest r_word z_tail query) coins then
    r_bit
  else !r_bit) ^^ pol

/-- Semantic equation for `ioWordStepPredictor`. -/
theorem ioWordStepPredictor_eq (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (n k m1 idx : ℕ)
    (pad h1 image h2 digest r_word pol_word z_tail coins query : List Bool) :
    ioWordStepPredictor evaluate n k m1 idx pad h1 image h2 digest r_word pol_word z_tail coins
        query =
      ((if evaluate (n, ioWordChallenge k m1 idx pad h1 image h2 digest r_word z_tail query)
          coins then
        r_word.headD false
      else !(r_word.headD false)) ^^ (pol_word.headD false)) := rfl

@[local fun_prop]
theorem computableInPolyTime_ioWordStepPredictor {α : Type} {encode : α ↪ List Bool}
    {evaluate : (ℕ × List Bool) → List Bool → Bool}
    {n k m1 idx : α → ℕ}
    {pad h1 image h2 digest r_word pol_word z_tail coins query : α → List Bool}
    (hevaluate : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => evaluate p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encBool)
    (hn : ComputableInPolyTime n encode encUnary)
    (hk : ComputableInPolyTime k encode encUnary)
    (hm1 : ComputableInPolyTime m1 encode encUnary)
    (hidx : ComputableInPolyTime idx encode encUnary)
    (hpad : ComputableInPolyTime pad encode encBits)
    (hh1 : ComputableInPolyTime h1 encode encBits)
    (himage : ComputableInPolyTime image encode encBits)
    (hh2 : ComputableInPolyTime h2 encode encBits)
    (hdigest : ComputableInPolyTime digest encode encBits)
    (hr_word : ComputableInPolyTime r_word encode encBits)
    (hpol_word : ComputableInPolyTime pol_word encode encBits)
    (hz_tail : ComputableInPolyTime z_tail encode encBits)
    (hcoins : ComputableInPolyTime coins encode encBits)
    (hquery : ComputableInPolyTime query encode encBits) :
    ComputableInPolyTime
      (fun a => ioWordStepPredictor evaluate (n a) (k a) (m1 a) (idx a) (pad a) (h1 a)
        (image a) (h2 a) (digest a) (r_word a) (pol_word a) (z_tail a) (coins a) (query a))
      encode encBool := by
  have heval : ComputableInPolyTime
      (fun a => evaluate (n a, ioWordChallenge (k a) (m1 a) (idx a) (pad a) (h1 a) (image a)
        (h2 a) (digest a) (r_word a) (z_tail a) (query a)) (coins a)) encode encBool :=
    hevaluate.comp' ((hn.prod (computableInPolyTime_ioWordChallenge hk hm1 hidx hpad hh1
      himage hh2 hdigest hr_word hz_tail hquery)).prod hcoins)
  have hr_bit : ComputableInPolyTime (fun a => (r_word a).headD false) encode encBool :=
    (ComputableInPolyTime.headD false).comp' hr_word
  exact ComputableInPolyTime.bool_xor.comp'
    ((heval.ite hr_bit (ComputableInPolyTime.bool_not.comp' hr_bit)).prod
      ((ComputableInPolyTime.headD (encA := encBool) false).comp' hpol_word))

/-- Polynomial upper bound on the number of random coins used by distinguisher `evaluate`. -/
@[expose] def ioCondCoinBudget (c_eval d_eval γ n : ℕ) : ℕ :=
  c_eval * (3 * n + γ * Nat.log 2 n + 2) ^ d_eval

/-- Semantic equation for `ioCondCoinBudget`. -/
theorem ioCondCoinBudget_eq (c_eval d_eval γ n : ℕ) :
    ioCondCoinBudget c_eval d_eval γ n =
      c_eval * (3 * n + γ * Nat.log 2 n + 2) ^ d_eval := rfl

@[local fun_prop]
theorem computableInPolyTime_ioCondCoinBudget {α : Type} {encode : α ↪ List Bool}
    (c_eval d_eval γ : ℕ) {n : α → ℕ} (hn : ComputableInPolyTime n encode encUnary) :
    ComputableInPolyTime (fun a => ioCondCoinBudget c_eval d_eval γ (n a))
      encode encUnary := by unfold ioCondCoinBudget; fun_prop

/-- Inner Goldreich-Levin inverter subroutine given sampled prefix blocks. -/
@[expose] noncomputable def ioInnerGuessInverter (g : List Bool → List Bool)
    (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (d γ_core deg n k r_val j : ℕ)
    (pad h1 image r_word pol_word z_tail coins : List Bool) : ProbComp (List Bool) := do
  let h2 ← BitString.sampleList (ioH2Rows d γ_core k * k)
  let digest ← BitString.sampleList (ioL2Val d k r_val + j)
  let masks ← BitString.sampleList
    (GoldreichLevin.maskCount k (GoldreichLevin.precision deg k) * k)
  return GoldreichLevin.wordDecode g
    (ioWordStepPredictor evaluate n k (ioL1Val d k r_val) (ioL2Val d k r_val + j)
      pad h1 image h2 digest r_word pol_word z_tail coins)
    deg k image masks

@[local fun_prop]
theorem isPPTOn_ioInnerGuessInverter {α : Type} {encode : α ↪ List Bool}
    {g : List Bool → List Bool} {evaluate : (ℕ × List Bool) → List Bool → Bool}
    (d γ_core deg : ℕ)
    {n k r_val j : α → ℕ} {pad h1 image r_word pol_word z_tail coins : α → List Bool}
    (hg : ComputableInPolyTime g encBits encBits)
    (hevaluate : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => evaluate p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encBool)
    (hn : ComputableInPolyTime n encode encUnary)
    (hk : ComputableInPolyTime k encode encUnary)
    (hr_val : ComputableInPolyTime r_val encode encUnary)
    (hj : ComputableInPolyTime j encode encUnary)
    (hpad : ComputableInPolyTime pad encode encBits)
    (hh1 : ComputableInPolyTime h1 encode encBits)
    (himage : ComputableInPolyTime image encode encBits)
    (hr_word : ComputableInPolyTime r_word encode encBits)
    (hpol_word : ComputableInPolyTime pol_word encode encBits)
    (hz_tail : ComputableInPolyTime z_tail encode encBits)
    (hcoins : ComputableInPolyTime coins encode encBits) :
    IsPPTOn encode encBits (fun a => ioInnerGuessInverter g evaluate d γ_core deg
      (n a) (k a) (r_val a) (j a) (pad a) (h1 a) (image a)
      (r_word a) (pol_word a) (z_tail a) (coins a)) := by
  unfold ioInnerGuessInverter; fun_prop

/-- Fixed-parameter inversion step sampling randomness for `ioInnerGuessInverter`. -/
@[expose] noncomputable def ioStepAuxInverter (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (d γ_core γ c_eval d_eval deg k r_val n_offset j : ℕ)
    (image : List Bool) : ProbComp (List Bool) := do
  let pad ← BitString.sampleList n_offset
  let h1 ← BitString.sampleList (k * imgLen k)
  let r_word ← BitString.sampleList 1
  let pol_word ← BitString.sampleList 1
  let z_tail ← BitString.sampleList
    (ioMActual d γ k (ioCoreSeedLen imgLen d γ_core k + n_offset) - (j + 1))
  let coins ← BitString.sampleList
    (ioCondCoinBudget c_eval d_eval γ (ioCoreSeedLen imgLen d γ_core k + n_offset))
  ioInnerGuessInverter g evaluate d γ_core deg
    (ioCoreSeedLen imgLen d γ_core k + n_offset) k r_val j pad h1 image r_word pol_word z_tail
    coins

/-- Semantic equation for `ioStepAuxInverter`. -/
theorem ioStepAuxInverter_eq (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (d γ_core γ c_eval d_eval deg k r_val n_offset j : ℕ)
    (image : List Bool) :
    ioStepAuxInverter g imgLen evaluate d γ_core γ c_eval d_eval deg k r_val n_offset j image =
      (do
        let pad ← BitString.sampleList n_offset
        let h1 ← BitString.sampleList (k * imgLen k)
        let r_word ← BitString.sampleList 1
        let pol_word ← BitString.sampleList 1
        let z_tail ← BitString.sampleList
          (ioMActual d γ k (ioCoreSeedLen imgLen d γ_core k + n_offset) - (j + 1))
        let coins ← BitString.sampleList
          (ioCondCoinBudget c_eval d_eval γ (ioCoreSeedLen imgLen d γ_core k + n_offset))
        ioInnerGuessInverter g evaluate d γ_core deg
          (ioCoreSeedLen imgLen d γ_core k + n_offset) k r_val j pad h1 image r_word pol_word z_tail
          coins) := rfl

@[local fun_prop]
theorem isPPTOn_ioStepAuxInverter {α : Type} {encode : α ↪ List Bool}
    {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    {evaluate : (ℕ × List Bool) → List Bool → Bool}
    (d γ_core γ c_eval d_eval deg : ℕ)
    {k r_val n_offset j : α → ℕ} {image : α → List Bool}
    (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary)
    (hevaluate : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => evaluate p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encBool)
    (hk : ComputableInPolyTime k encode encUnary)
    (hr_val : ComputableInPolyTime r_val encode encUnary)
    (hn_offset : ComputableInPolyTime n_offset encode encUnary)
    (hj : ComputableInPolyTime j encode encUnary)
    (himage : ComputableInPolyTime image encode encBits) :
    IsPPTOn encode encBits (fun a => ioStepAuxInverter g imgLen evaluate d γ_core γ
      c_eval d_eval deg (k a) (r_val a) (n_offset a) (j a) (image a)) := by
  unfold ioStepAuxInverter; fun_prop

/-- Uniform PPT inverter built by averaging `ioStepAuxInverter` over random
`(r_val, n_offset, j)`. -/
@[expose] noncomputable def ioCondInverter (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (d γ_core γ c_eval d_eval deg : ℕ) : Inverter := fun k image => do
  let r_val ← ProbComp.sampleDyadicIndex (k + 1)
  let n_offset ← ProbComp.sampleDyadicIndex (ioCoreSeedLen imgLen d γ_core (k + 1))
  let j ← ProbComp.sampleDyadicIndex
    (ioMActual d γ k (ioCoreSeedLen imgLen d γ_core k + n_offset))
  ioStepAuxInverter g imgLen evaluate d γ_core γ c_eval d_eval deg k r_val n_offset j image

/-- Semantic equation for `ioCondInverter`. -/
theorem ioCondInverter_eq (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (d γ_core γ c_eval d_eval deg k : ℕ) (image : List Bool) :
    ioCondInverter g imgLen evaluate d γ_core γ c_eval d_eval deg k image = (do
      let r_val ← ProbComp.sampleDyadicIndex (k + 1)
      let n_offset ← ProbComp.sampleDyadicIndex (ioCoreSeedLen imgLen d γ_core (k + 1))
      let j ← ProbComp.sampleDyadicIndex
        (ioMActual d γ k (ioCoreSeedLen imgLen d γ_core k + n_offset))
      ioStepAuxInverter g imgLen evaluate d γ_core γ c_eval d_eval deg k r_val n_offset j
        image) := rfl

theorem isPPT_ioCondInverter {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    {evaluate : (ℕ × List Bool) → List Bool → Bool}
    (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary)
    (hevaluate : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => evaluate p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encBool)
    (d γ_core γ c_eval d_eval deg : ℕ) :
    IsPPT encBits (ioCondInverter g imgLen evaluate d γ_core γ c_eval d_eval deg) := by
  unfold ioCondInverter; fun_prop

/-- Typed `BitString` wrapper around `ioWordStepPredictor` for use with
`Pseudoentropy.guessInverter`. -/
@[expose] def ioStepPredictor (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (n k imgLen_k d γ_core r_val j : ℕ)
    (pad h1 r_word pol_word z_tail coins : List Bool)
    (image : BitString imgLen_k)
    (rows : Fin (ioH2Rows d γ_core k) → BitString k)
    (digest : BitString (ioL2Val d k r_val + j))
    (query : BitString k) : Bool :=
  ioWordStepPredictor evaluate n k (ioL1Val d k r_val) (ioL2Val d k r_val + j)
    pad h1 (List.ofFn image)
    (List.ofFn ((blocksEquiv (m := ioH2Rows d γ_core k) (k := k)).symm rows))
    (List.ofFn digest) r_word pol_word z_tail coins (List.ofFn query)

/-- Semantic equation for `ioStepPredictor`. -/
theorem ioStepPredictor_eq (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (n k imgLen_k d γ_core r_val j : ℕ)
    (pad h1 r_word pol_word z_tail coins : List Bool)
    (image : BitString imgLen_k)
    (rows : Fin (ioH2Rows d γ_core k) → BitString k)
    (digest : BitString (ioL2Val d k r_val + j))
    (query : BitString k) :
    ioStepPredictor evaluate n k imgLen_k d γ_core r_val j pad h1 r_word pol_word z_tail coins
        image rows digest query =
      ioWordStepPredictor evaluate n k (ioL1Val d k r_val) (ioL2Val d k r_val + j)
        pad h1 (List.ofFn image)
        (List.ofFn ((blocksEquiv (m := ioH2Rows d γ_core k) (k := k)).symm rows))
        (List.ofFn digest) r_word pol_word z_tail coins (List.ofFn query) := rfl

theorem eval_ioInnerGuessInverter {k imgLen_k : ℕ}
    (g : List Bool → List Bool) (f : BitString k → BitString imgLen_k)
    (hf : ∀ x : BitString k, g (List.ofFn x) = List.ofFn (f x))
    (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (d γ_core deg n r_val j : ℕ)
    (pad h1 r_word pol_word z_tail coins : List Bool) (image : BitString imgLen_k) :
    ProbComp.eval (ioInnerGuessInverter g evaluate d γ_core deg n k r_val j
        pad h1 (List.ofFn image) r_word pol_word z_tail coins) =
      (Pseudoentropy.guessInverter f
        (ioStepPredictor evaluate n k imgLen_k d γ_core r_val j pad h1 r_word pol_word z_tail coins
          image)
        (PMF.uniformOfFintype (Fin (ioH2Rows d γ_core k) → BitString k))
        (GoldreichLevin.precision deg k) image).map List.ofFn := by
  have hmatrix : uniformList (ioH2Rows d γ_core k * k) =
      (PMF.uniformOfFintype (Fin (ioH2Rows d γ_core k) → BitString k)).map
        (fun rows => List.ofFn ((blocksEquiv (m := ioH2Rows d γ_core k) (k := k)).symm rows)) := by
    rw [uniformList,
      ← PMF.uniformOfFintype_map_equiv (blocksEquiv (m := ioH2Rows d γ_core k) (k := k)).symm,
      PMF.map_comp]
    rfl
  have hfunction : (fun bits : BitString k => g (List.ofFn bits)) =
      (List.ofFn : BitString imgLen_k → List Bool) ∘ f := funext hf
  have hdecode (predictor : List Bool → Bool) :
      (uniformList (GoldreichLevin.maskCount k (GoldreichLevin.precision deg k) * k)).bind
        (fun masks => PMF.pure (GoldreichLevin.wordDecode g predictor deg k
          (List.ofFn image) masks)) =
      (GoldreichLevin.invertFixed f (fun query => predictor (List.ofFn query))
        (GoldreichLevin.maskCount k (GoldreichLevin.precision deg k)) image).map List.ofFn := by
    change (uniformList _).map (GoldreichLevin.wordDecode g predictor deg k (List.ofFn image)) = _
    rw [GoldreichLevin.uniform_wordDecode, hfunction,
      GoldreichLevin.invertFixed_comp_injective f List.ofFn (fun _ _ h => List.ofFn_inj.mp h)]
  simp only [ioInnerGuessInverter, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList]
  simp_rw [hdecode, hmatrix]
  simp only [pmf_norm, uniformList, Pseudoentropy.guessInverter]
  rfl

end Papers.arxiv_2409_12744
