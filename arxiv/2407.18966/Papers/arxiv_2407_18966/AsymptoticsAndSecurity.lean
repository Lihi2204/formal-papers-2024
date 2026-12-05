module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatsuru Kikuchi, "Towards A Post-Quantum
   Cryptography in Blockchain I: Basic Review on Theoretical Cryptography and Quantum
   Information Theory", arXiv:2407.18966, https://arxiv.org/abs/2407.18966. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Computational.Encryption.MessageRecovery
public import CslibFrontier.Crypto.Computational.Encryption.ParityPrediction
public import CslibFrontier.Crypto.Negligible.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Semantic Security, Message Recovery, Parity Prediction, and Asymptotics

Formalizes Section 2.1 (Definitions 2.4–2.15, Theorems 2.4–2.5, and Corollary 2.1) of
`arXiv:2407.18966` (`main.tex`, lines 137–263):

- **Definitions 2.4–2.5** (`main.tex:137-155`): Attack Game 1 (semantic security) and semantic
  security (`semanticSecurityExperiment`, `semanticSecurityAdvantage`, `SemanticallySecureWord`).
- **Definitions 2.6–2.7 & Theorem 2.4** (`main.tex:157-179`): Attack Game 2 (message recovery),
  message recovery security, and the reduction from semantic security
  (`theorem_2_4_messageRecovery_concrete`, `theorem_2_4_semanticSecure_implies_messageRecovery`).
- **Definitions 2.8–2.9 & Theorem 2.5** (`main.tex:181-203`): Attack Game 3 (parity prediction),
  parity prediction security, and the reduction from semantic security
  (`theorem_2_5_parityPrediction_concrete`, `theorem_2_5_semanticSecure_implies_parityPrediction`),
  plus a length-0 sharpness counterexample (`parityWordAdvantage_zero_length_eq_half`).
- **Definition 2.10 & Corollary 2.1** (`main.tex:205-214`): negligible functions (`IsNegligible`),
  equivalence with `Cslib.Crypto.Negligible` (`isNegligible_iff_cslibNegligible`), and the limit
  characterization `lim_{n → ∞} f(n) n^c = 0` (`corollary_2_1_negligible_iff_tendsto`).
- **Definitions 2.11–2.15** (`main.tex:216-263`): super-poly functions (`IsSuperPoly`, guarded
  against totalized `1 / 0 = 0`), poly-bounded functions (`IsPolyBounded`), efficient probabilistic
  algorithms (`IsEfficientRuntime`), system parameterizations (`SystemParameterization`,
  `SpaceFamily`), and computational ciphers (`ComputationalCipher`).

## Formalization notes

1. In Definition 2.11 (`main.tex:216-218`), `f` is super-poly if `1 / f` is negligible; to avoid
   Lean's totalized `1 / 0 = 0` admitting `f = 0`, `IsSuperPoly` requires `∀ᶠ n, f n ≠ 0` alongside
   `IsNegligible (fun n => 1 / f n)`, proved equivalent to `∀ c > 0, ∃ n₀, ∀ n ≥ n₀, n^c < |f n|`.
2. In Theorem 2.4 (`main.tex:177-179`), Attack Game 1 admits only equal-length challenge pairs, so
   the message-recovery reduction requires fixed-length message space `{0, 1}^{msgLen n}` and
   in-domain adversary outputs (`hA_len`).
3. In Theorem 2.5 (`main.tex:201-203`), non-empty bitstrings `1 ≤ msgLen n` are required; for
   `msgLen n = 0`, parity is identically `false` and the constant predictor achieves advantage `1/2`
   (`parityWordAdvantage_zero_length_eq_half`).
-/

public section

namespace Papers.arxiv_2407_18966

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Filter Turing.MultiTapeTM
open scoped NNReal ENNReal Topology

/-! ### Negligible, super-poly, and poly-bounded functions (Defs 2.10–2.12, Cor 2.1) -/

/-- **Definition 2.10 (Negligible function)** (`main.tex:205-207`): `f : ℕ → ℝ` is negligible if
for every `c > 0` there exists `n₀ : ℕ` such that `|f n| < 1 / n ^ c` for all `n ≥ n₀`. -/
def IsNegligible (f : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → |f n| < 1 / (n : ℝ) ^ c

/-- Equivalence between `IsNegligible` (`main.tex:205-207`) and `Cslib.Crypto.Negligible` on
`fun n => Real.toNNReal |f n|`. -/
theorem isNegligible_iff_cslibNegligible (f : ℕ → ℝ) :
    IsNegligible f ↔ Negligible (fun n => Real.toNNReal |f n|) := by
  rw [negligible_iff]
  constructor
  · intro hneg k δ hδ
    have hc : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    obtain ⟨n₀, hn₀⟩ := hneg ((k : ℝ) + 1) hc
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := hδ
    refine ⟨max n₀ (max 1 (Nat.ceil (1 / (δ : ℝ)) + 1)), fun n hn => ?_⟩
    have hn₀' : n₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_ceil : Nat.ceil (1 / (δ : ℝ)) + 1 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hbound := hn₀ n hn₀'
    have hrpow : (n : ℝ) ^ ((k : ℝ) + 1) = (n : ℝ) ^ k * (n : ℝ) := by
      rw [Real.rpow_add hn_pos, Real.rpow_natCast, Real.rpow_one]
    have h1 : (n : ℝ) ^ k * |f n| < 1 / (n : ℝ) := by
      rw [hrpow] at hbound
      have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
      have hmul := mul_lt_mul_of_pos_left hbound hnk_pos
      calc
        (n : ℝ) ^ k * |f n| < (n : ℝ) ^ k * (1 / ((n : ℝ) ^ k * (n : ℝ))) := hmul
        _ = 1 / (n : ℝ) := by field_simp [hnk_pos.ne', hn_pos.ne']
    have hinv : 1 / (n : ℝ) < (δ : ℝ) := by
      have hlt : 1 / (δ : ℝ) < (n : ℝ) := by
        calc
          1 / (δ : ℝ) ≤ (Nat.ceil (1 / (δ : ℝ)) : ℝ) := Nat.le_ceil _
          _ < (Nat.ceil (1 / (δ : ℝ)) : ℝ) + 1 := lt_add_one _
          _ = ((Nat.ceil (1 / (δ : ℝ)) + 1 : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (n : ℝ) := by exact_mod_cast hn_ceil
      rw [div_lt_iff₀ hn_pos]
      have hmul := (div_lt_iff₀ hδ_pos).mp hlt
      linarith
    have hreal : ((n : ℝ≥0) ^ k * Real.toNNReal |f n| : ℝ) < (δ : ℝ) := by
      simpa [Real.coe_toNNReal _ (abs_nonneg _)] using h1.trans hinv
    exact_mod_cast hreal
  · intro hneg c hc
    obtain ⟨m, hm⟩ := hneg (Nat.ceil c) 1 one_pos
    refine ⟨max m 1, fun n hn => ?_⟩
    have hm' : m ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hpow_le : (n : ℝ) ^ c ≤ (n : ℝ) ^ (Nat.ceil c) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (Nat.le_ceil c)
    have hstrict : (n : ℝ) ^ (Nat.ceil c) * |f n| < 1 := by
      have hnn : (((n : ℝ≥0) ^ (Nat.ceil c) * Real.toNNReal |f n| : ℝ≥0) : ℝ) < (1 : ℝ) := by
        exact_mod_cast hm n hm'
      simpa [Real.coe_toNNReal _ (abs_nonneg _)] using hnn
    have hle : (n : ℝ) ^ c * |f n| ≤ (n : ℝ) ^ (Nat.ceil c) * |f n| :=
      mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
    have hnc_pos : (0 : ℝ) < (n : ℝ) ^ c := Real.rpow_pos_of_pos hn_pos c
    rw [lt_div_iff₀ hnc_pos, mul_comm]
    exact lt_of_le_of_lt hle hstrict

/-- **Corollary 2.1** (`main.tex:209-214`): a function `f : ℕ → ℝ` is negligible if and only if
for every `c > 0`, `lim_{n → ∞} f(n) * n ^ c = 0`. -/
theorem corollary_2_1_negligible_iff_tendsto (f : ℕ → ℝ) :
    IsNegligible f ↔ ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ ↦ f n * (n : ℝ) ^ c) atTop (𝓝 0) := by
  constructor
  · intro hneg c hc
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hneg (c + 1) (by linarith)
    refine ⟨max n₀ (max 1 (Nat.ceil (1 / ε) + 1)), fun n hn => ?_⟩
    have hn₀' : n₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_ceil : Nat.ceil (1 / ε) + 1 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hnc_pos : (0 : ℝ) < (n : ℝ) ^ c := Real.rpow_pos_of_pos hn_pos c
    have hbound := hn₀ n hn₀'
    rw [Real.rpow_add hn_pos, Real.rpow_one] at hbound
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hnc_pos]
    have h1 : |f n| * (n : ℝ) ^ c < 1 / (n : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hbound hnc_pos
      calc
        |f n| * (n : ℝ) ^ c < 1 / ((n : ℝ) ^ c * (n : ℝ)) * (n : ℝ) ^ c := hmul
        _ = 1 / (n : ℝ) := by field_simp [hnc_pos.ne', hn_pos.ne']
    have h2 : 1 / (n : ℝ) < ε := by
      have hlt : 1 / ε < (n : ℝ) := by
        calc
          1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
          _ < (Nat.ceil (1 / ε) : ℝ) + 1 := lt_add_one _
          _ = ((Nat.ceil (1 / ε) + 1 : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (n : ℝ) := by exact_mod_cast hn_ceil
      rw [div_lt_iff₀ hn_pos]
      have hmul := (div_lt_iff₀ hε).mp hlt
      linarith
    exact h1.trans h2
  · intro htend c hc
    have hlim := Metric.tendsto_atTop.mp (htend c hc) 1 one_pos
    obtain ⟨n₀, hn₀⟩ := hlim
    refine ⟨max n₀ 1, fun n hn => ?_⟩
    have hn₀' : n₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hnc_pos : (0 : ℝ) < (n : ℝ) ^ c := Real.rpow_pos_of_pos hn_pos c
    have hdist := hn₀ n hn₀'
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hnc_pos] at hdist
    rwa [lt_div_iff₀ hnc_pos]

/-- **Definition 2.11 (Super-poly function)** (`main.tex:216-218`): `f : ℕ → ℝ` is super-poly if
`f` is eventually nonzero and `1 / f` is negligible. (The eventual-nonzero guard prevents Lean's
totalized `1 / 0 = 0` from falsely classifying the zero function as super-poly.) -/
def IsSuperPoly (f : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, f n ≠ 0) ∧ IsNegligible (fun n => 1 / f n)

/-- Semantic characterization of `IsSuperPoly`: `f` is super-poly iff `|f n|` eventually strictly
exceeds `n ^ c` for every `c > 0`. -/
theorem isSuperPoly_iff_eventually_gt_rpow (f : ℕ → ℝ) :
    IsSuperPoly f ↔ ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ c < |f n| := by
  constructor
  · rintro ⟨hnz, hneg⟩ c hc
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp hnz
    obtain ⟨n₂, hn₂⟩ := hneg c hc
    refine ⟨max (max n₁ n₂) 1, fun n hn => ?_⟩
    have hn₁' : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn₂' : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_one : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hfn_pos : 0 < |f n| := abs_pos.mpr (hn₁ n hn₁')
    have hnc_pos : (0 : ℝ) < (n : ℝ) ^ c := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn_one) c
    have hlt := hn₂ n hn₂'
    dsimp only at hlt
    rw [one_div, abs_inv, one_div] at hlt
    exact (inv_lt_inv₀ hfn_pos hnc_pos).mp hlt
  · intro hgt
    constructor
    · obtain ⟨n₀, hn₀⟩ := hgt 1 one_pos
      refine eventually_atTop.mpr ⟨max n₀ 1, fun n hn => ?_⟩
      have hn₀' : n₀ ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hpos : (0 : ℝ) < |f n| := by
        have h1 : (0 : ℝ) < (n : ℝ) ^ (1 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) 1
        exact h1.trans (hn₀ n hn₀')
      exact abs_pos.mp hpos
    · intro c hc
      obtain ⟨n₀, hn₀⟩ := hgt c hc
      refine ⟨max n₀ 1, fun n hn => ?_⟩
      have hn₀' : n₀ ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hnc_pos : (0 : ℝ) < (n : ℝ) ^ c := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) c
      have hlt := hn₀ n hn₀'
      have hfn_pos : 0 < |f n| := hnc_pos.trans hlt
      dsimp only
      rw [one_div, abs_inv, one_div]
      exact (inv_lt_inv₀ hfn_pos hnc_pos).mpr hlt

/-- **Definition 2.12 (Poly-bounded function)** (`main.tex:220-222`): `f : ℕ → ℝ` is poly-bounded
if there exist `c, d > 0` such that `|f n| ≤ n ^ c + d` for all `n : ℕ`. -/
def IsPolyBounded (f : ℕ → ℝ) : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ n : ℕ, |f n| ≤ (n : ℝ) ^ c + d

/-- Every `Cslib.PolynomiallyBounded` natural-number function is `IsPolyBounded` over `ℝ`. -/
theorem isPolyBounded_of_cslib {p : ℕ → ℕ} (hp : Cslib.PolynomiallyBounded p) :
    IsPolyBounded (fun n => (p n : ℝ)) := by
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hp
  have h1 : ∀ n : ℕ, (p n : ℝ) ≤ (c : ℝ) * ((n : ℝ) + 1) ^ d := fun n => by
    exact_mod_cast hcd n
  -- Bound `c * (n + 1)^d ≤ n^(d + 1) + (c + 1) * (2 * (c + 1) + 1)^d + 1`.
  let K : ℕ := c * 2 ^ d + 1
  refine ⟨(d + 1 : ℝ), ((c * (K + 1) ^ d + 1 : ℕ) : ℝ), by positivity, by positivity, fun n => ?_⟩
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  by_cases hn : n ≤ K
  · have hle : (n : ℝ) + 1 ≤ (K : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
    have hpow : ((n : ℝ) + 1) ^ d ≤ ((K : ℝ) + 1) ^ d :=
      pow_le_pow_left₀ (by positivity) hle d
    have hmul : (c : ℝ) * ((n : ℝ) + 1) ^ d ≤ (c : ℝ) * ((K : ℝ) + 1) ^ d :=
      mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg c)
    have hnr : (0 : ℝ) ≤ (n : ℝ) ^ ((d + 1 : ℕ) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hcast : ((c * (K + 1) ^ d + 1 : ℕ) : ℝ) = (c : ℝ) * ((K : ℝ) + 1) ^ d + 1 := by
      push_cast; ring
    rw [hcast]
    have hnr' : (0 : ℝ) ≤ (n : ℝ) ^ ((d : ℝ) + 1) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    linarith [h1 n]
  · push Not at hn
    have hn_ge1 : 1 ≤ n := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_of_lt hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_ge1
    have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
      linarith
    have hpow : ((n : ℝ) + 1) ^ d ≤ (2 : ℝ) ^ d * (n : ℝ) ^ d := by
      calc
        ((n : ℝ) + 1) ^ d ≤ (2 * (n : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) h2n d
        _ = (2 : ℝ) ^ d * (n : ℝ) ^ d := mul_pow 2 (n : ℝ) d
    have hc2 : (c : ℝ) * (2 : ℝ) ^ d ≤ (n : ℝ) := by
      have hK : c * 2 ^ d < n := lt_of_le_of_lt (Nat.le_succ _) hn
      exact_mod_cast le_of_lt hK
    have hmul : (c : ℝ) * ((n : ℝ) + 1) ^ d ≤ (n : ℝ) ^ ((d : ℝ) + 1) := by
      rw [Real.rpow_add hn_pos, Real.rpow_natCast, Real.rpow_one]
      calc
        (c : ℝ) * ((n : ℝ) + 1) ^ d ≤ (c : ℝ) * ((2 : ℝ) ^ d * (n : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg c)
        _ = ((c : ℝ) * (2 : ℝ) ^ d) * (n : ℝ) ^ d := by ring
        _ ≤ (n : ℝ) * (n : ℝ) ^ d := mul_le_mul_of_nonneg_right hc2 (by positivity)
        _ = (n : ℝ) ^ d * (n : ℝ) := mul_comm _ _
    have hd_nonneg : (0 : ℝ) ≤ ((c * (K + 1) ^ d + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith [h1 n]

/-! ### Efficient algorithms, system parameterizations, and ciphers (Defs 2.13–2.15) -/

/-- **Definition 2.13 (Efficient probabilistic algorithm)** (`main.tex:224-226`): a probabilistic
algorithm whose runtime distribution `runtime n x` on inputs `x` of length `≤ inputBound n` exceeds
some poly-bounded bound `τ n` with at most negligible probability `ε n`. -/
def IsEfficientRuntime (inputBound : ℕ → ℕ)
    (runtime : (n : ℕ) → {x : List Bool // x.length ≤ inputBound n} → PMF ℕ) : Prop :=
  Cslib.PolynomiallyBounded inputBound ∧
    ∃ (τ ε : ℕ → ℝ), IsPolyBounded τ ∧ IsNegligible ε ∧
      ∀ (n : ℕ) (x : {x : List Bool // x.length ≤ inputBound n}),
        (runtime n x).toOuterMeasure {t : ℕ | τ n < (t : ℝ)} ≤ ENNReal.ofReal (ε n)

/-- Any algorithm whose worst-case runtime is bounded by a `Cslib.PolynomiallyBounded` function
satisfies `IsEfficientRuntime` with negligible overflow probability `ε = 0`. -/
theorem isEfficientRuntime_of_polyBounded_bound {inputBound timeBound : ℕ → ℕ}
    (hIn : Cslib.PolynomiallyBounded inputBound) (hTime : Cslib.PolynomiallyBounded timeBound)
    (runtime : (n : ℕ) → {x : List Bool // x.length ≤ inputBound n} → PMF ℕ)
    (hle : ∀ n x t, t ∈ (runtime n x).support → t ≤ timeBound n) :
    IsEfficientRuntime inputBound runtime := by
  refine ⟨hIn, fun n => (timeBound n : ℝ), fun _ => 0, isPolyBounded_of_cslib hTime, ?_, ?_⟩
  · intro c hc
    refine ⟨1, fun n hn => ?_⟩
    rw [abs_zero]
    exact div_pos one_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) c)
  · intro n x
    have hzero : (runtime n x).toOuterMeasure {t : ℕ | (timeBound n : ℝ) < (t : ℝ)} = 0 := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_eq_zero_iff.mpr fun t => ?_
      by_cases ht : t ∈ {t : ℕ | (timeBound n : ℝ) < (t : ℝ)}
      · rw [Set.indicator_of_mem ht]
        by_contra hne
        have hmem : t ∈ (runtime n x).support := (PMF.mem_support_iff _ _).mpr hne
        have h1 : (t : ℝ) ≤ (timeBound n : ℝ) := by exact_mod_cast hle n x t hmem
        exact not_lt_of_ge h1 ht
      · exact Set.indicator_of_notMem ht _
    rw [hzero]
    exact bot_le

/-- **Definition 2.14 (System parameterization)** (`main.tex:228-230`): an efficient probabilistic
algorithm `P` outputting a system parameter `Λ ∈ {0, 1}^{≤ p(λ)}` on security parameter `λ`. -/
@[ext]
structure SystemParameterization where
  /-- Probabilistic parameter generation algorithm `P(λ)`. -/
  gen : ℕ → ProbComp (List Bool)
  /-- `P` is uniform strict PPT. -/
  gen_isPPT : IsPPTOn encUnary encBits gen
  /-- Polynomial upper bound on parameter bit-length. -/
  lenBound : ℕ → ℕ
  /-- `lenBound` is polynomially bounded. -/
  polyBounded_len : Cslib.PolynomiallyBounded lenBound
  /-- Every generated system parameter has bit-length at most `lenBound λ`. -/
  len_le : ∀ n Λ, Λ ∈ (ProbComp.eval (gen n)).support → Λ.length ≤ lenBound n

/-- **Definition 2.14 (Family of spaces with system parameterization `P`)** (`main.tex:231-233`):
a collection `S_{λ, Λ}` of finite sets of bit strings of polynomially bounded length. -/
@[ext]
structure SpaceFamily (P : SystemParameterization) where
  /-- Finite set `S_{λ, Λ}` of bit strings for each security parameter `λ` and parameter `Λ`. -/
  carrier : ℕ → List Bool → Finset (List Bool)
  /-- Polynomial upper bound on string lengths in `S_{λ, Λ}`. -/
  elemLenBound : ℕ → ℕ
  /-- `elemLenBound` is polynomially bounded. -/
  polyBounded_elemLen : Cslib.PolynomiallyBounded elemLenBound
  /-- Every string in `S_{λ, Λ}` has length at most `elemLenBound λ`. -/
  elem_len_le : ∀ n Λ, Λ ∈ (ProbComp.eval (P.gen n)).support →
    ∀ s ∈ carrier n Λ, s.length ≤ elemLenBound n

/-- **Definition 2.14 (Efficiently recognizable family of spaces)** (`main.tex:234-235`):
there is a deterministic polynomial-time algorithm deciding `s ∈ S_{λ, Λ}` on inputs `(λ, Λ, s)`.
(Corrects the typo `λ ∈ S_{λ, Λ}` in `main.tex:234` to `s ∈ S_{λ, Λ}`.) -/
def SpaceFamily.EfficientlyRecognizable {P : SystemParameterization} (S : SpaceFamily P) : Prop :=
  ∃ recAlg : ℕ × List Bool × List Bool → Bool,
    ComputableInPolyTime recAlg (encPair encUnary (encPair encBits encBits)) encBool ∧
    ∀ n Λ, Λ ∈ (ProbComp.eval (P.gen n)).support →
      ∀ s : List Bool, s.length ≤ S.elemLenBound n →
        recAlg (n, Λ, s) = decide (s ∈ S.carrier n Λ)

/-- **Definition 2.14 (Efficiently sampleable family of spaces)** (`main.tex:236-237`):
there is a uniform PPT algorithm outputting a uniformly random element of `S_{λ, Λ}`. -/
def SpaceFamily.EfficientlySampleable {P : SystemParameterization} (S : SpaceFamily P) : Prop :=
  ∃ sampleAlg : ℕ × List Bool → ProbComp (List Bool),
    IsPPTOn (encPair encUnary encBits) encBits sampleAlg ∧
    ∀ n Λ, Λ ∈ (ProbComp.eval (P.gen n)).support →
      ∃ hne : (S.carrier n Λ).Nonempty,
        ProbComp.eval (sampleAlg (n, Λ)) = PMF.uniformOfFinset (S.carrier n Λ) hne

/-- **Definition 2.14 (Efficient length function on a family of spaces)** (`main.tex:238-239`):
there is a deterministic polynomial-time algorithm assigning a non-negative integer length bounded
by `S.elemLenBound λ` to each `s ∈ S_{λ, Λ}`. -/
def SpaceFamily.HasEfficientLength {P : SystemParameterization} (S : SpaceFamily P) : Prop :=
  ∃ lenAlg : ℕ × List Bool × List Bool → ℕ,
    ComputableInPolyTime lenAlg (encPair encUnary (encPair encBits encBits)) encUnary ∧
    ∀ n Λ, Λ ∈ (ProbComp.eval (P.gen n)).support →
      ∀ s ∈ S.carrier n Λ, lenAlg (n, Λ, s) ≤ S.elemLenBound n

/-- **Definition 2.15 (Computational cipher)** (`main.tex:242-263`): algorithms `(Enc, Dec)` over
key, message, and ciphertext space families `(K, M, C)` parameterized by `P`, with recognizability,
key sampleability, message length function, polynomial-time efficiency, and perfect correctness. -/
structure ComputationalCipher (P : SystemParameterization) where
  /-- Family of key spaces `K_{λ, Λ}`. -/
  keySpace : SpaceFamily P
  /-- Family of message spaces `M_{λ, Λ}`. -/
  msgSpace : SpaceFamily P
  /-- Family of ciphertext spaces `C_{λ, Λ}`. -/
  ctSpace : SpaceFamily P
  /-- `K` is efficiently recognizable. -/
  keySpace_rec : keySpace.EfficientlyRecognizable
  /-- `M` is efficiently recognizable. -/
  msgSpace_rec : msgSpace.EfficientlyRecognizable
  /-- `C` is efficiently recognizable. -/
  ctSpace_rec : ctSpace.EfficientlyRecognizable
  /-- `K` is efficiently sampleable. -/
  keySpace_sample : keySpace.EfficientlySampleable
  /-- `M` has an efficient length function. -/
  msgSpace_len : msgSpace.HasEfficientLength
  /-- Efficient probabilistic encryption algorithm `Enc(λ, Λ; k, m)`. -/
  enc : ℕ × List Bool × List Bool × List Bool → ProbComp (List Bool)
  /-- `Enc` is uniform strict PPT. -/
  enc_isPPT : IsPPTOn (encPair encUnary (encPair encBits (encPair encBits encBits))) encBits enc
  /-- Efficient deterministic decryption algorithm `Dec(λ, Λ; k, c)` (`none` denotes reject). -/
  dec : ℕ × List Bool × List Bool × List Bool → Option (List Bool)
  /-- `Dec` is computable in polynomial time. -/
  dec_polyTime : ComputableInPolyTime dec
    (encPair encUnary (encPair encBits (encPair encBits encBits))) (encOption encBits)
  /-- On valid `(λ, Λ, k, c)`, every non-rejecting decryption output lies in `M_{λ, Λ}`. -/
  dec_mem_msgSpace : ∀ n Λ, Λ ∈ (ProbComp.eval (P.gen n)).support →
    ∀ k ∈ keySpace.carrier n Λ, ∀ c ∈ ctSpace.carrier n Λ, ∀ m,
      dec (n, Λ, k, c) = some m → m ∈ msgSpace.carrier n Λ
  /-- Every ciphertext produced on valid inputs lies in `C_{λ, Λ}` and decrypts to `m`. -/
  correct : ∀ n Λ, Λ ∈ (ProbComp.eval (P.gen n)).support →
    ∀ k ∈ keySpace.carrier n Λ, ∀ m ∈ msgSpace.carrier n Λ,
    ∀ c ∈ (ProbComp.eval (enc (n, Λ, k, m))).support,
      c ∈ ctSpace.carrier n Λ ∧ dec (n, Λ, k, c) = some m

/-! ### Attack Games 1–3 and Theorems 2.4–2.5 (Defs 2.4–2.9, Thms 2.4–2.5) -/

/-- **Definition 2.4 (Attack Game 1 — concrete semantic security experiment)** (`main.tex:137-151`):
one-time left-or-right indistinguishability experiment for a cipher `E`. -/
noncomputable abbrev semanticSecurityExperiment {K M C σ : Type} (E : Cipher K M C)
    (sampleKey : ProbComp K) (valid : M → M → Bool)
    (A : TwoStage Unit (MessagePair M) C Bool σ) (b : Bool) : Experiment :=
  E.oneTimeExperiment sampleKey valid A b

/-- **Definition 2.4 (Semantic security advantage `SSadv`)** (`main.tex:149`):
`|Pr[W₀] - Pr[W₁]|` in Attack Game 1. -/
noncomputable abbrev semanticSecurityAdvantage {K M C σ : Type} (E : Cipher K M C)
    (sampleKey : ProbComp K) (valid : M → M → Bool)
    (A : TwoStage Unit (MessagePair M) C Bool σ) : ℝ≥0 :=
  Experiment.advantage (semanticSecurityExperiment E sampleKey valid A false)
    (semanticSecurityExperiment E sampleKey valid A true)

/-- **Definition 2.5 (Semantic security for word ciphers)** (`main.tex:153-155`): a symmetric
cipher with uniform `keyLen n`-bit keys is semantically secure on admissible pairs `valid` iff
every uniform strict PPT two-stage adversary has negligible advantage in Attack Game 1. -/
abbrev SemanticallySecureWord (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool)) : Prop :=
  DEMOneTimeKeyINDCPAOn valid encBits keyLen encryptSym

/-- **Definition 2.6 (Attack Game 2 — concrete message recovery experiment)** (`main.tex:157-171`):
uniform message `m ∈ M`, key `k ← sampleKey`, ciphertext `c ← Enc(k, m)`, adversary wins iff
`m' = m`. -/
noncomputable abbrev messageRecoveryGame {K M C : Type} (E : Cipher K M C)
    [Fintype M] [Nonempty M] [DecidableEq M]
    (sampleKey : ProbComp K) (A : C → ProbComp M) : Experiment :=
  messageRecoveryExperiment E sampleKey A

/-- **Definition 2.6 (Concrete message recovery advantage `MRadv`)** (`main.tex:169`):
`|Pr[W] - 1 / |M||`. -/
noncomputable abbrev messageRecoveryAdv {K M C : Type} (E : Cipher K M C)
    [Fintype M] [Nonempty M] [DecidableEq M]
    (sampleKey : ProbComp K) (A : C → ProbComp M) : ℝ≥0 :=
  messageRecoveryAdvantage E sampleKey A

/-- **Definition 2.7 (Message recovery security for `{0, 1}^{msgLen n}`)** (`main.tex:173-175`):
every uniform strict PPT adversary outputting `msgLen n`-bit guesses has negligible message
recovery advantage. -/
def MessageRecoverySecureWord (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool)) : Prop :=
  ∀ A : ℕ → List Bool → ProbComp (List Bool),
    IsPPTOn (encPair encUnary encBits) encBits (fun ⟨n, ct⟩ => A n ct) →
    (∀ n ct mHat, mHat ∈ (ProbComp.eval (A n ct)).support → mHat.length = msgLen n) →
    Negligible (messageRecoveryWordAdvantage msgLen keyLen encryptSym A)

/-- **Theorem 2.4 (concrete reduction identity)** (`main.tex:177-179`): for any cipher `E` over
`(K, M, C)` with finite nonempty `M` and admissible predicate accepting all pairs in `M`,
`MRadv[A, E] = SSadv[B, E]` for the explicit reduction `B = messageRecoveryReduction`. -/
theorem theorem_2_4_messageRecovery_concrete {K M C : Type} (E : Cipher K M C)
    [Fintype M] [Nonempty M] [DecidableEq M] (sampleKey : ProbComp K)
    {valid : M → M → Bool} (hvalid : ∀ m₀ m₁ : M, valid m₀ m₁ = true)
    (A : C → ProbComp M) :
    messageRecoveryAdv E sampleKey A =
      semanticSecurityAdvantage E sampleKey valid
        (messageRecoveryReduction (ProbComp.uniform M) A) :=
  messageRecoveryAdvantage_eq_advantage_messageRecoveryReduction E sampleKey hvalid A

/-- **Theorem 2.4 (asymptotic)** (`main.tex:177-179`): if a cipher over `{0, 1}^{msgLen n}` is
semantically secure (for polynomial-time `msgLen`), then it is secure against message recovery. -/
theorem theorem_2_4_semanticSecure_implies_messageRecovery {msgLen keyLen : ℕ → ℕ}
    {encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hsec : SemanticallySecureWord
      (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n) keyLen encryptSym)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) :
    MessageRecoverySecureWord msgLen keyLen encryptSym :=
  fun _ hA hA_len => hsec.negligible_messageRecoveryWordAdvantage hmsgLen hA hA_len

/-- **Definition 2.8 (Attack Game 3 — concrete parity prediction experiment)**
(`main.tex:181-195`): uniform `m ∈ {0, 1}^L`, key `k ← sampleKey`, adversary outputs `b'` and wins
iff `b' = parity(m)`. -/
noncomputable abbrev parityPredictionGame {K C : Type} {L : ℕ} (E : Cipher K (BitString L) C)
    (sampleKey : ProbComp K) (A : C → ProbComp Bool) : Experiment :=
  parityExperiment E sampleKey A

/-- **Definition 2.8 (Concrete parity prediction advantage `Parityadv`)** (`main.tex:193`):
`|Pr[W] - 1 / 2|`. -/
noncomputable abbrev parityPredictionAdv {K C : Type} {L : ℕ} (E : Cipher K (BitString L) C)
    (sampleKey : ProbComp K) (A : C → ProbComp Bool) : ℝ≥0 :=
  parityAdvantage E sampleKey A

/-- **Definition 2.9 (Parity prediction security for `{0, 1}^{msgLen n}`)** (`main.tex:197-199`):
every uniform strict PPT adversary has negligible parity prediction advantage. -/
def ParityPredictionSecureWord (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool)) : Prop :=
  ∀ A : ℕ → List Bool → ProbComp Bool,
    IsPPTOn (encPair encUnary encBits) encBool (fun ⟨n, ct⟩ => A n ct) →
    Negligible (parityWordAdvantage msgLen keyLen encryptSym A)

/-- **Theorem 2.5 (concrete reduction identity)** (`main.tex:201-203`): for any cipher `E` over
bitstrings of length `L ≥ 1`, `Parityadv[A, E] = (1 / 2) * SSadv[B, E]` for the explicit reduction
`B = parityReduction`. -/
theorem theorem_2_5_parityPrediction_concrete {K C : Type} {L : ℕ} (E : Cipher K (BitString L) C)
    (sampleKey : ProbComp K) (hL : 1 ≤ L) {valid : BitString L → BitString L → Bool}
    (hvalid : ∀ m₀ : BitString L, valid m₀ (flipLastBitString hL m₀) = true)
    (A : C → ProbComp Bool) :
    (parityPredictionAdv E sampleKey A : ℝ) =
      (1 / 2 : ℝ) *
        (semanticSecurityAdvantage E sampleKey valid
          (parityReduction (ProbComp.uniform (BitString L))
            (flipLastBitString hL) (Cslib.parity L) A) : ℝ) :=
  parityAdvantage_eq_half_mul_advantage_parityReduction E sampleKey hL hvalid A

/-- **Theorem 2.5 (asymptotic)** (`main.tex:201-203`): if a cipher over non-empty bitstrings
`{0, 1}^{msgLen n}` (`1 ≤ msgLen n`, `msgLen` polynomial-time) is semantically secure, then it is
secure against parity prediction. -/
theorem theorem_2_5_semanticSecure_implies_parityPrediction {msgLen keyLen : ℕ → ℕ}
    {encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hsec : SemanticallySecureWord
      (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n) keyLen encryptSym)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hpos : ∀ n, 1 ≤ msgLen n) :
    ParityPredictionSecureWord msgLen keyLen encryptSym :=
  fun _ hA => hsec.negligible_parityWordAdvantage hmsgLen hpos hA

/-- Sharpness witness for Theorem 2.5 (`main.tex:201-203`): if `msgLen n = 0`, then the empty
message has deterministic parity `false`, so the constant-`false` predictor wins with probability
`1` and achieves non-negligible advantage `1 / 2`. -/
theorem parityWordAdvantage_zero_length_eq_half (keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool)) (n : ℕ) :
    parityWordAdvantage (fun _ => 0) keyLen encryptSym (fun _ _ => pure false) n = 1 / 2 := by
  have heval : ProbComp.eval
      (parityWordExperiment (fun _ => 0) keyLen encryptSym (fun _ _ => pure false) n) =
      PMF.pure true := by
    simp only [parityWordExperiment, BitString.eval_sampleList, BitString.uniformList,
      BitString.wordParity, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map,
      Function.comp_def, List.ofFn_zero, List.foldr_nil, PMF.pure_bind, beq_self_eq_true,
      PMF.bind_const]
  rw [parityWordAdvantage]
  apply NNReal.coe_injective
  rw [Game.coe_guessingAdvantage, heval]
  simp [Game.succProbability]
  norm_num

/-! ### Non-vacuity witnesses -/

/-- Non-vacuity witnesses for Definitions 2.10–2.12: `(1/2)^n` is negligible, `2^n` is super-poly,
and `n^2 + 1` is poly-bounded. -/
theorem nonvacuity_asymptotic_classes :
    IsNegligible (fun n : ℕ => (1 / 2 : ℝ) ^ n) ∧
      IsSuperPoly (fun n : ℕ => (2 : ℝ) ^ n) ∧
      IsPolyBounded (fun n : ℕ => (n : ℝ) ^ 2 + 1) := by
  have hneg_half : IsNegligible (fun n : ℕ => (1 / 2 : ℝ) ^ n) := by
    rw [isNegligible_iff_cslibNegligible]
    have hgeom : Negligible (fun n : ℕ => ((1 / 2 : ℝ≥0) ^ n)) :=
      negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)
    refine hgeom.congr fun n => ?_
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (abs_nonneg _), abs_of_nonneg (pow_nonneg (by norm_num) n)]
    norm_num
  refine ⟨hneg_half, ?_, ?_⟩
  · refine ⟨eventually_atTop.mpr ⟨0, fun n _ => by positivity⟩, ?_⟩
    have heq : (fun n : ℕ => 1 / (2 : ℝ) ^ n) = (fun n : ℕ => (1 / 2 : ℝ) ^ n) := by
      ext n; rw [one_div_pow]
    rwa [heq]
  · refine ⟨2, 1, by norm_num, by norm_num, fun n => ?_⟩
    rw [abs_of_nonneg (by positivity), Real.rpow_two]

/-- Non-vacuity witness for Theorems 2.4–2.5: the `(n + 1)`-bit word one-time pad is semantically
secure, hence secure against both message recovery and parity prediction. -/
theorem nonvacuity_semantic_messageRecovery_parity_otp :
    SemanticallySecureWord
        (fun n _ m₀ m₁ => m₀.length == (n + 1) && m₁.length == (n + 1))
        (fun n => n + 1) (otpKeyWordEncrypt (fun n => n + 1)) ∧
      MessageRecoverySecureWord (fun n => n + 1) (fun n => n + 1)
        (otpKeyWordEncrypt (fun n => n + 1)) ∧
      ParityPredictionSecureWord (fun n => n + 1) (fun n => n + 1)
        (otpKeyWordEncrypt (fun n => n + 1)) := by
  have hlen : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_succ
  have hval : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool × List Bool =>
        x.2.2.1.length == (x.1 + 1) && x.2.2.2.length == (x.1 + 1))
      (encChallengePairInput encBits) encBool := by
    polytime
  have hsec : SemanticallySecureWord
      (fun n _ m₀ m₁ => m₀.length == (n + 1) && m₁.length == (n + 1))
      (fun n => n + 1) (otpKeyWordEncrypt (fun n => n + 1)) :=
    (demOneTimeKeyINDCPA_otpKeyWordEncrypt (fun n => n + 1)).demOneTimeKeyINDCPAOn hval
  exact ⟨hsec,
    theorem_2_4_semanticSecure_implies_messageRecovery hsec hlen,
    theorem_2_5_semanticSecure_implies_parityPrediction hsec hlen (fun n => Nat.succ_pos n)⟩

/-- Non-vacuity witness for Definitions 2.14–2.15: a trivial system parameterization and the
`n`-bit word one-time pad instantiate `SystemParameterization`, `SpaceFamily`, and
`ComputationalCipher`. -/
theorem nonvacuity_computationalCipher_inhabited :
    ∃ P : SystemParameterization, Nonempty (ComputationalCipher P) := by
  let P : SystemParameterization :=
    { gen := fun _ => pure []
      gen_isPPT := ComputableInPolyTime.isPPTOn (ComputableInPolyTime.const ([] : List Bool))
      lenBound := fun _ => 0
      polyBounded_len := Cslib.polynomiallyBounded_iff_le.mpr ⟨0, 0, fun _ => by simp⟩
      len_le := fun n Λ hΛ => by
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hΛ
        simp [hΛ] }
  let S : SpaceFamily P :=
    { carrier := fun n _ => Finset.univ.image (fun b : BitString n => List.ofFn b)
      elemLenBound := id
      polyBounded_elemLen := Cslib.polynomiallyBounded_iff_le.mpr ⟨1, 1, fun n => by simp⟩
      elem_len_le := fun n _ _ s hs => by
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hs
        simp }
  have hmem_iff : ∀ (n : ℕ) (Λ s : List Bool), s ∈ S.carrier n Λ ↔ s.length = n := by
    intro n Λ s
    constructor
    · intro hs
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hs
      simp
    · intro hlen
      exact Finset.mem_image.mpr ⟨BitString.ofList n s, Finset.mem_univ _,
        BitString.ofFn_ofList hlen⟩
  have hrec : S.EfficientlyRecognizable := by
    refine ⟨fun p => p.2.2.length == p.1, ?_, fun n Λ _ s _ => ?_⟩
    · have hp1 := ComputableInPolyTime.fst encUnary (encPair encBits encBits)
      have hps := (ComputableInPolyTime.snd encUnary (encPair encBits encBits)).snd'
      exact hps.length_bits_comp.beq hp1
    · rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      exact (hmem_iff n Λ s).symm
  have hsample : S.EfficientlySampleable := by
    refine ⟨fun p => BitString.sampleList p.1, ?_, fun n Λ _ => ?_⟩
    · ppt
    · have hne : (S.carrier n Λ).Nonempty :=
        ⟨List.replicate n false, (hmem_iff n Λ _).mpr (List.length_replicate)⟩
      refine ⟨hne, ?_⟩
      have hinj : Function.Injective (List.ofFn : BitString n → List Bool) :=
        fun a b hab => by
          have := congrArg (BitString.ofList n) hab
          simpa [BitString.ofList_ofFn] using this
      have hcard : (S.carrier n Λ).card = Fintype.card (BitString n) := by
        rw [show S.carrier n Λ = Finset.univ.image (List.ofFn : BitString n → List Bool) from rfl,
          Finset.card_image_of_injective _ hinj, Finset.card_univ]
      ext s
      rw [BitString.eval_sampleList, BitString.uniformList, PMF.map_apply,
        PMF.uniformOfFinset_apply, hcard]
      by_cases hs : s ∈ S.carrier n Λ
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hs
        rw [ite_eq_left_of_eq_true _ _ (eq_true hs), tsum_eq_single b]
        · simp [PMF.uniformOfFintype_apply]
        · intro b' hb'
          have hne' : List.ofFn b ≠ List.ofFn b' := fun h => hb' (hinj h.symm)
          simp [hne']
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
        refine tsum_eq_zero_iff.mpr fun b => ?_
        have hne' : s ≠ List.ofFn b :=
          fun h => hs (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b))
        simp [hne']
  have hlenFn : S.HasEfficientLength := by
    refine ⟨fun p => p.2.2.length, by polytime, fun n Λ hΛ s hs => S.elem_len_le n Λ hΛ s hs⟩
  have hprep : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool => (p.1, p.2.2.1, p.2.2.2))
      (encPair encUnary (encPair encBits (encPair encBits encBits)))
      (encKeyedInput encBits) := by
    have h1 := ComputableInPolyTime.fst encUnary (encPair encBits (encPair encBits encBits))
    have h2 := (ComputableInPolyTime.snd encUnary (encPair encBits (encPair encBits encBits))).snd'
    have h2' : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × List Bool => (p.2.2.1, p.2.2.2))
        (encPair encUnary (encPair encBits (encPair encBits encBits)))
        (encPair encBits encBits) :=
      h2.fst'.pair h2.snd'
    exact h1.pair h2'
  have henc_ppt : IsPPTOn (encPair encUnary (encPair encBits (encPair encBits encBits))) encBits
      (fun p => otpWordEncrypt p.1 p.2.2.1 p.2.2.2) :=
    isPPTOn_otpWordEncrypt.preprocess
      (input := encPair encUnary (encPair encBits (encPair encBits encBits)))
      (prepare := fun p => (p.1, p.2.2.1, p.2.2.2)) hprep
  have hdec_pt : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool => some (otpWordDecrypt p.1 p.2.2.1 p.2.2.2))
      (encPair encUnary (encPair encBits (encPair encBits encBits))) (encOption encBits) :=
    (ComputableInPolyTime.optionSome encBits).comp
      (computableInPolyTime_otpWordDecrypt.comp hprep)
  refine ⟨P, ⟨{
    keySpace := S
    msgSpace := S
    ctSpace := S
    keySpace_rec := hrec
    msgSpace_rec := hrec
    ctSpace_rec := hrec
    keySpace_sample := hsample
    msgSpace_len := hlenFn
    enc := fun p => otpWordEncrypt p.1 p.2.2.1 p.2.2.2
    enc_isPPT := henc_ppt
    dec := fun p => some (otpWordDecrypt p.1 p.2.2.1 p.2.2.2)
    dec_polyTime := hdec_pt
    dec_mem_msgSpace := fun n Λ _ k _ c _ m hm => by
      injection hm with hm'
      rw [← hm']
      exact (hmem_iff n Λ _).mpr (BitString.length_listXor n _)
    correct := fun n Λ _ k _ m hm c hc => by
      have hm_len : m.length = n := (hmem_iff n Λ m).mp hm
      simp only [otpWordEncrypt, otpKeyWordEncrypt, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hc
      subst hc
      exact ⟨(hmem_iff n Λ _).mpr (BitString.length_listXor n _),
        congrArg some (otpWordDecrypt_otpWordEncrypt k hm_len)⟩
  }⟩⟩

end Papers.arxiv_2407_18966

end
