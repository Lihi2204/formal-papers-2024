module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cocconi, Letian Chen, "On the
   efficiency of an autonomous dynamic Szilard engine operating on a single active particle",
   arXiv:2401.08496 (v1), https://arxiv.org/abs/2401.08496v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.CycleFlux
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direct Measurement in an Autonomous Dynamic Szilard Engine

This module formalizes Section II (Direct measurement, Eqs. (1)–(13)) of Luca Cocconi and
Letian Chen, *On the efficiency of an autonomous dynamic Szilard engine operating on a single
active particle* (`arXiv:2401.08496v1`), under standard Lean axioms.

## Main Definitions

* `Papers.arxiv_2401_08496.directSpin`: binary spin representation `true ↦ 1`, `false ↦ -1`.
* `Papers.arxiv_2401_08496.directAuxColMatrix` and `Papers.arxiv_2401_08496.directGenerator`:
  conditional column-convention rate matrix for the measurement device `s` (Eq. (2)) and the
  joint four-state Markov generator on `(w, s) ∈ Bool × Bool`.
* `Papers.arxiv_2401_08496.directStationary`: steady-state joint distribution `π_{w,s}` (Eq. (3)).
* `Papers.arxiv_2401_08496.freeRnTEPR`, `Papers.arxiv_2401_08496.reservoirBias`,
  `Papers.arxiv_2401_08496.directMarkovEPR`, `Papers.arxiv_2401_08496.directPositionalOMDiff`,
  and `Papers.arxiv_2401_08496.directExcessEPR`: free run-and-tumble entropy production rate,
  chemical reservoir bias, Schnakenberg four-state Markov entropy production rate (Eq. (5)),
  Onsager–Machlup positional action difference (Eq. (6)), and excess entropy production rate.
* `Papers.arxiv_2401_08496.maxExtractablePower`, `Papers.arxiv_2401_08496.directAvgPower`,
  `Papers.arxiv_2401_08496.directSpinCorr`, `Papers.arxiv_2401_08496.directNaiveForce`,
  `Papers.arxiv_2401_08496.directNaivePower`, `Papers.arxiv_2401_08496.directNaiveCritError`,
  and `Papers.arxiv_2401_08496.directNaiveEfficiency`: naïve direct-measurement protocol,
  extracted power (Eq. (7)), steady-state spin correlation (Eq. (8)), and informational
  efficiency (Eq. (9)).
* `Papers.arxiv_2401_08496.directCondProb`, `Papers.arxiv_2401_08496.directBayesianForce`,
  `Papers.arxiv_2401_08496.directBayesianPower`, and
  `Papers.arxiv_2401_08496.directBayesianEfficiency`: posterior probabilities `π_{w|s}`,
  Bayesian feedback protocol (Eq. (10)), extracted power (Eq. (11)), and informational
  efficiency (Eq. (12)).

## Main Results

* `Papers.arxiv_2401_08496.directGenerator_isMarkovGenerator` and
  `Papers.arxiv_2401_08496.directGenerator_isIrreducibleGenerator`: Markov generator and
  irreducibility properties of the joint `(w, s)` rate matrix.
* `Papers.arxiv_2401_08496.directGenerator_vecMul_stationary_eq_zero` and
  `Papers.arxiv_2401_08496.directGenerator_stationary_exp_invariant`: stationarity of
  `directStationary` and invariance under the matrix exponential semigroup `exp (t • Q)`.
* `Papers.arxiv_2401_08496.directMarkovEPR_eq` and
  `Papers.arxiv_2401_08496.directExcessEPR_eq_directMarkovEPR`: closed-form Schnakenberg
  entropy production rate and equality with the excess entropy production rate under the
  dual-reversed protocol convention `F†(s) = -F(s)`.
* `Papers.arxiv_2401_08496.directNaivePower_eq`,
  `Papers.arxiv_2401_08496.directNaiveEfficiency_eq`,
  `Papers.arxiv_2401_08496.directNaive_malgaretti_pagonabarraga`, and
  `Papers.arxiv_2401_08496.tendsto_directNaiveEfficiency_atTop`: power, efficiency, relation to
  total-dissipation efficiency, and unbounded growth as `ν → ∞`.
* `Papers.arxiv_2401_08496.directAvgPower_le_directBayesianPower`,
  `Papers.arxiv_2401_08496.directBayesianPower_eq`,
  `Papers.arxiv_2401_08496.directNaivePower_lt_directBayesianPower`,
  `Papers.arxiv_2401_08496.directBayesianEfficiency_eq`, and
  `Papers.arxiv_2401_08496.tendsto_directBayesianEfficiency_nhdsLT_half`: optimality of the
  Bayesian protocol among all `s`-dependent protocols, strict power dominance over the naïve
  protocol, corrected efficiency formula, and decoupling-limit efficiency (Eq. (13)).

## Formalization Notes

1. **Equation (2) (`w = -1` block sign placement)**: In `arXiv:2401.08496v1` Eq. (2), the
   column-convention rate matrix `\Xi_s` for `w = -1` is written with entries
   `m * [[1 - ε, ε], [-(1 - ε), -ε]]`, placing the minus sign on the off-diagonal `(2, 1)`
   entry instead of the diagonal `(1, 1)` entry (making the diagonal positive for `m > 0, ε < 1`).
   The physically consistent matrix is `directAuxColMatrix m ε false` with entries
   `m * [[-(1 - ε), ε], [1 - ε, -ε]]`, whose transpose matches the `w = false` block of
   `directGenerator` (up to the `-α I` diagonal tumbling exit rate);
   `erratum_eq2_literal_diag_pos` witnesses the sign discrepancy.
2. **Equations (7), (9) and critical error `\epsilon_c` (factor-of-2 and `4\epsilon` typos)**:
   Evaluating `-\langle F_{\rm ext}^{\rm (n)}(s)(\nu w + F_{\rm ext}^{\rm (n)}(s))\rangle` with
   `F_{\rm ext}^{\rm (n)}(s) = -s\nu/2` gives `\frac{\nu^2}{2}[\langle ws\rangle - \frac{1}{2}
   \langle s^2\rangle] = \dot{W}_{\rm max} \frac{m(1 - 4\epsilon) - 2\alpha}{2\alpha + m}` and
   `\epsilon_c = \frac{m - 2\alpha}{4m}`. In `arXiv:2401.08496v1` Eq. (7) (and consequently Eq. (9)
   and `\epsilon_c = \frac{m - 2\alpha}{2m}`), the prefactor is written `\frac{\nu^2}{4}` and the
   right-hand side is written `\dot{W}_{\rm max} \frac{m(1/2 - \epsilon) - \alpha}{2\alpha + m}`,
   losing both an overall factor of `2` and a factor of `2` multiplying `\epsilon`;
   `erratum_eq7_naive_power_gt_bayesian` witnesses that at `α = 1/100, m = 1, ε = 2/5, ν = 2`
   the printed Eq. (7) expression exceeds the Bayesian optimal power while the actual naïve power
   is strictly negative.
3. **Equations (12)–(13) (`m + 4α` denominator typo)**: Dividing Eq. (11)
   `\dot{W}_{\rm max} m^2 (1 - 2ε)^2 / (2α + m)^2` by `\beta^{-1} \dot{\mathcal{S}}_{\rm exc}`
   from Eq. (5) yields `\beta \dot{W}_{\rm max} m (1 - 2ε) / (α (2α + m) \ln((1 - ε)/ε))`
   with decoupling limit `\beta \dot{W}_{\rm max} m / (2α (2α + m))`. In `arXiv:2401.08496v1`
   Eqs. (12)–(13), `2α + m` is misprinted as `m + 4α`; `erratum_eq12_denominator_ne` disproves
   the misprinted denominator at `α = 1, m = 1, ε = 1/4, ν = 2, β = 1`.
-/

public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace Papers.arxiv_2401_08496

/-! ### 1. Binary State Representation -/

/-- Binary spin sign map `true ↦ 1`, `false ↦ -1` representing `w, s ∈ {+1, -1}`. -/
def directSpin (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Definitional expansion of `directSpin`. -/
theorem directSpin_def : directSpin = fun b ↦ if b then 1 else -1 := by
  ext b
  simp [directSpin]

/-- Pointwise evaluation of `directSpin`. -/
@[simp]
theorem directSpin_apply (b : Bool) : directSpin b = if b then 1 else -1 := by
  simp [directSpin]

/-- `directSpin true = 1`. -/
theorem directSpin_true : directSpin true = 1 := by
  simp [directSpin]

/-- `directSpin false = -1`. -/
theorem directSpin_false : directSpin false = -1 := by
  simp [directSpin]

/-- Negating a boolean negates its spin value. -/
theorem directSpin_not (b : Bool) : directSpin (!b) = -directSpin b := by
  cases b <;> simp

/-- Every binary spin squares to `1`. -/
theorem directSpin_sq (b : Bool) : directSpin b ^ 2 = 1 := by
  cases b <;> simp

/-- Multiplying a binary spin by itself gives `1`. -/
theorem directSpin_mul_self (b : Bool) : directSpin b * directSpin b = 1 := by
  cases b <;> simp

/-! ### 2. Four-State Markov Generator and Stationary Distribution -/

/-- Corrected column-convention conditional rate matrix `\Xi_s(w)` for the auxiliary measurement
device `s ∈ Bool` given `w ∈ Bool` (Eq. (2)), acting on `(P_{s=+1}, P_{s=-1})ᵀ`. -/
def directAuxColMatrix (m ε : ℝ) (w : Bool) : Matrix Bool Bool ℝ :=
  fun s' s ↦
    match w, s', s with
    | true, true, true => -(m * ε)
    | true, true, false => m * (1 - ε)
    | true, false, true => m * ε
    | true, false, false => -(m * (1 - ε))
    | false, true, true => -(m * (1 - ε))
    | false, true, false => m * ε
    | false, false, true => m * (1 - ε)
    | false, false, false => -(m * ε)

/-- Definitional expansion of `directAuxColMatrix`. -/
theorem directAuxColMatrix_def (m ε : ℝ) (w : Bool) :
    directAuxColMatrix m ε w = fun s' s ↦
      match w, s', s with
      | true, true, true => -(m * ε)
      | true, true, false => m * (1 - ε)
      | true, false, true => m * ε
      | true, false, false => -(m * (1 - ε))
      | false, true, true => -(m * (1 - ε))
      | false, true, false => m * ε
      | false, false, true => m * (1 - ε)
      | false, false, false => -(m * ε) := by
  ext s' s
  cases w <;> cases s' <;> cases s <;> exact rfl

/-- Entrywise evaluation of `directAuxColMatrix`. -/
@[simp]
theorem directAuxColMatrix_apply (m ε : ℝ) (w s' s : Bool) :
    directAuxColMatrix m ε w s' s =
      match w, s', s with
      | true, true, true => -(m * ε)
      | true, true, false => m * (1 - ε)
      | true, false, true => m * ε
      | true, false, false => -(m * (1 - ε))
      | false, true, true => -(m * (1 - ε))
      | false, true, false => m * ε
      | false, false, true => m * (1 - ε)
      | false, false, false => -(m * ε) := by
  cases w <;> cases s' <;> cases s <;> exact rfl

/-- Literal matrix printed in Eq. (2) of `arXiv:2401.08496v1`, retaining the sign placement on the
`w = false` block (`m * [[1 - ε, ε], [-(1 - ε), -ε]]`). -/
def directEq2RawAuxMatrix (m ε : ℝ) (w : Bool) : Matrix Bool Bool ℝ :=
  fun s' s ↦
    match w, s', s with
    | true, true, true => -(m * ε)
    | true, true, false => m * (1 - ε)
    | true, false, true => m * ε
    | true, false, false => -(m * (1 - ε))
    | false, true, true => m * (1 - ε)
    | false, true, false => m * ε
    | false, false, true => -(m * (1 - ε))
    | false, false, false => -(m * ε)

/-- Definitional expansion of `directEq2RawAuxMatrix`. -/
theorem directEq2RawAuxMatrix_def (m ε : ℝ) (w : Bool) :
    directEq2RawAuxMatrix m ε w = fun s' s ↦
      match w, s', s with
      | true, true, true => -(m * ε)
      | true, true, false => m * (1 - ε)
      | true, false, true => m * ε
      | true, false, false => -(m * (1 - ε))
      | false, true, true => m * (1 - ε)
      | false, true, false => m * ε
      | false, false, true => -(m * (1 - ε))
      | false, false, false => -(m * ε) := by
  ext s' s
  cases w <;> cases s' <;> cases s <;> exact rfl

/-- Entrywise evaluation of `directEq2RawAuxMatrix`. -/
@[simp]
theorem directEq2RawAuxMatrix_apply (m ε : ℝ) (w s' s : Bool) :
    directEq2RawAuxMatrix m ε w s' s =
      match w, s', s with
      | true, true, true => -(m * ε)
      | true, true, false => m * (1 - ε)
      | true, false, true => m * ε
      | true, false, false => -(m * (1 - ε))
      | false, true, true => m * (1 - ε)
      | false, true, false => m * ε
      | false, false, true => -(m * (1 - ε))
      | false, false, false => -(m * ε) := by
  cases w <;> cases s' <;> cases s <;> exact rfl

/-- Erratum witness for Eq. (2): for `0 < m` and `ε < 1`, the literal `w = -1` matrix in Eq. (2)
has a strictly positive `(1, 1)` diagonal entry `m * (1 - ε) > 0` (and negative `(2, 1)` entry). -/
theorem erratum_eq2_literal_diag_pos {m ε : ℝ} (hm : 0 < m) (hε : ε < 1) :
    0 < directEq2RawAuxMatrix m ε false true true ∧
      directEq2RawAuxMatrix m ε false false true < 0 := by
  simp only [directEq2RawAuxMatrix_apply]
  have h1 : 0 < m * (1 - ε) := mul_pos hm (sub_pos.mpr hε)
  exact ⟨h1, neg_lt_zero.mpr h1⟩

/-- Row-convention four-state Markov generator `Q` on `(w, s) ∈ Bool × Bool` for the joint
run-and-tumble motility `w` (tumbling rate `α`) and auxiliary measurement state `s` (coupling
rate `m`, error probability `ε`). -/
def directGenerator (α m ε : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  fun p q ↦
    match p, q with
    | (true, true), (true, true) => -(α + m * ε)
    | (true, true), (true, false) => m * ε
    | (true, true), (false, true) => α
    | (true, true), (false, false) => 0
    | (true, false), (true, true) => m * (1 - ε)
    | (true, false), (true, false) => -(α + m * (1 - ε))
    | (true, false), (false, true) => 0
    | (true, false), (false, false) => α
    | (false, true), (true, true) => α
    | (false, true), (true, false) => 0
    | (false, true), (false, true) => -(α + m * (1 - ε))
    | (false, true), (false, false) => m * (1 - ε)
    | (false, false), (true, true) => 0
    | (false, false), (true, false) => α
    | (false, false), (false, true) => m * ε
    | (false, false), (false, false) => -(α + m * ε)

/-- Definitional expansion of `directGenerator`. -/
theorem directGenerator_def (α m ε : ℝ) :
    directGenerator α m ε = fun p q ↦
      match p, q with
      | (true, true), (true, true) => -(α + m * ε)
      | (true, true), (true, false) => m * ε
      | (true, true), (false, true) => α
      | (true, true), (false, false) => 0
      | (true, false), (true, true) => m * (1 - ε)
      | (true, false), (true, false) => -(α + m * (1 - ε))
      | (true, false), (false, true) => 0
      | (true, false), (false, false) => α
      | (false, true), (true, true) => α
      | (false, true), (true, false) => 0
      | (false, true), (false, true) => -(α + m * (1 - ε))
      | (false, true), (false, false) => m * (1 - ε)
      | (false, false), (true, true) => 0
      | (false, false), (true, false) => α
      | (false, false), (false, true) => m * ε
      | (false, false), (false, false) => -(α + m * ε) := by
  ext ⟨w₁, s₁⟩ ⟨w₂, s₂⟩
  cases w₁ <;> cases s₁ <;> cases w₂ <;> cases s₂ <;> exact rfl

/-- Entrywise evaluation of `directGenerator`. -/
@[simp]
theorem directGenerator_apply (α m ε : ℝ) (p q : Bool × Bool) :
    directGenerator α m ε p q =
      match p, q with
      | (true, true), (true, true) => -(α + m * ε)
      | (true, true), (true, false) => m * ε
      | (true, true), (false, true) => α
      | (true, true), (false, false) => 0
      | (true, false), (true, true) => m * (1 - ε)
      | (true, false), (true, false) => -(α + m * (1 - ε))
      | (true, false), (false, true) => 0
      | (true, false), (false, false) => α
      | (false, true), (true, true) => α
      | (false, true), (true, false) => 0
      | (false, true), (false, true) => -(α + m * (1 - ε))
      | (false, true), (false, false) => m * (1 - ε)
      | (false, false), (true, true) => 0
      | (false, false), (true, false) => α
      | (false, false), (false, true) => m * ε
      | (false, false), (false, false) => -(α + m * ε) := by
  rcases p with ⟨w₁, s₁⟩; rcases q with ⟨w₂, s₂⟩
  cases w₁ <;> cases s₁ <;> cases w₂ <;> cases s₂ <;> exact rfl

/-- Off-diagonal entries (`s₁ ≠ s₂`) of `(directAuxColMatrix m ε w)ᵀ` equal the fixed-`w`
entries of `directGenerator α m ε`. -/
theorem directAuxColMatrix_transpose_eq_directGenerator_of_ne (α m ε : ℝ) (w : Bool)
    {s₁ s₂ : Bool} (hs : s₁ ≠ s₂) :
    (directAuxColMatrix m ε w)ᵀ s₁ s₂ = directGenerator α m ε (w, s₁) (w, s₂) := by
  cases w <;> cases s₁ <;> cases s₂ <;> simp at hs ⊢

/-- The fixed-`w` block of `directGenerator α m ε` equals `(directAuxColMatrix m ε w)ᵀ` minus
the diagonal tumbling exit rate `α`. -/
theorem directGenerator_fixed_w_eq_transpose_sub (α m ε : ℝ) (w s₁ s₂ : Bool) :
    directGenerator α m ε (w, s₁) (w, s₂) =
      (directAuxColMatrix m ε w)ᵀ s₁ s₂ - (if s₁ = s₂ then α else 0) := by
  cases w <;> cases s₁ <;> cases s₂ <;> simp <;> ring

/-- For `0 ≤ α`, `0 ≤ m`, and `0 ≤ ε ≤ 1`, `directGenerator α m ε` is a Markov generator. -/
theorem directGenerator_isMarkovGenerator {α m ε : ℝ}
    (hα : 0 ≤ α) (hm : 0 ≤ m) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    (directGenerator α m ε).IsMarkovGenerator := by
  have hmε : 0 ≤ m * ε := mul_nonneg hm hε₀
  have hm1ε : 0 ≤ m * (1 - ε) := mul_nonneg hm (sub_nonneg.mpr hε₁)
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨Matrix.isMetzler_iff.mpr fun p q hpq ↦ ?_, fun p ↦ ?_⟩
  · rcases p with ⟨w₁, s₁⟩; rcases q with ⟨w₂, s₂⟩
    cases w₁ <;> cases s₁ <;> cases w₂ <;> cases s₂ <;>
      simp only [directGenerator_apply] at hpq ⊢ <;>
      first | exact False.elim (hpq rfl) | exact le_rfl | assumption
  · rcases p with ⟨w, s⟩
    cases w <;> cases s <;> simp [Fintype.sum_prod_type]

/-- For `0 < α`, `0 < m`, and `0 < ε < 1`, `directGenerator α m ε` is an irreducible Markov
generator on `Bool × Bool`. -/
theorem directGenerator_isIrreducibleGenerator {α m ε : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    (directGenerator α m ε).IsIrreducibleGenerator := by
  have hmε : 0 < m * ε := mul_pos hm hε₀
  have hm1ε : 0 < m * (1 - ε) := mul_pos hm (sub_pos.mpr hε₁)
  rw [Matrix.isIrreducibleGenerator_iff]
  refine ⟨directGenerator_isMarkovGenerator hα.le hm.le hε₀.le hε₁.le, fun u v ↦ ?_⟩
  rcases u with ⟨w₁, s₁⟩; rcases v with ⟨w₂, s₂⟩
  have hw : Relation.ReflTransGen
      (fun a b : Bool × Bool ↦ a ≠ b ∧ 0 < directGenerator α m ε a b) (w₁, s₁) (w₂, s₁) := by
    by_cases h : w₁ = w₂
    · subst h; exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single ⟨by simp [h], ?_⟩
      cases w₁ <;> cases w₂ <;> cases s₁ <;>
        first | exact False.elim (h rfl) | (simp only [directGenerator_apply]; exact hα)
  have hs : Relation.ReflTransGen
      (fun a b : Bool × Bool ↦ a ≠ b ∧ 0 < directGenerator α m ε a b) (w₂, s₁) (w₂, s₂) := by
    by_cases h : s₁ = s₂
    · subst h; exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single ⟨by simp [h], ?_⟩
      cases w₂ <;> cases s₁ <;> cases s₂ <;>
        first | exact False.elim (h rfl) | (simp only [directGenerator_apply]; assumption)
  exact hw.trans hs

/-- Steady-state joint probability distribution `π_{w,s}` of `(w, s) ∈ Bool × Bool` (Eq. (3)). -/
def directStationary (α m ε : ℝ) (p : Bool × Bool) : ℝ :=
  if p.1 = p.2 then (α + m * (1 - ε)) / (2 * (2 * α + m))
  else (α + m * ε) / (2 * (2 * α + m))

/-- Definitional expansion of `directStationary`. -/
theorem directStationary_def (α m ε : ℝ) :
    directStationary α m ε = fun p : Bool × Bool ↦
      if p.1 = p.2 then (α + m * (1 - ε)) / (2 * (2 * α + m))
      else (α + m * ε) / (2 * (2 * α + m)) := by
  ext p
  simp [directStationary]

/-- Pointwise evaluation of `directStationary`. -/
@[simp]
theorem directStationary_apply (α m ε : ℝ) (p : Bool × Bool) :
    directStationary α m ε p =
      if p.1 = p.2 then (α + m * (1 - ε)) / (2 * (2 * α + m))
      else (α + m * ε) / (2 * (2 * α + m)) := by
  simp [directStationary]

/-- Evaluation of `directStationary` at `(true, true)`. -/
theorem directStationary_true_true (α m ε : ℝ) :
    directStationary α m ε (true, true) = (α + m * (1 - ε)) / (2 * (2 * α + m)) := by
  simp [directStationary_apply]

/-- Evaluation of `directStationary` at `(true, false)`. -/
theorem directStationary_true_false (α m ε : ℝ) :
    directStationary α m ε (true, false) = (α + m * ε) / (2 * (2 * α + m)) := by
  simp [directStationary_apply]

/-- Evaluation of `directStationary` at `(false, true)`. -/
theorem directStationary_false_true (α m ε : ℝ) :
    directStationary α m ε (false, true) = (α + m * ε) / (2 * (2 * α + m)) := by
  simp [directStationary_apply]

/-- Evaluation of `directStationary` at `(false, false)`. -/
theorem directStationary_false_false (α m ε : ℝ) :
    directStationary α m ε (false, false) = (α + m * (1 - ε)) / (2 * (2 * α + m)) := by
  simp [directStationary_apply]

/-- Nonnegativity of `directStationary` for `0 ≤ α`, `0 ≤ m`, and `0 ≤ ε ≤ 1`. -/
theorem directStationary_nonneg {α m ε : ℝ}
    (hα : 0 ≤ α) (hm : 0 ≤ m) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (p : Bool × Bool) :
    0 ≤ directStationary α m ε p := by
  have hden : 0 ≤ 2 * (2 * α + m) := by linarith
  rcases p with ⟨w, s⟩
  cases w <;> cases s
  · rw [directStationary_false_false]
    exact div_nonneg (add_nonneg hα (mul_nonneg hm (sub_nonneg.mpr hε₁))) hden
  · rw [directStationary_false_true]
    exact div_nonneg (add_nonneg hα (mul_nonneg hm hε₀)) hden
  · rw [directStationary_true_false]
    exact div_nonneg (add_nonneg hα (mul_nonneg hm hε₀)) hden
  · rw [directStationary_true_true]
    exact div_nonneg (add_nonneg hα (mul_nonneg hm (sub_nonneg.mpr hε₁))) hden

/-- The steady-state probabilities `directStationary α m ε` sum to `1` whenever `2 * α + m ≠ 0`. -/
theorem sum_directStationary_eq_one {α m ε : ℝ} (hden : 2 * α + m ≠ 0) :
    ∑ p : Bool × Bool, directStationary α m ε p = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, directStationary_true_true,
    directStationary_true_false, directStationary_false_true, directStationary_false_false]
  set d := 2 * α + m
  have hd : d ≠ 0 := hden
  field_simp [hd]
  ring

/-- In the decoupled limit `ε = 1 / 2`, the stationary distribution is uniform `1 / 4` whenever
`2 * α + m ≠ 0`. -/
theorem directStationary_decoupled {α m : ℝ} (hden : 2 * α + m ≠ 0) (p : Bool × Bool) :
    directStationary α m (1 / 2) p = 1 / 4 := by
  rcases p with ⟨w, s⟩
  cases w <;> cases s <;>
    simp only [directStationary_true_true, directStationary_true_false,
      directStationary_false_true, directStationary_false_false] <;>
    (set d := 2 * α + m; have hd : d ≠ 0 := hden; field_simp [hd]; ring)

/-- `directStationary α m ε` is a left null vector (`π ᵥ* Q = 0`) of `directGenerator α m ε`. -/
theorem directGenerator_vecMul_stationary_eq_zero (α m ε : ℝ) :
    directStationary α m ε ᵥ* directGenerator α m ε = 0 := by
  ext ⟨w, s⟩
  cases w <;> cases s <;>
    simp [Matrix.vecMul, dotProduct, Fintype.sum_prod_type] <;>
    ring

/-- The stationary distribution `directStationary α m ε` is invariant for all times `t : ℝ` under
the matrix exponential semigroup `NormedSpace.exp (t • directGenerator α m ε)`. -/
theorem directGenerator_stationary_exp_invariant (α m ε t : ℝ) :
    directStationary α m ε ᵥ* NormedSpace.exp (t • directGenerator α m ε) =
      directStationary α m ε :=
  Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero
    (directGenerator_vecMul_stationary_eq_zero α m ε) t

/-! ### 3. Section II.A: Excess Entropy Production -/

/-- Free run-and-tumble entropy production rate `\dot{\mathcal{S}}_{\rm RnT} = ν^2 / D_x`. -/
def freeRnTEPR (ν D_x : ℝ) : ℝ :=
  ν ^ 2 / D_x

/-- Definitional expansion of `freeRnTEPR`. -/
theorem freeRnTEPR_def (ν D_x : ℝ) : freeRnTEPR ν D_x = ν ^ 2 / D_x := by
  simp [freeRnTEPR]

/-- Pointwise evaluation of `freeRnTEPR`. -/
@[simp]
theorem freeRnTEPR_apply (ν D_x : ℝ) : freeRnTEPR ν D_x = ν ^ 2 / D_x := by
  simp [freeRnTEPR]

/-- Nonnegativity of `freeRnTEPR` for `0 ≤ D_x`. -/
theorem freeRnTEPR_nonneg (ν : ℝ) {D_x : ℝ} (hD : 0 ≤ D_x) : 0 ≤ freeRnTEPR ν D_x :=
  div_nonneg (sq_nonneg ν) hD

/-- Chemical reservoir free-energy bias `\Delta \mu = \beta^{-1} \ln[(1 - \epsilon) / \epsilon]`.
-/
def reservoirBias (β ε : ℝ) : ℝ :=
  β⁻¹ * Real.log ((1 - ε) / ε)

/-- Definitional expansion of `reservoirBias`. -/
theorem reservoirBias_def (β ε : ℝ) : reservoirBias β ε = β⁻¹ * Real.log ((1 - ε) / ε) := by
  simp [reservoirBias]

/-- Pointwise evaluation of `reservoirBias`. -/
@[simp]
theorem reservoirBias_apply (β ε : ℝ) : reservoirBias β ε = β⁻¹ * Real.log ((1 - ε) / ε) := by
  simp [reservoirBias]

/-- At `ε = 1 / 2`, the reservoir free-energy bias vanishes. -/
theorem reservoirBias_half (β : ℝ) : reservoirBias β (1 / 2) = 0 := by
  have h1 : (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 := by norm_num
  rw [reservoirBias_apply, h1, Real.log_one, mul_zero]

/-- Schnakenberg directed-edge entropy production rate of the four-state `(w, s)` Markov
process. -/
def directMarkovEPR (α m ε : ℝ) : ℝ :=
  ∑ e : (Bool × Bool) × (Bool × Bool),
    (1 / 2 : ℝ) *
      (directStationary α m ε e.1 * directGenerator α m ε e.1 e.2 -
        directStationary α m ε e.2 * directGenerator α m ε e.2 e.1) *
      Real.log
        ((directStationary α m ε e.1 * directGenerator α m ε e.1 e.2) /
          (directStationary α m ε e.2 * directGenerator α m ε e.2 e.1))

/-- Definitional expansion of `directMarkovEPR`. -/
theorem directMarkovEPR_def (α m ε : ℝ) :
    directMarkovEPR α m ε =
      ∑ e : (Bool × Bool) × (Bool × Bool),
        (1 / 2 : ℝ) *
          (directStationary α m ε e.1 * directGenerator α m ε e.1 e.2 -
            directStationary α m ε e.2 * directGenerator α m ε e.2 e.1) *
          Real.log
            ((directStationary α m ε e.1 * directGenerator α m ε e.1 e.2) /
              (directStationary α m ε e.2 * directGenerator α m ε e.2 e.1)) := by
  simp [directMarkovEPR]

private lemma directMarkovEPR_two_term_form {α m ε : ℝ} (hα : α ≠ 0) :
    directMarkovEPR α m ε =
      2 * (m * ε * directStationary α m ε (true, true) -
          m * (1 - ε) * directStationary α m ε (true, false)) *
        Real.log
          ((m * ε * directStationary α m ε (true, true)) /
            (m * (1 - ε) * directStationary α m ε (true, false))) +
      2 * α * (directStationary α m ε (true, true) - directStationary α m ε (false, true)) *
        Real.log
          (directStationary α m ε (true, true) / directStationary α m ε (false, true)) := by
  have h11 : directStationary α m ε (false, false) = directStationary α m ε (true, true) := by
    simp [directStationary_apply]
  have h10 : directStationary α m ε (false, true) = directStationary α m ε (true, false) := by
    simp [directStationary_apply]
  simp only [directMarkovEPR_def, Fintype.sum_prod_type, Fintype.sum_bool,
    directGenerator_apply, h11, h10]
  have hlog_inv₁ :
      Real.log
        ((directStationary α m ε (true, false) * (m * (1 - ε))) /
          (directStationary α m ε (true, true) * (m * ε))) =
      -Real.log
        ((m * ε * directStationary α m ε (true, true)) /
          (m * (1 - ε) * directStationary α m ε (true, false))) := by
    rw [← Real.log_inv]
    congr 1
    field_simp
  have hlog_inv₂ :
      Real.log
        ((directStationary α m ε (true, false) * α) /
          (directStationary α m ε (true, true) * α)) =
      -Real.log
        (directStationary α m ε (true, true) / directStationary α m ε (true, false)) := by
    rw [← Real.log_inv]
    congr 1
    field_simp [hα]
  have hlog_fwd₁ :
      Real.log
        ((directStationary α m ε (true, true) * (m * ε)) /
          (directStationary α m ε (true, false) * (m * (1 - ε)))) =
      Real.log
        ((m * ε * directStationary α m ε (true, true)) /
          (m * (1 - ε) * directStationary α m ε (true, false))) := by
    congr 1; ring
  have hlog_fwd₂ :
      Real.log
        ((directStationary α m ε (true, true) * α) /
          (directStationary α m ε (true, false) * α)) =
      Real.log
        (directStationary α m ε (true, true) / directStationary α m ε (true, false)) := by
    congr 1
    field_simp [hα]
  simp only [sub_self, zero_mul, mul_zero, zero_add, add_zero, hlog_fwd₁, hlog_inv₁,
    hlog_fwd₂, hlog_inv₂]
  ring

/-- Closed-form expression for the four-state Markov entropy production rate (Eq. (5)):
`directMarkovEPR α m ε = α * m * (1 - 2 * ε) / (2 * α + m) * Real.log ((1 - ε) / ε)`. -/
theorem directMarkovEPR_eq {α m ε : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    directMarkovEPR α m ε =
      α * m * (1 - 2 * ε) / (2 * α + m) * Real.log ((1 - ε) / ε) := by
  have hden : 2 * α + m ≠ 0 := by linarith
  have h2den : 2 * (2 * α + m) ≠ 0 := mul_ne_zero two_ne_zero hden
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  have hA : 0 < α + m * (1 - ε) := by positivity
  have hB : 0 < α + m * ε := by positivity
  rw [directMarkovEPR_two_term_form hα.ne']
  have hflux₁ :
      2 * (m * ε * directStationary α m ε (true, true) -
        m * (1 - ε) * directStationary α m ε (true, false)) =
      -(α * m * (1 - 2 * ε) / (2 * α + m)) := by
    rw [directStationary_true_true, directStationary_true_false]
    field_simp [h2den]
    ring
  have hflux₂ :
      2 * α * (directStationary α m ε (true, true) - directStationary α m ε (false, true)) =
      α * m * (1 - 2 * ε) / (2 * α + m) := by
    rw [directStationary_true_true, directStationary_false_true]
    field_simp [h2den]
    ring
  have hratio₁ :
      (m * ε * directStationary α m ε (true, true)) /
        (m * (1 - ε) * directStationary α m ε (true, false)) =
      (((1 - ε) / ε)⁻¹) * ((α + m * (1 - ε)) / (α + m * ε)) := by
    rw [directStationary_true_true, directStationary_true_false]
    field_simp [hm.ne', hε₀.ne', h1ε.ne', h2den, hB.ne']
  have hratio₂ :
      directStationary α m ε (true, true) / directStationary α m ε (false, true) =
      (α + m * (1 - ε)) / (α + m * ε) := by
    rw [directStationary_true_true, directStationary_false_true]
    field_simp [h2den, hB.ne']
  rw [hflux₁, hflux₂, hratio₁, hratio₂,
    Real.log_mul (inv_ne_zero (div_ne_zero h1ε.ne' hε₀.ne')) (div_ne_zero hA.ne' hB.ne'),
    Real.log_inv]
  ring

/-- Nonnegativity of `directMarkovEPR` for `0 < α`, `0 < m`, and `0 < ε ≤ 1 / 2`. -/
theorem directMarkovEPR_nonneg {α m ε : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hε₀ : 0 < ε) (hε : ε ≤ 1 / 2) :
    0 ≤ directMarkovEPR α m ε := by
  have hε₁ : ε < 1 := by linarith
  rw [directMarkovEPR_eq hα hm hε₀ hε₁]
  have h1 : 0 ≤ α * m * (1 - 2 * ε) / (2 * α + m) := by
    refine div_nonneg ?_ (by linarith)
    exact mul_nonneg (mul_nonneg hα.le hm.le) (by linarith)
  have h2 : 0 ≤ Real.log ((1 - ε) / ε) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hε₀]
    linarith
  exact mul_nonneg h1 h2

/-- At the decoupling point `ε = 1 / 2`, `directMarkovEPR` vanishes for `0 < α, 0 < m`. -/
theorem directMarkovEPR_half {α m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    directMarkovEPR α m (1 / 2) = 0 := by
  rw [directMarkovEPR_eq hα hm (by norm_num) (by norm_num)]
  ring

/-- Logarithmic divergence of `directMarkovEPR` as `ε → 0⁺` for `0 < α` and `0 < m`. -/
theorem tendsto_directMarkovEPR_nhdsGT_zero {α m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    Tendsto (fun ε ↦ directMarkovEPR α m ε) (𝓝[>] (0 : ℝ)) atTop := by
  have hcoeff : Tendsto (fun ε : ℝ ↦ α * m * (1 - 2 * ε) / (2 * α + m))
      (𝓝[>] (0 : ℝ)) (𝓝 (α * m / (2 * α + m))) := by
    have hc : Continuous (fun ε : ℝ ↦ α * m * (1 - 2 * ε) / (2 * α + m)) := by fun_prop
    have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    convert h0 using 2
    ring
  have hinv : Tendsto (fun ε : ℝ ↦ ε⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hsub : Tendsto (fun ε : ℝ ↦ (1 - ε) / ε) (𝓝[>] (0 : ℝ)) atTop := by
    have h1 : Tendsto (fun ε : ℝ ↦ ε⁻¹ + (-1 : ℝ)) (𝓝[>] (0 : ℝ)) atTop :=
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).comp hinv
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    field_simp [hε.ne']
    ring
  have hlog : Tendsto (fun ε : ℝ ↦ Real.log ((1 - ε) / ε)) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp hsub
  have hprod : Tendsto (fun ε : ℝ ↦
      α * m * (1 - 2 * ε) / (2 * α + m) * Real.log ((1 - ε) / ε)) (𝓝[>] (0 : ℝ)) atTop :=
    Tendsto.pos_mul_atTop (div_pos (mul_pos hα hm) (by linarith)) hcoeff hlog
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
  exact (directMarkovEPR_eq hα hm hε.1 hε.2).symm

/-- Instantaneous Onsager–Machlup positional action difference integrand (Eq. (6)):
`((x_dot + ν w + F†(s))^2 - (x_dot - ν w - F(s))^2) / (4 D_x)`. -/
def directPositionalOMIntegrand (ν D_x : ℝ) (F F_dag : Bool → ℝ)
    (x_dot : ℝ) (w s : Bool) : ℝ :=
  ((x_dot + ν * directSpin w + F_dag s) ^ 2 -
    (x_dot - ν * directSpin w - F s) ^ 2) / (4 * D_x)

/-- Definitional expansion of `directPositionalOMIntegrand`. -/
theorem directPositionalOMIntegrand_def (ν D_x : ℝ) (F F_dag : Bool → ℝ)
    (x_dot : ℝ) (w s : Bool) :
    directPositionalOMIntegrand ν D_x F F_dag x_dot w s =
      ((x_dot + ν * directSpin w + F_dag s) ^ 2 -
        (x_dot - ν * directSpin w - F s) ^ 2) / (4 * D_x) := by
  simp [directPositionalOMIntegrand]

/-- Under the dual-reversed protocol convention `F†(s) = -F(s)`, the Onsager–Machlup positional
integrand simplifies to `(ν / D_x) * (x_dot - F s) * directSpin w`. -/
theorem directPositionalOMIntegrand_dualReversed (ν D_x : ℝ) (F : Bool → ℝ)
    (x_dot : ℝ) (w s : Bool) :
    directPositionalOMIntegrand ν D_x F (fun s' ↦ -F s') x_dot w s =
      (ν / D_x) * (x_dot - F s) * directSpin w := by
  rw [directPositionalOMIntegrand_def]
  have hnum : (x_dot + ν * directSpin w + -F s) ^ 2 - (x_dot - ν * directSpin w - F s) ^ 2 =
      4 * (ν * (x_dot - F s) * directSpin w) := by ring
  rw [hnum, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  ring

/-- Stationary expectation of the Onsager–Machlup positional log-likelihood ratio rate along the
drift `\dot{x} = \nu w + F(s)`. -/
def directPositionalOMDiff (α m ε ν D_x : ℝ) (F F_dag : Bool → ℝ) : ℝ :=
  ∑ p : Bool × Bool,
    directStationary α m ε p *
      directPositionalOMIntegrand ν D_x F F_dag (ν * directSpin p.1 + F p.2) p.1 p.2

/-- Definitional expansion of `directPositionalOMDiff`. -/
theorem directPositionalOMDiff_def (α m ε ν D_x : ℝ) (F F_dag : Bool → ℝ) :
    directPositionalOMDiff α m ε ν D_x F F_dag =
      ∑ p : Bool × Bool,
        directStationary α m ε p *
          directPositionalOMIntegrand ν D_x F F_dag (ν * directSpin p.1 + F p.2) p.1 p.2 := by
  simp [directPositionalOMDiff]

/-- Under `F†(s) = -F(s)`, the stationary Onsager–Machlup positional contribution equals the free
run-and-tumble entropy production rate `freeRnTEPR ν D_x = ν^2 / D_x`. -/
theorem directPositionalOMDiff_dualReversed {α m ε ν D_x : ℝ} (hden : 2 * α + m ≠ 0)
    (F : Bool → ℝ) :
    directPositionalOMDiff α m ε ν D_x F (fun s ↦ -F s) = freeRnTEPR ν D_x := by
  rw [directPositionalOMDiff_def]
  have hterm : ∀ p : Bool × Bool,
      directStationary α m ε p *
        directPositionalOMIntegrand ν D_x F (fun s ↦ -F s) (ν * directSpin p.1 + F p.2) p.1 p.2 =
      directStationary α m ε p * freeRnTEPR ν D_x := fun p ↦ by
    rw [directPositionalOMIntegrand_dualReversed]
    have hspin : (ν / D_x) * (ν * directSpin p.1 + F p.2 - F p.2) * directSpin p.1 =
        freeRnTEPR ν D_x := by
      calc (ν / D_x) * (ν * directSpin p.1 + F p.2 - F p.2) * directSpin p.1
          = (ν / D_x) * ν * (directSpin p.1 * directSpin p.1) := by ring
        _ = (ν / D_x) * ν * 1 := by rw [directSpin_mul_self]
        _ = freeRnTEPR ν D_x := by rw [freeRnTEPR_apply]; ring
    rw [hspin]
  simp_rw [hterm, ← Finset.sum_mul, sum_directStationary_eq_one hden, one_mul]

/-- Total entropy production rate `\dot{\mathcal{S}}` (Eq. (4)). -/
def directTotalEPR (α m ε ν D_x : ℝ) (F F_dag : Bool → ℝ) : ℝ :=
  directMarkovEPR α m ε + directPositionalOMDiff α m ε ν D_x F F_dag

/-- Definitional expansion of `directTotalEPR`. -/
theorem directTotalEPR_def (α m ε ν D_x : ℝ) (F F_dag : Bool → ℝ) :
    directTotalEPR α m ε ν D_x F F_dag =
      directMarkovEPR α m ε + directPositionalOMDiff α m ε ν D_x F F_dag := by
  simp [directTotalEPR]

/-- Excess entropy production rate `\dot{\mathcal{S}}_{\rm exc} \equiv \dot{\mathcal{S}} -
\dot{\mathcal{S}}_{\rm RnT}` quantifying the thermodynamic cost of measurement. -/
def directExcessEPR (α m ε ν D_x : ℝ) (F F_dag : Bool → ℝ) : ℝ :=
  directTotalEPR α m ε ν D_x F F_dag - freeRnTEPR ν D_x

/-- Definitional expansion of `directExcessEPR`. -/
theorem directExcessEPR_def (α m ε ν D_x : ℝ) (F F_dag : Bool → ℝ) :
    directExcessEPR α m ε ν D_x F F_dag =
      directTotalEPR α m ε ν D_x F F_dag - freeRnTEPR ν D_x := by
  simp [directExcessEPR]

/-- Under `F†(s) = -F(s)`, the excess entropy production rate `directExcessEPR` equals
`directMarkovEPR`. -/
theorem directExcessEPR_eq_directMarkovEPR {α m ε ν D_x : ℝ} (hden : 2 * α + m ≠ 0)
    (F : Bool → ℝ) :
    directExcessEPR α m ε ν D_x F (fun s ↦ -F s) = directMarkovEPR α m ε := by
  rw [directExcessEPR_def, directTotalEPR_def, directPositionalOMDiff_dualReversed hden F]
  ring

/-! ### 4. Section II.B: Naïve Protocol -/

/-- Maximum extractable power `\dot{W}_{\rm max} = \nu^2 / 4` when `w` is directly observable. -/
def maxExtractablePower (ν : ℝ) : ℝ :=
  ν ^ 2 / 4

/-- Definitional expansion of `maxExtractablePower`. -/
theorem maxExtractablePower_def (ν : ℝ) : maxExtractablePower ν = ν ^ 2 / 4 := by
  simp [maxExtractablePower]

/-- Pointwise evaluation of `maxExtractablePower`. -/
@[simp]
theorem maxExtractablePower_apply (ν : ℝ) : maxExtractablePower ν = ν ^ 2 / 4 := by
  simp [maxExtractablePower]

/-- Nonnegativity of `maxExtractablePower`. -/
theorem maxExtractablePower_nonneg (ν : ℝ) : 0 ≤ maxExtractablePower ν :=
  div_nonneg (sq_nonneg ν) (by norm_num)

/-- Positivity of `maxExtractablePower ν` when `ν ≠ 0`. -/
theorem maxExtractablePower_pos {ν : ℝ} (hν : ν ≠ 0) : 0 < maxExtractablePower ν :=
  div_pos (sq_pos_of_ne_zero hν) (by norm_num)

/-- Average steady-state extracted power `\langle \dot{W}[F_{\rm ext}] \rangle` for an
`s`-dependent feedback protocol `F : Bool → ℝ`. -/
def directAvgPower (α m ε ν : ℝ) (F : Bool → ℝ) : ℝ :=
  ∑ p : Bool × Bool, directStationary α m ε p * (-F p.2 * (ν * directSpin p.1 + F p.2))

/-- Definitional expansion of `directAvgPower`. -/
theorem directAvgPower_def (α m ε ν : ℝ) (F : Bool → ℝ) :
    directAvgPower α m ε ν F =
      ∑ p : Bool × Bool,
        directStationary α m ε p * (-F p.2 * (ν * directSpin p.1 + F p.2)) := by
  simp [directAvgPower]

private lemma pointwise_power_eq_sub_sq (ν f : ℝ) (w : Bool) :
    -f * (ν * directSpin w + f) =
      maxExtractablePower ν - (f + ν * directSpin w / 2) ^ 2 := by
  rw [maxExtractablePower_apply]
  have hsq := directSpin_sq w
  linear_combination (ν ^ 2 / 4) * hsq

/-- Under direct observability of `w`, any `w`-dependent protocol `G : Bool → ℝ` achieves average
power at most `maxExtractablePower ν`. -/
theorem directFullObsPower_le {α m ε ν : ℝ}
    (hα : 0 ≤ α) (hm : 0 ≤ m) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hden : 2 * α + m ≠ 0)
    (G : Bool → ℝ) :
    ∑ p : Bool × Bool, directStationary α m ε p * (-G p.1 * (ν * directSpin p.1 + G p.1)) ≤
      maxExtractablePower ν := by
  calc ∑ p : Bool × Bool, directStationary α m ε p * (-G p.1 * (ν * directSpin p.1 + G p.1))
      ≤ ∑ p : Bool × Bool, directStationary α m ε p * maxExtractablePower ν := by
        refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_
          (directStationary_nonneg hα hm hε₀ hε₁ p)
        rw [pointwise_power_eq_sub_sq]
        linarith [sq_nonneg (G p.1 + ν * directSpin p.1 / 2)]
    _ = (∑ p : Bool × Bool, directStationary α m ε p) * maxExtractablePower ν :=
        (Finset.sum_mul _ _ _).symm
    _ = maxExtractablePower ν := by rw [sum_directStationary_eq_one hden, one_mul]

/-- The full-observability optimal protocol `F^*(w) = -ν w / 2` attains `maxExtractablePower ν`. -/
theorem directFullObsPower_attained {α m ε ν : ℝ} (hden : 2 * α + m ≠ 0) :
    ∑ p : Bool × Bool,
      directStationary α m ε p *
        (-(-ν * directSpin p.1 / 2) * (ν * directSpin p.1 + (-ν * directSpin p.1 / 2))) =
      maxExtractablePower ν := by
  have hterm : ∀ p : Bool × Bool,
      directStationary α m ε p *
        (-(-ν * directSpin p.1 / 2) * (ν * directSpin p.1 + (-ν * directSpin p.1 / 2))) =
      directStationary α m ε p * maxExtractablePower ν := fun p ↦ by
    rw [pointwise_power_eq_sub_sq]; ring
  simp_rw [hterm, ← Finset.sum_mul, sum_directStationary_eq_one hden, one_mul]

/-- Every `s`-dependent protocol `F : Bool → ℝ` is bounded above in average power by
`maxExtractablePower ν`. -/
theorem directAvgPower_le_maxExtractablePower {α m ε ν : ℝ}
    (hα : 0 ≤ α) (hm : 0 ≤ m) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hden : 2 * α + m ≠ 0)
    (F : Bool → ℝ) :
    directAvgPower α m ε ν F ≤ maxExtractablePower ν := by
  rw [directAvgPower_def]
  calc ∑ p : Bool × Bool, directStationary α m ε p * (-F p.2 * (ν * directSpin p.1 + F p.2))
      ≤ ∑ p : Bool × Bool, directStationary α m ε p * maxExtractablePower ν := by
        refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_
          (directStationary_nonneg hα hm hε₀ hε₁ p)
        rw [pointwise_power_eq_sub_sq]
        linarith [sq_nonneg (F p.2 + ν * directSpin p.1 / 2)]
    _ = (∑ p : Bool × Bool, directStationary α m ε p) * maxExtractablePower ν :=
        (Finset.sum_mul _ _ _).symm
    _ = maxExtractablePower ν := by rw [sum_directStationary_eq_one hden, one_mul]

/-- Steady-state spin correlation `\langle w s \rangle`. -/
def directSpinCorr (α m ε : ℝ) : ℝ :=
  ∑ p : Bool × Bool, directStationary α m ε p * (directSpin p.1 * directSpin p.2)

/-- Definitional expansion of `directSpinCorr`. -/
theorem directSpinCorr_def (α m ε : ℝ) :
    directSpinCorr α m ε =
      ∑ p : Bool × Bool, directStationary α m ε p * (directSpin p.1 * directSpin p.2) := by
  simp [directSpinCorr]

/-- Closed-form steady-state correlation `\langle w s \rangle = m (1 - 2\epsilon) / (2\alpha + m)`
(Eq. (8)). -/
theorem directSpinCorr_eq {α m ε : ℝ} (hden : 2 * α + m ≠ 0) :
    directSpinCorr α m ε = m * (1 - 2 * ε) / (2 * α + m) := by
  have h2den : 2 * (2 * α + m) ≠ 0 := mul_ne_zero two_ne_zero hden
  simp only [directSpinCorr_def, Fintype.sum_prod_type, Fintype.sum_bool,
    directStationary_true_true, directStationary_true_false,
    directStationary_false_true, directStationary_false_false,
    directSpin_true, directSpin_false]
  field_simp [h2den]
  ring

/-- Naïve feedback protocol `F_{\rm ext}^{(n)}(s) = -s \nu / 2`. -/
def directNaiveForce (ν : ℝ) (s : Bool) : ℝ :=
  -directSpin s * ν / 2

/-- Definitional expansion of `directNaiveForce`. -/
theorem directNaiveForce_def (ν : ℝ) :
    directNaiveForce ν = fun s ↦ -directSpin s * ν / 2 := by
  ext s
  simp [directNaiveForce]

/-- Pointwise evaluation of `directNaiveForce`. -/
@[simp]
theorem directNaiveForce_apply (ν : ℝ) (s : Bool) :
    directNaiveForce ν s = -directSpin s * ν / 2 := by
  simp [directNaiveForce]

/-- Average extracted power `\langle \dot{W}[F_{\rm ext}^{(n)}] \rangle` of the naïve protocol. -/
def directNaivePower (α m ε ν : ℝ) : ℝ :=
  directAvgPower α m ε ν (directNaiveForce ν)

/-- Definitional expansion of `directNaivePower`. -/
theorem directNaivePower_def (α m ε ν : ℝ) :
    directNaivePower α m ε ν = directAvgPower α m ε ν (directNaiveForce ν) := by
  simp [directNaivePower]

/-- Closed-form average power of the naïve protocol (corrected Eq. (7)):
`directNaivePower α m ε ν = maxExtractablePower ν * ((m * (1 - 4 * ε) - 2 * α) / (2 * α + m))`.
Note: `arXiv:2401.08496v1` Eq. (7) omits a factor of `2` in `(ν^2 / 4)` and a factor of `2` on `ε`,
printing `(m * (1/2 - ε) - α) / (2α + m)` instead of `(m * (1 - 4ε) - 2α) / (2α + m)`. -/
theorem directNaivePower_eq {α m ε ν : ℝ} (hden : 2 * α + m ≠ 0) :
    directNaivePower α m ε ν =
      maxExtractablePower ν * ((m * (1 - 4 * ε) - 2 * α) / (2 * α + m)) := by
  have h2den : 2 * (2 * α + m) ≠ 0 := mul_ne_zero two_ne_zero hden
  simp only [directNaivePower_def, directAvgPower_def, directNaiveForce_apply,
    maxExtractablePower_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    directStationary_true_true, directStationary_true_false,
    directStationary_false_true, directStationary_false_false,
    directSpin_true, directSpin_false]
  have hsum :
      ((α + m * (1 - ε)) / (2 * (2 * α + m)) * (-( -1 * ν / 2) * (ν * 1 + -1 * ν / 2)) +
        (α + m * ε) / (2 * (2 * α + m)) * (-( -(-1) * ν / 2) * (ν * 1 + -(-1) * ν / 2))) +
        ((α + m * ε) / (2 * (2 * α + m)) * (-( -1 * ν / 2) * (ν * -1 + -1 * ν / 2)) +
          (α + m * (1 - ε)) / (2 * (2 * α + m)) * (-( -(-1) * ν / 2) * (ν * -1 + -(-1) * ν / 2))) =
      ((ν ^ 2 / 4) * (m * (1 - 4 * ε) - 2 * α)) / (2 * α + m) := by
    simp only [div_mul_eq_mul_div, ← add_div]
    rw [div_eq_div_iff h2den hden]
    ring
  rw [hsum]
  ring

/-- Critical error probability threshold `\epsilon_c = (m - 2\alpha) / (4m)` above which the
naïve protocol extracts negative average power (repaired from `(m - 2\alpha) / (2m)` in
`arXiv:2401.08496v1` line 185). -/
def directNaiveCritError (α m : ℝ) : ℝ :=
  (m - 2 * α) / (4 * m)

/-- Definitional expansion of `directNaiveCritError`. -/
theorem directNaiveCritError_def (α m : ℝ) :
    directNaiveCritError α m = (m - 2 * α) / (4 * m) := by
  simp [directNaiveCritError]

/-- Pointwise evaluation of `directNaiveCritError`. -/
@[simp]
theorem directNaiveCritError_apply (α m : ℝ) :
    directNaiveCritError α m = (m - 2 * α) / (4 * m) := by
  simp [directNaiveCritError]

/-- For `0 < α`, `0 < m`, and `ν ≠ 0`, the naïve protocol extracts strictly positive average power
if and only if `ε < directNaiveCritError α m`. -/
theorem directNaivePower_pos_iff {α m ε ν : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hν : ν ≠ 0) :
    0 < directNaivePower α m ε ν ↔ ε < directNaiveCritError α m := by
  have hden : 2 * α + m ≠ 0 := by linarith
  rw [directNaivePower_eq hden, mul_pos_iff_of_pos_left (maxExtractablePower_pos hν),
    div_pos_iff_of_pos_right (by linarith : 0 < 2 * α + m), directNaiveCritError_apply,
    lt_div_iff₀ (by linarith : 0 < 4 * m)]
  constructor <;> intro h <;> linarith

/-- When `m ≤ 2 * α` (for `0 < α`, `0 < m`, `0 ≤ ε`), the naïve protocol cannot extract positive
power even at zero error (`ε = 0`). -/
theorem directNaivePower_nonpos_of_le_two_mul {α m ε ν : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hmα : m ≤ 2 * α) (hε : 0 ≤ ε) :
    directNaivePower α m ε ν ≤ 0 := by
  have hden : 2 * α + m ≠ 0 := by linarith
  rw [directNaivePower_eq hden]
  refine mul_nonpos_of_nonneg_of_nonpos (maxExtractablePower_nonneg ν) ?_
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by linarith)
  nlinarith

/-- For `0 < α`, `0 < m`, and `ν ≠ 0`, `directNaivePower α m · ν` is strictly decreasing in `ε`.
-/
theorem directNaivePower_strictAnti {α m ν : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hν : ν ≠ 0) :
    StrictAnti (fun ε ↦ directNaivePower α m ε ν) := by
  intro ε₁ ε₂ hε
  have hden : 2 * α + m ≠ 0 := by linarith
  dsimp only
  rw [directNaivePower_eq hden, directNaivePower_eq hden]
  refine mul_lt_mul_of_pos_left ?_ (maxExtractablePower_pos hν)
  refine div_lt_div_of_pos_right ?_ (by linarith : 0 < 2 * α + m)
  nlinarith

/-- Informational efficiency `\eta^{(n)} \equiv \langle \dot{W}[F_{\rm ext}^{(n)}] \rangle /
(\beta^{-1} \dot{\mathcal{S}}_{\rm exc})` of the naïve protocol. -/
def directNaiveEfficiency (α m ε ν β : ℝ) : ℝ :=
  directNaivePower α m ε ν / (β⁻¹ * directMarkovEPR α m ε)

/-- Definitional expansion of `directNaiveEfficiency`. -/
theorem directNaiveEfficiency_def (α m ε ν β : ℝ) :
    directNaiveEfficiency α m ε ν β =
      directNaivePower α m ε ν / (β⁻¹ * directMarkovEPR α m ε) := by
  simp [directNaiveEfficiency]

/-- First closed-form expression for the informational efficiency of the naïve protocol (corrected
Eq. (9)): `\eta^{(n)} = \beta \dot{W}_{\rm max} \frac{m(1 - 4\epsilon) - 2\alpha}{\alpha m
(1 - 2\epsilon) \ln[(1 - \epsilon)/\epsilon]}`. -/
theorem directNaiveEfficiency_eq {α m ε ν β : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hβ : β ≠ 0) :
    directNaiveEfficiency α m ε ν β =
      β * maxExtractablePower ν *
        ((m * (1 - 4 * ε) - 2 * α) / (α * m * (1 - 2 * ε) * Real.log ((1 - ε) / ε))) := by
  have hden : 2 * α + m ≠ 0 := by linarith
  rw [directNaiveEfficiency_def, directNaivePower_eq hden, directMarkovEPR_eq hα hm hε₀ hε₁]
  field_simp [hden, hβ]

/-- Second closed-form expression for the informational efficiency of the naïve protocol (corrected
Eq. (9)): `\eta^{(n)} = \frac{\beta \dot{W}_{\rm max}}{\ln[(1 - \epsilon)/\epsilon]}
\left[\frac{1 - 4\epsilon}{\alpha(1 - 2\epsilon)} - \frac{2}{m(1 - 2\epsilon)}\right]`. -/
theorem directNaiveEfficiency_eq_sub {α m ε ν β : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hεh : ε ≠ 1 / 2) (hβ : β ≠ 0) :
    directNaiveEfficiency α m ε ν β =
      (β * maxExtractablePower ν / Real.log ((1 - ε) / ε)) *
        ((1 - 4 * ε) / (α * (1 - 2 * ε)) - 2 / (m * (1 - 2 * ε))) := by
  have h12 : 1 - 2 * ε ≠ 0 := by intro h; apply hεh; linarith
  rw [directNaiveEfficiency_eq hα hm hε₀ hε₁ hβ]
  field_simp [hα.ne', hm.ne', h12]

/-- Total-input efficiency `\tilde{\eta} = \langle \dot{W} \rangle / (\langle \dot{W} \rangle +
\beta^{-1}(\dot{\mathcal{S}}_{\rm exc} + \dot{\mathcal{S}}_{\rm RnT}))` of Ref. [21] (note
`main.tex` line 201 includes `1 +` inside `\tilde{\eta}(1 + \eta^{-1} + \beta^{-1}\dot{S}_{\rm RnT}
/ \langle \dot{W} \rangle) = 1`, which identifies the total free-energy expenditure as work plus
total dissipation). -/
def totalDissipationEfficiency (W S_exc S_RnT β : ℝ) : ℝ :=
  W / (W + β⁻¹ * (S_exc + S_RnT))

/-- Excess-dissipation informational efficiency `\eta = \langle \dot{W} \rangle / (\beta^{-1}
\dot{\mathcal{S}}_{\rm exc})`. -/
def excessDissipationEfficiency (W S_exc β : ℝ) : ℝ :=
  W / (β⁻¹ * S_exc)

/-- Malgaretti–Pagonabarraga efficiency conversion identity (Section II.B, line 201):
`\tilde{\eta} (1 + \eta^{-1} + \beta^{-1} \dot{S}_{\rm RnT} / \langle \dot{W} \rangle) = 1`. -/
theorem totalDissipationEfficiency_mul_eq_one {W S_exc S_RnT β : ℝ}
    (hW : W ≠ 0) (hβ : β ≠ 0) (htot : W + β⁻¹ * (S_exc + S_RnT) ≠ 0) :
    totalDissipationEfficiency W S_exc S_RnT β *
      (1 + (excessDissipationEfficiency W S_exc β)⁻¹ + (β⁻¹ * S_RnT) / W) = 1 := by
  have hden2 : W * β + S_exc + S_RnT ≠ 0 := by
    intro h
    apply htot
    calc W + β⁻¹ * (S_exc + S_RnT) = (W * β + S_exc + S_RnT) / β := by field_simp [hβ]; ring
      _ = 0 := by rw [h, zero_div]
  simp only [totalDissipationEfficiency, excessDissipationEfficiency]
  field_simp [hW, hβ, htot]
  rw [← add_assoc (W * β)]
  exact div_self hden2

/-- Specialization of the Malgaretti–Pagonabarraga relation to the naïve protocol. -/
theorem directNaive_malgaretti_pagonabarraga {α m ε ν D_x β : ℝ}
    (hW : directNaivePower α m ε ν ≠ 0) (hβ : β ≠ 0)
    (htot : directNaivePower α m ε ν + β⁻¹ * (directMarkovEPR α m ε + freeRnTEPR ν D_x) ≠ 0) :
    totalDissipationEfficiency (directNaivePower α m ε ν)
        (directMarkovEPR α m ε) (freeRnTEPR ν D_x) β *
      (1 + (directNaiveEfficiency α m ε ν β)⁻¹ +
        (β⁻¹ * freeRnTEPR ν D_x) / directNaivePower α m ε ν) = 1 :=
  totalDissipationEfficiency_mul_eq_one hW hβ htot

/-- Unboundedness of the naïve protocol efficiency as `ν → ∞` at fixed temperature (`0 < β`)
whenever `0 < α`, `2 * α < m`, and `0 < ε < directNaiveCritError α m`. -/
theorem tendsto_directNaiveEfficiency_atTop {α m ε β : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hm : 0 < m)
    (hε₀ : 0 < ε) (hεc : ε < directNaiveCritError α m) :
    Tendsto (fun ν ↦ directNaiveEfficiency α m ε ν β) atTop atTop := by
  have hεh : ε < 1 / 2 := by
    have hc : directNaiveCritError α m < 1 / 2 := by
      rw [directNaiveCritError_apply, div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hW_pos : 0 < directNaivePower α m ε 1 :=
    (directNaivePower_pos_iff hα hm one_ne_zero).mpr hεc
  have hS_pos : 0 < β⁻¹ * directMarkovEPR α m ε :=
    mul_pos (inv_pos.mpr hβ) (by
      rw [directMarkovEPR_eq hα hm hε₀ (by linarith)]
      refine mul_pos (div_pos (mul_pos (mul_pos hα hm) (by linarith)) (by linarith)) ?_
      exact Real.log_pos ((one_lt_div hε₀).mpr (by linarith)))
  have hscale : ∀ ν : ℝ,
      directNaiveEfficiency α m ε ν β =
        (directNaivePower α m ε 1 / (β⁻¹ * directMarkovEPR α m ε)) * ν ^ 2 := fun ν ↦ by
    have hden : 2 * α + m ≠ 0 := by linarith
    simp only [directNaiveEfficiency_def, directNaivePower_eq hden, maxExtractablePower_apply]
    ring
  simp_rw [hscale]
  exact Tendsto.const_mul_atTop (div_pos hW_pos hS_pos) (tendsto_pow_atTop (by norm_num : 2 ≠ 0))

/-! ### 5. Section II.C: Bayesian Protocol -/

/-- Steady-state conditional probability `\pi_{w|s} = \pi_{w,s} / \pi_s` of the hidden
self-propulsion state `w` given the measurement device state `s`. -/
def directCondProb (α m ε : ℝ) (w s : Bool) : ℝ :=
  directStationary α m ε (w, s) / (∑ w' : Bool, directStationary α m ε (w', s))

/-- Definitional expansion of `directCondProb`. -/
theorem directCondProb_def (α m ε : ℝ) (w s : Bool) :
    directCondProb α m ε w s =
      directStationary α m ε (w, s) / (∑ w' : Bool, directStationary α m ε (w', s)) := by
  simp [directCondProb]

/-- Closed-form conditional probabilities `\pi_{w|s}` when `2 * α + m ≠ 0`. -/
theorem directCondProb_eq {α m ε : ℝ} (hden : 2 * α + m ≠ 0) (w s : Bool) :
    directCondProb α m ε w s =
      if w = s then (α + m * (1 - ε)) / (2 * α + m)
      else (α + m * ε) / (2 * α + m) := by
  have h2den : 2 * (2 * α + m) ≠ 0 := mul_ne_zero two_ne_zero hden
  rw [directCondProb_def, Fintype.sum_bool]
  cases w <;> cases s <;>
    simp only [directStationary_true_true, directStationary_true_false,
      directStationary_false_true, directStationary_false_false,
      Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] <;>
    (rw [← add_div, div_div_div_cancel_right₀ h2den]; congr 1; ring)

/-- Bayesian feedback protocol `F_{\rm ext}^{(b)}(s) = -(\nu / 2)(\pi_{1|s} - \pi_{-1|s})`
proportional to the posterior expectation of the self-propulsion velocity. -/
def directBayesianForce (α m ε ν : ℝ) (s : Bool) : ℝ :=
  -(ν / 2) * (directCondProb α m ε true s - directCondProb α m ε false s)

/-- Definitional expansion of `directBayesianForce`. -/
theorem directBayesianForce_def (α m ε ν : ℝ) :
    directBayesianForce α m ε ν = fun s ↦
      -(ν / 2) * (directCondProb α m ε true s - directCondProb α m ε false s) := by
  ext s
  simp [directBayesianForce]

/-- Closed-form expression for the Bayesian protocol (Eq. (10)):
`directBayesianForce α m ε ν s = -(directSpin s * ν / 2) * (m * (1 - 2 * ε) / (2 * α + m))`. -/
theorem directBayesianForce_eq {α m ε ν : ℝ} (hden : 2 * α + m ≠ 0) (s : Bool) :
    directBayesianForce α m ε ν s =
      -(directSpin s * ν / 2) * (m * (1 - 2 * ε) / (2 * α + m)) := by
  simp only [directBayesianForce_def, directCondProb_eq hden]
  cases s <;>
    simp only [directSpin_true, directSpin_false,
      Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] <;>
    (set d := 2 * α + m; have hd : d ≠ 0 := hden; field_simp [hd]; ring)

/-- At the decoupling error `ε = 1 / 2`, the Bayesian protocol applies zero external force. -/
theorem directBayesianForce_half {α m ν : ℝ} (hden : 2 * α + m ≠ 0) (s : Bool) :
    directBayesianForce α m (1 / 2) ν s = 0 := by
  rw [directBayesianForce_eq hden s]
  ring

/-- In the simultaneous high-rate, zero-error limit `m → ∞` and `ε → 0` at fixed `α`, the
Bayesian protocol saturates to the full-observability optimal protocol `-directSpin s * ν / 2`. -/
theorem tendsto_directBayesianForce_limit (α ν : ℝ) (s : Bool) :
    Tendsto (fun p : ℝ × ℝ ↦ directBayesianForce α p.1 p.2 ν s)
      (atTop ×ˢ 𝓝 (0 : ℝ)) (𝓝 (-directSpin s * ν / 2)) := by
  have hm : Tendsto (fun p : ℝ × ℝ ↦ p.1 / (2 * α + p.1)) (atTop ×ˢ 𝓝 (0 : ℝ)) (𝓝 1) := by
    have h1 : Tendsto (fun m : ℝ ↦ m / (2 * α + m)) atTop (𝓝 1) := by
      have hshift : Tendsto (fun m : ℝ ↦ 1 - 2 * α / (2 * α + m)) atTop (𝓝 1) := by
        have hdiv : Tendsto (fun m : ℝ ↦ (2 * α) / (2 * α + m)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop (2 * α) tendsto_id)
        simpa using tendsto_const_nhds.sub hdiv
      refine hshift.congr' ?_
      filter_upwards [eventually_gt_atTop (max 0 (-2 * α))] with m hm
      have hden : 2 * α + m ≠ 0 := by linarith [le_max_right (0 : ℝ) (-2 * α)]
      field_simp [hden]
      ring
    exact h1.comp tendsto_fst
  have hε : Tendsto (fun p : ℝ × ℝ ↦ 1 - 2 * p.2) (atTop ×ˢ 𝓝 (0 : ℝ)) (𝓝 1) := by
    have h2 : Tendsto (fun ε : ℝ ↦ 1 - 2 * ε) (𝓝 (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ ↦ 1 - 2 * ε) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact h2.comp tendsto_snd
  have hprod : Tendsto (fun p : ℝ × ℝ ↦
      -(directSpin s * ν / 2) * ((p.1 / (2 * α + p.1)) * (1 - 2 * p.2)))
      (atTop ×ˢ 𝓝 (0 : ℝ)) (𝓝 (-directSpin s * ν / 2)) := by
    have hmul := (tendsto_const_nhds (x := -(directSpin s * ν / 2))).mul (hm.mul hε)
    convert hmul using 2
    ring
  refine hprod.congr' ?_
  filter_upwards [Filter.mem_prod_iff.mpr
    ⟨Set.Ioi (max 0 (-2 * α)), Ioi_mem_atTop _, Set.univ, univ_mem, fun _ h ↦ h⟩] with p hp
  have hp1 : max 0 (-2 * α) < p.1 := hp.1
  have hneg : -2 * α ≤ max 0 (-2 * α) := le_max_right (0 : ℝ) (-2 * α)
  have hden : 2 * α + p.1 ≠ 0 := by linarith
  rw [directBayesianForce_eq hden s]
  ring

/-- Average extracted power `\langle \dot{W}[F_{\rm ext}^{(b)}] \rangle` of the Bayesian
protocol. -/
def directBayesianPower (α m ε ν : ℝ) : ℝ :=
  directAvgPower α m ε ν (directBayesianForce α m ε ν)

/-- Definitional expansion of `directBayesianPower`. -/
theorem directBayesianPower_def (α m ε ν : ℝ) :
    directBayesianPower α m ε ν = directAvgPower α m ε ν (directBayesianForce α m ε ν) := by
  simp [directBayesianPower]

/-- Exact quadratic gap between the Bayesian protocol power and any `s`-dependent protocol
`F : Bool → ℝ`. -/
theorem directBayesianPower_sub_directAvgPower {α m ε ν : ℝ} (hden : 2 * α + m ≠ 0)
    (F : Bool → ℝ) :
    directBayesianPower α m ε ν - directAvgPower α m ε ν F =
      (1 / 2 : ℝ) *
        ((F true - directBayesianForce α m ε ν true) ^ 2 +
          (F false - directBayesianForce α m ε ν false) ^ 2) := by
  simp only [directBayesianPower_def, directAvgPower_def, directBayesianForce_eq hden,
    Fintype.sum_prod_type, Fintype.sum_bool,
    directStationary_true_true, directStationary_true_false,
    directStationary_false_true, directStationary_false_false,
    directSpin_true, directSpin_false]
  set d := 2 * α + m
  have hd : d ≠ 0 := hden
  field_simp [hd]
  ring

/-- Optimality of the Bayesian protocol: `directBayesianForce` maximizes average extracted power
among all `s`-dependent protocols `F : Bool → ℝ`. -/
theorem directAvgPower_le_directBayesianPower {α m ε ν : ℝ} (hden : 2 * α + m ≠ 0)
    (F : Bool → ℝ) :
    directAvgPower α m ε ν F ≤ directBayesianPower α m ε ν := by
  have hgap := directBayesianPower_sub_directAvgPower (ε := ε) (ν := ν) hden F
  have hnn : 0 ≤ (1 / 2 : ℝ) *
      ((F true - directBayesianForce α m ε ν true) ^ 2 +
        (F false - directBayesianForce α m ε ν false) ^ 2) := by positivity
  linarith

/-- Closed-form average extracted power of the Bayesian protocol (Eq. (11)):
`directBayesianPower α m ε ν = maxExtractablePower ν * (m ^ 2 * (1 - 2 * ε) ^ 2 / (2 * α + m) ^ 2)`.
-/
theorem directBayesianPower_eq {α m ε ν : ℝ} (hden : 2 * α + m ≠ 0) :
    directBayesianPower α m ε ν =
      maxExtractablePower ν * (m ^ 2 * (1 - 2 * ε) ^ 2 / (2 * α + m) ^ 2) := by
  simp only [directBayesianPower_def, directAvgPower_def, directBayesianForce_eq hden,
    maxExtractablePower_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    directStationary_true_true, directStationary_true_false,
    directStationary_false_true, directStationary_false_false,
    directSpin_true, directSpin_false]
  set d := 2 * α + m
  have hd : d ≠ 0 := hden
  field_simp [hd]
  ring

/-- Strict dominance of the Bayesian protocol over the naïve protocol in extracted power for all
`0 < α`, `0 < m`, `0 < ν`, and `0 ≤ ε`. -/
theorem directNaivePower_lt_directBayesianPower {α m ε ν : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hν : 0 < ν) (hε₀ : 0 ≤ ε) :
    directNaivePower α m ε ν < directBayesianPower α m ε ν := by
  have hden : 2 * α + m ≠ 0 := by linarith
  have hgap := directBayesianPower_sub_directAvgPower (ε := ε) (ν := ν) hden (directNaiveForce ν)
  rw [← directNaivePower_def] at hgap
  have hdiff_ne : directNaiveForce ν true - directBayesianForce α m ε ν true ≠ 0 := by
    rw [directNaiveForce_apply, directBayesianForce_eq hden true]
    simp only [directSpin_true]
    intro heq
    have h1 : ν * (2 * α + 2 * m * ε) = 0 := by
      have h2 := congrArg (fun x ↦ x * (2 * (2 * α + m))) heq
      field_simp [hden] at h2
      linarith
    rcases mul_eq_zero.mp h1 with hν0 | hpos
    · exact hν.ne' hν0
    · linarith [mul_nonneg hm.le hε₀]
  have hpos : 0 < (1 / 2 : ℝ) *
      ((directNaiveForce ν true - directBayesianForce α m ε ν true) ^ 2 +
        (directNaiveForce ν false - directBayesianForce α m ε ν false) ^ 2) := by
    have hsq1 : 0 < (directNaiveForce ν true - directBayesianForce α m ε ν true) ^ 2 :=
      sq_pos_of_ne_zero hdiff_ne
    have hsq2 : 0 ≤ (directNaiveForce ν false - directBayesianForce α m ε ν false) ^ 2 :=
      sq_nonneg _
    linarith
  linarith

/-- Informational efficiency `\eta^{(b)} \equiv \langle \dot{W}[F_{\rm ext}^{(b)}] \rangle /
(\beta^{-1} \dot{\mathcal{S}}_{\rm exc})` of the Bayesian protocol. -/
def directBayesianEfficiency (α m ε ν β : ℝ) : ℝ :=
  directBayesianPower α m ε ν / (β⁻¹ * directMarkovEPR α m ε)

/-- Definitional expansion of `directBayesianEfficiency`. -/
theorem directBayesianEfficiency_def (α m ε ν β : ℝ) :
    directBayesianEfficiency α m ε ν β =
      directBayesianPower α m ε ν / (β⁻¹ * directMarkovEPR α m ε) := by
  simp [directBayesianEfficiency]

/-- Closed-form informational efficiency of the Bayesian protocol (corrected Eq. (12)):
`\eta^{(b)} = \frac{\beta \dot{W}_{\rm max} m (1 - 2\epsilon)}{\alpha (2\alpha + m)
\ln[(1 - \epsilon)/\epsilon]}`. -/
theorem directBayesianEfficiency_eq {α m ε ν β : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hεh : ε ≠ 1 / 2) (hβ : β ≠ 0) :
    directBayesianEfficiency α m ε ν β =
      β * maxExtractablePower ν * m * (1 - 2 * ε) /
        (α * (2 * α + m) * Real.log ((1 - ε) / ε)) := by
  have hden : 2 * α + m ≠ 0 := by linarith
  have h12 : 1 - 2 * ε ≠ 0 := by intro h; apply hεh; linarith
  rw [directBayesianEfficiency_def, directBayesianPower_eq hden, directMarkovEPR_eq hα hm hε₀ hε₁]
  field_simp [hden, hα.ne', hm.ne', h12, hβ]

/-- Limit `(1 - 2ε) / Real.log ((1 - ε) / ε) → 1 / 2` as `ε → 1 / 2` (`ε ≠ 1 / 2`). -/
theorem tendsto_one_sub_two_mul_div_log_nhdsNE :
    Tendsto (fun ε : ℝ ↦ (1 - 2 * ε) / Real.log ((1 - ε) / ε))
      (𝓝[≠] (1 / 2 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
  have hderiv : HasDerivAt (fun ε : ℝ ↦ Real.log ((1 - ε) / ε)) (-4 : ℝ) (1 / 2 : ℝ) := by
    have hd1 : HasDerivAt (fun ε : ℝ ↦ Real.log (1 - ε)) (-2 : ℝ) (1 / 2 : ℝ) := by
      have hsub : HasDerivAt (fun ε : ℝ ↦ 1 - ε) (-1 : ℝ) (1 / 2 : ℝ) := by
        simpa using (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (1 / 2 : ℝ))
      have hlog := Real.hasDerivAt_log (by norm_num : (1 - (1 / 2 : ℝ)) ≠ 0)
      have hcomp := hlog.comp (1 / 2 : ℝ) hsub
      norm_num at hcomp
      exact hcomp
    have hd2 : HasDerivAt Real.log (2 : ℝ) (1 / 2 : ℝ) := by
      convert Real.hasDerivAt_log (by norm_num : (1 / 2 : ℝ) ≠ 0) using 1
      norm_num
    have hdsub : HasDerivAt (fun ε : ℝ ↦ Real.log (1 - ε) - Real.log ε) (-4 : ℝ) (1 / 2 : ℝ) := by
      convert hd1.fun_sub hd2 using 1
      norm_num
    refine hdsub.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with ε hε
    exact Real.log_div (sub_pos.mpr hε.2).ne' hε.1.ne'
  have hsl : Tendsto (fun ε : ℝ ↦ Real.log ((1 - ε) / ε) / (ε - 1 / 2))
      (𝓝[≠] (1 / 2 : ℝ)) (𝓝 (-4 : ℝ)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hderiv).congr fun ε ↦ ?_
    rw [slope_def_field, show (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 by norm_num, Real.log_one, sub_zero]
  have hrec : Tendsto (fun ε : ℝ ↦ Real.log ((1 - ε) / ε) / (1 - 2 * ε))
      (𝓝[≠] (1 / 2 : ℝ)) (𝓝 (2 : ℝ)) := by
    have hmul : Tendsto (fun ε : ℝ ↦ (-1 / 2 : ℝ) * (Real.log ((1 - ε) / ε) / (ε - 1 / 2)))
        (𝓝[≠] (1 / 2 : ℝ)) (𝓝 ((-1 / 2 : ℝ) * (-4))) :=
      hsl.const_mul (-1 / 2 : ℝ)
    norm_num at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 1 / 2)
    have h1 : ε - 1 / 2 ≠ 0 := sub_ne_zero.mpr hε
    have h2 : 1 - 2 * ε = -(2 * (ε - 1 / 2)) := by ring
    rw [h2]
    field_simp [h1]
  have hinv : Tendsto (fun ε : ℝ ↦ (Real.log ((1 - ε) / ε) / (1 - 2 * ε))⁻¹)
      (𝓝[≠] (1 / 2 : ℝ)) (𝓝 (2⁻¹ : ℝ)) :=
    hrec.inv₀ (by norm_num : (2 : ℝ) ≠ 0)
  norm_num at hinv
  exact hinv

/-- Decoupling-limit efficiency of the Bayesian protocol as `ε → (1 / 2)⁻` (corrected Eq. (13)):
`\lim_{\epsilon \to (1/2)^-} \eta^{(b)} = \frac{\beta \dot{W}_{\rm max} m}{2 \alpha (2\alpha + m)}`.
-/
theorem tendsto_directBayesianEfficiency_nhdsLT_half {α m ν β : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hβ : β ≠ 0) :
    Tendsto (fun ε ↦ directBayesianEfficiency α m ε ν β)
      (𝓝[<] (1 / 2 : ℝ))
      (𝓝 (β * maxExtractablePower ν * m / (2 * α * (2 * α + m)))) := by
  have hden : 2 * α + m ≠ 0 := by linarith
  have hsub_nhds : 𝓝[<] (1 / 2 : ℝ) ≤ 𝓝[≠] (1 / 2 : ℝ) :=
    nhdsWithin_mono (1 / 2 : ℝ) fun (_ : ℝ) (h : _ < 1 / 2) ↦ ne_of_lt h
  have hlim : Tendsto (fun ε : ℝ ↦
      (β * maxExtractablePower ν * m / (α * (2 * α + m))) *
        ((1 - 2 * ε) / Real.log ((1 - ε) / ε)))
      (𝓝[<] (1 / 2 : ℝ))
      (𝓝 (β * maxExtractablePower ν * m / (2 * α * (2 * α + m)))) := by
    have hm1 := (tendsto_one_sub_two_mul_div_log_nhdsNE.mono_left hsub_nhds).const_mul
      (β * maxExtractablePower ν * m / (α * (2 * α + m)))
    convert hm1 using 2
    field_simp [hα.ne', hden]
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with
    ε (hε : ε ∈ Set.Ioo 0 (1 / 2))
  rw [directBayesianEfficiency_eq hα hm hε.1 (by linarith [hε.2]) (ne_of_lt hε.2) hβ]
  have hlog_ne : Real.log ((1 - ε) / ε) ≠ 0 :=
    (Real.log_pos ((one_lt_div hε.1).mpr (by linarith [hε.2]))).ne'
  field_simp [hα.ne', hden, hlog_ne]

/-- Unboundedness of the Bayesian protocol efficiency as `ν → ∞` at fixed temperature (`0 < β`)
whenever `0 < α`, `0 < m`, and `0 < ε < 1 / 2`. -/
theorem tendsto_directBayesianEfficiency_atTop {α m ε β : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hm : 0 < m) (hε₀ : 0 < ε) (hεh : ε < 1 / 2) :
    Tendsto (fun ν ↦ directBayesianEfficiency α m ε ν β) atTop atTop := by
  have hlog_pos : 0 < Real.log ((1 - ε) / ε) :=
    Real.log_pos ((one_lt_div hε₀).mpr (by linarith))
  have hc_pos : 0 < β * (1 / 4 : ℝ) * m * (1 - 2 * ε) /
      (α * (2 * α + m) * Real.log ((1 - ε) / ε)) := by
    refine div_pos ?_ ?_
    · exact mul_pos (mul_pos (mul_pos hβ (by norm_num)) hm) (by linarith)
    · exact mul_pos (mul_pos hα (by linarith)) hlog_pos
  have hscale : ∀ ν : ℝ,
      directBayesianEfficiency α m ε ν β =
        (β * (1 / 4 : ℝ) * m * (1 - 2 * ε) /
          (α * (2 * α + m) * Real.log ((1 - ε) / ε))) * ν ^ 2 := fun ν ↦ by
    rw [directBayesianEfficiency_eq hα hm hε₀ (by linarith) (ne_of_lt hεh) hβ.ne',
      maxExtractablePower_apply]
    ring
  simp_rw [hscale]
  exact Tendsto.const_mul_atTop hc_pos (tendsto_pow_atTop (by norm_num : 2 ≠ 0))

/-- Concrete counterexample disproving the misprinted Eq. (12) denominator `α * (m + 4 * α)` in
`arXiv:2401.08496v1` at `α = 1`, `m = 1`, `ε = 1 / 4`, `ν = 2`, `β = 1`. -/
theorem erratum_eq12_denominator_ne :
    directBayesianEfficiency 1 1 (1 / 4) 2 1 ≠
      (1 : ℝ) * maxExtractablePower 2 * 1 * (1 - 2 * (1 / 4)) /
        (1 * (1 + 4 * 1) * Real.log ((1 - 1 / 4) / (1 / 4))) := by
  rw [directBayesianEfficiency_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) one_ne_zero, maxExtractablePower_apply]
  have hlog : Real.log ((1 - (1 / 4 : ℝ)) / (1 / 4)) = Real.log 3 := by
    congr 1; norm_num
  rw [hlog]
  have hlog_pos : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  intro heq
  have h1 : (1 : ℝ) * (2 ^ 2 / 4) * 1 * (1 - 2 * (1 / 4)) / (1 * (2 * 1 + 1) * Real.log 3) =
      1 / (6 * Real.log 3) := by ring
  have h2 : (1 : ℝ) * (2 ^ 2 / 4) * 1 * (1 - 2 * (1 / 4)) / (1 * (1 + 4 * 1) * Real.log 3) =
      1 / (10 * Real.log 3) := by ring
  rw [h1, h2] at heq
  have h3 : (6 : ℝ) * Real.log 3 = 10 * Real.log 3 := by
    have h4 := congrArg Inv.inv heq
    simpa [inv_div] using h4
  linarith

/-- Concrete counterexample disproving the printed Eq. (7) formula and critical error threshold
`\epsilon_c = (m - 2\alpha)/(2m)` in `arXiv:2401.08496v1` at `α = 1 / 100`, `m = 1`, `ε = 2 / 5`,
`ν = 2`: the actual naïve average power is strictly negative, whereas the printed Eq. (7) expression
is strictly greater than the optimal Bayesian power `directBayesianPower`. -/
theorem erratum_eq7_naive_power_gt_bayesian :
    directNaivePower (1 / 100) 1 (2 / 5) 2 < 0 ∧
      directBayesianPower (1 / 100) 1 (2 / 5) 2 <
        maxExtractablePower 2 * ((1 * (1 / 2 - (2 / 5 : ℝ)) - 1 / 100) / (2 * (1 / 100) + 1)) := by
  have hden : 2 * (1 / 100 : ℝ) + 1 ≠ 0 := by norm_num
  rw [directNaivePower_eq hden, directBayesianPower_eq hden, maxExtractablePower_apply]
  norm_num

end Papers.arxiv_2401_08496

end
