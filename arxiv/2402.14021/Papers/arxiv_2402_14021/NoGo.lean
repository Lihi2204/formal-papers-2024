module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhimanyu Pallavi Sudhir, Long Tran-Thanh,
   "Betting on what is neither verifiable nor falsifiable", arXiv:2402.14021,
   https://arxiv.org/abs/2402.14021. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Rat.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Real
public import TauCeti.Computability.Hierarchy.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.RecursiveIn

/-!
# Partial Approximations and Impossibility of Computable Resolution Mechanisms (Section 1.3)

Formalizes Section 1.3 of *Betting on what is neither verifiable nor falsifiable*
(`arXiv:2402.14021`):

- The checkerboard counterexample (`checkerboard_false_globally`, `checkerboard_true_bounded`,
  Fig. 2 / Section 1.3): `P(x, y) := (x ≥ y)` makes `∃ x, ∀ y, P(x, y)` false globally yet
  `∃ x ≤ t, ∀ y ≤ t, P(x, y)` true for every finite window `t`.
- Computable real numbers and computable real-valued functions via dyadic Cauchy approximations
  (`SignedNat`, `IsComputableReal`, `IsComputableRealFun`), including `isComputableReal_one`
  and `isComputableReal_log_rat` for rational `p ∈ (0, 1)`.
- Exact arithmetical complexity of limits (`isPi_three_tendsto_of_computable`): for any
  computable real-valued function `f : ℕ × α → ℝ` and computable real `c`, the predicate
  `lim_{t → ∞} f(t, a) = c` is `Π⁰₃` in `TauCeti.ArithmeticalHierarchy`.
- Arithmetical hierarchy strictness (`exists_isSigma_not_isPi`, `exists_isPi_not_isSigma`)
  via a universal `Σ⁰ₙ` predicate and diagonalization.
- **Lemma 1.1 (`lem:nogo`)**: No computable asset mechanism (`no_assetMechanism`) and no
  computable scoring-rule mechanism (`no_scoringRuleMechanism`) exists whenever the class of
  propositions includes `Σ⁰₄` or `Π⁰₄` predicates.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_14021

open Filter Topology TauCeti.ArithmeticalHierarchy

/-! ### Checkerboard Counterexample (Section 1.3, Fig. 2) -/

/-- For `P(x, y) := (x ≥ y)`, the `Σ₂` sentence `∃ x, ∀ y, x ≥ y` is false
(Section 1.3, Fig. 2). -/
theorem checkerboard_false_globally : ¬ ∃ x : ℕ, ∀ y : ℕ, x ≥ y := by
  rintro ⟨x, hx⟩
  have h := hx (x + 1)
  omega

/-- For `P(x, y) := (x ≥ y)`, the bounded approximation `∃ x ≤ t, ∀ y ≤ t, x ≥ y` is true
for every finite window `t` (Section 1.3, Fig. 2). -/
theorem checkerboard_true_bounded (t : ℕ) : ∃ x ≤ t, ∀ y ≤ t, x ≥ y :=
  ⟨t, le_rfl, fun _ hy => hy⟩

/-! ### Computable Real Numbers and Computable Real-Valued Functions -/

/-- A signed natural number `(isNeg, mag)` representing `-mag` if `isNeg` else `+mag`. -/
abbrev SignedNat : Type := Bool × ℕ

/-- Real value of a signed natural number. -/
def signedNatVal (s : SignedNat) : ℝ :=
  if s.1 then -(s.2 : ℝ) else (s.2 : ℝ)

/-- Natural-number distance `|signedNatVal a - signedNatVal b|`. -/
def signedNatDist (a b : SignedNat) : ℕ :=
  if a.1 = b.1 then (a.2 - b.2) + (b.2 - a.2) else a.2 + b.2

theorem signedNatDist_eq_abs (a b : SignedNat) :
    (signedNatDist a b : ℝ) = |signedNatVal a - signedNatVal b| := by
  rcases a with ⟨ba, ma⟩
  rcases b with ⟨bb, mb⟩
  cases ba <;> cases bb <;> simp only [signedNatDist, signedNatVal, ↓reduceIte,
    Bool.false_eq_true, Bool.true_eq_false]
  · by_cases h : ma ≤ mb
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos]
      · ring
      · have h' : (ma : ℝ) ≤ (mb : ℝ) := by exact_mod_cast h
        linarith
    · push Not at h
      have hle : mb ≤ ma := Nat.le_of_lt h
      rw [Nat.sub_eq_zero_of_le hle, add_zero, Nat.cast_sub hle, abs_of_nonneg]
      have h' : (mb : ℝ) ≤ (ma : ℝ) := by exact_mod_cast hle
      linarith
  · rw [sub_neg_eq_add, abs_of_nonneg (by positivity)]
    push_cast
    rfl
  · have : -(ma : ℝ) - (mb : ℝ) = -((ma : ℝ) + (mb : ℝ)) := by ring
    rw [this, abs_neg, abs_of_nonneg (by positivity)]
    push_cast
    rfl
  · by_cases h : ma ≤ mb
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, sub_neg_eq_add, abs_of_nonneg]
      · ring
      · have h' : (ma : ℝ) ≤ (mb : ℝ) := by exact_mod_cast h
        linarith
    · push Not at h
      have hle : mb ≤ ma := Nat.le_of_lt h
      rw [Nat.sub_eq_zero_of_le hle, add_zero, Nat.cast_sub hle, sub_neg_eq_add, abs_of_nonpos]
      · ring
      · have h' : (mb : ℝ) ≤ (ma : ℝ) := by exact_mod_cast hle
        linarith

private theorem primrec₂_natPow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_signedNatDist : Primrec₂ signedNatDist := by
  have hbeq : Primrec (fun p : SignedNat × SignedNat => decide (p.1.1 = p.2.1)) :=
    (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).decide
  have ha : Primrec (fun p : SignedNat × SignedNat => p.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hb : Primrec (fun p : SignedNat × SignedNat => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hsame : Primrec (fun p : SignedNat × SignedNat => (p.1.2 - p.2.2) + (p.2.2 - p.1.2)) :=
    Primrec.nat_add.comp (Primrec.nat_sub.comp ha hb) (Primrec.nat_sub.comp hb ha)
  have hdiff : Primrec (fun p : SignedNat × SignedNat => p.1.2 + p.2.2) :=
    Primrec.nat_add.comp ha hb
  exact Primrec₂.mk <| (Primrec.cond hbeq hsame hdiff).of_eq fun p => by
    unfold signedNatDist
    by_cases h : p.1.1 = p.2.1 <;> simp [h]

/-- A real number `x` is computable if there is a computable dyadic approximation
`q : ℕ → SignedNat` with `|x - q(k) / 2^k| ≤ 2⁻ᵏ` for all `k`. -/
def IsComputableReal (x : ℝ) : Prop :=
  ∃ q : ℕ → SignedNat, Computable q ∧
    ∀ k : ℕ, |x - signedNatVal (q k) / (2 : ℝ) ^ k| ≤ (1 / 2 : ℝ) ^ k

/-- A real-valued function `f : α → ℝ` is computable if there is a computable dyadic
approximation `q : α → ℕ → SignedNat` with `|f(a) - q(a, k) / 2^k| ≤ 2⁻ᵏ` for all `a, k`. -/
def IsComputableRealFun {α : Type*} [Primcodable α] (f : α → ℝ) : Prop :=
  ∃ q : α → ℕ → SignedNat, Computable₂ q ∧
    ∀ a k, |f a - signedNatVal (q a k) / (2 : ℝ) ^ k| ≤ (1 / 2 : ℝ) ^ k

/-- Every natural number is a computable real. -/
theorem isComputableReal_nat (n : ℕ) : IsComputableReal (n : ℝ) := by
  refine ⟨fun k => (false, n * 2 ^ k), ?_, fun k => ?_⟩
  · exact (Primrec.pair (Primrec.const false)
      (Primrec.nat_mul.comp (Primrec.const n)
        (primrec₂_natPow.comp (Primrec.const 2) Primrec.id))).to_comp
  · simp only [signedNatVal, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [mul_div_cancel_right₀ _ hpos, sub_self, abs_zero]
    positivity

/-- The constant `1 : ℝ` is a computable real. -/
theorem isComputableReal_one : IsComputableReal 1 := by
  simpa using isComputableReal_nat 1

/-- Partial sum numerator/denominator `(P, Q)` of `∑_{j=1}^{N} (a / b)^j / j` for `a, b : ℕ`. -/
private def logSeriesFrac (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | j + 1 =>
    let pq := logSeriesFrac a b j
    let d := (j + 1) * b ^ (j + 1)
    let num := a ^ (j + 1)
    (pq.1 * d + num * pq.2, pq.2 * d)

private theorem logSeriesFrac_snd_pos {b : ℕ} (hb : 0 < b) (N : ℕ) (a : ℕ) :
    0 < (logSeriesFrac a b N).2 := by
  induction N with
  | zero => exact Nat.zero_lt_one
  | succ j ih =>
    simp only [logSeriesFrac]
    exact Nat.mul_pos ih (Nat.mul_pos (Nat.succ_pos j) (Nat.pow_pos hb))

private theorem logSeriesFrac_val {a b : ℕ} (hb : 0 < b) (N : ℕ) :
    ((logSeriesFrac a b N).1 : ℝ) / ((logSeriesFrac a b N).2 : ℝ) =
      ∑ j ∈ Finset.range N, ((a : ℝ) / (b : ℝ)) ^ (j + 1) / (j + 1 : ℝ) := by
  induction N with
  | zero => simp [logSeriesFrac]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [logSeriesFrac]
    have hq : ((logSeriesFrac a b j).2 : ℝ) ≠ 0 := by
      exact_mod_cast (logSeriesFrac_snd_pos hb j a).ne'
    have hd : (((j + 1) * b ^ (j + 1) : ℕ) : ℝ) ≠ 0 := by
      have : 0 < (j + 1) * b ^ (j + 1) := Nat.mul_pos (Nat.succ_pos j) (Nat.pow_pos hb)
      exact_mod_cast this.ne'
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have hjR : (j : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [div_pow]
    field_simp [hq, hbR, hjR]

private theorem primrec_logSeriesFrac (a b : ℕ) : Primrec (logSeriesFrac a b) := by
  have hstep : Primrec (fun p : ℕ × (ℕ × ℕ) =>
      let j := p.1
      let pq := p.2
      let d := (j + 1) * b ^ (j + 1)
      let num := a ^ (j + 1)
      (pq.1 * d + num * pq.2, pq.2 * d)) := by
    have hj1 : Primrec (fun p : ℕ × (ℕ × ℕ) => p.1 + 1) :=
      Primrec.succ.comp Primrec.fst
    have hp1 : Primrec (fun p : ℕ × (ℕ × ℕ) => p.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hp2 : Primrec (fun p : ℕ × (ℕ × ℕ) => p.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hd : Primrec (fun p : ℕ × (ℕ × ℕ) => (p.1 + 1) * b ^ (p.1 + 1)) :=
      Primrec.nat_mul.comp hj1 (primrec₂_natPow.comp (Primrec.const b) hj1)
    have hnum : Primrec (fun p : ℕ × (ℕ × ℕ) => a ^ (p.1 + 1)) :=
      primrec₂_natPow.comp (Primrec.const a) hj1
    exact Primrec.pair
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hp1 hd) (Primrec.nat_mul.comp hnum hp2))
      (Primrec.nat_mul.comp hp2 hd)
  rw [← Primrec.encode_iff]
  have hrec : Nat.Primrec (fun n => Encodable.encode (logSeriesFrac a b n)) := by
    have hstepN : Nat.Primrec (fun z : ℕ =>
        Encodable.encode (let j := z.unpair.1
          let pq : ℕ × ℕ := z.unpair.2.unpair
          let d := (j + 1) * b ^ (j + 1)
          let num := a ^ (j + 1)
          (pq.1 * d + num * pq.2, pq.2 * d))) := by
      have h : Primrec (fun z : ℕ => Encodable.encode (let j := z.unpair.1
          let pq : ℕ × ℕ := z.unpair.2.unpair
          let d := (j + 1) * b ^ (j + 1)
          let num := a ^ (j + 1)
          (pq.1 * d + num * pq.2, pq.2 * d))) :=
        Primrec.encode.comp (hstep.comp
          (Primrec.pair (Primrec.fst.comp Primrec.unpair)
            (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
      exact Primrec.nat_iff.1 h
    refine (Nat.Primrec.prec1 (Encodable.encode (0, 1)) hstepN).of_eq fun n => ?_
    induction n with
    | zero => rfl
    | succ j ih =>
      change Encodable.encode _ = _
      rw [Nat.unpair_pair, ih]
      have hu : Nat.unpair (Encodable.encode (logSeriesFrac a b j)) = logSeriesFrac a b j := by
        rw [Encodable.encode_prod_val, Encodable.encode_nat, Encodable.encode_nat, Nat.unpair_pair]
      simp only [hu, logSeriesFrac]
  exact Primrec.nat_iff.2 hrec

/-- For every rational `p ∈ (0, 1)`, `Real.log (p : ℝ)` is a computable real. -/
theorem isComputableReal_log_rat {p : ℚ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsComputableReal (Real.log (p : ℝ)) := by
  -- Write `1 - p = a / b` with `0 < a < b`.
  set q : ℚ := 1 - p
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hq1 : q < 1 := sub_lt_self 1 hp0
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq0
  set a : ℕ := q.num.toNat
  set b : ℕ := q.den
  have hb : 0 < b := q.den_pos
  have ha_eq : (a : ℤ) = q.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
  have hq_real : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def, ← ha_eq, Int.cast_natCast]
  have hx0 : (0 : ℝ) < (a : ℝ) / (b : ℝ) := by
    rw [← hq_real]; exact_mod_cast hq0
  have hx1 : (a : ℝ) / (b : ℝ) < 1 := by
    rw [← hq_real]; exact_mod_cast hq1
  have hp_real : (p : ℝ) = 1 - (a : ℝ) / (b : ℝ) := by
    rw [← hq_real]
    simp only [q]
    push_cast
    ring
  -- Find `M` with `((a / b) : ℝ) ^ M ≤ 1 / 2` and `C` with `1 / (p : ℝ) ≤ 2 ^ C`.
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ((a : ℝ) / (b : ℝ)) ^ M ≤ 1 / 2 := by
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hx0.le hx1
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨M, hM⟩ := hlim (1 / 2) (by norm_num)
    refine ⟨M, ?_⟩
    have h := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    linarith
  obtain ⟨C, hC⟩ : ∃ C : ℕ, 1 / (p : ℝ) ≤ (2 : ℝ) ^ C := by
    obtain ⟨C, hC⟩ := exists_nat_gt (1 / (p : ℝ))
    refine ⟨C, hC.le.trans ?_⟩
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := C))
  -- Define the computable dyadic approximation using `N(k) = M * (k + C + 1)`.
  let N : ℕ → ℕ := fun k => M * (k + C + 1)
  let approx : ℕ → SignedNat := fun k =>
    let pq := logSeriesFrac a b (N k)
    (true, (2 * pq.1 * 2 ^ k + pq.2) / (2 * pq.2))
  refine ⟨approx, ?_, fun k => ?_⟩
  · have hN : Primrec N :=
      Primrec.nat_mul.comp (Primrec.const M)
        (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.id (Primrec.const C))
          (Primrec.const 1))
    have hpq : Primrec (fun k => logSeriesFrac a b (N k)) :=
      (primrec_logSeriesFrac a b).comp hN
    have hp1 : Primrec (fun k => (logSeriesFrac a b (N k)).1) := Primrec.fst.comp hpq
    have hp2 : Primrec (fun k => (logSeriesFrac a b (N k)).2) := Primrec.snd.comp hpq
    have hpow : Primrec (fun k => 2 ^ k) := primrec₂_natPow.comp (Primrec.const 2) Primrec.id
    have hnum : Primrec (fun k =>
        2 * (logSeriesFrac a b (N k)).1 * 2 ^ k + (logSeriesFrac a b (N k)).2) :=
      Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hp1) hpow) hp2
    have hden : Primrec (fun k => 2 * (logSeriesFrac a b (N k)).2) :=
      Primrec.nat_mul.comp (Primrec.const 2) hp2
    exact (Primrec.pair (Primrec.const true) (Primrec.nat_div.comp hnum hden)).to_comp
  · -- Bound `|Real.log p - approx k / 2^k| ≤ (1 / 2)^k`.
    have habs : |(a : ℝ) / (b : ℝ)| < 1 := by
      rw [abs_of_pos hx0]
      exact hx1
    have hhasSum : HasSum (fun j : ℕ => ((a : ℝ) / (b : ℝ)) ^ (j + 1) / ((j : ℝ) + 1))
        (-Real.log (p : ℝ)) := by
      rw [hp_real]
      exact Real.hasSum_pow_div_log_of_abs_lt_one habs
    -- Bound the tail `∑_{j ≥ N k} x^(j+1)/(j+1) ≤ x^(N k) / p ≤ (1 / 2)^(k + 1)`.
    set x : ℝ := (a : ℝ) / (b : ℝ)
    set S : ℝ := ∑ j ∈ Finset.range (N k), x ^ (j + 1) / ((j : ℝ) + 1)
    have htail_nonneg : 0 ≤ -Real.log (p : ℝ) - S := by
      rw [← hhasSum.tsum_eq]
      have hle := hhasSum.summable.sum_le_tsum (Finset.range (N k)) (fun j _ => by positivity)
      linarith
    have htail_le : -Real.log (p : ℝ) - S ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      have htsum_split : (∑' j : ℕ, x ^ (j + 1) / ((j : ℝ) + 1)) =
          S + ∑' j : ℕ, x ^ (j + N k + 1) / ((j + N k + 1 : ℕ) : ℝ) := by
        have h := (hhasSum.summable.sum_add_tsum_nat_add (N k)).symm
        simpa [S, Nat.cast_add] using h
      rw [← hhasSum.tsum_eq, htsum_split, add_sub_cancel_left]
      have hdom : ∀ j : ℕ, x ^ (j + N k + 1) / ((j + N k + 1 : ℕ) : ℝ) ≤
          x ^ (N k) * x ^ j := by
        intro j
        have h1 : (1 : ℝ) ≤ ((j + N k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
        have hpow_le : x ^ (j + N k + 1) ≤ x ^ (N k) * x ^ j := by
          have : x ^ (j + N k + 1) = x ^ (N k) * x ^ j * x := by ring
          rw [this]
          exact mul_le_of_le_one_right (by positivity) hx1.le
        exact (div_le_self (by positivity) h1).trans hpow_le
      have hgeom : Summable (fun j : ℕ => x ^ (N k) * x ^ j) :=
        (summable_geometric_of_lt_one hx0.le hx1).mul_left _
      have htail_summ : Summable (fun j : ℕ => x ^ (j + N k + 1) / ((j + N k + 1 : ℕ) : ℝ)) := by
        have h := hhasSum.summable.comp_injective (add_right_injective (N k))
        exact h.congr fun j => by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          rw [add_comm (N k) j, add_comm (N k : ℝ) (j : ℝ)]
      have hsum_le : (∑' j : ℕ, x ^ (j + N k + 1) / ((j + N k + 1 : ℕ) : ℝ)) ≤
          ∑' j : ℕ, x ^ (N k) * x ^ j :=
        htail_summ.tsum_le_tsum hdom hgeom
      rw [tsum_mul_left, tsum_geometric_of_lt_one hx0.le hx1, ← hp_real] at hsum_le
      have hxN : x ^ (N k) ≤ (1 / 2 : ℝ) ^ (k + C + 1) := by
        dsimp only [N]
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) hM (k + C + 1)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
      have hfin : x ^ (N k) * (p : ℝ)⁻¹ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
        calc x ^ (N k) * (p : ℝ)⁻¹
            ≤ (1 / 2 : ℝ) ^ (k + C + 1) * (p : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hxN (inv_nonneg.mpr hp_pos.le)
          _ = (1 / 2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ C * (1 / (p : ℝ))) := by
              rw [one_div]; ring
          _ ≤ (1 / 2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ C * (2 : ℝ) ^ C) := by
              gcongr
          _ = (1 / 2 : ℝ) ^ (k + 1) := by
              rw [← mul_pow]; norm_num
      exact hsum_le.trans hfin
    -- Bound the rounding error `|S - m / 2^k| ≤ (1 / 2)^(k + 1)`.
    set P := (logSeriesFrac a b (N k)).1
    set Q := (logSeriesFrac a b (N k)).2
    have hQpos : 0 < Q := logSeriesFrac_snd_pos hb (N k) a
    have hQreal : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
    have hS_eq : S = (P : ℝ) / (Q : ℝ) := (logSeriesFrac_val hb (N k)).symm
    set m : ℕ := (2 * P * 2 ^ k + Q) / (2 * Q)
    have hm_low : 2 * Q * m ≤ 2 * P * 2 ^ k + Q := Nat.mul_div_le _ _
    have hm_high : 2 * P * 2 ^ k + Q < 2 * Q * (m + 1) :=
      Nat.lt_mul_div_succ (2 * P * 2 ^ k + Q) (Nat.mul_pos (by decide : 0 < 2) hQpos)
    have hm_lowR : (2 : ℝ) * Q * m ≤ 2 * P * (2 : ℝ) ^ k + Q := by exact_mod_cast hm_low
    have hm_highR : (2 : ℝ) * P * (2 : ℝ) ^ k + Q ≤ 2 * Q * ((m : ℝ) + 1) := by
      exact_mod_cast hm_high.le
    have hround : |S - (m : ℝ) / (2 : ℝ) ^ k| ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      rw [hS_eq, abs_le]
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h2Q : (0 : ℝ) < 2 * (Q : ℝ) * (2 : ℝ) ^ k := by positivity
      constructor
      · rw [show -(1 / 2 : ℝ) ^ (k + 1) = -(1 : ℝ) / (2 * (2 : ℝ) ^ k) by
          rw [pow_succ, one_div_pow]; ring]
        rw [div_sub_div _ _ hQreal.ne' h2k.ne', le_div_iff₀ (mul_pos hQreal h2k)]
        have : -(1 : ℝ) / (2 * (2 : ℝ) ^ k) * ((Q : ℝ) * (2 : ℝ) ^ k) = -(Q : ℝ) / 2 := by
          field_simp [h2k.ne']
        rw [this]
        linarith
      · rw [show (1 / 2 : ℝ) ^ (k + 1) = (1 : ℝ) / (2 * (2 : ℝ) ^ k) by
          rw [pow_succ, one_div_pow]; ring]
        rw [div_sub_div _ _ hQreal.ne' h2k.ne', div_le_iff₀ (mul_pos hQreal h2k)]
        have : (1 : ℝ) / (2 * (2 : ℝ) ^ k) * ((Q : ℝ) * (2 : ℝ) ^ k) = (Q : ℝ) / 2 := by
          field_simp [h2k.ne']
        rw [this]
        linarith
    -- Combine tail error and rounding error.
    have hval : signedNatVal (approx k) = -(m : ℝ) := by
      simp only [approx, signedNatVal, ↓reduceIte, m, P, Q]
    rw [hval, neg_div, sub_neg_eq_add]
    have heq : Real.log (p : ℝ) + (m : ℝ) / (2 : ℝ) ^ k =
        -(((-Real.log (p : ℝ) - S) + (S - (m : ℝ) / (2 : ℝ) ^ k))) := by ring
    rw [heq, abs_neg]
    calc |(-Real.log (p : ℝ) - S) + (S - (m : ℝ) / (2 : ℝ) ^ k)|
        ≤ |-Real.log (p : ℝ) - S| + |S - (m : ℝ) / (2 : ℝ) ^ k| := abs_add_le _ _
      _ ≤ (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) := by
          rw [abs_of_nonneg htail_nonneg]
          exact add_le_add htail_le hround
      _ = (1 / 2 : ℝ) ^ k := by rw [pow_succ]; ring

/-! ### `Π⁰₃` Complexity of Limits of Computable Real-Valued Functions -/

/-- **Arithmetical complexity of limits (proof of Lemma 1.1, `lem:nogo`)**:
For any computable real-valued function `f : ℕ × α → ℝ` and computable real `c : ℝ`,
the limit predicate `lim_{t → ∞} f(t, a) = c` is `Π⁰₃` (`IsPi ∅ 3`). -/
theorem isPi_three_tendsto_of_computable {α : Type*} [Primcodable α]
    {f : ℕ × α → ℝ} (hf : IsComputableRealFun f) {c : ℝ} (hc : IsComputableReal c) :
    IsPi (∅ : Set ℕ) 3 (fun a => Tendsto (fun t => f (t, a)) atTop (𝓝 c)) := by
  obtain ⟨qf, hqf, hqf_err⟩ := hf
  obtain ⟨qc, hqc, hqc_err⟩ := hc
  -- Express `Tendsto (fun t => f (t, a)) atTop (𝓝 c)` as:
  -- `∀ m, ∃ T, ∀ p : ℕ, let t := p.unpair.1; let k := p.unpair.2;
  --   T ≤ t → signedNatDist (qf (t, a) k) (qc k) * 2^m ≤ 2^k + 2 * 2^m`.
  let R : ((α × ℕ) × ℕ) × ℕ → Prop := fun x =>
    let a := x.1.1.1
    let m := x.1.1.2
    let T := x.1.2
    let t := x.2.unpair.1
    let k := x.2.unpair.2
    T ≤ t → signedNatDist (qf (t, a) k) (qc k) * 2 ^ m ≤ 2 ^ k + 2 * 2 ^ m
  have hR_dec : ∃ b : (((α × ℕ) × ℕ) × ℕ) → Bool,
      ComputableIn {((∅ : Set ℕ).oracle)} b ∧ ∀ x, b x = true ↔ R x := by
    let b : (((α × ℕ) × ℕ) × ℕ) → Bool := fun x =>
      let a := x.1.1.1
      let m := x.1.1.2
      let T := x.1.2
      let t := x.2.unpair.1
      let k := x.2.unpair.2
      !(decide (T ≤ t)) ||
        decide (signedNatDist (qf (t, a) k) (qc k) * 2 ^ m ≤ 2 ^ k + 2 * 2 ^ m)
    refine ⟨b, ?_, fun x => ?_⟩
    · have ha : Computable (fun x : (((α × ℕ) × ℕ) × ℕ) => x.1.1.1) :=
        Computable.fst.comp (Computable.fst.comp Computable.fst)
      have hm : Computable (fun x : (((α × ℕ) × ℕ) × ℕ) => x.1.1.2) :=
        Computable.snd.comp (Computable.fst.comp Computable.fst)
      have hT : Computable (fun x : (((α × ℕ) × ℕ) × ℕ) => x.1.2) :=
        Computable.snd.comp Computable.fst
      have ht : Computable (fun x : (((α × ℕ) × ℕ) × ℕ) => x.2.unpair.1) :=
        (Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.snd
      have hk : Computable (fun x : (((α × ℕ) × ℕ) × ℕ) => x.2.unpair.2) :=
        (Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.snd
      have hqfa : Computable (fun x : (((α × ℕ) × ℕ) × ℕ) =>
          qf (x.2.unpair.1, x.1.1.1) x.2.unpair.2) :=
        hqf.comp (ht.pair ha) hk
      have hqck : Computable (fun x : (((α × ℕ) × ℕ) × ℕ) => qc x.2.unpair.2) :=
        hqc.comp hk
      have hdist : Computable (fun x : (((α × ℕ) × ℕ) × ℕ) =>
          signedNatDist (qf (x.2.unpair.1, x.1.1.1) x.2.unpair.2) (qc x.2.unpair.2)) :=
        primrec_signedNatDist.to_comp.comp hqfa hqck
      have h2m : Computable (fun x : (((α × ℕ) × ℕ) × ℕ) => 2 ^ x.1.1.2) :=
        (primrec₂_natPow.comp (Primrec.const 2) Primrec.id).to_comp.comp hm
      have h2k : Computable (fun x : (((α × ℕ) × ℕ) × ℕ) => 2 ^ x.2.unpair.2) :=
        (primrec₂_natPow.comp (Primrec.const 2) Primrec.id).to_comp.comp hk
      have hlhs : Computable (fun x : (((α × ℕ) × ℕ) × ℕ) =>
          signedNatDist (qf (x.2.unpair.1, x.1.1.1) x.2.unpair.2) (qc x.2.unpair.2) *
            2 ^ x.1.1.2) :=
        Primrec.nat_mul.to_comp.comp hdist h2m
      have hrhs : Computable (fun x : (((α × ℕ) × ℕ) × ℕ) =>
          2 ^ x.2.unpair.2 + 2 * 2 ^ x.1.1.2) :=
        Primrec.nat_add.to_comp.comp h2k
          (Primrec.nat_mul.to_comp.comp (Computable.const 2) h2m)
      have hle1 : Computable (fun x : (((α × ℕ) × ℕ) × ℕ) => decide (x.1.2 ≤ x.2.unpair.1)) :=
        Primrec.nat_le.decide.to_comp.comp hT ht
      have hle2 : Computable (fun x : (((α × ℕ) × ℕ) × ℕ) =>
          decide (signedNatDist (qf (x.2.unpair.1, x.1.1.1) x.2.unpair.2) (qc x.2.unpair.2) *
            2 ^ x.1.1.2 ≤ 2 ^ x.2.unpair.2 + 2 * 2 ^ x.1.1.2)) :=
        Primrec.nat_le.decide.to_comp.comp hlhs hrhs
      have hb_comp : Computable b :=
        Primrec.or.to_comp.comp (Primrec.not.to_comp.comp hle1) hle2
      exact hb_comp.computableIn
    · simp only [b, R, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      tauto
  have hR_pi0 : IsSigma (∅ : Set ℕ) 0 R := isSigma_zero_iff.2 hR_dec
  have hPi1 : IsPi (∅ : Set ℕ) 1 (fun y : (α × ℕ) × ℕ => ∀ p : ℕ, R (y, p)) :=
    isPi_succ_iff.2 ⟨R, hR_pi0, fun _ => Iff.rfl⟩
  have hSigma2 : IsSigma (∅ : Set ℕ) 2 (fun z : α × ℕ => ∃ T : ℕ, ∀ p : ℕ, R ((z, T), p)) :=
    isSigma_succ_iff.2 ⟨_, hPi1, fun _ => Iff.rfl⟩
  have hPi3 : IsPi (∅ : Set ℕ) 3
      (fun a : α => ∀ m : ℕ, ∃ T : ℕ, ∀ p : ℕ, R (((a, m), T), p)) :=
    isPi_succ_iff.2 ⟨_, hSigma2, fun _ => Iff.rfl⟩
  refine hPi3.of_eq fun a => ?_
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 / 2 : ℝ) ^ m < ε := by
      have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)
      rw [Metric.tendsto_atTop] at hlim
      obtain ⟨m, hm⟩ := hlim ε hε
      refine ⟨m, ?_⟩
      have hm' := hm m le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm'
    obtain ⟨T, hT⟩ := h m
    refine ⟨T, fun t ht => ?_⟩
    rw [Real.dist_eq]
    -- Show `|f (t, a) - c| ≤ (1 / 2)^m` by letting `k → ∞`.
    have hle : |f (t, a) - c| ≤ (1 / 2 : ℝ) ^ m := by
      by_contra hgt
      push Not at hgt
      set δ := |f (t, a) - c| - (1 / 2 : ℝ) ^ m
      have hδ : 0 < δ := sub_pos.mpr hgt
      have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)
      rw [Metric.tendsto_atTop] at hlim
      obtain ⟨k, hk⟩ := hlim (δ / 4) (by linarith)
      have hk' := hk k le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk'
      have hRtk : signedNatDist (qf (t, a) k) (qc k) * 2 ^ m ≤ 2 ^ k + 2 * 2 ^ m := by
        have hp := hT (Nat.pair t k)
        simp only [R, Nat.unpair_pair] at hp
        exact hp ht
      have hRtk_real : (signedNatDist (qf (t, a) k) (qc k) : ℝ) * (2 : ℝ) ^ m ≤
          (2 : ℝ) ^ k + 2 * (2 : ℝ) ^ m := by exact_mod_cast hRtk
      rw [signedNatDist_eq_abs] at hRtk_real
      have h2mk : (0 : ℝ) < (2 : ℝ) ^ m * (2 : ℝ) ^ k := by positivity
      have hqdiff : |signedNatVal (qf (t, a) k) / (2 : ℝ) ^ k -
          signedNatVal (qc k) / (2 : ℝ) ^ k| ≤ (1 / 2 : ℝ) ^ m + 2 * (1 / 2 : ℝ) ^ k := by
        rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
        have hmul : ((1 / 2 : ℝ) ^ m + 2 * (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ k * (2 : ℝ) ^ m =
            (2 : ℝ) ^ k + 2 * (2 : ℝ) ^ m := by
          have h1 : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
          have h2 : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
          calc ((1 / 2 : ℝ) ^ m + 2 * (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ k * (2 : ℝ) ^ m
              = ((1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m) * (2 : ℝ) ^ k +
                2 * ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) * (2 : ℝ) ^ m := by ring
            _ = (2 : ℝ) ^ k + 2 * (2 : ℝ) ^ m := by rw [h1, h2]; ring
        have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        nlinarith
      have htri : |f (t, a) - c| ≤ |f (t, a) - signedNatVal (qf (t, a) k) / (2 : ℝ) ^ k| +
          |signedNatVal (qf (t, a) k) / (2 : ℝ) ^ k - signedNatVal (qc k) / (2 : ℝ) ^ k| +
          |c - signedNatVal (qc k) / (2 : ℝ) ^ k| := by
        have h1 := abs_sub_le (f (t, a)) (signedNatVal (qf (t, a) k) / (2 : ℝ) ^ k) c
        have h2 := abs_sub_le (signedNatVal (qf (t, a) k) / (2 : ℝ) ^ k)
          (signedNatVal (qc k) / (2 : ℝ) ^ k) c
        rw [abs_sub_comm (signedNatVal (qc k) / (2 : ℝ) ^ k) c] at h2
        linarith
      have he1 := hqf_err (t, a) k
      have he2 := hqc_err k
      linarith
    exact lt_of_le_of_lt hle hm
  · intro h m
    obtain ⟨T, hT⟩ := h ((1 / 2 : ℝ) ^ m) (by positivity)
    refine ⟨T, fun p ht => ?_⟩
    set t := p.unpair.1
    set k := p.unpair.2
    have hft : |f (t, a) - c| < (1 / 2 : ℝ) ^ m := by
      simpa [Real.dist_eq] using hT t ht
    have htri : |signedNatVal (qf (t, a) k) / (2 : ℝ) ^ k -
        signedNatVal (qc k) / (2 : ℝ) ^ k| ≤ (1 / 2 : ℝ) ^ m + 2 * (1 / 2 : ℝ) ^ k := by
      have h1 := abs_sub_le (signedNatVal (qf (t, a) k) / (2 : ℝ) ^ k) (f (t, a))
        (signedNatVal (qc k) / (2 : ℝ) ^ k)
      have h2 := abs_sub_le (f (t, a)) c (signedNatVal (qc k) / (2 : ℝ) ^ k)
      rw [abs_sub_comm (signedNatVal (qf (t, a) k) / (2 : ℝ) ^ k) (f (t, a))] at h1
      have he1 := hqf_err (t, a) k
      have he2 := hqc_err k
      linarith
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k),
      div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)] at htri
    have hmul : ((1 / 2 : ℝ) ^ m + 2 * (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ k * (2 : ℝ) ^ m =
        (2 : ℝ) ^ k + 2 * (2 : ℝ) ^ m := by
      have h1 : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
      have h2 : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      calc ((1 / 2 : ℝ) ^ m + 2 * (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ k * (2 : ℝ) ^ m
          = ((1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m) * (2 : ℝ) ^ k +
            2 * ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) * (2 : ℝ) ^ m := by ring
        _ = (2 : ℝ) ^ k + 2 * (2 : ℝ) ^ m := by rw [h1, h2]; ring
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hreal : (signedNatDist (qf (t, a) k) (qc k) : ℝ) * (2 : ℝ) ^ m ≤
        (2 : ℝ) ^ k + 2 * (2 : ℝ) ^ m := by
      rw [signedNatDist_eq_abs]
      nlinarith
    exact_mod_cast hreal

/-! ### Arithmetical Hierarchy Strictness (Universal `Σ⁰ₙ` Predicate and Diagonalization) -/

/-- Universal `Σ⁰_{n+1}` predicate on `ℕ × ℕ` (for `Z = ∅`). -/
def univSigma : ℕ → ℕ × ℕ → Prop
  | 0, (e, x) => (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) x).Dom
  | n + 1, (e, x) => ∃ y : ℕ, ¬ univSigma n (e, Nat.pair x y)

/-- `univSigma n` belongs to `Σ⁰_{n+1}`. -/
theorem isSigma_univSigma (n : ℕ) : IsSigma (∅ : Set ℕ) (n + 1) (univSigma n) := by
  induction n with
  | zero =>
    have hre : REPred (univSigma 0) := by
      have hcomp : Partrec (fun p : ℕ × ℕ =>
          Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code p.1) p.2) :=
        Nat.Partrec.Code.eval_part.comp
          ((Primrec.ofNat Nat.Partrec.Code).to_comp.comp Computable.fst) Computable.snd
      exact hcomp.dom_re
    exact isSigma_one_empty_iff_rePred.mpr hre
  | succ n ih =>
    refine isSigma_succ_iff.2 ⟨fun a : (ℕ × ℕ) × ℕ => ¬ univSigma n (a.1.1, Nat.pair a.1.2 a.2),
      ?_, fun _ => Iff.rfl⟩
    have hf : ComputableIn {((∅ : Set ℕ).oracle)}
        (fun a : (ℕ × ℕ) × ℕ => (a.1.1, Nat.pair a.1.2 a.2)) :=
      (Computable.fst.comp Computable.fst).pair
        (Primrec₂.natPair.to_comp.comp
          (Computable.snd.comp Computable.fst) Computable.snd) |>.computableIn
    exact isPi_not_iff.mpr (ih.preimage hf)

/-- `univSigma n` is universal for all `Σ⁰_{n+1}` predicates on `ℕ`. -/
theorem univSigma_universal (n : ℕ) :
    ∀ p : ℕ → Prop, IsSigma (∅ : Set ℕ) (n + 1) p → ∃ e : ℕ, ∀ x, p x ↔ univSigma n (e, x) := by
  induction n with
  | zero =>
    intro p hp
    have hre : REPred p := isSigma_one_empty_iff_rePred.mp hp
    have hf : Partrec (fun x : ℕ =>
        (Part.assert (p x) fun _ => Part.some ()).bind fun _ => Part.some (0 : ℕ)) :=
      hre.bind ((Computable.const (0 : ℕ)).partrec.comp Computable.snd)
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf)
    refine ⟨Encodable.encode c, fun x => ?_⟩
    simp only [univSigma, Denumerable.ofNat_encode, hc]
    constructor
    · intro hx
      exact Part.dom_iff_mem.mpr ⟨0, by simp [hx]⟩
    · intro hdom
      obtain ⟨_, hmem⟩ := Part.dom_iff_mem.mp hdom
      exact (by simpa using hmem : p x ∧ _).1
  | succ n ih =>
    intro p hp
    obtain ⟨q, hq, heq⟩ := isSigma_succ_iff.mp hp
    have hq' : IsSigma (∅ : Set ℕ) (n + 1) (fun z : ℕ => ¬ q z.unpair) :=
      (isSigma_not_iff.mpr hq).preimage Primrec.unpair.to_comp.computableIn
    obtain ⟨e, he⟩ := ih _ hq'
    refine ⟨e, fun x => ?_⟩
    rw [heq x]
    refine exists_congr fun y => ?_
    have h := he (Nat.pair x y)
    simp only [Nat.unpair_pair] at h
    simpa only [not_not] using h.not

/-- Strictness of the arithmetical hierarchy: for every `n ≥ 1`, there is a `Σ⁰ₙ` predicate
on `ℕ` that is not `Π⁰ₙ`. -/
theorem exists_isSigma_not_isPi (n : ℕ) :
    ∃ p : ℕ → Prop, IsSigma (∅ : Set ℕ) (n + 1) p ∧ ¬ IsPi (∅ : Set ℕ) (n + 1) p := by
  refine ⟨fun x => univSigma n (x, x), ?_, ?_⟩
  · exact (isSigma_univSigma n).preimage (Computable.id.pair Computable.id).computableIn
  · intro hpi
    have hnot : IsSigma (∅ : Set ℕ) (n + 1) (fun x => ¬ univSigma n (x, x)) :=
      isSigma_not_iff.mpr hpi
    obtain ⟨e, he⟩ := univSigma_universal n _ hnot
    exact iff_not_self (he e).symm

/-- Strictness of the arithmetical hierarchy: for every `n ≥ 1`, there is a `Π⁰ₙ` predicate
on `ℕ` that is not `Σ⁰ₙ`. -/
theorem exists_isPi_not_isSigma (n : ℕ) :
    ∃ p : ℕ → Prop, IsPi (∅ : Set ℕ) (n + 1) p ∧ ¬ IsSigma (∅ : Set ℕ) (n + 1) p := by
  obtain ⟨p, hpS, hpNotP⟩ := exists_isSigma_not_isPi n
  exact ⟨fun x => ¬ p x, isPi_not_iff.mpr hpS, fun h => hpNotP (isSigma_not_iff.mp h)⟩

/-! ### Asset Mechanisms, Scoring Rule Mechanisms, and Lemma 1.1 (`lem:nogo`) -/

/-- A class of propositions `P` (with truth predicate `truth`) includes `Σ⁰ₙ` sentences if
every `Σ⁰ₙ` predicate on `ℕ` computably embeds into `(P, truth)`. -/
def IncludesSigma {P : Type*} [Primcodable P] (n : ℕ) (truth : P → Prop) : Prop :=
  ∀ q : ℕ → Prop, IsSigma (∅ : Set ℕ) n q →
    ∃ e : ℕ → P, Computable e ∧ ∀ x, truth (e x) ↔ q x

/-- Characterization of `IncludesSigma`. -/
theorem includesSigma_iff {P : Type*} [Primcodable P] {n : ℕ} {truth : P → Prop} :
    IncludesSigma n truth ↔
      ∀ q : ℕ → Prop, IsSigma (∅ : Set ℕ) n q →
        ∃ e : ℕ → P, Computable e ∧ ∀ x, truth (e x) ↔ q x :=
  Iff.rfl

/-- A class of propositions `P` (with truth predicate `truth`) includes `Π⁰ₙ` sentences if
every `Π⁰ₙ` predicate on `ℕ` computably embeds into `(P, truth)`. -/
def IncludesPi {P : Type*} [Primcodable P] (n : ℕ) (truth : P → Prop) : Prop :=
  ∀ q : ℕ → Prop, IsPi (∅ : Set ℕ) n q →
    ∃ e : ℕ → P, Computable e ∧ ∀ x, truth (e x) ↔ q x

/-- Characterization of `IncludesPi`. -/
theorem includesPi_iff {P : Type*} [Primcodable P] {n : ℕ} {truth : P → Prop} :
    IncludesPi n truth ↔
      ∀ q : ℕ → Prop, IsPi (∅ : Set ℕ) n q →
        ∃ e : ℕ → P, Computable e ∧ ∀ x, truth (e x) ↔ q x :=
  Iff.rfl

/-- An **asset mechanism** (`lem:nogo`, Section 1.3): a computable real-valued function
`v : ℕ × P → ℝ` whose limit as `t → ∞` is `1` if `truth φ` and `0` if `¬ truth φ`. -/
def IsAssetMechanism {P : Type*} [Primcodable P] (truth : P → Prop) (v : ℕ × P → ℝ) : Prop :=
  IsComputableRealFun v ∧
    ∀ φ : P, (truth φ → Tendsto (fun t => v (t, φ)) atTop (𝓝 1)) ∧
      (¬ truth φ → Tendsto (fun t => v (t, φ)) atTop (𝓝 0))

/-- A **scoring rule mechanism** (`lem:nogo`, Section 1.3): a computable real-valued function
`s : ℕ × P × ℚ → ℝ` (for rational probabilities `p ∈ (0, 1)`) whose limit as `t → ∞` is
`Real.log p` if `truth φ` and `Real.log (1 - p)` if `¬ truth φ`. -/
def IsScoringRuleMechanism {P : Type*} [Primcodable P] (truth : P → Prop)
    (s : ℕ × P → ℚ → ℝ) : Prop :=
  (∀ p : ℚ, 0 < p → p < 1 → IsComputableRealFun (fun x => s x p)) ∧
    ∀ (φ : P) (p : ℚ), 0 < p → p < 1 →
      (truth φ → Tendsto (fun t => s (t, φ) p) atTop (𝓝 (Real.log (p : ℝ)))) ∧
      (¬ truth φ → Tendsto (fun t => s (t, φ) p) atTop (𝓝 (Real.log (1 - (p : ℝ)))))

private theorem not_isPi_three_of_includes_four {P : Type*} [Primcodable P]
    {truth : P → Prop} (hinc : IncludesSigma 4 truth ∨ IncludesPi 4 truth)
    (hpi3 : IsPi (∅ : Set ℕ) 3 truth) : False := by
  rcases hinc with hS4 | hP4
  · obtain ⟨q, hqS4, hqNotP4⟩ := exists_isSigma_not_isPi 3
    obtain ⟨e, he, heq⟩ := hS4 q hqS4
    have hqPi3 : IsPi (∅ : Set ℕ) 3 q :=
      (hpi3.preimage he.computableIn).of_eq heq
    exact hqNotP4 hqPi3.succ
  · obtain ⟨q, hqP4, hqNotS4⟩ := exists_isPi_not_isSigma 3
    obtain ⟨e, he, heq⟩ := hP4 q hqP4
    have hqPi3 : IsPi (∅ : Set ℕ) 3 q :=
      (hpi3.preimage he.computableIn).of_eq heq
    exact hqNotS4 hqPi3.sigma_succ

/-- **Lemma 1.1 (Part 1, `lem:nogo`, Section 1.3)**: If the class of propositions includes
`Σ⁰₄` or `Π⁰₄` sentences, no computable asset mechanism exists. -/
theorem no_assetMechanism {P : Type*} [Primcodable P] {truth : P → Prop}
    (hinc : IncludesSigma 4 truth ∨ IncludesPi 4 truth) :
    ¬ ∃ v : ℕ × P → ℝ, IsAssetMechanism truth v := by
  rintro ⟨v, hv_comp, hv_lim⟩
  have hpi3 : IsPi (∅ : Set ℕ) 3 (fun φ => Tendsto (fun t => v (t, φ)) atTop (𝓝 1)) :=
    isPi_three_tendsto_of_computable hv_comp isComputableReal_one
  have heq : ∀ φ, Tendsto (fun t => v (t, φ)) atTop (𝓝 1) ↔ truth φ := by
    intro φ
    refine ⟨fun h1 => ?_, (hv_lim φ).1⟩
    by_contra hnt
    have h0 := (hv_lim φ).2 hnt
    have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique h1 h0
    norm_num at h01
  exact not_isPi_three_of_includes_four hinc (hpi3.of_eq heq)

/-- **Lemma 1.1 (Part 2, `lem:nogo`, Section 1.3)**: If the class of propositions includes
`Σ⁰₄` or `Π⁰₄` sentences, no computable scoring-rule mechanism exists. -/
theorem no_scoringRuleMechanism {P : Type*} [Primcodable P] {truth : P → Prop}
    (hinc : IncludesSigma 4 truth ∨ IncludesPi 4 truth) :
    ¬ ∃ s : ℕ × P → ℚ → ℝ, IsScoringRuleMechanism truth s := by
  rintro ⟨s, hs_comp, hs_lim⟩
  have hp0 : (0 : ℚ) < 1 / 4 := by norm_num
  have hp1 : (1 / 4 : ℚ) < 1 := by norm_num
  have hpi3 : IsPi (∅ : Set ℕ) 3
      (fun φ => Tendsto (fun t => s (t, φ) (1 / 4)) atTop (𝓝 (Real.log ((1 / 4 : ℚ) : ℝ)))) :=
    isPi_three_tendsto_of_computable (hs_comp (1 / 4) hp0 hp1)
      (isComputableReal_log_rat hp0 hp1)
  have heq : ∀ φ,
      Tendsto (fun t => s (t, φ) (1 / 4)) atTop (𝓝 (Real.log ((1 / 4 : ℚ) : ℝ))) ↔ truth φ := by
    intro φ
    refine ⟨fun h1 => ?_, (hs_lim φ (1 / 4) hp0 hp1).1⟩
    by_contra hnt
    have h0 := (hs_lim φ (1 / 4) hp0 hp1).2 hnt
    have heql : Real.log ((1 / 4 : ℚ) : ℝ) = Real.log (1 - ((1 / 4 : ℚ) : ℝ)) :=
      tendsto_nhds_unique h1 h0
    have hlt : Real.log ((1 / 4 : ℚ) : ℝ) < Real.log (1 - ((1 / 4 : ℚ) : ℝ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    exact ne_of_lt hlt heql
  exact not_isPi_three_of_includes_four hinc (hpi3.of_eq heq)

end Papers.arxiv_2402_14021
