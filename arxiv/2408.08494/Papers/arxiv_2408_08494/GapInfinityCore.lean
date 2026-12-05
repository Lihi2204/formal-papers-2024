module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, Honghao Lin, David P. Woodruff,
   "Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms",
   arXiv:2408.08494, https://arxiv.org/abs/2408.08494. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.Communication.Rectangle
public import CslibFrontier.Computability.Communication.Information
public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.Divergence
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Int.Basic

import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gap-Infinity Definitions and Information-Complexity Core (`arXiv:2408.08494`, §4.2)

Provides Definition 4.6 (`GapInfinityRel`, `GapInfinityUniqueRel`), the multi-instance relations
for Corollary 4.8 (`MultiGapInfinityRel`, `MultiGapInfinityUniqueRel`), one-way Bob-output
protocols (`OneWayProtocol`, `PublicCoinOneWay`), the Jensen–Shannon to squared-Hellinger
inequality, the cut-and-paste staircase Hellinger inequalities, the direct-sum inequality for
conditional mutual information, shared mode-reweighting / Cauchy–Schwarz lemmas, and the Case-1
sharpness witness `cor_multi_gap_infinity_half_witness`.

## Main definitions

- `Papers.arxiv_2408_08494.GapInfinityZero`, `GapInfinityOne`, `GapInfinityOneUnique`,
  `GapInfinityRel`, `GapInfinityUniqueRel`: Definition 4.6 (`main.tex:748–750, 756`).
- `Papers.arxiv_2408_08494.MultiGapInfinityRel`, `MultiGapInfinityUniqueRel`: Corollary 4.8.
- `Papers.arxiv_2408_08494.OneWayProtocol`, `PublicCoinOneWay`: one-way `b`-bit protocols.

## Main results

- `Papers.arxiv_2408_08494.hellingerSq_le_two_mul_log_two_mul_mutualInfo`
- `Papers.arxiv_2408_08494.staircase_hellingerSq_le`, `chain_hellingerSq_le`
- `Papers.arxiv_2408_08494.sum_condMutualInfo_le_condMutualInfo_pi`
- `Papers.arxiv_2408_08494.cor_multi_gap_infinity_half_witness`
-/

open Cslib Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

public section

namespace Papers.arxiv_2408_08494

/-! ### Part 1: Gap-Infinity Definitions (Definition 4.6 & Corollary 4.8) -/

/-- `0`-instance of Gap-infinity: `‖a - b‖_∞ ≤ 1`. -/
@[expose] def GapInfinityZero {n : ℕ} (a b : Fin n → ℤ) : Prop :=
  ∀ i : Fin n, |a i - b i| ≤ 1

/-- `1`-instance of Gap-infinity with gap `s`: `‖a - b‖_∞ ≥ s`. -/
@[expose] def GapInfinityOne {n : ℕ} (s : ℕ) (a b : Fin n → ℤ) : Prop :=
  ∃ i : Fin n, (s : ℤ) ≤ |a i - b i|

/-- `1`-instance of Gap-infinity with the single-hard-coordinate promise (`main.tex:756`). -/
@[expose] def GapInfinityOneUnique {n : ℕ} (s : ℕ) (a b : Fin n → ℤ) : Prop :=
  ∃ i : Fin n, (s : ℤ) ≤ |a i - b i| ∧ ∀ j : Fin n, j ≠ i → |a j - b j| ≤ 1

/-- Partial relation for Gap-infinity (Definition 4.6, `main.tex:748–750`). -/
@[expose] def GapInfinityRel {n : ℕ} (s : ℕ) (a b : Fin n → ℤ) (z : Bool) : Prop :=
  (GapInfinityZero a b → z = false) ∧ (GapInfinityOne s a b → z = true)

/-- Partial relation for Gap-infinity under the unique-hard-coordinate promise (`main.tex:756`). -/
@[expose] def GapInfinityUniqueRel {n : ℕ} (s : ℕ) (a b : Fin n → ℤ) (z : Bool) : Prop :=
  (GapInfinityZero a b → z = false) ∧ (GapInfinityOneUnique s a b → z = true)

theorem gapInfinityRel_imp_unique {n s : ℕ} {a b : Fin n → ℤ} {z : Bool}
    (h : GapInfinityRel s a b z) : GapInfinityUniqueRel s a b z :=
  ⟨h.1, fun ⟨i, hi, _⟩ ↦ h.2 ⟨i, hi⟩⟩

/-- Multi-instance Gap-infinity relation (Corollary 4.8). -/
@[expose] def MultiGapInfinityRel (t n s : ℕ) (γ : ℝ)
    (a b : Fin t → Fin n → ℤ) (z : Fin t → Bool) : Prop :=
  (∀ r : Fin t, GapInfinityZero (a r) (b r) ∨ GapInfinityOne s (a r) (b r)) →
    γ * (t : ℝ) ≤
      ((@Finset.filter _ (fun r : Fin t ↦ GapInfinityRel s (a r) (b r) (z r))
        (Classical.decPred _) Finset.univ).card : ℝ)

/-- Multi-instance Gap-infinity relation under the unique-hard-coordinate promise. -/
@[expose] def MultiGapInfinityUniqueRel (t n s : ℕ) (γ : ℝ)
    (a b : Fin t → Fin n → ℤ) (z : Fin t → Bool) : Prop :=
  (∀ r : Fin t, GapInfinityZero (a r) (b r) ∨ GapInfinityOneUnique s (a r) (b r)) →
    γ * (t : ℝ) ≤
      ((@Finset.filter _ (fun r : Fin t ↦ GapInfinityUniqueRel s (a r) (b r) (z r))
        (Classical.decPred _) Finset.univ).card : ℝ)

theorem multiGapInfinityRel_imp_unique {t n s : ℕ} {γ : ℝ}
    {a b : Fin t → Fin n → ℤ} {z : Fin t → Bool}
    (h : MultiGapInfinityRel t n s γ a b z) : MultiGapInfinityUniqueRel t n s γ a b z := by
  classical
  intro hvalid
  have hvalid' : ∀ r : Fin t, GapInfinityZero (a r) (b r) ∨ GapInfinityOne s (a r) (b r) :=
    fun r ↦ (hvalid r).imp_right fun ⟨i, hi, _⟩ ↦ ⟨i, hi⟩
  refine (h hvalid').trans ?_
  exact_mod_cast Finset.card_le_card fun r hr ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact gapInfinityRel_imp_unique hr

/-- Embedding from `Fin (s + 1)` vectors into `ℤ` vectors. -/
@[expose] def boxToInt {n s : ℕ} (x : Fin n → Fin (s + 1)) : Fin n → ℤ :=
  fun i ↦ (x i : ℤ)

/-- Coordinatewise evaluation of `boxToInt`. -/
theorem boxToInt_apply {n s : ℕ} (x : Fin n → Fin (s + 1)) (i : Fin n) :
    boxToInt x i = (x i : ℤ) := rfl

/-- Embedding from `t` boxed instances into `t` integer instances. -/
@[expose] def multiBoxToInt {t n s : ℕ} (x : Fin t → Fin n → Fin (s + 1)) :
    Fin t → Fin n → ℤ :=
  fun r ↦ boxToInt (x r)

/-- Instancewise evaluation of `multiBoxToInt`. -/
theorem multiBoxToInt_apply {t n s : ℕ} (x : Fin t → Fin n → Fin (s + 1)) (r : Fin t) :
    multiBoxToInt x r = boxToInt (x r) := rfl

/-- Standard bounded box domain `{0, 1, ..., s}^n ⊆ ℤ^n` for Gap-infinity (`[BJKS04]`). -/
@[expose] def boxDomain (n s : ℕ) : Set (Fin n → ℤ) :=
  {v | ∀ j : Fin n, 0 ≤ v j ∧ v j ≤ (s : ℤ)}

/-- Standard bounded box domain `({0, 1, ..., s}^n)^t` for `t`-instance Gap-infinity. -/
@[expose] def multiBoxDomain (t n s : ℕ) : Set (Fin t → Fin n → ℤ) :=
  {v | ∀ r : Fin t, ∀ j : Fin n, 0 ≤ v r j ∧ v r j ≤ (s : ℤ)}

theorem boxToInt_mem_boxDomain {n s : ℕ} (x : Fin n → Fin (s + 1)) :
    boxToInt x ∈ boxDomain n s := fun j ↦
  ⟨Nat.cast_nonneg _, by dsimp [boxToInt]; exact_mod_cast Nat.le_of_lt_succ (x j).isLt⟩

theorem multiBoxToInt_mem_multiBoxDomain {t n s : ℕ} (x : Fin t → Fin n → Fin (s + 1)) :
    multiBoxToInt x ∈ multiBoxDomain t n s := fun r j ↦
  boxToInt_mem_boxDomain (x r) j

/-- A deterministic one-way communication protocol of cost `b` bits where Alice sends a `b`-bit
message and Bob locally computes the output from Alice's message and his own input. -/
@[ext] structure OneWayProtocol (b : ℕ) (X Y Z : Type*) where
  /-- Alice's `b`-bit message function. -/
  msg : X → BitString b
  /-- Bob's local decoder from Alice's message and Bob's input. -/
  dec : BitString b → Y → Z

/-- Evaluation of a deterministic one-way protocol. -/
@[expose] def OneWayProtocol.run {b : ℕ} {X Y Z : Type*}
    (P : OneWayProtocol b X Y Z) (x : X) (y : Y) : Z :=
  P.dec (P.msg x) y

/-- Evaluation formula for `OneWayProtocol.run`. -/
theorem OneWayProtocol.run_eq {b : ℕ} {X Y Z : Type*}
    (P : OneWayProtocol b X Y Z) (x : X) (y : Y) :
    P.run x y = P.dec (P.msg x) y := rfl

/-- A public-coin randomized one-way protocol of cost `b` bits. -/
abbrev PublicCoinOneWay (b : ℕ) (X Y Z : Type*) : Type _ :=
  PMF (OneWayProtocol b X Y Z)

/-- Error probability of a public-coin one-way protocol on inputs `(x, y)`. -/
@[expose] noncomputable def PublicCoinOneWay.errorProb {b : ℕ} {X Y Z : Type*}
    (π : PublicCoinOneWay b X Y Z) (R : X → Y → Z → Prop) (x : X) (y : Y) : ℝ :=
  (π.toOuterMeasure {P : OneWayProtocol b X Y Z | ¬ R x y (P.run x y)}).toReal

/-- Outer-measure formula for `PublicCoinOneWay.errorProb`. -/
theorem PublicCoinOneWay.errorProb_eq {b : ℕ} {X Y Z : Type*}
    (π : PublicCoinOneWay b X Y Z) (R : X → Y → Z → Prop) (x : X) (y : Y) :
    π.errorProb R x y =
      (π.toOuterMeasure {P : OneWayProtocol b X Y Z | ¬ R x y (P.run x y)}).toReal := rfl

/-- A public-coin one-way protocol solves `R` on `A × B` with error at most `ε`. -/
@[expose] def PublicCoinOneWay.Solves {b : ℕ} {X Y Z : Type*}
    (π : PublicCoinOneWay b X Y Z) (ε : ℝ) (R : X → Y → Z → Prop)
    (A : Set X) (B : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, π.errorProb R x y ≤ ε

/-- Easy direction of Yao's principle for public-coin one-way protocols over a finite
distribution. -/
theorem PublicCoinOneWay.Solves.exists_distributionalError_le {b : ℕ} {X Y Z : Type*}
    [Finite X] [Finite Y] {π : PublicCoinOneWay b X Y Z} {ε : ℝ}
    {R : X → Y → Z → Prop} {A : Set X} {B : Set Y}
    (hsol : π.Solves ε R A B) (ν : PMF (X × Y))
    (hν : ∀ q ∈ ν.support, q.1 ∈ A ∧ q.2 ∈ B) :
    ∃ P ∈ π.support, (ν.toOuterMeasure {q : X × Y | ¬ R q.1 q.2 (P.run q.1 q.2)}).toReal ≤ ε := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have hε_nn : 0 ≤ ε := by
    obtain ⟨q, hq⟩ := ν.support_nonempty
    exact le_trans ENNReal.toReal_nonneg (hsol q.1 (hν q hq).1 q.2 (hν q hq).2)
  by_contra hall
  push Not at hall
  have hlt : ∀ P : OneWayProtocol b X Y Z, P ∈ π.support →
      ENNReal.ofReal ε < ν.toOuterMeasure {q : X × Y | ¬ R q.1 q.2 (P.run q.1 q.2)} :=
    fun P hP ↦ (ENNReal.ofReal_lt_iff_lt_toReal hε_nn (toOuterMeasure_ne_top _ _)).mpr (hall P hP)
  have hsum_le : ∑ q : X × Y, ν q * π.toOuterMeasure {P | ¬ R q.1 q.2 (P.run q.1 q.2)} ≤
      ENNReal.ofReal ε := by
    calc ∑ q : X × Y, ν q * π.toOuterMeasure {P | ¬ R q.1 q.2 (P.run q.1 q.2)}
        ≤ ∑ q : X × Y, ν q * ENNReal.ofReal ε := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          by_cases hq : q ∈ ν.support
          · refine mul_le_mul_of_nonneg_left ?_ zero_le
            rw [← ENNReal.ofReal_toReal (toOuterMeasure_ne_top π _)]
            exact ENNReal.ofReal_le_ofReal (hsol q.1 (hν q hq).1 q.2 (hν q hq).2)
          · simp [(PMF.apply_eq_zero_iff ν q).mpr hq]
      _ = (∑ q : X × Y, ν q) * ENNReal.ofReal ε := (Finset.sum_mul ..).symm
      _ = ENNReal.ofReal ε := by
          rw [show (∑ q : X × Y, ν q) = 1 by simpa [tsum_fintype] using ν.tsum_coe, one_mul]
  have hfub : ∑ q : X × Y, ν q * π.toOuterMeasure {P | ¬ R q.1 q.2 (P.run q.1 q.2)} =
      ∑' P : OneWayProtocol b X Y Z,
        π P * ν.toOuterMeasure {q : X × Y | ¬ R q.1 q.2 (P.run q.1 q.2)} := by
    have hlhs : ∀ q : X × Y, ν q * π.toOuterMeasure {P | ¬ R q.1 q.2 (P.run q.1 q.2)} =
        ∑' P : OneWayProtocol b X Y Z,
          if ¬ R q.1 q.2 (P.run q.1 q.2) then ν q * π P else 0 := fun q ↦ by
      rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun P ↦ by by_cases h : ¬ R q.1 q.2 (P.run q.1 q.2) <;> simp [h]
    have hcomm : ∀ s : Finset (X × Y),
        ∑ q ∈ s, (∑' P : OneWayProtocol b X Y Z,
            if ¬ R q.1 q.2 (P.run q.1 q.2) then ν q * π P else 0) =
          ∑' P : OneWayProtocol b X Y Z,
            ∑ q ∈ s, if ¬ R q.1 q.2 (P.run q.1 q.2) then ν q * π P else 0 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp only [Finset.sum_insert ha, ih, ← tsum_add]
    simp_rw [hlhs]
    rw [hcomm Finset.univ]
    refine tsum_congr fun P ↦ ?_
    rw [PMF.toOuterMeasure_apply_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by
      by_cases h : ¬ R q.1 q.2 (P.run q.1 q.2) <;> simp [h, mul_comm]
  rw [hfub] at hsum_le
  obtain ⟨P₀, hP₀⟩ := π.support_nonempty
  have hgt_all : ENNReal.ofReal ε <
      ∑' P : OneWayProtocol b X Y Z,
        π P * ν.toOuterMeasure {q : X × Y | ¬ R q.1 q.2 (P.run q.1 q.2)} := by
    have heq : ENNReal.ofReal ε = ∑' P : OneWayProtocol b X Y Z, π P * ENNReal.ofReal ε := by
      rw [ENNReal.tsum_mul_right, π.tsum_coe, one_mul]
    rw [heq]
    have hle : ∀ P : OneWayProtocol b X Y Z,
        π P * ENNReal.ofReal ε ≤
          π P * ν.toOuterMeasure {q : X × Y | ¬ R q.1 q.2 (P.run q.1 q.2)} := fun P ↦ by
      by_cases hP : P ∈ π.support
      · exact mul_le_mul_of_nonneg_left (hlt P hP).le zero_le
      · simp [(PMF.apply_eq_zero_iff π P).mpr hP]
    have hstrict : π P₀ * ENNReal.ofReal ε <
        π P₀ * ν.toOuterMeasure {q : X × Y | ¬ R q.1 q.2 (P₀.run q.1 q.2)} := by
      rw [mul_comm (π P₀), mul_comm (π P₀)]
      exact ENNReal.mul_lt_mul_left hP₀ (π.apply_ne_top P₀) (hlt P₀ hP₀)
    have hne_top : (∑' P : OneWayProtocol b X Y Z, π P * ENNReal.ofReal ε) ≠ ⊤ := by
      rw [← heq]; exact ENNReal.ofReal_ne_top
    exact ENNReal.tsum_lt_tsum hne_top hle hstrict
  exact (not_lt_of_ge hsum_le) hgt_all

/-! ### Part 2: Jensen–Shannon Mutual Information Bounds Squared Hellinger Distance -/

private lemma log_symm_ge_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ 2 ≤ (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x) := by
  by_cases hx_eq : x = 1
  · subst hx_eq
    simp only [one_pow, sub_self, zero_mul, add_zero, Real.log_zero]
    have hlog2 := Real.log_two_gt_d9
    norm_num at hlog2 ⊢; linarith
  · have hx_lt : x < 1 := lt_of_le_of_ne hx1 hx_eq
    let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt g (1 / (1 + t) + 1 / (1 - t) - 2) t := by
      intro t ⟨ht0, htx⟩
      have h1 : 0 < 1 + t := by linarith
      have h2 : 0 < 1 - t := by linarith
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log h1.ne'
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
        have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
          · rfl
          · norm_num
        simpa [div_eq_mul_inv] using hsub.log h2.ne'
      have hd3 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      convert (hd1.sub hd2).sub hd3 using 1; ring
    have hg_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) x, 0 ≤ g t := by
      have hmono : MonotoneOn g (Set.Icc 0 x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
          (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦
            (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        have hmem : t ∈ Set.Icc 0 x := interior_subset ht
        rw [(hg_deriv t hmem).deriv]
        have h1 : 0 < 1 + t := by linarith [hmem.1]
        have h2 : 0 < 1 - t := by linarith [hmem.2]
        have hEq : 1 / (1 + t) + 1 / (1 - t) - 2 = 2 * t ^ 2 / ((1 + t) * (1 - t)) := by
          field_simp [h1.ne', h2.ne']; ring
        rw [hEq]; positivity
      intro t ht
      have h0 : g 0 = 0 := by simp [g]
      rw [← h0]; exact hmono ⟨le_rfl, hx0⟩ ht ht.1
    let f : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) - t ^ 2
    have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt f (g t) t := by
      intro t ⟨ht0, htx⟩
      have h1 : 0 < 1 + t := by linarith
      have h2 : 0 < 1 - t := by linarith
      have hd1 : HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.log (1 + s))
          (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t :=
        ((hasDerivAt_id t).const_add 1).mul (by
          simpa using ((hasDerivAt_id t).const_add 1).log h1.ne')
      have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.log (1 - s))
          ((-1) * Real.log (1 - t) + (1 - t) * (-1 / (1 - t))) t := by
        have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
          · rfl
          · norm_num
        exact hsub.mul (by simpa [div_eq_mul_inv] using hsub.log h2.ne')
      have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert (hd1.add hd2).sub hd3 using 1
      dsimp [g]; field_simp [h1.ne', h2.ne']; ring
    have hf_mono : MonotoneOn f (Set.Icc 0 x) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦
          (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hf_deriv t (interior_subset ht)).deriv]
          exact hg_nonneg t (interior_subset ht))
    have hf0 : f 0 = 0 := by simp [f]
    have hfx : 0 ≤ f x := hf0 ▸ hf_mono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    dsimp [f] at hfx; linarith

private lemma sqrt_sub_sq_le_js_term {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤
      2 * (a * Real.log (2 * a / (a + b)) + b * Real.log (2 * b / (a + b))) := by
  by_cases hsum : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hsum)
    have hcore : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → v ≤ u → 0 < u + v →
        (Real.sqrt u - Real.sqrt v) ^ 2 ≤
          2 * (u * Real.log (2 * u / (u + v)) + v * Real.log (2 * v / (u + v))) := by
      intro u v hu hv hvu huv
      let x := (u - v) / (u + v)
      have hx0 : 0 ≤ x := div_nonneg (by linarith) huv.le
      have hx1 : x ≤ 1 := by rw [div_le_one huv]; linarith
      have h1px : 1 + x = 2 * u / (u + v) := by dsimp [x]; field_simp [huv.ne']; ring
      have h1mx : 1 - x = 2 * v / (u + v) := by dsimp [x]; field_simp [huv.ne']; ring
      have hlog := log_symm_ge_sq hx0 hx1
      have hmul := mul_le_mul_of_nonneg_left hlog huv.le
      have hrhs : (u + v) * ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) =
          2 * (u * Real.log (2 * u / (u + v)) + v * Real.log (2 * v / (u + v))) := by
        rw [h1px, h1mx]; field_simp [huv.ne']
      have hlhs : (u + v) * x ^ 2 = (u - v) ^ 2 / (u + v) := by
        dsimp [x]; field_simp [huv.ne']
      have hsq : (Real.sqrt u - Real.sqrt v) ^ 2 ≤ (u - v) ^ 2 / (u + v) := by
        rw [le_div_iff₀ huv]
        have hdiff : (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) = u - v := by
          nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
        have hadd : u + v ≤ (Real.sqrt u + Real.sqrt v) ^ 2 := by
          have : 0 ≤ Real.sqrt u * Real.sqrt v :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
        calc (Real.sqrt u - Real.sqrt v) ^ 2 * (u + v)
            ≤ (Real.sqrt u - Real.sqrt v) ^ 2 * (Real.sqrt u + Real.sqrt v) ^ 2 :=
              mul_le_mul_of_nonneg_left hadd (sq_nonneg _)
          _ = ((Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v)) ^ 2 := by ring
          _ = (u - v) ^ 2 := by rw [hdiff]
      linarith
    rcases le_total b a with hba | hab
    · exact hcore a b ha hb hba hpos
    · have h := hcore b a hb ha hab (by linarith)
      rw [show (Real.sqrt b - Real.sqrt a) ^ 2 = (Real.sqrt a - Real.sqrt b) ^ 2 by ring,
        add_comm b a] at h
      linarith

/-- Uniform binary mixture of two discrete distributions `p` and `q`. -/
@[expose] noncomputable def unifBitMixture {τ : Type*} (p q : PMF τ) : PMF (Bool × τ) :=
  (PMF.uniformOfFintype Bool).bind fun b ↦ (if b then p else q).map (b, ·)

/-- Bind characterization of `unifBitMixture`. -/
theorem unifBitMixture_eq_bind {τ : Type*} (p q : PMF τ) :
    unifBitMixture p q =
      (PMF.uniformOfFintype Bool).bind fun b ↦ (if b then p else q).map (b, ·) := rfl

/-- Squared Hellinger distance is bounded by `2 * log 2` times Jensen–Shannon mutual information. -/
theorem hellingerSq_le_two_mul_log_two_mul_mutualInfo {τ : Type*} [Finite τ] (p q : PMF τ) :
    hellingerSq p q ≤ 2 * Real.log 2 * mutualInfo (unifBitMixture p q) := by
  classical
  let := Fintype.ofFinite τ
  let : MeasurableSpace Bool := ⊤
  let : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩
  let : MeasurableSpace τ := ⊤
  let : MeasurableSingletonClass τ := ⟨fun _ ↦ trivial⟩
  let joint := unifBitMixture p q
  have hmi : mutualInfo joint =
      (InformationTheory.klDiv joint.toMeasure
        ((joint.map Prod.fst).toMeasure.prod (joint.map Prod.snd).toMeasure)).toReal /
        Real.log 2 := by
    have hdef : mutualInfo joint =
        entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint := by
      have h := mutualInfo_map joint Prod.fst Prod.snd
      rwa [show (fun ω : Bool × τ ↦ (ω.1, ω.2)) = id from rfl, PMF.map_id] at h
    rw [hdef]
    exact entropy_map_fst_add_entropy_map_snd_sub_entropy joint
  rw [hmi, mul_assoc, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  rw [← toMeasure_bind_pair, toReal_klDiv_toMeasure (support_subset_bind_map_prodMk joint)]
  have hfst : joint.map Prod.fst = PMF.uniformOfFintype Bool := map_fst_bind_pair _ _
  have hsnd : ∀ t : τ, ((joint.map Prod.snd) t).toReal = ((p t).toReal + (q t).toReal) / 2 := by
    intro t
    have hmap : (joint.map Prod.snd) t = (2 : ℝ≥0∞)⁻¹ * p t + (2 : ℝ≥0∞)⁻¹ * q t := by
      dsimp [joint, unifBitMixture]
      rw [PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def, PMF.bind_apply, tsum_fintype,
        Fintype.sum_bool, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
      simp [PMF.map_apply, tsum_fintype]
    rw [hmap, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (p.apply_ne_top t))
      (ENNReal.mul_ne_top (by simp) (q.apply_ne_top t)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp; ring
  have hjoint_apply : ∀ (b : Bool) (t : τ),
      (joint (b, t)).toReal = (if b then (p t).toReal else (q t).toReal) / 2 := by
    intro b t
    have h1 : joint (b, t) = (2 : ℝ≥0∞)⁻¹ * (if b then p t else q t) := by
      dsimp [joint, unifBitMixture]
      rw [tsum_fintype, Fintype.sum_bool]
      cases b <;> simp [PMF.uniformOfFintype_apply, PMF.map_apply, tsum_fintype]
    rw [h1, ENNReal.toReal_mul]
    by_cases hb : b <;> simp [hb, div_eq_inv_mul]
  have hprod_apply : ∀ (b : Bool) (t : τ),
      (((joint.map Prod.fst).bind fun a ↦ (joint.map Prod.snd).map (a, ·)) (b, t)).toReal =
        ((p t).toReal + (q t).toReal) / 4 := by
    intro b t
    rw [bind_map_prodMk_apply, ENNReal.toReal_mul, hfst, PMF.uniformOfFintype_apply, hsnd t]
    simp; ring
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib, Finset.mul_sum,
    hellingerSq_eq_sum, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [hjoint_apply true t, hjoint_apply false t, hprod_apply true t, hprod_apply false t]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hdiv1 : ((p t).toReal / 2) / (((p t).toReal + (q t).toReal) / 4) =
      2 * (p t).toReal / ((p t).toReal + (q t).toReal) := by
    rw [show ((p t).toReal + (q t).toReal) / 4 = 4⁻¹ * ((p t).toReal + (q t).toReal) by ring,
      div_mul_eq_div_div, div_inv_eq_mul]
    ring
  have hdiv2 : ((q t).toReal / 2) / (((p t).toReal + (q t).toReal) / 4) =
      2 * (q t).toReal / ((p t).toReal + (q t).toReal) := by
    rw [show ((p t).toReal + (q t).toReal) / 4 = 4⁻¹ * ((p t).toReal + (q t).toReal) by ring,
      div_mul_eq_div_div, div_inv_eq_mul]
    ring
  rw [hdiv1, hdiv2]
  have hpt := sqrt_sub_sq_le_js_term (ENNReal.toReal_nonneg (a := p t))
    (ENNReal.toReal_nonneg (a := q t))
  linarith

/-- Invariant mutual information under an injective map on the first component of a `PMF`. -/
theorem mutualInfo_map_prodMap_fst {α α' β : Type*} [Finite α] [Finite α'] [Finite β]
    (μ : PMF (α × β)) {e : α → α'} (he : Function.Injective e) :
    mutualInfo (μ.map (Prod.map e id)) = mutualInfo μ := by
  have h1 : mutualInfo (μ.map (Prod.map e id)) =
      entropy (μ.map (fun q ↦ e q.1)) + entropy (μ.map Prod.snd) -
        entropy (μ.map (Prod.map e id)) := by
    have h := mutualInfo_map μ (fun q ↦ e q.1) Prod.snd
    rwa [show (fun q : α × β ↦ (e q.1, q.2)) = Prod.map e id from rfl] at h
  have h2 : mutualInfo μ =
      entropy (μ.map Prod.fst) + entropy (μ.map Prod.snd) - entropy μ := by
    have h := mutualInfo_map μ Prod.fst Prod.snd
    rwa [show (fun q : α × β ↦ (q.1, q.2)) = id from rfl, PMF.map_id] at h
  have e1 : entropy (μ.map (fun q ↦ e q.1)) = entropy (μ.map Prod.fst) :=
    entropy_map_eq_of_comp μ (F := Prod.fst) (G := fun q ↦ e q.1) (e := e) he
      (fun _ _ ↦ rfl)
  have e2 : entropy (μ.map (Prod.map e id)) = entropy μ := by
    simpa [PMF.map_id] using
      entropy_map_eq_of_comp μ (F := id) (G := Prod.map e id) (e := Prod.map e id)
        (he.prodMap Function.injective_id) (fun _ _ ↦ rfl)
  rw [h1, h2, e1, e2]

/-! ### Part 3: Cut-and-Paste and Staircase Hellinger Bounds -/

/-- Cut-and-paste invariance for rectangularly factored families of distributions. -/
theorem hellingerDist_cut_and_paste {A B τ : Type*} [Finite τ]
    (P : A → B → PMF τ)
    (hrect : ∃ (α : τ → A → ℝ≥0∞) (β : τ → B → ℝ≥0∞), ∀ a b t, P a b t = α t a * β t b)
    (a a' : A) (b b' : B) :
    hellingerDist (P a b) (P a' b') = hellingerDist (P a b') (P a' b) := by
  let := Fintype.ofFinite τ
  obtain ⟨α, β, hP⟩ := hrect
  rw [hellingerDist_eq_sqrt_one_sub_bhattacharyya, hellingerDist_eq_sqrt_one_sub_bhattacharyya,
    bhattacharyya_eq_sum, bhattacharyya_eq_sum]
  congr 2
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  rw [hP a b t, hP a' b' t, hP a b' t, hP a' b t,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
  ring

/-- Staircase Hellinger inequality on `Fin (s + 1) × Fin (s + 1)` under cut-and-paste invariance. -/
theorem staircase_hellingerDist_le {τ : Type*} [Finite τ] {s : ℕ}
    (P : Fin (s + 1) → Fin (s + 1) → PMF τ)
    (hcp : ∀ a a' b b', hellingerDist (P a b) (P a' b') = hellingerDist (P a b') (P a' b)) :
    hellingerDist (P 0 (Fin.last s)) (P (Fin.last s) (Fin.last s)) ≤
      ∑ j : Fin s,
        (hellingerDist (P j.castSucc j.succ) (P j.succ j.succ) +
          2 * hellingerDist (P j.castSucc j.castSucc) (P j.castSucc j.succ)) := by
  have hind : ∀ k (hk : k ≤ s),
      hellingerDist (P 0 ⟨k, by omega⟩) (P ⟨k, by omega⟩ ⟨k, by omega⟩) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.val < k),
          (hellingerDist (P j.castSucc j.succ) (P j.succ j.succ) +
            2 * hellingerDist (P j.castSucc j.castSucc) (P j.castSucc j.succ)) := by
    intro k; induction k with
    | zero => intro _; have h0 : (⟨0, by omega⟩ : Fin (s + 1)) = 0 := rfl; simp [h0]
    | succ k ih =>
      intro hk
      let fk : Fin s := ⟨k, by omega⟩
      have hset : (Finset.univ.filter fun j : Fin s ↦ j.val < k + 1) =
          insert fk (Finset.univ.filter fun j : Fin s ↦ j.val < k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, fk]; omega
      rw [hset, Finset.sum_insert (by simp [fk])]
      have h1 := hellingerDist_triangle (P 0 fk.succ) (P fk.castSucc fk.castSucc)
        (P fk.succ fk.succ)
      have h2 := hcp 0 fk.castSucc fk.succ fk.castSucc
      have h3 := hellingerDist_triangle (P 0 fk.castSucc) (P fk.castSucc fk.castSucc)
        (P fk.castSucc fk.succ)
      have h4 := hellingerDist_triangle (P fk.castSucc fk.castSucc) (P fk.castSucc fk.succ)
        (P fk.succ fk.succ)
      have hih := ih (by omega)
      change hellingerDist (P 0 fk.castSucc) (P fk.castSucc fk.castSucc) ≤ _ at hih
      change hellingerDist (P 0 fk.succ) (P fk.succ fk.succ) ≤ _
      linarith
  have hfinal := hind s le_rfl
  rw [show (Finset.univ.filter fun j : Fin s ↦ j.val < s) = Finset.univ by
    ext j; simp] at hfinal
  simpa [Fin.last] using hfinal

/-- Squared staircase Hellinger inequality via Cauchy–Schwarz. -/
theorem staircase_hellingerSq_le {τ : Type*} [Finite τ] {s : ℕ}
    (P : Fin (s + 1) → Fin (s + 1) → PMF τ)
    (hcp : ∀ a a' b b', hellingerDist (P a b) (P a' b') = hellingerDist (P a b') (P a' b)) :
    hellingerSq (P 0 (Fin.last s)) (P (Fin.last s) (Fin.last s)) ≤
      5 * (s : ℝ) * ∑ j : Fin s,
        (hellingerSq (P j.castSucc j.succ) (P j.succ j.succ) +
          hellingerSq (P j.castSucc j.castSucc) (P j.castSucc j.succ)) := by
  have hsq : hellingerSq (P 0 (Fin.last s)) (P (Fin.last s) (Fin.last s)) ≤
      (∑ j : Fin s,
        (hellingerDist (P j.castSucc j.succ) (P j.succ j.succ) +
          2 * hellingerDist (P j.castSucc j.castSucc) (P j.castSucc j.succ))) ^ 2 := by
    rw [← hellingerDist_sq]
    exact pow_le_pow_left₀ (hellingerDist_nonneg _ _) (staircase_hellingerDist_le P hcp) 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin s)) (fun _ ↦ (1 : ℝ))
    (fun j ↦ hellingerDist (P j.castSucc j.succ) (P j.succ j.succ) +
      2 * hellingerDist (P j.castSucc j.castSucc) (P j.castSucc j.succ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hpt : ∀ j : Fin s,
      (hellingerDist (P j.castSucc j.succ) (P j.succ j.succ) +
          2 * hellingerDist (P j.castSucc j.castSucc) (P j.castSucc j.succ)) ^ 2 ≤
        5 * (hellingerSq (P j.castSucc j.succ) (P j.succ j.succ) +
          hellingerSq (P j.castSucc j.castSucc) (P j.castSucc j.succ)) := fun j ↦ by
    have ha := hellingerDist_sq (P j.castSucc j.succ) (P j.succ j.succ)
    have hb := hellingerDist_sq (P j.castSucc j.castSucc) (P j.castSucc j.succ)
    nlinarith [sq_nonneg (2 * hellingerDist (P j.castSucc j.succ) (P j.succ j.succ) -
      hellingerDist (P j.castSucc j.castSucc) (P j.castSucc j.succ))]
  calc hellingerSq (P 0 (Fin.last s)) (P (Fin.last s) (Fin.last s))
      ≤ (s : ℝ) * ∑ j : Fin s,
          (hellingerDist (P j.castSucc j.succ) (P j.succ j.succ) +
            2 * hellingerDist (P j.castSucc j.castSucc) (P j.castSucc j.succ)) ^ 2 :=
        hsq.trans hcs
    _ ≤ (s : ℝ) * ∑ j : Fin s,
          5 * (hellingerSq (P j.castSucc j.succ) (P j.succ j.succ) +
            hellingerSq (P j.castSucc j.castSucc) (P j.castSucc j.succ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt j) (Nat.cast_nonneg s)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- One-way chain Hellinger inequality on `Fin (s + 1)`. -/
theorem chain_hellingerSq_le {τ : Type*} [Finite τ] {s : ℕ} (Q : Fin (s + 1) → PMF τ) :
    hellingerSq (Q 0) (Q (Fin.last s)) ≤
      (s : ℝ) * ∑ j : Fin s, hellingerSq (Q j.castSucc) (Q j.succ) := by
  have hind : ∀ k (hk : k ≤ s),
      hellingerDist (Q 0) (Q ⟨k, by omega⟩) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.val < k),
          hellingerDist (Q j.castSucc) (Q j.succ) := by
    intro k; induction k with
    | zero => intro _; have h0 : (⟨0, by omega⟩ : Fin (s + 1)) = 0 := rfl; simp [h0]
    | succ k ih =>
      intro hk
      let fk : Fin s := ⟨k, by omega⟩
      have hset : (Finset.univ.filter fun j : Fin s ↦ j.val < k + 1) =
          insert fk (Finset.univ.filter fun j : Fin s ↦ j.val < k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, fk]; omega
      rw [hset, Finset.sum_insert (by simp [fk])]
      have htri := hellingerDist_triangle (Q 0) (Q fk.castSucc) (Q fk.succ)
      have hih := ih (by omega)
      change hellingerDist (Q 0) (Q fk.castSucc) ≤ _ at hih
      change hellingerDist (Q 0) (Q fk.succ) ≤ _
      linarith
  have hdist : hellingerDist (Q 0) (Q (Fin.last s)) ≤
      ∑ j : Fin s, hellingerDist (Q j.castSucc) (Q j.succ) := by
    have h1 := hind s le_rfl
    rw [show (Finset.univ.filter fun j : Fin s ↦ j.val < s) = Finset.univ by
      ext j; simp] at h1
    simpa [Fin.last] using h1
  have hsq : hellingerSq (Q 0) (Q (Fin.last s)) ≤
      (∑ j : Fin s, hellingerDist (Q j.castSucc) (Q j.succ)) ^ 2 := by
    rw [← hellingerDist_sq]
    exact pow_le_pow_left₀ (hellingerDist_nonneg _ _) hdist 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin s))
    (fun _ ↦ (1 : ℝ)) (fun j ↦ hellingerDist (Q j.castSucc) (Q j.succ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hellingerDist_sq] at hcs
  exact hsq.trans hcs

/-- Half-`L¹` statistical distance bounds the gap `1 - p1(S) - p2(Sᶜ)` for any event `S`. -/
theorem one_sub_err_le_dist {τ : Type*} [Fintype τ] (p1 p2 : PMF τ) (S : Set τ) :
    1 - (p1.toOuterMeasure S).toReal - (p2.toOuterMeasure Sᶜ).toReal ≤ dist p2 p1 := by
  classical
  have hcompl := toOuterMeasure_toReal_add_compl p2 S
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, dist_eq]
  have h1 : (∑ ℓ, if ℓ ∈ S then (p2 ℓ).toReal else 0) -
      (∑ ℓ, if ℓ ∈ S then (p1 ℓ).toReal else 0) =
      ∑ ℓ, if ℓ ∈ S then ((p2 ℓ).toReal - (p1 ℓ).toReal) else 0 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ℓ _ ↦ by split_ifs <;> ring
  have h2 : ∑ ℓ, ((p2 ℓ).toReal - (p1 ℓ).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, sum_toReal, sum_toReal, sub_self]
  have h3 : 2 * (∑ ℓ, if ℓ ∈ S then ((p2 ℓ).toReal - (p1 ℓ).toReal) else 0) =
      ∑ ℓ, (if ℓ ∈ S then ((p2 ℓ).toReal - (p1 ℓ).toReal)
        else ((p1 ℓ).toReal - (p2 ℓ).toReal)) := by
    have h4 : ∑ ℓ, (if ℓ ∈ S then ((p2 ℓ).toReal - (p1 ℓ).toReal) else 0) +
        ∑ ℓ, (if ℓ ∈ S then 0 else ((p2 ℓ).toReal - (p1 ℓ).toReal)) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun ℓ _ ↦ by split_ifs <;> ring).trans h2
    have h5 : ∑ ℓ, (if ℓ ∈ S then (p2 ℓ).toReal - (p1 ℓ).toReal
        else (p1 ℓ).toReal - (p2 ℓ).toReal) =
        ∑ ℓ, (if ℓ ∈ S then (p2 ℓ).toReal - (p1 ℓ).toReal else 0) -
        ∑ ℓ, (if ℓ ∈ S then 0 else (p2 ℓ).toReal - (p1 ℓ).toReal) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ℓ _ ↦ by split_ifs <;> ring
    linarith
  have h6 : ∑ ℓ, (if ℓ ∈ S then (p2 ℓ).toReal - (p1 ℓ).toReal
        else (p1 ℓ).toReal - (p2 ℓ).toReal) ≤ ∑ ℓ, |(p2 ℓ).toReal - (p1 ℓ).toReal| := by
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    split_ifs
    · exact le_abs_self _
    · rw [abs_sub_comm]; exact le_abs_self _
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal] at hcompl
  linarith

/-! ### Part 4: Conditional Mutual Information Direct Sum -/

/-- Exact conditional mutual information identity:
`I((A, B); T | C) - I(A; T | C) - I(B; T | C) = I(A; B | C, T) - I(A; B | C)`. -/
theorem condMutualInfo_pair_sub_eq {Ω γ α β τ : Type*} [Finite γ] [Finite α] [Finite β]
    [Finite τ] (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) (T : Ω → τ) :
    condMutualInfo (ν.map fun ω ↦ (C ω, (A ω, B ω), T ω)) -
        condMutualInfo (ν.map fun ω ↦ (C ω, A ω, T ω)) -
        condMutualInfo (ν.map fun ω ↦ (C ω, B ω, T ω)) =
      condMutualInfo (ν.map fun ω ↦ ((C ω, T ω), A ω, B ω)) -
        condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) := by
  simp only [condMutualInfo_map]
  have e1 := entropy_map_eq_of_comp ν (F := fun ω ↦ (C ω, A ω, B ω))
    (G := fun ω ↦ (C ω, (A ω, B ω))) (e := fun x ↦ (x.1, (x.2.1, x.2.2)))
    (fun x y h ↦ by cases x; cases y; simp_all) (fun _ _ ↦ rfl)
  have e2 := entropy_map_eq_of_comp ν (F := fun ω ↦ (C ω, (A ω, B ω), T ω))
    (G := fun ω ↦ ((C ω, T ω), A ω, B ω)) (e := fun x ↦ ((x.1, x.2.2), x.2.1.1, x.2.1.2))
    (fun x y h ↦ by
      rcases x with ⟨c1, ⟨a1, b1⟩, t1⟩; rcases y with ⟨c2, ⟨a2, b2⟩, t2⟩; simp_all)
    (fun _ _ ↦ rfl)
  have e3 := entropy_map_eq_of_comp ν (F := fun ω ↦ (C ω, A ω, T ω))
    (G := fun ω ↦ ((C ω, T ω), A ω)) (e := fun x ↦ ((x.1, x.2.2), x.2.1))
    (fun x y h ↦ by rcases x with ⟨c1, a1, t1⟩; rcases y with ⟨c2, a2, t2⟩; simp_all)
    (fun _ _ ↦ rfl)
  have e4 := entropy_map_eq_of_comp ν (F := fun ω ↦ (C ω, B ω, T ω))
    (G := fun ω ↦ ((C ω, T ω), B ω)) (e := fun x ↦ ((x.1, x.2.2), x.2.1))
    (fun x y h ↦ by rcases x with ⟨c1, b1, t1⟩; rcases y with ⟨c2, b2, t2⟩; simp_all)
    (fun _ _ ↦ rfl)
  linarith

/-- Superadditivity of conditional mutual information for conditionally independent `A, B | C`. -/
theorem condMutualInfo_add_le_pair {Ω γ α β τ : Type*} [Finite γ] [Finite α] [Finite β]
    [Finite τ] (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) (T : Ω → τ)
    (hind : condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) = 0) :
    condMutualInfo (ν.map fun ω ↦ (C ω, A ω, T ω)) +
        condMutualInfo (ν.map fun ω ↦ (C ω, B ω, T ω)) ≤
      condMutualInfo (ν.map fun ω ↦ (C ω, (A ω, B ω), T ω)) := by
  have hid := condMutualInfo_pair_sub_eq ν C A B T
  have hnn := condMutualInfo_nonneg (ν.map fun ω ↦ ((C ω, T ω), A ω, B ω))
  linarith

/-- Disintegration of conditional mutual information by values of the conditioning variable `C`. -/
theorem condMutualInfo_map_eq_sum {Ω γ α β : Type*} [Fintype γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) =
      ∑ c : γ, ((ν.map C) c).toReal *
        mutualInfo ((conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c).map fun ω ↦ (A ω, B ω)) := by
  rw [condMutualInfo_map]
  have h1 := entropy_map_prodMk_eq_add_sum ν C A
  have h2 := entropy_map_prodMk_eq_add_sum ν C B
  have h3 := entropy_map_prodMk_eq_add_sum ν C (fun ω ↦ (A ω, B ω))
  have h4 : ∀ c : γ,
      mutualInfo ((conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c).map fun ω ↦ (A ω, B ω)) =
        entropy ((conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c).map A) +
          entropy ((conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c).map B) -
          entropy ((conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c).map fun ω ↦ (A ω, B ω)) :=
    fun c ↦ mutualInfo_map _ A B
  simp_rw [h4, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

/-- Conditional mutual information is invariant under injective re-encoding of the middle
variable. -/
theorem condMutualInfo_map_congr_mid {Ω γ α α' τ : Type*} [Finite γ] [Finite α] [Finite α']
    [Finite τ] (ν : PMF Ω) (C : Ω → γ) {A : Ω → α} {A' : Ω → α'} (T : Ω → τ)
    {e : α → α'} (he : Function.Injective e) (h : ∀ ω ∈ ν.support, A' ω = e (A ω)) :
    condMutualInfo (ν.map fun ω ↦ (C ω, A' ω, T ω)) =
      condMutualInfo (ν.map fun ω ↦ (C ω, A ω, T ω)) := by
  rw [condMutualInfo_map, condMutualInfo_map,
    entropy_map_eq_of_comp ν (F := fun ω ↦ (C ω, A ω)) (e := Prod.map id e)
      (Function.injective_id.prodMap he) (fun ω hω ↦ by rw [h ω hω]; rfl),
    entropy_map_eq_of_comp ν (F := fun ω ↦ (C ω, A ω, T ω))
      (e := Prod.map id (Prod.map e id))
      (Function.injective_id.prodMap (he.prodMap Function.injective_id))
      (fun ω hω ↦ by rw [h ω hω]; rfl)]

/-- Generic direct sum: if `W : Ω → Fin N → α` has conditionally independent coordinates under `ν`
given `C : Ω → γ` (i.e., for each `c`, `(ν | C = c).map W` is a product `PMF.pi (law c)`), then
`∑ i, I(W_i; T | C) ≤ I(W; T | C)` for any function `T : Ω → τ`. -/
theorem sum_condMutualInfo_le_of_cond_pi {Ω γ α τ : Type*} {N : ℕ}
    [Finite γ] [Finite α] [Finite τ]
    (ν : PMF Ω) (C : Ω → γ) (W : Ω → Fin N → α) (T : Ω → τ)
    (law : γ → Fin N → PMF α)
    (hpi : ∀ c ∈ (ν.map C).support,
      (conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c).map W = PMF.pi (law c)) :
    ∑ i : Fin N, condMutualInfo (ν.map fun ω ↦ (C ω, W ω i, T ω)) ≤
      condMutualInfo (ν.map fun ω ↦ (C ω, W ω, T ω)) := by
  classical
  let := Fintype.ofFinite γ
  let := Fintype.ofFinite α
  have hind : ∀ k (hk : k ≤ N),
      ∑ i : Fin k, condMutualInfo (ν.map fun ω ↦ (C ω, W ω ⟨i.val, by omega⟩, T ω)) ≤
        condMutualInfo (ν.map fun ω ↦ (C ω, (fun i : Fin k ↦ W ω ⟨i.val, by omega⟩), T ω)) := by
    intro k; induction k with
    | zero => intro _; simp [condMutualInfo_nonneg]
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      have hih := ih (by omega)
      let fk : Fin N := ⟨k, by omega⟩
      have hind_pair : condMutualInfo (ν.map fun ω ↦
          (C ω, (fun i : Fin k ↦ W ω ⟨i.val, by omega⟩), W ω fk)) = 0 := by
        rw [condMutualInfo_map_eq_sum]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        by_cases hc : c ∈ (ν.map C).support
        · have hzero : mutualInfo
              ((conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c).map fun ω ↦
                ((fun i : Fin k ↦ W ω ⟨i.val, by omega⟩), W ω fk)) = 0 := by
            have hmap : ((conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c).map fun ω ↦
                  ((fun i : Fin k ↦ W ω ⟨i.val, by omega⟩), W ω fk)) =
                (PMF.pi (law c)).map fun w ↦ ((fun i : Fin k ↦ w ⟨i.val, by omega⟩), w fk) := by
              rw [← hpi c hc, PMF.map_comp]; rfl
            rw [hmap]
            have hprod_eq : (PMF.pi (law c)).map (fun w ↦
                  ((fun i : Fin k ↦ w ⟨i.val, by omega⟩), w fk)) =
                (PMF.pi (fun i : Fin k ↦ law c ⟨i.val, by omega⟩)).bind fun a ↦
                  (law c fk).map (a, ·) := by
              ext ⟨prev, cur⟩
              rw [PMF.map_apply, tsum_fintype, bind_map_prodMk_apply, pi_apply]
              let good : Fin N → α → Prop := fun j w ↦
                if hlt : j.val < k then w = prev ⟨j.val, hlt⟩
                else if j.val = k then w = cur else True
              have hiff : ∀ w : Fin N → α,
                  ((prev, cur) = ((fun i : Fin k ↦ w ⟨i.val, by omega⟩), w fk)) ↔
                    ∀ j : Fin N, good j (w j) := fun w ↦ by
                constructor
                · intro h j; rcases Prod.mk.inj h with ⟨hp, hc⟩
                  dsimp [good]; split_ifs with hlt heq
                  · exact (congrFun hp ⟨j.val, hlt⟩).symm
                  · rw [show j = fk from Fin.ext heq]; exact hc.symm
                · intro hall; refine Prod.ext (funext fun i ↦ ?_) ?_
                  · have h := hall ⟨i.val, by omega⟩; simp [good, i.isLt] at h; exact h.symm
                  · have h := hall fk; simp [good, fk] at h; exact h.symm
              simp_rw [hiff]
              have hsum : (∑ w : Fin N → α,
                  if (∀ j, good j (w j)) then PMF.pi (law c) w else 0) =
                  ∏ j : Fin N, ∑ x, if good j x then law c j x else 0 := by
                rw [Fintype.prod_sum]
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                by_cases hall : ∀ j, good j (w j)
                · rw [ite_eq_left_iff.mpr fun h ↦ (h hall).elim, pi_apply]
                  exact Finset.prod_congr rfl fun j _ ↦ by simp [hall j]
                · rw [ite_eq_right_iff.mpr fun h ↦ (hall h).elim]
                  push Not at hall
                  obtain ⟨j0, hj0⟩ := hall
                  exact (Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0])).symm
              rw [hsum]
              have hpart : (Finset.univ : Finset (Fin N)) =
                  (Finset.univ.filter fun j : Fin N ↦ j.val < k) ∪
                  ({fk} ∪ Finset.univ.filter fun j : Fin N ↦ k < j.val) := by
                ext j; simp [fk, Fin.ext_iff]; omega
              rw [hpart, Finset.prod_union (by
                rw [Finset.disjoint_left]; intro j hj; simp [fk, Fin.ext_iff] at hj ⊢; omega),
                Finset.prod_union (by rw [Finset.disjoint_singleton_left]; simp [fk]),
                Finset.prod_singleton]
              have hlt_p : ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k),
                  (∑ x, if good j x then law c j x else 0) =
                  ∏ i : Fin k, law c ⟨i.val, by omega⟩ (prev i) := by
                refine Finset.prod_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun j1 _ j2 _ h ↦ Fin.ext (congrArg (Fin.val (n := k)) h))
                  (fun i _ ↦ ⟨⟨i.val, by omega⟩, by simp [i.isLt], rfl⟩)
                  (fun j hj ↦ ?_)
                have hlt := (Finset.mem_filter.mp hj).2; simp [good, hlt]
              have heq_p : (∑ x, if good fk x then law c fk x else 0) = law c fk cur := by
                simp [good, fk]
              have hgt_p : ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ k < j.val),
                  (∑ x, if good j x then law c j x else 0) = 1 := by
                refine Finset.prod_eq_one fun j hj ↦ ?_
                have hgt := (Finset.mem_filter.mp hj).2
                have htr : ∀ x, good j x := fun x ↦ by
                  dsimp [good]; split_ifs <;> omega
                simp only [htr, ↓reduceIte]
                simpa [tsum_fintype] using (law c j).tsum_coe
              rw [hlt_p, heq_p, hgt_p, mul_one]
            rw [hprod_eq]; exact mutualInfo_bind_map_prodMk _ _
          rw [hzero, mul_zero]
        · rw [(PMF.apply_eq_zero_iff (ν.map C) c).mpr hc, ENNReal.toReal_zero, zero_mul]
      have hpair := condMutualInfo_add_le_pair ν C
        (fun ω (i : Fin k) ↦ W ω ⟨i.val, by omega⟩) (fun ω ↦ W ω fk) T hind_pair
      have hcongr : condMutualInfo (ν.map fun ω ↦
            (C ω, ((fun i : Fin k ↦ W ω ⟨i.val, by omega⟩), W ω fk), T ω)) =
          condMutualInfo (ν.map fun ω ↦
            (C ω, (fun i : Fin (k + 1) ↦ W ω ⟨i.val, by omega⟩), T ω)) := by
        let e : ((Fin k → α) × α) → (Fin (k + 1) → α) :=
          fun p i ↦ if h : i.val < k then p.1 ⟨i.val, h⟩ else p.2
        have he : Function.Injective e := fun ⟨p1, w1⟩ ⟨p2, w2⟩ h ↦
          Prod.ext (funext fun i ↦ by simpa [e, i.isLt] using congrFun h i.castSucc)
            (by simpa [e] using congrFun h (Fin.last k))
        symm
        refine condMutualInfo_map_congr_mid _ _ _ he fun ω _ ↦ funext fun i ↦ ?_
        dsimp [e]; split_ifs with hlt
        · rfl
        · have hi : i.val = k := by omega
          exact congrArg (W ω) (Fin.ext hi)
      rw [hcongr] at hpair
      simp only [Fin.val_castSucc, Fin.val_last]
      linarith
  exact hind N le_rfl

/-- Direct sum inequality for product distributions of `(D_i, W_i)` across `i : Fin N`. -/
theorem sum_condMutualInfo_le_condMutualInfo_pi {N : ℕ} {Δ Ω_i τ : Type*}
    [Finite Δ] [Finite Ω_i] [Finite τ]
    (μ_i : Fin N → PMF (Δ × Ω_i)) (T : (Fin N → Δ × Ω_i) → τ) :
    ∑ i : Fin N,
        condMutualInfo ((PMF.pi μ_i).map fun q ↦ ((fun j ↦ (q j).1), (q i).2, T q)) ≤
      condMutualInfo ((PMF.pi μ_i).map fun q ↦ ((fun j ↦ (q j).1), (fun j ↦ (q j).2), T q)) := by
  classical
  let := Fintype.ofFinite Δ
  let := Fintype.ofFinite Ω_i
  refine sum_condMutualInfo_le_of_cond_pi (PMF.pi μ_i) (fun q j ↦ (q j).1) (fun q j ↦ (q j).2) T
    (fun d j ↦ conditionalSnd (μ_i j) (d j)) fun d hd ↦ ?_
  have hd' : d ∈ (PMF.pi fun j ↦ (μ_i j).map Prod.fst).support := by
    have hmap : ((PMF.pi μ_i).map fun q j ↦ (q j).1) = PMF.pi fun j ↦ (μ_i j).map Prod.fst :=
      (pi_map _ _).symm
    rwa [← hmap]
  have h1 := conditionalSnd_pi_joint μ_i d hd'
  rw [← h1]
  ext w
  have hfst1 : ((PMF.pi μ_i).map fun q ↦ ((fun j ↦ (q j).1), q)).map Prod.fst =
      PMF.pi fun j ↦ (μ_i j).map Prod.fst := by
    rw [PMF.map_comp]
    exact (pi_map μ_i (fun _ ↦ Prod.fst)).symm
  have hfst2 : ((PMF.pi μ_i).map fun q ↦ ((fun j ↦ (q j).1), fun j ↦ (q j).2)).map Prod.fst =
      PMF.pi fun j ↦ (μ_i j).map Prod.fst := by
    rw [PMF.map_comp]
    exact (pi_map μ_i (fun _ ↦ Prod.fst)).symm
  rw [PMF.map_apply, tsum_fintype, conditionalSnd_apply _ _ (by rwa [hfst2])]
  simp_rw [conditionalSnd_apply _ _ (by rwa [hfst1]), ENNReal.div_eq_inv_mul]
  rw [hfst1, hfst2]
  have hpull : ∀ q : Fin N → Δ × Ω_i,
      (if w = fun j ↦ (q j).2 then
        ((PMF.pi fun j ↦ (μ_i j).map Prod.fst) d)⁻¹ *
          ((PMF.pi μ_i).map fun q' ↦ ((fun j ↦ (q' j).1), q')) (d, q) else 0) =
      ((PMF.pi fun j ↦ (μ_i j).map Prod.fst) d)⁻¹ *
        (if w = fun j ↦ (q j).2 then
          ((PMF.pi μ_i).map fun q' ↦ ((fun j ↦ (q' j).1), q')) (d, q) else 0) :=
    fun q ↦ by split_ifs <;> simp
  simp_rw [hpull, ← Finset.mul_sum]
  congr 1
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [PMF.map_apply, tsum_fintype]
  by_cases hw : w = fun j ↦ (q j).2
  · subst hw; simp only [↓reduceIte]
    have hqeq : ∀ q', ((d, q) = ((fun j ↦ (q' j).1), q') ↔
        q' = q ∧ d = fun j ↦ (q j).1) := fun q' ↦
      ⟨fun h ↦ by rcases Prod.mk.inj h with ⟨h1, rfl⟩; exact ⟨rfl, h1⟩,
       fun ⟨rfl, h1⟩ ↦ Prod.ext h1 rfl⟩
    simp_rw [hqeq]; by_cases hdk : d = fun j ↦ (q j).1 <;> simp [hdk]
  · have hne : (d, w) ≠ ((fun j ↦ (q j).1), fun j ↦ (q j).2) := fun h ↦ hw (Prod.mk.inj h).2
    simp only [hw, hne, ↓reduceIte]

/-- Upper bound `I(W; T | D) ≤ log₂ |τ|`. -/
theorem condMutualInfo_le_logb_card {Ω γ α τ : Type*} [Finite γ] [Finite α] [Fintype τ]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (T : Ω → τ) :
    condMutualInfo (ν.map fun ω ↦ (C ω, A ω, T ω)) ≤ Real.logb 2 (Fintype.card τ) := by
  have h1 := condMutualInfo_le_conditionalEntropy_snd (ν.map fun ω ↦ (C ω, A ω, T ω))
  have h2 := conditionalEntropy_le_entropy_map_snd
    ((ν.map fun ω ↦ (C ω, A ω, T ω)).map (Prod.map id Prod.snd))
  have h3 : ((ν.map fun ω ↦ (C ω, A ω, T ω)).map (Prod.map id Prod.snd)).map Prod.snd =
      ν.map T := by
    simp only [PMF.map_comp]; rfl
  rw [h3] at h2
  exact h1.trans (h2.trans (entropy_le_log_card _))

/-! ### Part 5: Shared Mode Distribution & Reweighting / Cauchy–Schwarz Engine -/

/-- Three-way mode distribution with weights `(α, (1 - α) / 2, (1 - α) / 2)`. -/
noncomputable def modePMF (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : PMF (Fin 3) :=
  PMF.ofFintype
    (fun m : Fin 3 ↦ match m with
      | ⟨0, _⟩ => ENNReal.ofReal α
      | ⟨1, _⟩ => ENNReal.ofReal ((1 - α) / 2)
      | ⟨2, _⟩ => ENNReal.ofReal ((1 - α) / 2))
    (by
      rw [Fin.sum_univ_three, ← ENNReal.ofReal_add hα0 (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith),
        show α + (1 - α) / 2 + (1 - α) / 2 = 1 by ring, ENNReal.ofReal_one])

/-- Every mode has strictly positive probability under `modePMF α` when `0 < α < 1`. -/
theorem modePMF_ne_zero {α : ℝ} {hα0 : 0 ≤ α} {hα1 : α ≤ 1} (h0 : 0 < α) (h1 : α < 1)
    (m : Fin 3) : modePMF α hα0 hα1 m ≠ 0 := by
  rcases m with ⟨m, hm⟩
  match m, hm with
  | 0, _ => simp [modePMF, h0]
  | 1, _ => simp [modePMF]; linarith
  | 2, _ => simp [modePMF]; linarith

/-- Generic key-product reweighting + Cauchy–Schwarz bound for the three-mode hard distribution
`(α, (1 - α)/2, (1 - α)/2)` on `t` independent instances with auxiliary coordinate key type `K`. -/
theorem mode_reweight_sum_hsq_ge {t n : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    (ht : 1 ≤ t) (hn : 1 ≤ n)
    {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hη_pos : 0 < 2 * (1 - δ) * γ - 1)
    (errAt : Fin t → (Fin t → Fin 3 × Fin n × K) → ℝ)
    (herr_nn : ∀ r ks, 0 ≤ errAt r ks)
    (hdist : Fin t → (Fin t → Fin 3 × Fin n × K) → Fin n → ℝ)
    (hstep : ∀ (r : Fin t) (ks : Fin t → Fin 3 × Fin n × K) (j : Fin n),
      (ks r).1 = 0 →
      1 - errAt r (Function.update ks r (1, j, (ks r).2.2)) -
          errAt r (Function.update ks r (2, j, (ks r).2.2)) ≤
        Real.sqrt 2 * hdist r ks j)
    (havg_err :
      let η := 2 * (1 - δ) * γ - 1
      let α := η / 2
      have hα0 : 0 ≤ α := by dsimp only [α, η]; linarith
      have hα1 : α ≤ 1 := by dsimp only [α, η]; nlinarith
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      let keyLaw : PMF (Fin 3 × Fin n × K) :=
        (modePMF α hα0 hα1).bind fun m ↦
          (PMF.uniformOfFintype (Fin n)).bind fun j₀ ↦
            (PMF.uniformOfFintype K).map fun d ↦ (m, j₀, d)
      let keysLaw := PMF.pi fun _ : Fin t ↦ keyLaw
      ((t : ℝ)⁻¹ * ∑ r : Fin t, ∑ ks : Fin t → Fin 3 × Fin n × K,
        (keysLaw ks).toReal * errAt r ks) ≤ 1 - (1 - δ) * γ) :
    let η := 2 * (1 - δ) * γ - 1
    let α := η / 2
    have hα0 : 0 ≤ α := by dsimp only [α, η]; linarith
    have hα1 : α ≤ 1 := by dsimp only [α, η]; nlinarith
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let keyLaw : PMF (Fin 3 × Fin n × K) :=
      (modePMF α hα0 hα1).bind fun m ↦
        (PMF.uniformOfFintype (Fin n)).bind fun j₀ ↦
          (PMF.uniformOfFintype K).map fun d ↦ (m, j₀, d)
    let keysLaw := PMF.pi fun _ : Fin t ↦ keyLaw
    (α * η ^ 2 / 8) * (t : ℝ) ≤
      ∑ r : Fin t, ∑ ks : Fin t → Fin 3 × Fin n × K,
        (keysLaw ks).toReal *
          if (ks r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n, (hdist r ks j) ^ 2 else 0 := by
  classical
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let η : ℝ := 2 * (1 - δ) * γ - 1
  let α : ℝ := η / 2
  have hα0 : 0 < α := by dsimp [α, η]; linarith
  have hα_lt1 : α < 1 := by
    have hη_le1 : η ≤ 1 := by dsimp [η]; nlinarith
    dsimp [α]; linarith
  let keyLaw : PMF (Fin 3 × Fin n × K) :=
    (modePMF α hα0.le hα_lt1.le).bind fun m ↦
      (PMF.uniformOfFintype (Fin n)).bind fun j₀ ↦
        (PMF.uniformOfFintype K).map fun d ↦ (m, j₀, d)
  let keysLaw : PMF (Fin t → Fin 3 × Fin n × K) := PMF.pi fun _ : Fin t ↦ keyLaw
  have hmode0_mass : ∀ r : Fin t,
      ∑ ks : Fin t → Fin 3 × Fin n × K, (if (ks r).1 = 0 then (keysLaw ks).toReal else 0) = α := by
    intro r
    have h1 : (keysLaw.toOuterMeasure {ks | (ks r).1 = 0}).toReal =
        ((keysLaw.map fun ks ↦ (ks r).1).toOuterMeasure {0}).toReal := by
      rw [PMF.toOuterMeasure_map_apply]; rfl
    have h2 : keysLaw.map (fun ks ↦ (ks r).1) = modePMF α hα0.le hα_lt1.le := by
      have hst : (keysLaw.map fun ks ↦ (ks r).1) = (keysLaw.map fun ks ↦ ks r).map Prod.fst := by
        rw [PMF.map_comp]; rfl
      rw [hst, pi_map_eval]; dsimp [keyLaw]; rw [PMF.map_bind]
      have hinner : ∀ m : Fin 3,
          ((PMF.uniformOfFintype (Fin n)).bind fun j₀ ↦
            (PMF.uniformOfFintype K).map fun d ↦ (m, j₀, d)).map Prod.fst = PMF.pure m := fun m ↦ by
        rw [PMF.map_bind]
        have hstep1 : ∀ j₀ : Fin n,
            ((PMF.uniformOfFintype K).map fun d ↦ (m, j₀, d)).map Prod.fst = PMF.pure m := by
          intro j₀; ext x
          rw [PMF.map_comp, PMF.map_apply, PMF.pure_apply]
          by_cases hx : x = m
          · subst hx; simp only [Function.comp_def, ↓reduceIte, PMF.tsum_coe]
          · simp only [Function.comp_def, hx, ↓reduceIte, tsum_zero]
        simp_rw [hstep1, PMF.bind_const]
      simp_rw [hinner, PMF.bind_pure]
    have h1' : (∑ ks : Fin t → Fin 3 × Fin n × K,
        if (ks r).1 = 0 then (keysLaw ks).toReal else 0) =
        (keysLaw.toOuterMeasure {ks | (ks r).1 = 0}).toReal := by
      rw [toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun ks _ ↦ by simp
    rw [h1', h1, h2, PMF.toOuterMeasure_apply_singleton]
    simp [modePMF, ENNReal.toReal_ofReal hα0.le]
  have hmode_sum : ∀ r : Fin t,
      ∑ ks : Fin t → Fin 3 × Fin n × K, (keysLaw ks).toReal *
        (if (ks r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n,
          (errAt r (Function.update ks r (1, j, (ks r).2.2)) +
           errAt r (Function.update ks r (2, j, (ks r).2.2))) else 0) =
      (2 * α / (1 - α)) * ∑ ks : Fin t → Fin 3 × Fin n × K,
        (keysLaw ks).toReal * (if (ks r).1 ≠ 0 then errAt r ks else 0) := by
    intro r
    have hsplit_ks : ∀ (m : Fin 3) (hm : m ≠ 0),
        ∑ ks : Fin t → Fin 3 × Fin n × K, (keysLaw ks).toReal *
          (if (ks r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n,
            errAt r (Function.update ks r (m, j, (ks r).2.2)) else 0) =
        (2 * α / (1 - α)) * ∑ ks : Fin t → Fin 3 × Fin n × K,
          (keysLaw ks).toReal * (if (ks r).1 = m then errAt r ks else 0) := by
      intro m hm
      let eR : (Fin t → Fin 3 × Fin n × K) ≃
          ({ r' : Fin t // r' ≠ r } → Fin 3 × Fin n × K) × Fin 3 × Fin n × K :=
        { toFun := fun ks ↦ (fun r' ↦ ks r'.1, (ks r).1, (ks r).2.1, (ks r).2.2)
          invFun := fun q r' ↦ if h : r' = r then (q.2.1, q.2.2.1, q.2.2.2) else q.1 ⟨r', h⟩
          left_inv := fun ks ↦ funext fun r' ↦ by by_cases h : r' = r <;> simp [h]
          right_inv := fun ⟨f, m', j₀, d⟩ ↦
            Prod.ext (funext fun ⟨r', hr'⟩ ↦ by simp [hr']) (by simp) }
      have hratio : ∀ f j₀ j d,
          (keysLaw (eR.symm (f, 0, j₀, d))).toReal =
            (2 * α / (1 - α)) * (keysLaw (eR.symm (f, m, j, d))).toReal := by
        intro f j₀ j d
        have hlhs : keysLaw (eR.symm (f, 0, j₀, d)) =
            keyLaw (0, j₀, d) * ∏ r' ∈ Finset.univ.erase r, keyLaw (eR.symm (f, 0, j₀, d) r') := by
          rw [show keysLaw (eR.symm (f, 0, j₀, d)) =
            ∏ r' : Fin t, keyLaw (eR.symm (f, 0, j₀, d) r') from pi_apply _ _,
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
          simp [eR]
        have hrhs : keysLaw (eR.symm (f, m, j, d)) =
            keyLaw (m, j, d) * ∏ r' ∈ Finset.univ.erase r, keyLaw (eR.symm (f, m, j, d) r') := by
          rw [show keysLaw (eR.symm (f, m, j, d)) =
            ∏ r' : Fin t, keyLaw (eR.symm (f, m, j, d) r') from pi_apply _ _,
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
          simp [eR]
        have hpeq : ∏ r' ∈ Finset.univ.erase r, keyLaw (eR.symm (f, 0, j₀, d) r') =
            ∏ r' ∈ Finset.univ.erase r, keyLaw (eR.symm (f, m, j, d) r') :=
          Finset.prod_congr rfl fun r' hr' ↦ by simp [eR, (Finset.mem_erase.mp hr').1]
        have hkv : ∀ (m' : Fin 3) (j' : Fin n),
            keyLaw (m', j', d) = modePMF α hα0.le hα_lt1.le m' *
              ((n : ℝ≥0∞)⁻¹ * (Fintype.card K : ℝ≥0∞)⁻¹) := fun m' j' ↦ by
          change ((modePMF α hα0.le hα_lt1.le).bind fun m'' ↦
            (PMF.uniformOfFintype (Fin n)).bind fun j'' ↦
              (PMF.uniformOfFintype K).map fun d'' ↦ (m'', j'', d'')) (m', j', d) = _
          rw [PMF.bind_apply, tsum_eq_single m']
          · rw [PMF.bind_apply, tsum_eq_single j']
            · rw [PMF.map_apply, tsum_eq_single d]
              · simp [PMF.uniformOfFintype_apply]
              · intro d' hd'; simp [Ne.symm hd']
            · intro j'' hj''; rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun _ ↦ by
                simp [hj''.symm]), mul_zero]
          · intro m'' hm''; rw [PMF.bind_apply, tsum_eq_zero_iff.mpr (fun _ ↦ by
              rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun _ ↦ by simp [hm''.symm]), mul_zero]),
              mul_zero]
        rw [hlhs, hrhs, hpeq, hkv 0 j₀, hkv m j]
        simp only [ENNReal.toReal_mul]
        have hm0' : (modePMF α hα0.le hα_lt1.le 0).toReal = α := by
          simp [modePMF, ENNReal.toReal_ofReal hα0.le]
        have hmm' : (modePMF α hα0.le hα_lt1.le m).toReal = (1 - α) / 2 := by
          rcases (by omega : m.val = 0 ∨ m.val = 1 ∨ m.val = 2) with h0 | h1 | h2
          · exact (hm (Fin.ext h0)).elim
          · rw [show m = ⟨1, by omega⟩ from Fin.ext h1]
            simp [modePMF, ENNReal.toReal_ofReal (show 0 ≤ (1 - α) / 2 by linarith)]
          · rw [show m = ⟨2, by omega⟩ from Fin.ext h2]
            simp [modePMF, ENNReal.toReal_ofReal (show 0 ≤ (1 - α) / 2 by linarith)]
        rw [hm0', hmm']; field_simp [show (1 - α) ≠ 0 by linarith]
      rw [Fintype.sum_equiv eR
            (fun ks ↦ (keysLaw ks).toReal *
              if (ks r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n,
                errAt r (Function.update ks r (m, j, (ks r).2.2)) else 0)
            (fun q ↦ (keysLaw (eR.symm q)).toReal *
              if (eR.symm q r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n,
                errAt r (Function.update (eR.symm q) r (m, j, (eR.symm q r).2.2)) else 0)
            (fun ks ↦ by simp),
          Fintype.sum_equiv eR
            (fun ks ↦ (keysLaw ks).toReal * if (ks r).1 = m then errAt r ks else 0)
            (fun q ↦ (keysLaw (eR.symm q)).toReal *
              if (eR.symm q r).1 = m then errAt r (eR.symm q) else 0)
            (fun ks ↦ by simp)]
      simp only [Fintype.sum_prod_type]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      have hL : ∑ m' : Fin 3, ∑ j₀ : Fin n, ∑ d : K,
          (keysLaw (eR.symm (f, m', j₀, d))).toReal *
            (if (eR.symm (f, m', j₀, d) r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n,
              errAt r (Function.update (eR.symm (f, m', j₀, d)) r
                (m, j, (eR.symm (f, m', j₀, d) r).2.2)) else 0) =
          ∑ j₀ : Fin n, ∑ d : K, (keysLaw (eR.symm (f, 0, j₀, d))).toReal *
            ((n : ℝ)⁻¹ * ∑ j : Fin n, errAt r (eR.symm (f, m, j, d))) := by
        rw [Finset.sum_eq_single (0 : Fin 3)]
        · refine Finset.sum_congr rfl fun j₀ _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
          have hupd : ∀ j, Function.update (eR.symm (f, 0, j₀, d)) r (m, j, d) =
              eR.symm (f, m, j, d) := fun j ↦ funext fun r' ↦ by
            by_cases hr' : r' = r <;> simp [eR, hr']
          have hr_val : eR.symm (f, 0, j₀, d) r = (0, j₀, d) := by simp [eR]
          rw [hr_val]
          simp only [↓reduceIte]
          congr 2
          exact Finset.sum_congr rfl fun j _ ↦ congrArg (errAt r) (hupd j)
        · intro m' _ hm'; refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [eR, hm']
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hR : ∑ m' : Fin 3, ∑ j : Fin n, ∑ d : K,
          (keysLaw (eR.symm (f, m', j, d))).toReal *
            (if (eR.symm (f, m', j, d) r).1 = m then errAt r (eR.symm (f, m', j, d)) else 0) =
          ∑ j : Fin n, ∑ d : K,
            (keysLaw (eR.symm (f, m, j, d))).toReal * errAt r (eR.symm (f, m, j, d)) := by
        rw [Finset.sum_eq_single m]
        · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun d _ ↦ by simp [eR]
        · intro m' _ hm'; refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [eR, hm']
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hL, hR]
      calc ∑ j₀ : Fin n, ∑ d : K, (keysLaw (eR.symm (f, 0, j₀, d))).toReal *
              ((n : ℝ)⁻¹ * ∑ j : Fin n, errAt r (eR.symm (f, m, j, d)))
          = ∑ j₀ : Fin n, (n : ℝ)⁻¹ * ∑ j : Fin n, ∑ d : K,
              (2 * α / (1 - α)) * (keysLaw (eR.symm (f, m, j, d))).toReal *
                errAt r (eR.symm (f, m, j, d)) := by
            refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
            have hstep : ∑ d : K, (keysLaw (eR.symm (f, 0, j₀, d))).toReal *
                  ((n : ℝ)⁻¹ * ∑ j : Fin n, errAt r (eR.symm (f, m, j, d))) =
                ∑ d : K, ∑ j : Fin n, (n : ℝ)⁻¹ *
                  ((2 * α / (1 - α)) * (keysLaw (eR.symm (f, m, j, d))).toReal *
                    errAt r (eR.symm (f, m, j, d))) := by
              refine Finset.sum_congr rfl fun d _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by rw [hratio f j₀ j d]; ring
            rw [hstep, Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum ..).symm
        _ = (2 * α / (1 - α)) * ∑ j : Fin n, ∑ d : K,
              (keysLaw (eR.symm (f, m, j, d))).toReal * errAt r (eR.symm (f, m, j, d)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
              mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ by ring
    have h1 := hsplit_ks 1 (by decide)
    have h2 := hsplit_ks 2 (by decide)
    have hadd_lhs : ∑ ks : Fin t → Fin 3 × Fin n × K, (keysLaw ks).toReal *
        (if (ks r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n,
          (errAt r (Function.update ks r (1, j, (ks r).2.2)) +
           errAt r (Function.update ks r (2, j, (ks r).2.2))) else 0) =
        (∑ ks : Fin t → Fin 3 × Fin n × K, (keysLaw ks).toReal *
          (if (ks r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n,
            errAt r (Function.update ks r (1, j, (ks r).2.2)) else 0)) +
        (∑ ks : Fin t → Fin 3 × Fin n × K, (keysLaw ks).toReal *
          (if (ks r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n,
            errAt r (Function.update ks r (2, j, (ks r).2.2)) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ks _ ↦ by
        by_cases h0 : (ks r).1 = 0 <;> simp [h0, Finset.sum_add_distrib, mul_add]
    have hadd_rhs : ∑ ks : Fin t → Fin 3 × Fin n × K, (keysLaw ks).toReal *
          (if (ks r).1 ≠ 0 then errAt r ks else 0) =
        (∑ ks : Fin t → Fin 3 × Fin n × K, (keysLaw ks).toReal *
          (if (ks r).1 = 1 then errAt r ks else 0)) +
        (∑ ks : Fin t → Fin 3 × Fin n × K, (keysLaw ks).toReal *
          (if (ks r).1 = 2 then errAt r ks else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ks _ ↦ ?_
      rcases (by omega : (ks r).1.val = 0 ∨ (ks r).1.val = 1 ∨ (ks r).1.val = 2) with h0 | h1 | h2
      · rw [show (ks r).1 = 0 from Fin.ext h0]; simp
      · rw [show (ks r).1 = 1 from Fin.ext h1]; simp
      · rw [show (ks r).1 = 2 from Fin.ext h2]; simp
    rw [hadd_lhs, h1, h2, hadd_rhs]; ring
  have havg_hdist :
      (α * η / 2) ≤
        Real.sqrt 2 * ((t : ℝ)⁻¹ * ∑ r : Fin t, ∑ ks : Fin t → Fin 3 × Fin n × K,
          (keysLaw ks).toReal *
            if (ks r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n, hdist r ks j else 0) := by
    have hsum_step : ∀ r : Fin t,
        α - ∑ ks : Fin t → Fin 3 × Fin n × K, (keysLaw ks).toReal *
            (if (ks r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n,
              (errAt r (Function.update ks r (1, j, (ks r).2.2)) +
               errAt r (Function.update ks r (2, j, (ks r).2.2))) else 0) ≤
          Real.sqrt 2 * ∑ ks : Fin t → Fin 3 × Fin n × K, (keysLaw ks).toReal *
            if (ks r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n, hdist r ks j else 0 := by
      intro r
      have h1 : α - ∑ ks : Fin t → Fin 3 × Fin n × K, (keysLaw ks).toReal *
            (if (ks r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n,
              (errAt r (Function.update ks r (1, j, (ks r).2.2)) +
               errAt r (Function.update ks r (2, j, (ks r).2.2))) else 0) =
          ∑ ks : Fin t → Fin 3 × Fin n × K, (keysLaw ks).toReal *
            (if (ks r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n,
              (1 - errAt r (Function.update ks r (1, j, (ks r).2.2)) -
                errAt r (Function.update ks r (2, j, (ks r).2.2))) else 0) := by
        rw [← hmode0_mass r, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ks _ ↦ ?_
        by_cases h0 : (ks r).1 = 0
        · simp only [h0, ↓reduceIte]
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hsub : (n : ℝ)⁻¹ * ∑ j : Fin n,
              (1 - errAt r (Function.update ks r (1, j, (ks r).2.2)) -
                errAt r (Function.update ks r (2, j, (ks r).2.2))) =
              1 - (n : ℝ)⁻¹ * ∑ j : Fin n,
                (errAt r (Function.update ks r (1, j, (ks r).2.2)) +
                  errAt r (Function.update ks r (2, j, (ks r).2.2))) := by
            simp_rw [sub_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hn_pos.ne']
          rw [hsub]; ring
        · simp [h0]
      rw [h1, Finset.mul_sum]
      refine Finset.sum_le_sum fun ks _ ↦ ?_
      by_cases h0 : (ks r).1 = 0
      · simp only [h0, ↓reduceIte]
        rw [mul_left_comm (Real.sqrt 2)]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [mul_left_comm (Real.sqrt 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ hstep r ks j h0
      · simp [h0]
    have hsum_r := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hsum_step r
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum_r
    have hmul_t := mul_le_mul_of_nonneg_left hsum_r (show 0 ≤ (t : ℝ)⁻¹ by positivity)
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    have hlhs_simp : (t : ℝ)⁻¹ * ((t : ℝ) * α - ∑ r : Fin t, ∑ ks : Fin t → Fin 3 × Fin n × K,
          (keysLaw ks).toReal * (if (ks r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n,
            (errAt r (Function.update ks r (1, j, (ks r).2.2)) +
              errAt r (Function.update ks r (2, j, (ks r).2.2))) else 0)) =
        α - (2 * α / (1 - α)) * ((t : ℝ)⁻¹ * ∑ r : Fin t, ∑ ks : Fin t → Fin 3 × Fin n × K,
          (keysLaw ks).toReal * (if (ks r).1 ≠ 0 then errAt r ks else 0)) := by
      simp_rw [hmode_sum, ← Finset.mul_sum]; field_simp [ht_pos.ne']
    have herr_sub : (t : ℝ)⁻¹ * ∑ r : Fin t, ∑ ks : Fin t → Fin 3 × Fin n × K,
          (keysLaw ks).toReal * (if (ks r).1 ≠ 0 then errAt r ks else 0) ≤ 1 - (1 - δ) * γ := by
      refine le_trans ?_ havg_err
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦
        Finset.sum_le_sum fun ks _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
        (by positivity)
      split_ifs
      · exact le_rfl
      · exact herr_nn r ks
    have hα_calc : α * η / 2 ≤ α - (2 * α / (1 - α)) * (1 - (1 - δ) * γ) := by
      have h1m : 1 - (1 - δ) * γ = (1 - η) / 2 := by dsimp [η]; ring
      have h1ma_pos : 0 < 1 - α := by linarith
      rw [h1m, show α - 2 * α / (1 - α) * ((1 - η) / 2) =
          α * (η - α) / (1 - α) by field_simp [h1ma_pos.ne']; ring,
        le_div_iff₀ h1ma_pos, show η - α = η / 2 by dsimp [α]; ring]
      nlinarith [hα0, hη_pos, mul_pos hα0 hη_pos]
    have hcomb := mul_le_mul_of_nonneg_left herr_sub (show 0 ≤ 2 * α / (1 - α) by
      have h1ma : 0 < 1 - α := by linarith
      positivity)
    linarith [hmul_t, hlhs_simp, hα_calc, hcomb]
  have hcs_avg :
      ((t : ℝ)⁻¹ * ∑ r : Fin t, ∑ ks : Fin t → Fin 3 × Fin n × K,
        (keysLaw ks).toReal *
          if (ks r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n, hdist r ks j else 0) ^ 2 ≤
      α * ((t : ℝ)⁻¹ * ∑ r : Fin t, ∑ ks : Fin t → Fin 3 × Fin n × K,
        (keysLaw ks).toReal *
          if (ks r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n, (hdist r ks j) ^ 2 else 0) := by
    let idx := Fin t × (Fin t → Fin 3 × Fin n × K) × Fin n
    let w : idx → ℝ := fun q ↦
      if (q.2.1 q.1).1 = 0 then ((t : ℝ) * (n : ℝ))⁻¹ * (keysLaw q.2.1).toReal else 0
    let f : idx → ℝ := fun q ↦ hdist q.1 q.2.1 q.2.2
    have hw_nn : ∀ q : idx, 0 ≤ w q := fun q ↦ by dsimp [w]; split_ifs <;> positivity
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset idx)
      (fun q ↦ Real.sqrt (w q)) (fun q ↦ Real.sqrt (w q) * f q)
    have hL : ∑ q : idx, Real.sqrt (w q) * (Real.sqrt (w q) * f q) =
        (t : ℝ)⁻¹ * ∑ r : Fin t, ∑ ks : Fin t → Fin 3 × Fin n × K,
          (keysLaw ks).toReal *
            if (ks r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n, hdist r ks j else 0 := by
      have hpt : ∀ q : idx, Real.sqrt (w q) * (Real.sqrt (w q) * f q) = w q * f q := fun q ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (hw_nn q)]
      simp_rw [hpt]
      dsimp only [idx]
      simp_rw [Fintype.sum_prod_type]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ks _ ↦ ?_
      by_cases h0 : (ks r).1 = 0
      · simp only [w, f, h0, ↓reduceIte, ← Finset.mul_sum, mul_inv]; ring
      · simp only [w, f, h0, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]
    have hW : ∑ q : idx, Real.sqrt (w q) ^ 2 = α := by
      have hsq_w : ∀ q : idx, Real.sqrt (w q) ^ 2 = w q := fun q ↦ Real.sq_sqrt (hw_nn q)
      simp_rw [hsq_w]
      dsimp only [idx]
      simp_rw [Fintype.sum_prod_type]
      dsimp only [w]
      have hinner : ∀ r : Fin t, ∑ ks : Fin t → Fin 3 × Fin n × K, ∑ _j : Fin n,
          (if (ks r).1 = 0 then ((t : ℝ) * (n : ℝ))⁻¹ * (keysLaw ks).toReal else 0) =
          (t : ℝ)⁻¹ * α := fun r ↦ by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hpt : ∀ ks : Fin t → Fin 3 × Fin n × K,
            (n : ℝ) * (if (ks r).1 = 0 then ((t : ℝ) * (n : ℝ))⁻¹ * (keysLaw ks).toReal else 0) =
            (t : ℝ)⁻¹ * (if (ks r).1 = 0 then (keysLaw ks).toReal else 0) := fun ks ↦ by
          by_cases h0 : (ks r).1 = 0
          · simp only [h0, ↓reduceIte, mul_inv]; field_simp [hn_pos.ne']
          · simp [h0]
        simp_rw [hpt, ← Finset.mul_sum, hmode0_mass r]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (show (t : ℝ) ≠ 0 from (Nat.cast_pos.mpr ht).ne'), one_mul]
    have hR : ∑ q : idx, (Real.sqrt (w q) * f q) ^ 2 =
        (t : ℝ)⁻¹ * ∑ r : Fin t, ∑ ks : Fin t → Fin 3 × Fin n × K,
          (keysLaw ks).toReal *
            if (ks r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n, (hdist r ks j) ^ 2 else 0 := by
      have hpt : ∀ q : idx, (Real.sqrt (w q) * f q) ^ 2 = w q * f q ^ 2 := fun q ↦ by
        rw [mul_pow, Real.sq_sqrt (hw_nn q)]
      simp_rw [hpt]
      dsimp only [idx]
      simp_rw [Fintype.sum_prod_type]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ks _ ↦ ?_
      by_cases h0 : (ks r).1 = 0
      · simp only [w, f, h0, ↓reduceIte, ← Finset.mul_sum, mul_inv]; ring
      · simp only [w, f, h0, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]
    rwa [hL, hW, hR] at hcs
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ α * η / 2) havg_hdist 2
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  have hcomb := hsq.trans (mul_le_mul_of_nonneg_left hcs_avg (by norm_num))
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hdiv := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ (t : ℝ) / (2 * α) by positivity)
  have hlhs : (t : ℝ) / (2 * α) * (α * η / 2) ^ 2 = (α * η ^ 2 / 8) * (t : ℝ) := by
    field_simp [hα0.ne']; ring
  have hrhs : (t : ℝ) / (2 * α) * (2 * (α * ((t : ℝ)⁻¹ * ∑ r : Fin t,
      ∑ ks : Fin t → Fin 3 × Fin n × K, (keysLaw ks).toReal *
        if (ks r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n, (hdist r ks j) ^ 2 else 0))) =
      ∑ r : Fin t, ∑ ks : Fin t → Fin 3 × Fin n × K, (keysLaw ks).toReal *
        if (ks r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n, (hdist r ks j) ^ 2 else 0 := by
    field_simp [hα0.ne', ht_pos.ne']
  change (α * η ^ 2 / 8) * (t : ℝ) ≤
    ∑ r : Fin t, ∑ ks : Fin t → Fin 3 × Fin n × K, (keysLaw ks).toReal *
      if (ks r).1 = 0 then (n : ℝ)⁻¹ * ∑ j : Fin n, (hdist r ks j) ^ 2 else 0
  linarith

/-! ### Part 6: Case-1 Sharpness Witness for Corollary 4.8 (`γ = 1 / 2`) -/

/-- **Case-1 sharpness witness for Corollary 4.8 (`main.tex:760`)**:
Corollary 4.8 states "solve a constant fraction of the instances" without specifying `γ > 1 / 2`.
At `γ = 1 / 2`, on balanced tuples where at least half of the `t` instances are `0`-instances,
the `0`-bit constant protocol `Protocol.output (fun _ ↦ false)` solves at least `(1 / 2) * t`
instances deterministically (error `0`). -/
theorem cor_multi_gap_infinity_half_witness {t n s : ℕ} (hs : 2 ≤ s) :
    ∃ p : Protocol (Fin t → Fin n → ℤ) (Fin t → Fin n → ℤ) (Fin t → Bool),
      p.depth = 0 ∧
      ∀ (a b : Fin t → Fin n → ℤ),
        (t : ℝ) / 2 ≤
          ((@Finset.filter _ (fun r : Fin t ↦ GapInfinityZero (a r) (b r))
            (Classical.decPred _) Finset.univ).card : ℝ) →
        (1 / 2 : ℝ) * (t : ℝ) ≤
          ((@Finset.filter _ (fun r : Fin t ↦
            GapInfinityRel s (a r) (b r) (p.run a b r))
            (Classical.decPred _) Finset.univ).card : ℝ) := by
  classical
  refine ⟨Protocol.output (fun _ ↦ false), rfl, fun a b hbal ↦ ?_⟩
  have hsub : (Finset.univ.filter fun r : Fin t ↦ GapInfinityZero (a r) (b r)) ⊆
      (Finset.univ.filter fun r : Fin t ↦ GapInfinityRel s (a r) (b r) false) := by
    intro r hr
    have h0 := (Finset.mem_filter.mp hr).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl, fun ⟨i, hi⟩ ↦ ?_⟩
    exfalso; have := h0 i; omega
  have hcard : ((Finset.univ.filter fun r : Fin t ↦ GapInfinityZero (a r) (b r)).card : ℝ) ≤
      ((Finset.univ.filter fun r : Fin t ↦
        GapInfinityRel s (a r) (b r) ((Protocol.output (fun _ ↦ false)).run a b r)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

end Papers.arxiv_2408_08494
end
