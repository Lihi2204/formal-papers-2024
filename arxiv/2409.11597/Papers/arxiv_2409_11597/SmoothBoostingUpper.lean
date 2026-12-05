module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Alexandre Hayderi, Caleb Koch,
   Li-Yang Tan, "The Sample Complexity of Smooth Boosting and the Tightness of the Hardcore
   Theorem", arXiv:2409.11597, https://arxiv.org/abs/2409.11597. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11597.Concentration
public import Papers.arxiv_2409_11597.Defs
public import Papers.arxiv_2409_11597.SmoothBoostingLower

import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Boosting Upper Bound: Correlation of `G_S` with `F` (Section 8.2.2)

Formalization of Section 8.2.2 of `arXiv:2409.11597` (`BoostingProofs.tex`):
* `marginalProb`, `condMeanSum`, `condMean`: marginal probabilities `D_i(x)` and conditional
  expectations `μ_i(x) = 𝔼_D[F(X) | X^(i) = x]`.
* `claim_weak_correlation_expectation` (`claim:weak-correlation-expectation`):
  `𝔼_S[𝔼_D[F(X) G_S(X)]] ≥ 1 / (128 κ³)`.
* `lem_weak_correlation` (`lem:weak-correlation`): with probability at least
  `1 - exp(-m / (524288 k² κ⁸))` over `S ~ D^m` (`m = 2^n`), `𝔼_D[F(X) G_S(X)] ≥ 1 / (256 κ³)`.

## Main definitions

* `marginalProb`, `condMeanSum`, `condMean`

## Main results

* `claim_weak_correlation_expectation`
* `lem_weak_correlation`
-/

public section

namespace Papers.arxiv_2409_11597

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Marginal probabilities, conditional means, and properties of `trainEst` -/

/-- Any `κ`-smooth distribution on a nonempty finite type satisfies `1 ≤ κ`. -/
theorem one_le_of_isKappaSmooth {α : Type*} [Fintype α] [Nonempty α] {κ : ℝ}
    (D : PMF α) (hD : IsKappaSmooth κ D) : 1 ≤ κ := by
  have h1 : (1 : ℝ) ≤ ∑ _a : α, κ / (Fintype.card α : ℝ) := by
    calc (1 : ℝ) = ∑ a : α, (D a).toReal := (Cslib.Probability.PMF.sum_toReal D).symm
      _ ≤ ∑ _a : α, κ / (Fintype.card α : ℝ) := Finset.sum_le_sum fun a _ => hD a
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hc] at h1
  exact h1

/-- Marginal probability `D_i(x) = Pr_{X ~ D}[X^(i) = x]` (`BoostingProofs.tex`, §8.2.1). -/
@[expose] noncomputable def marginalProb {k n : ℕ} (D : PMF (BitString (k * n)))
    (i : Fin k) (x : BitString n) : ℝ :=
  ∑ X : BitString (k * n), (D X).toReal * if blockOf X i = x then 1 else 0

/-- Sum formula for `marginalProb`. -/
theorem marginalProb_eq_sum {k n : ℕ} (D : PMF (BitString (k * n)))
    (i : Fin k) (x : BitString n) :
    marginalProb D i x =
      ∑ X : BitString (k * n), (D X).toReal * if blockOf X i = x then 1 else 0 := rfl

/-- Unnormalized conditional sum `∑_{X : X^(i) = x} D(X) F(X) = D_i(x) * μ_i(x)`. -/
@[expose] noncomputable def condMeanSum {k n : ℕ} (D : PMF (BitString (k * n)))
    (F : BooleanFunction (k * n)) (i : Fin k) (x : BitString n) : ℝ :=
  ∑ X : BitString (k * n), (D X).toReal * if blockOf X i = x then signVal (F X) else 0

/-- Sum formula for `condMeanSum`. -/
theorem condMeanSum_eq_sum {k n : ℕ} (D : PMF (BitString (k * n)))
    (F : BooleanFunction (k * n)) (i : Fin k) (x : BitString n) :
    condMeanSum D F i x =
      ∑ X : BitString (k * n), (D X).toReal * if blockOf X i = x then signVal (F X) else 0 := rfl

/-- Conditional expectation `μ_i(x) = 𝔼_{X ~ D}[F(X) | X^(i) = x]` (`0` when `D_i(x) = 0`). -/
@[expose] noncomputable def condMean {k n : ℕ} (D : PMF (BitString (k * n)))
    (F : BooleanFunction (k * n)) (i : Fin k) (x : BitString n) : ℝ :=
  if marginalProb D i x = 0 then 0 else condMeanSum D F i x / marginalProb D i x

/-- `marginalProb` is nonnegative. -/
theorem marginalProb_nonneg {k n : ℕ} (D : PMF (BitString (k * n))) (i : Fin k)
    (x : BitString n) : 0 ≤ marginalProb D i x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)

/-- `∑_x D_i(x) = 1`. -/
theorem sum_marginalProb {k n : ℕ} (D : PMF (BitString (k * n))) (i : Fin k) :
    ∑ x : BitString n, marginalProb D i x = 1 := by
  unfold marginalProb
  rw [Finset.sum_comm]
  have h1 : ∀ X : BitString (k * n),
      (∑ x : BitString n, (D X).toReal * if blockOf X i = x then (1 : ℝ) else 0) =
        (D X).toReal := fun X => by
    simp
  simp_rw [h1, Cslib.Probability.PMF.sum_toReal]

/-- `marginalProb D i x ≤ 1`. -/
theorem marginalProb_le_one {k n : ℕ} (D : PMF (BitString (k * n))) (i : Fin k)
    (x : BitString n) : marginalProb D i x ≤ 1 := by
  rw [← sum_marginalProb D i]
  exact Finset.single_le_sum (fun y _ => marginalProb_nonneg D i y) (Finset.mem_univ x)

/-- For a `κ`-smooth distribution `D`, every block marginal satisfies `D_i(x) ≤ κ / 2^n`. -/
theorem marginalProb_le_of_isKappaSmooth {k n : ℕ} {κ : ℝ} (D : PMF (BitString (k * n)))
    (hD : IsKappaSmooth κ D) (i : Fin k) (x : BitString n) :
    marginalProb D i x ≤ κ / (2 : ℝ) ^ n := by
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one (one_le_of_isKappaSmooth D hD)
  have hcard : (Finset.univ.filter fun X : BitString (k * n) => blockOf X i = x).card =
      2 ^ (k * n - n) := by
    let e : BitString (k * n) ≃ (Fin k → BitString n) := (blockEquiv k n).symm
    have hbij : (Finset.univ.filter fun X : BitString (k * n) => blockOf X i = x).card =
        (Finset.univ.filter fun Y : Fin k → BitString n => Y i = x).card := by
      refine Finset.card_bij (fun X _ => e X) ?_ ?_ ?_
      · intro X hX; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢; exact hX
      · intro X₁ _ X₂ _ hEq; exact e.injective hEq
      · intro Y hY
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
        exact ⟨e.symm Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [blockOf_eq, e, hY]⟩,
          by simp⟩
    rw [hbij]
    -- Count `{Y : Fin k → BitString n | Y i = x}` via bijection with `({j // j ≠ i} → BitString
    -- n)`.
    let e2 : {Y : Fin k → BitString n // Y i = x} ≃ ({j : Fin k // j ≠ i} → BitString n) :=
      { toFun := fun Y j => Y.1 j.1
        invFun := fun Z => ⟨fun j => if h : j = i then x else Z ⟨j, h⟩, by simp⟩
        left_inv := fun ⟨Y, hY⟩ => by ext j; by_cases h : j = i <;> simp [h, hY]
        right_inv := fun Z => by ext ⟨j, hj⟩; simp [hj] }
    have hc1 : (Finset.univ.filter fun Y : Fin k → BitString n => Y i = x).card =
        Fintype.card {Y : Fin k → BitString n // Y i = x} := by
      rw [Fintype.card_subtype]
    rw [hc1, Fintype.card_congr e2, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique,
      ← pow_mul]
    have hmul : n * (k - 1) = k * n - n := by
      have hk1 : 1 ≤ k := Fin.pos i
      calc n * (k - 1) = (k - 1) * n := mul_comm _ _
        _ = k * n - 1 * n := Nat.sub_mul k 1 n
        _ = k * n - n := by rw [one_mul]
    rw [hmul]
  have hbound : marginalProb D i x ≤ (κ / (2 : ℝ) ^ (k * n)) * (2 : ℝ) ^ (k * n - n) := by
    unfold marginalProb
    calc ∑ X : BitString (k * n), (D X).toReal * (if blockOf X i = x then (1 : ℝ) else 0)
        ≤ ∑ X : BitString (k * n), (κ / (2 : ℝ) ^ (k * n)) *
            (if blockOf X i = x then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun X _ => ?_
          split_ifs
          · have hX := hD X
            rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
              Nat.cast_ofNat] at hX
            simpa using hX
          · simp
      _ = (κ / (2 : ℝ) ^ (k * n)) *
            ((Finset.univ.filter fun X : BitString (k * n) => blockOf X i = x).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_boole]
      _ = (κ / (2 : ℝ) ^ (k * n)) * (2 : ℝ) ^ (k * n - n) := by
          rw [hcard]; push_cast; rfl
  refine hbound.trans_eq ?_
  have hle : n ≤ k * n := Nat.le_mul_of_pos_left n (Fin.pos i)
  have hpow : (2 : ℝ) ^ (k * n) = (2 : ℝ) ^ (k * n - n) * (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  have h1 : (2 : ℝ) ^ (k * n - n) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

/-- `marginalProb D i x * condMean D F i x = condMeanSum D F i x`. -/
theorem marginalProb_mul_condMean {k n : ℕ} (D : PMF (BitString (k * n)))
    (F : BooleanFunction (k * n)) (i : Fin k) (x : BitString n) :
    marginalProb D i x * condMean D F i x = condMeanSum D F i x := by
  unfold condMean
  split_ifs with h0
  · rw [h0, zero_mul]
    symm
    have hpt : ∀ X : BitString (k * n),
        (D X).toReal * (if blockOf X i = x then signVal (F X) else 0) = 0 := fun X => by
      by_cases hbx : blockOf X i = x
      · have hle : (D X).toReal ≤ marginalProb D i x := by
          have := Finset.single_le_sum (f := fun Y : BitString (k * n) =>
            (D Y).toReal * (if blockOf Y i = x then (1 : ℝ) else 0))
            (fun Y _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
            (Finset.mem_univ X)
          simpa [marginalProb, hbx] using this
        have hDx0 : (D X).toReal = 0 := le_antisymm (h0 ▸ hle) ENNReal.toReal_nonneg
        simp [hDx0]
      · simp [hbx]
    exact Finset.sum_eq_zero fun X _ => hpt X
  · exact mul_div_cancel₀ _ h0

/-- `|condMean D F i x| ≤ 1`. -/
theorem abs_condMean_le_one {k n : ℕ} (D : PMF (BitString (k * n)))
    (F : BooleanFunction (k * n)) (i : Fin k) (x : BitString n) :
    |condMean D F i x| ≤ 1 := by
  unfold condMean
  split_ifs with h0
  · norm_num
  · have hpos : 0 < marginalProb D i x :=
      lt_of_le_of_ne (marginalProb_nonneg D i x) (Ne.symm h0)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    unfold condMeanSum marginalProb
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun X _ => ?_
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    split_ifs <;> simp [abs_signVal]

/-- `∑_x D_i(x) μ_i(x) f_i(x) = 𝔼_D[F(X) f_i(X^(i))]`. -/
theorem sum_marginalProb_mul_condMean_mul_eq_advantage {k n : ℕ}
    (D : PMF (BitString (k * n))) (F : BooleanFunction (k * n)) (i : Fin k)
    (fi : BooleanFunction n) :
    (∑ x : BitString n, marginalProb D i x * condMean D F i x * signVal (fi x)) =
      advantage D F (fun X => fi (blockOf X i)) := by
  simp_rw [marginalProb_mul_condMean]
  unfold condMeanSum; simp only [advantage_eq_pmfExpect, pmfExpect_eq_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  have hpt : (∑ x : BitString n,
      (D X).toReal * (if blockOf X i = x then signVal (F X) else 0) * signVal (fi x)) =
      (D X).toReal * (signVal (fi (blockOf X i)) * signVal (F X)) := by
    rw [Finset.sum_eq_single (blockOf X i)]
    · simp only [↓reduceIte]; ring
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact hpt

/-- `|trainEst S i x| ≤ 1` always. -/
theorem abs_trainEst_le_one {k n m : ℕ} (S : Fin m → BitString (k * n) × Bool)
    (i : Fin k) (x : BitString n) : |trainEst S i x| ≤ 1 := by
  simp only [trainEst_eq_ite]
  split_ifs
  · simp [abs_signVal]
  · norm_num

/-- `trainEst S i x` is always an integer (`-1`, `0`, or `1`). -/
theorem exists_int_trainEst {k n m : ℕ} (S : Fin m → BitString (k * n) × Bool)
    (i : Fin k) (x : BitString n) : ∃ z : ℤ, trainEst S i x = (z : ℝ) := by
  simp only [trainEst_eq_ite]
  split_ifs with h
  · cases (S (Finset.max' _ h)).2
    · exact ⟨1, by simp [signVal]⟩
    · exact ⟨-1, by simp [signVal]⟩
  · exact ⟨0, by simp⟩

/-- `sumEst S X` is always an integer in `[-k, k]`. -/
theorem exists_int_sumEst {k n m : ℕ} (S : Fin m → BitString (k * n) × Bool)
    (X : BitString (k * n)) : ∃ z : ℤ, sumEst S X = (z : ℝ) := by
  simp only [sumEst_eq_sum]
  choose z hz using fun i : Fin k => exists_int_trainEst S i (blockOf X i)
  exact ⟨∑ i : Fin k, z i, by simp [hz]⟩

/-- `|sumEst S X| ≤ k`. -/
theorem abs_sumEst_le {k n m : ℕ} (S : Fin m → BitString (k * n) × Bool)
    (X : BitString (k * n)) : |sumEst S X| ≤ (k : ℝ) := by
  simp only [sumEst_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin k, |trainEst S i (blockOf X i)|
      ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ => abs_trainEst_le_one S i _
    _ = (k : ℝ) := by simp

/-- **Exact expectation of the Figure 1 overwrite estimator**:
`𝔼_{S ~ D^m}[g_{i, S}(x)] = (1 - (1 - D_i(x))^m) * μ_i(x)`. -/
theorem sum_pi_trainEst_eq {k n m : ℕ} (D : PMF (BitString (k * n)))
    (F : BooleanFunction (k * n)) (i : Fin k) (x : BitString n) :
    (∑ S : Fin m → BitString (k * n),
      (Cslib.Probability.PMF.pi (fun _ : Fin m => D) S).toReal *
        trainEst (fun j => (S j, F (S j))) i x) =
    (1 - (1 - marginalProb D i x) ^ m) * condMean D F i x := by
  classical
  set Dm := Cslib.Probability.PMF.pi (fun _ : Fin m => D)
  by_cases hp0 : marginalProb D i x = 0
  · have hcm0 : condMean D F i x = 0 := by simp [condMean, hp0]
    rw [hcm0, mul_zero]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hS : S ∈ Dm.support
    · have hnohit : ∀ j : Fin m, blockOf (S j) i ≠ x := by
        intro j hbx
        have hj := (mem_support_pi_iff _ S).mp hS j
        have hpos : 0 < (D (S j)).toReal :=
          ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hj) (PMF.apply_ne_top D (S j))
        have hle : (D (S j)).toReal ≤ marginalProb D i x := by
          have := Finset.single_le_sum (f := fun Y : BitString (k * n) =>
            (D Y).toReal * (if blockOf Y i = x then (1 : ℝ) else 0))
            (fun Y _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
            (Finset.mem_univ (S j))
          simpa [marginalProb, hbx] using this
        linarith
      have hempty : (Finset.univ.filter fun j : Fin m => blockOf (S j) i = x) = ∅ := by
        ext j; simp [hnohit j]
      simp [trainEst_eq_ite, hempty]
    · rw [PMF.mem_support_iff, not_not] at hS
      simp [hS]
  · -- Partition `trainEst` by the last hitting index `j₀ : Fin m`.
    have hpart (S : Fin m → BitString (k * n)) :
        trainEst (fun j => (S j, F (S j))) i x =
          ∑ j₀ : Fin m,
            if blockOf (S j₀) i = x ∧ ∀ j : Fin m, j₀ < j → blockOf (S j) i ≠ x
            then signVal (F (S j₀)) else 0 := by
      simp only [trainEst_eq_ite]
      set hits := Finset.univ.filter (fun j : Fin m => blockOf (S j) i = x)
      split_ifs with h
      · let jstar := hits.max' h
        rw [Finset.sum_eq_single jstar]
        · have hjstar : blockOf (S jstar) i = x := (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
          have hmax : ∀ j : Fin m, jstar < j → blockOf (S j) i ≠ x := by
            intro j hj hbx
            have hmem : j ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbx⟩
            exact not_le.mpr hj (Finset.le_max' hits j hmem)
          have hboth : blockOf (S jstar) i = x ∧ ∀ j : Fin m, jstar < j → blockOf (S j) i ≠ x :=
            ⟨hjstar, hmax⟩
          exact (ite_eq_left hboth).symm
        · intro j₀ _ hj₀
          have hnot : ¬ (blockOf (S j₀) i = x ∧ ∀ j : Fin m, j₀ < j → blockOf (S j) i ≠ x) := by
            rintro ⟨hbx, hafter⟩
            have hmem : j₀ ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hbx⟩
            have hle : j₀ ≤ jstar := Finset.le_max' hits j₀ hmem
            have hlt : j₀ < jstar := lt_of_le_of_ne hle hj₀
            exact hafter jstar hlt (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
          simp only [hnot, ↓reduceIte]
        · intro hmem; exact absurd (Finset.mem_univ jstar) hmem
      · symm
        refine Finset.sum_eq_zero fun j₀ _ => ?_
        have hnot : ¬ (blockOf (S j₀) i = x ∧ ∀ j : Fin m, j₀ < j → blockOf (S j) i ≠ x) := by
          rintro ⟨hbx, _⟩
          exact h ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hbx⟩⟩
        simp only [hnot, ↓reduceIte]
    simp_rw [hpart, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (j₀ : Fin m) :
        (∑ S : Fin m → BitString (k * n),
          (Dm S).toReal *
            (if blockOf (S j₀) i = x ∧ ∀ j : Fin m, j₀ < j → blockOf (S j) i ≠ x
            then signVal (F (S j₀)) else 0)) =
        condMeanSum D F i x * (1 - marginalProb D i x) ^ (m - 1 - j₀.val) := by
      -- Factor as a product over `j : Fin m`.
      have hfac (S : Fin m → BitString (k * n)) :
          (Dm S).toReal *
            (if blockOf (S j₀) i = x ∧ ∀ j : Fin m, j₀ < j → blockOf (S j) i ≠ x
            then signVal (F (S j₀)) else 0) =
          ∏ j : Fin m,
            (D (S j)).toReal *
              (if j = j₀ then (if blockOf (S j) i = x then signVal (F (S j)) else 0)
              else if j₀ < j then (if blockOf (S j) i ≠ x then 1 else 0)
              else 1) := by
        rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
        congr 1
        by_cases hcond : blockOf (S j₀) i = x ∧ ∀ j : Fin m, j₀ < j → blockOf (S j) i ≠ x
        · rw [ite_eq_left hcond]
          symm
          rw [Finset.prod_eq_single j₀]
          · rw [ite_eq_left rfl, ite_eq_left hcond.1]
          · intro j _ hjj₀
            rw [ite_eq_right hjj₀]
            by_cases hlt : j₀ < j
            · rw [ite_eq_left hlt, ite_eq_left (hcond.2 j hlt)]
            · rw [ite_eq_right hlt]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · rw [ite_eq_right hcond]
          symm
          by_cases hbx : blockOf (S j₀) i = x
          · have hex : ∃ j : Fin m, j₀ < j ∧ blockOf (S j) i = x := by
              by_contra hall
              push Not at hall
              exact hcond ⟨hbx, hall⟩
            obtain ⟨j₁, hj₁, hbx₁⟩ := hex
            refine Finset.prod_eq_zero (Finset.mem_univ j₁) ?_
            simp [ne_of_gt hj₁, hj₁, hbx₁]
          · refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
            simp [hbx]
      simp_rw [hfac]
      rw [← Fintype.prod_sum (fun (j : Fin m) (X : BitString (k * n)) =>
        (D X).toReal *
          (if j = j₀ then (if blockOf X i = x then signVal (F X) else 0)
          else if j₀ < j then (if blockOf X i ≠ x then (1 : ℝ) else 0)
          else 1))]
      have hfactor (j : Fin m) :
          (∑ X : BitString (k * n),
            (D X).toReal *
              (if j = j₀ then (if blockOf X i = x then signVal (F X) else 0)
              else if j₀ < j then (if blockOf X i ≠ x then (1 : ℝ) else 0)
              else 1)) =
          if j = j₀ then condMeanSum D F i x
          else if j₀ < j then 1 - marginalProb D i x
          else 1 := by
        split_ifs with h1 h2
        · rfl
        · unfold marginalProb
          have hsub : ∀ X : BitString (k * n),
              (D X).toReal * (if blockOf X i ≠ x then (1 : ℝ) else 0) =
                (D X).toReal - (D X).toReal * (if blockOf X i = x then 1 else 0) := fun X => by
            by_cases h : blockOf X i = x <;> simp [h]
          simp_rw [hsub, Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal]
        · simp [Cslib.Probability.PMF.sum_toReal]
      simp_rw [hfactor]
      -- Compute the product over `j : Fin m`.
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      simp only [↓reduceIte]
      congr 1
      have hrest :
          (∏ j ∈ Finset.univ.erase j₀,
            if j = j₀ then condMeanSum D F i x
            else if j₀ < j then 1 - marginalProb D i x else 1) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin m => j₀ < j), (1 - marginalProb D i x) := by
        have hsub : Finset.univ.filter (fun j : Fin m => j₀ < j) ⊆ Finset.univ.erase j₀ := by
          intro j hj
          exact Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_filter.mp hj).2, Finset.mem_univ j⟩
        rw [← Finset.prod_subset hsub]
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hlt := (Finset.mem_filter.mp hj).2
          simp [ne_of_gt hlt, hlt]
        · intro j hj hnot
          have hne := (Finset.mem_erase.mp hj).1
          have hnlt : ¬ j₀ < j := fun hlt => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
          simp [hne, hnlt]
      rw [hrest, Finset.prod_const]
      congr 1
      have hcard : (Finset.univ.filter fun j : Fin m => j₀ < j).card = m - 1 - j₀.val := by
        have hbij : (Finset.univ.filter fun j : Fin m => j₀ < j).card =
            (Finset.Ioo j₀.val m).card := by
          refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
          · intro j₁ _ j₂ _ hEq; exact Fin.ext hEq
          · intro r hr
            have ⟨h1, h2⟩ := Finset.mem_Ioo.mp hr
            exact ⟨⟨r, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
        rw [hbij, Nat.card_Ioo]
        omega
      exact hcard
    simp_rw [hterm, ← Finset.mul_sum]
    have hgeom :
        (∑ j₀ : Fin m, (1 - marginalProb D i x) ^ (m - 1 - j₀.val)) =
          ∑ r ∈ Finset.range m, (1 - marginalProb D i x) ^ r := by
      refine Finset.sum_bij (fun j₀ _ => m - 1 - j₀.val) ?_ ?_ ?_ ?_
      · intro j₀ _; rw [Finset.mem_range]; omega
      · intro j₁ _ j₂ _ hEq; exact Fin.ext (by omega)
      · intro r hr
        rw [Finset.mem_range] at hr
        exact ⟨⟨m - 1 - r, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro _ _; rfl
    rw [hgeom, ← marginalProb_mul_condMean]
    have hmul_geom :
        marginalProb D i x * ∑ r ∈ Finset.range m, (1 - marginalProb D i x) ^ r =
          1 - (1 - marginalProb D i x) ^ m := by
      have h := geom_sum_mul (1 - marginalProb D i x) m
      linarith
    rw [mul_comm (marginalProb D i x) (condMean D F i x), mul_assoc, hmul_geom, mul_comm]

/-- Exact formula for `𝔼_D[F(X) G_S(X)]` (`BoostingProofs.tex`, eq. `eq:def-correlation`). -/
theorem expect_signVal_mul_sumEst_eq {k n m : ℕ} (D : PMF (BitString (k * n)))
    (F : BooleanFunction (k * n)) (S : Fin m → BitString (k * n) × Bool) :
    pmfExpect D (fun X => signVal (F X) * sumEst S X) =
      ∑ i : Fin k, ∑ x : BitString n, marginalProb D i x * condMean D F i x * trainEst S i x := by
  simp only [pmfExpect_eq_sum, sumEst_eq_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [marginalProb_mul_condMean]
  unfold condMeanSum
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_eq_single (blockOf X i)]
  · simp only [↓reduceIte]; ring
  · intro x _ hx; simp [hx.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact formula for `𝔼_D[G_S(X)]`. -/
theorem expect_sumEst_eq {k n m : ℕ} (D : PMF (BitString (k * n)))
    (S : Fin m → BitString (k * n) × Bool) :
    pmfExpect D (fun X => sumEst S X) =
      ∑ i : Fin k, ∑ x : BitString n, marginalProb D i x * trainEst S i x := by
  simp only [pmfExpect_eq_sum, sumEst_eq_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold marginalProb
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_eq_single (blockOf X i)]
  · simp only [↓reduceIte, mul_one]
  · intro x _ hx; simp [hx.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Changing one sample in `S` changes `trainEst S i` on at most the two block values of the
changed sample. -/
theorem trainEst_eq_of_update_ne {k n m : ℕ} (S : Fin m → BitString (k * n) × Bool)
    (j₀ : Fin m) (v : BitString (k * n) × Bool) (i : Fin k) (x : BitString n)
    (h1 : blockOf (S j₀).1 i ≠ x) (h2 : blockOf v.1 i ≠ x) :
    trainEst (Function.update S j₀ v) i x = trainEst S i x := by
  simp only [trainEst_eq_ite]
  have hfilt :
      (Finset.univ.filter fun j : Fin m => blockOf ((Function.update S j₀ v) j).1 i = x) =
        Finset.univ.filter fun j : Fin m => blockOf (S j).1 i = x := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j = j₀
    · subst hj; simp [Function.update_self, h1, h2]
    · simp [Function.update_of_ne hj]
  simp only [hfilt]
  split_ifs with h
  · have hne : (Finset.univ.filter fun j : Fin m => blockOf (S j).1 i = x).max' h ≠ j₀ := by
      intro heq
      have hmem := (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
      rw [heq] at hmem
      exact h1 hmem
    rw [Function.update_of_ne hne]
  · rfl

/-- Bounded-differences constant `4 * k * κ / 2^n` for `S ↦ 𝔼_D[F(X) G_S(X)]`. -/
theorem hasBoundedDifferences_expect_corr {k n m : ℕ} {κ : ℝ} (D : PMF (BitString (k * n)))
    (hD : IsKappaSmooth κ D) (F : BooleanFunction (k * n)) :
    HasBoundedDifferences
      (fun S : Fin m → BitString (k * n) =>
        pmfExpect D (fun X => signVal (F X) * sumEst (fun j => (S j, F (S j))) X))
      (fun _ => 4 * (k : ℝ) * κ / (2 : ℝ) ^ n) := by
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one (one_le_of_isKappaSmooth D hD)
  intro S j₀ v
  simp only [expect_signVal_mul_sumEst_eq]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcoord (i : Fin k) :
      |∑ x : BitString n, marginalProb D i x * condMean D F i x *
          trainEst (fun j => (Function.update S j₀ v j, F (Function.update S j₀ v j))) i x -
        ∑ x : BitString n, marginalProb D i x * condMean D F i x *
          trainEst (fun j => (S j, F (S j))) i x| ≤
      4 * κ / (2 : ℝ) ^ n := by
    rw [← Finset.sum_sub_distrib]
    let B : Finset (BitString n) := {blockOf (S j₀) i, blockOf v i}
    have hzero : ∀ x : BitString n, x ∉ B →
        marginalProb D i x * condMean D F i x *
          trainEst (fun j => (Function.update S j₀ v j, F (Function.update S j₀ v j))) i x -
        marginalProb D i x * condMean D F i x *
          trainEst (fun j => (S j, F (S j))) i x = 0 := by
      intro x hx
      have hx1 : blockOf (S j₀) i ≠ x := by
        intro h; exact hx (Finset.mem_insert.mpr (Or.inl h.symm))
      have hx2 : blockOf v i ≠ x := by
        intro h; exact hx (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h.symm)))
      have heq : (fun j : Fin m => (Function.update S j₀ v j, F (Function.update S j₀ v j))) =
          Function.update (fun j : Fin m => (S j, F (S j))) j₀ (v, F v) := by
        funext j
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      rw [heq, trainEst_eq_of_update_ne _ j₀ (v, F v) i x hx1 hx2, sub_self]
    rw [← Finset.sum_subset (Finset.subset_univ B) (fun x _ hx => hzero x hx)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt (x : BitString n) :
        |marginalProb D i x * condMean D F i x *
          trainEst (fun j => (Function.update S j₀ v j, F (Function.update S j₀ v j))) i x -
        marginalProb D i x * condMean D F i x *
          trainEst (fun j => (S j, F (S j))) i x| ≤
        2 * κ / (2 : ℝ) ^ n := by
      have hfactor :
          marginalProb D i x * condMean D F i x *
            trainEst (fun j => (Function.update S j₀ v j, F (Function.update S j₀ v j))) i x -
          marginalProb D i x * condMean D F i x *
            trainEst (fun j => (S j, F (S j))) i x =
          marginalProb D i x * (condMean D F i x *
            (trainEst (fun j => (Function.update S j₀ v j, F (Function.update S j₀ v j))) i x -
              trainEst (fun j => (S j, F (S j))) i x)) := by ring
      rw [hfactor, abs_mul, abs_mul, abs_of_nonneg (marginalProb_nonneg D i x)]
      have h1 := marginalProb_le_of_isKappaSmooth D hD i x
      have h2 := abs_condMean_le_one D F i x
      have h3 : |trainEst (fun j => (Function.update S j₀ v j, F (Function.update S j₀ v j))) i x -
          trainEst (fun j => (S j, F (S j))) i x| ≤ 2 := by
        refine (abs_sub _ _).trans ?_
        linarith [abs_trainEst_le_one
          (fun j => (Function.update S j₀ v j, F (Function.update S j₀ v j))) i x,
          abs_trainEst_le_one (fun j => (S j, F (S j))) i x]
      have h23 : |condMean D F i x| * |trainEst (fun j => (Function.update S j₀ v j,
          F (Function.update S j₀ v j))) i x - trainEst (fun j => (S j, F (S j))) i x| ≤ 2 := by
        nlinarith [abs_nonneg (condMean D F i x)]
      have : marginalProb D i x * (|condMean D F i x| *
          |trainEst (fun j => (Function.update S j₀ v j, F (Function.update S j₀ v j))) i x -
            trainEst (fun j => (S j, F (S j))) i x|) ≤ (κ / (2 : ℝ) ^ n) * 2 :=
        mul_le_mul h1 h23 (by positivity) (by positivity)
      exact this.trans_eq (by ring)
    calc ∑ x ∈ B, _ ≤ ∑ _x ∈ B, (2 * κ / (2 : ℝ) ^ n) := Finset.sum_le_sum fun x _ => hpt x
      _ = (B.card : ℝ) * (2 * κ / (2 : ℝ) ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (2 * κ / (2 : ℝ) ^ n) := by
          have hB : (B.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
          exact mul_le_mul_of_nonneg_right hB (by positivity)
      _ = 4 * κ / (2 : ℝ) ^ n := by ring
  calc ∑ i : Fin k, _ ≤ ∑ _i : Fin k, (4 * κ / (2 : ℝ) ^ n) :=
        Finset.sum_le_sum fun i _ => hcoord i
    _ = 4 * (k : ℝ) * κ / (2 : ℝ) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Bounded-differences constant `4 * k * κ / 2^n` for `S ↦ 𝔼_D[G_S(X)]`. -/
theorem hasBoundedDifferences_expect_sumEst {k n m : ℕ} {κ : ℝ} (D : PMF (BitString (k * n)))
    (hD : IsKappaSmooth κ D) (F : BooleanFunction (k * n)) :
    HasBoundedDifferences
      (fun S : Fin m → BitString (k * n) =>
        pmfExpect D (fun X => sumEst (fun j => (S j, F (S j))) X))
      (fun _ => 4 * (k : ℝ) * κ / (2 : ℝ) ^ n) := by
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one (one_le_of_isKappaSmooth D hD)
  intro S j₀ v
  simp only [expect_sumEst_eq]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcoord (i : Fin k) :
      |∑ x : BitString n, marginalProb D i x *
          trainEst (fun j => (Function.update S j₀ v j, F (Function.update S j₀ v j))) i x -
        ∑ x : BitString n, marginalProb D i x *
          trainEst (fun j => (S j, F (S j))) i x| ≤
      4 * κ / (2 : ℝ) ^ n := by
    rw [← Finset.sum_sub_distrib]
    let B : Finset (BitString n) := {blockOf (S j₀) i, blockOf v i}
    have hzero : ∀ x : BitString n, x ∉ B →
        marginalProb D i x *
          trainEst (fun j => (Function.update S j₀ v j, F (Function.update S j₀ v j))) i x -
        marginalProb D i x *
          trainEst (fun j => (S j, F (S j))) i x = 0 := by
      intro x hx
      have hx1 : blockOf (S j₀) i ≠ x := by
        intro h; exact hx (Finset.mem_insert.mpr (Or.inl h.symm))
      have hx2 : blockOf v i ≠ x := by
        intro h; exact hx (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h.symm)))
      have heq : (fun j : Fin m => (Function.update S j₀ v j, F (Function.update S j₀ v j))) =
          Function.update (fun j : Fin m => (S j, F (S j))) j₀ (v, F v) := by
        funext j
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      rw [heq, trainEst_eq_of_update_ne _ j₀ (v, F v) i x hx1 hx2, sub_self]
    rw [← Finset.sum_subset (Finset.subset_univ B) (fun x _ hx => hzero x hx)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt (x : BitString n) :
        |marginalProb D i x *
          trainEst (fun j => (Function.update S j₀ v j, F (Function.update S j₀ v j))) i x -
        marginalProb D i x *
          trainEst (fun j => (S j, F (S j))) i x| ≤
        2 * κ / (2 : ℝ) ^ n := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (marginalProb_nonneg D i x)]
      have h1 := marginalProb_le_of_isKappaSmooth D hD i x
      have h3 : |trainEst (fun j => (Function.update S j₀ v j, F (Function.update S j₀ v j))) i x -
          trainEst (fun j => (S j, F (S j))) i x| ≤ 2 := by
        refine (abs_sub _ _).trans ?_
        linarith [abs_trainEst_le_one
          (fun j => (Function.update S j₀ v j, F (Function.update S j₀ v j))) i x,
          abs_trainEst_le_one (fun j => (S j, F (S j))) i x]
      have : marginalProb D i x *
          |trainEst (fun j => (Function.update S j₀ v j, F (Function.update S j₀ v j))) i x -
            trainEst (fun j => (S j, F (S j))) i x| ≤ (κ / (2 : ℝ) ^ n) * 2 :=
        mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
      exact this.trans_eq (by ring)
    calc ∑ x ∈ B, _ ≤ ∑ _x ∈ B, (2 * κ / (2 : ℝ) ^ n) := Finset.sum_le_sum fun x _ => hpt x
      _ = (B.card : ℝ) * (2 * κ / (2 : ℝ) ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (2 * κ / (2 : ℝ) ^ n) := by
          have hB : (B.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
          exact mul_le_mul_of_nonneg_right hB (by positivity)
      _ = 4 * κ / (2 : ℝ) ^ n := by ring
  calc ∑ i : Fin k, _ ≤ ∑ _i : Fin k, (4 * κ / (2 : ℝ) ^ n) :=
        Finset.sum_le_sum fun i _ => hcoord i
    _ = 4 * (k : ℝ) * κ / (2 : ℝ) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ### Section 8.2.2: `G_S` is well correlated with `F` -/

/-- **Claim 8.7 (`claim:weak-correlation-expectation`)**: for `m = 2^n`, `k ≥ 1`, `n ≥ 1`,
`F = Lift_n(Maj_k)(f)` with balanced `f_i`, and `κ`-smooth `D` satisfying
`Odd k ∨ 2 * κ ≤ √(k + 1)`, `𝔼_{S ~ D^m}[𝔼_D[F(X) G_S(X)]] ≥ 1 / (128 * κ³)`. -/
theorem claim_weak_correlation_expectation {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (f : Fin k → BooleanFunction n) (hf : ∀ i, IsBalanced (f i))
    {κ : ℝ} (D : PMF (BitString (k * n))) (hD : IsKappaSmooth κ D)
    (hnd : Odd k ∨ 2 * κ ≤ Real.sqrt (k + 1)) :
    let m := 2 ^ n
    let F := liftedFun (majFun k) f
    1 / (128 * κ ^ 3) ≤
      pmfExpect (Cslib.Probability.PMF.pi (fun _ : Fin m => D))
        (fun S => pmfExpect D (fun X => signVal (F X) * sumEst (fun j => (S j, F (S j))) X)) := by
  intro m F
  have hκ1 : 1 ≤ κ := one_le_of_isKappaSmooth D hD
  have hκ0 : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  set Dm := Cslib.Probability.PMF.pi (fun _ : Fin m => D)
  have hexp_eq :
      pmfExpect Dm
        (fun S => pmfExpect D (fun X => signVal (F X) * sumEst (fun j => (S j, F (S j))) X)) =
      ∑ i : Fin k, ∑ x : BitString n,
        marginalProb D i x * (1 - (1 - marginalProb D i x) ^ m) * condMean D F i x ^ 2 := by
    simp_rw [expect_signVal_mul_sumEst_eq]
    simp only [pmfExpect_eq_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hpull :
        (∑ S : Fin m → BitString (k * n),
          (Dm S).toReal * (marginalProb D i x * condMean D F i x *
            trainEst (fun j => (S j, F (S j))) i x)) =
        marginalProb D i x * condMean D F i x *
          ∑ S : Fin m → BitString (k * n),
            (Dm S).toReal * trainEst (fun j => (S j, F (S j))) i x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hpull, sum_pi_trainEst_eq]
    ring
  rw [hexp_eq]
  -- Apply `fact_bin_large` and `marginalProb D i x ≤ κ / m`.
  have hstep1 :
      ((m : ℝ) / (1 + κ)) *
        ∑ i : Fin k, ∑ x : BitString n,
          (signVal (f i x) * marginalProb D i x * condMean D F i x) ^ 2 ≤
      ∑ i : Fin k, ∑ x : BitString n,
        marginalProb D i x * (1 - (1 - marginalProb D i x) ^ m) * condMean D F i x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hmp0 : 0 ≤ marginalProb D i x := marginalProb_nonneg D i x
    have hmp1 : marginalProb D i x ≤ 1 := marginalProb_le_one D i x
    have hq := fact_bin_large m hmp0 hmp1
    have hmp_sm : (m : ℝ) * marginalProb D i x ≤ κ := by
      have hle := marginalProb_le_of_isKappaSmooth D hD i x
      have hm_eq : (m : ℝ) = (2 : ℝ) ^ n := by dsimp [m]; norm_cast
      rw [hm_eq]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have := mul_le_mul_of_nonneg_left hle h2pos.le
      rwa [mul_div_cancel₀ _ h2pos.ne'] at this
    have hq' : (m : ℝ) * marginalProb D i x / (1 + κ) ≤ 1 - (1 - marginalProb D i x) ^ m := by
      refine le_trans ?_ hq
      rw [add_comm (1 : ℝ) κ]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hsq_f : signVal (f i x) ^ 2 = 1 := by rw [sq, signVal_mul_self]
    have hterm :
        ((m : ℝ) / (1 + κ)) * (signVal (f i x) * marginalProb D i x * condMean D F i x) ^ 2 =
          marginalProb D i x * ((m : ℝ) * marginalProb D i x / (1 + κ)) * condMean D F i x ^ 2 := by
      rw [mul_pow, mul_pow, hsq_f]; ring
    rw [hterm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq' hmp0) (sq_nonneg _)
  -- Cauchy-Schwarz over `x : BitString n` (cardinality `m = 2^n`).
  have hcs_x : ∀ i : Fin k,
      (∑ x : BitString n, marginalProb D i x * condMean D F i x * signVal (f i x)) ^ 2 ≤
        (m : ℝ) * ∑ x : BitString n,
          (signVal (f i x) * marginalProb D i x * condMean D F i x) ^ 2 := by
    intro i
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (BitString n)))
      (f := fun x : BitString n => signVal (f i x) * marginalProb D i x * condMean D F i x)
    have hcard : ((Finset.univ : Finset (BitString n)).card : ℝ) = (m : ℝ) := by
      simp [m, Fintype.card_bool, Fintype.card_fin]
    rw [hcard] at h
    refine le_trans ?_ h
    refine le_of_eq (congrArg (· ^ 2) (Finset.sum_congr rfl fun x _ => by ring))
  have hstep2 :
      (1 / (1 + κ)) * ∑ i : Fin k, (advantage D F (fun X => f i (blockOf X i))) ^ 2 ≤
      ((m : ℝ) / (1 + κ)) *
        ∑ i : Fin k, ∑ x : BitString n,
          (signVal (f i x) * marginalProb D i x * condMean D F i x) ^ 2 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sum_marginalProb_mul_condMean_mul_eq_advantage]
    have := mul_le_mul_of_nonneg_left (hcs_x i) (show (0 : ℝ) ≤ 1 / (1 + κ) by positivity)
    calc (1 / (1 + κ)) *
          (∑ x : BitString n, marginalProb D i x * condMean D F i x * signVal (f i x)) ^ 2
        ≤ (1 / (1 + κ)) * ((m : ℝ) * ∑ x : BitString n,
            (signVal (f i x) * marginalProb D i x * condMean D F i x) ^ 2) := this
      _ = ((m : ℝ) / (1 + κ)) * ∑ x : BitString n,
            (signVal (f i x) * marginalProb D i x * condMean D F i x) ^ 2 := by ring
  -- Cauchy-Schwarz over `i : Fin k` + `cor_many_f_correlated`.
  have hcs_i :
      (∑ i : Fin k, advantage D F (fun X => f i (blockOf X i))) ^ 2 ≤
        (k : ℝ) * ∑ i : Fin k, (advantage D F (fun X => f i (blockOf X i))) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
      (f := fun i : Fin k => advantage D F (fun X => f i (blockOf X i)))
    simpa using h
  have hcor := cor_many_f_correlated hk hn f hf D hD hnd
  have hcor_sq : (Real.sqrt k / (8 * κ)) ^ 2 ≤
      (∑ i : Fin k, advantage D F (fun X => f i (blockOf X i))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcor 2
  have hstep3 :
      1 / (128 * κ ^ 3) ≤
        (1 / (1 + κ)) * ∑ i : Fin k, (advantage D F (fun X => f i (blockOf X i))) ^ 2 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hsq_k : (Real.sqrt k / (8 * κ)) ^ 2 = (k : ℝ) / (64 * κ ^ 2) := by
      rw [div_pow, Real.sq_sqrt hk_pos.le]; ring
    rw [hsq_k] at hcor_sq
    have hsum_ge : 1 / (64 * κ ^ 2) ≤
        ∑ i : Fin k, (advantage D F (fun X => f i (blockOf X i))) ^ 2 := by
      have h1 : (k : ℝ) * (1 / (64 * κ ^ 2)) ≤
          (k : ℝ) * ∑ i : Fin k, (advantage D F (fun X => f i (blockOf X i))) ^ 2 := by
        calc (k : ℝ) * (1 / (64 * κ ^ 2)) = (k : ℝ) / (64 * κ ^ 2) := by ring
          _ ≤ (∑ i : Fin k, advantage D F (fun X => f i (blockOf X i))) ^ 2 := hcor_sq
          _ ≤ (k : ℝ) * ∑ i : Fin k, (advantage D F (fun X => f i (blockOf X i))) ^ 2 := hcs_i
      exact le_of_mul_le_mul_left h1 hk_pos
    have h1κ : 1 / (2 * κ) ≤ 1 / (1 + κ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    calc 1 / (128 * κ ^ 3) = (1 / (2 * κ)) * (1 / (64 * κ ^ 2)) := by ring
      _ ≤ (1 / (1 + κ)) * ∑ i : Fin k, (advantage D F (fun X => f i (blockOf X i))) ^ 2 :=
          mul_le_mul h1κ hsum_ge (by positivity) (by positivity)
  linarith

/-- **Lemma 8.6 (`lem:weak-correlation`)**: for `m = 2^n`, `k ≥ 1`, `n ≥ 1`, `F = Lift_n(Maj_k)(f)`
with balanced `f_i`, and `κ`-smooth `D` satisfying `Odd k ∨ 2 * κ ≤ √(k + 1)`, with probability at
least `1 - exp(-m / (524288 * k² * κ⁸))` over `S ~ D^m`,
`𝔼_D[F(X) G_S(X)] ≥ 1 / (256 * κ³)`. -/
theorem lem_weak_correlation {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (f : Fin k → BooleanFunction n) (hf : ∀ i, IsBalanced (f i))
    {κ : ℝ} (D : PMF (BitString (k * n))) (hD : IsKappaSmooth κ D)
    (hnd : Odd k ∨ 2 * κ ≤ Real.sqrt (k + 1)) :
    let m := 2 ^ n
    let F := liftedFun (majFun k) f
    ((Cslib.Probability.PMF.pi (fun _ : Fin m => D)).toOuterMeasure
      {S | pmfExpect D (fun X => signVal (F X) * sumEst (fun j => (S j, F (S j))) X) <
        1 / (256 * κ ^ 3)}).toReal ≤
      Real.exp (-(m : ℝ) / (524288 * (k : ℝ) ^ 2 * κ ^ 8)) := by
  intro m F
  have hκ0 : 0 < κ := lt_of_lt_of_le zero_lt_one (one_le_of_isKappaSmooth D hD)
  set Dm := Cslib.Probability.PMF.pi (fun _ : Fin m => D)
  set Φ : (Fin m → BitString (k * n)) → ℝ :=
    fun S => pmfExpect D (fun X => signVal (F X) * sumEst (fun j => (S j, F (S j))) X)
  have hmean := claim_weak_correlation_expectation hk hn f hf D hD hnd
  have hmean' : 1 / (128 * κ ^ 3) ≤ pmfExpect Dm Φ := hmean
  have hbd := hasBoundedDifferences_expect_corr (m := m) D hD F
  have hsub : {S | Φ S < 1 / (256 * κ ^ 3)} ⊆
      {S | Φ S ≤ pmfExpect Dm Φ - 1 / (256 * κ ^ 3)} := by
    intro S hS
    simp only [Set.mem_ofPred_eq] at hS ⊢
    have h2 : 1 / (128 * κ ^ 3) = 2 * (1 / (256 * κ ^ 3)) := by ring
    linarith
  have htail := hbd.pi_le_mean_sub (fun _ : Fin m => D) (ε := 1 / (256 * κ ^ 3)) (by positivity)
  have hmono : (Dm.toOuterMeasure {S | Φ S < 1 / (256 * κ ^ 3)}).toReal ≤
      (Dm.toOuterMeasure {S | Φ S ≤ pmfExpect Dm Φ - 1 / (256 * κ ^ 3)}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Dm.toOuterMeasure.mono hsub)
  refine hmono.trans (htail.trans ?_)
  refine Real.exp_le_exp.mpr ?_
  have hm_eq : (m : ℝ) = (2 : ℝ) ^ n := by dsimp [m]; norm_cast
  have hsum : (∑ _j : Fin m, (4 * (k : ℝ) * κ / (2 : ℝ) ^ n) ^ 2) =
      16 * (k : ℝ) ^ 2 * κ ^ 2 / (m : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hm_eq]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    field_simp; ring
  rw [hsum]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hdenom_pos : 0 < 16 * (k : ℝ) ^ 2 * κ ^ 2 / (m : ℝ) := by positivity
  have hEq :
      -2 * (1 / (256 * κ ^ 3)) ^ 2 / (16 * (k : ℝ) ^ 2 * κ ^ 2 / (m : ℝ)) =
        -(m : ℝ) / (524288 * (k : ℝ) ^ 2 * κ ^ 8) := by
    field_simp; ring
  rw [hEq]


end Papers.arxiv_2409_11597
