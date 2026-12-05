module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dror Baron, Hrushikesh Pramod Patil,
   Huiyang Zhou, "Maximum Likelihood Quantum Error Mitigation for Algorithms with a Single
   Correct Output", arXiv:2402.11830 (v1), https://arxiv.org/abs/2402.11830, DOI:
   https://doi.org/10.1109/QCE60285.2024.00024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2402_11830.Defs
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Shot-Complexity Bounds for Qubit-wise Majority Vote

Shot-complexity analysis for Baron, Patil, and Zhou,
*Maximum Likelihood Quantum Error Mitigation for Algorithms with a Single Correct Output*
(`arXiv:2402.11830v1`), Sections III.B and IV.B.

All theorems are proved under standard Lean axioms using the canonical discrete channel definitions
from `Papers.«arxiv-2402.11830».Defs` and the Stirling–Binet bounds from
`PaperLib.Analysis.SpecialFunctions.StirlingBinet`.

## Main declarations

- `qmvSingleBitErrorProb`, `qmvErrorProb`, `binomTerm`: single-qubit and multi-qubit QMV error
  probabilities and binomial probability terms.
- `qmvSingleBitErrorProb_false_even`, `qmvSingleBitErrorProb_true_even`,
  `qmvSingleBitErrorProb_true_eq_sub_even`, `erratum_type2_ne_type1_counterexample`,
  `qmvSingleBitErrorProb_true_eq_false_odd`: exact binomial-tail formulas for even and odd shot
  counts, including the even-`S` tie-breaking asymmetry counterexample and sharp repair.
- `binomTerm_ratio`, `binomTerm_ratio_le_first`, `binomTerm_le_central_mul_pow`,
  `qmvSingleBitErrorProb_lt_central_mul`: consecutive-term ratio monotonicity and geometric-series
  upper bound.
- `centralBinom_lt_stirling`, `centralBinom_stirling_asymptotic`,
  `qmvSingleBitErrorProb_lt_stirling_bound`: non-asymptotic and asymptotic Stirling bounds for the
  central binomial coefficient and single-qubit error probability.
- `four_mul_one_sub_mul_eq`, `stirling_poly_factor_eq`,
  `qmvSingleBitErrorProb_lt_exp_bound`, `qmvSingleBitErrorProb_lt_log_bound`,
  `qmvErrorProb_le_sum_singleBit`, `qmvErrorProb_lt_inv_sqrt_log`: parametrization identities and
  logarithmic shot-complexity bounds `S ≥ (1/2) ln(n) / ε²` with union bound over `n` qubits.
- `prob_observe_true_single_shot`, `prob_observe_true_in_shots`,
  `prob_observe_true_in_shots_eq`, `prob_observe_true_in_shots_le`,
  `shots_lower_bound_of_observe_prob`: exponential shot lower bound for methods requiring direct
  observation of the ground-truth bitstring.
-/

public section

namespace Papers.arxiv_2402_11830

open scoped BigOperators Asymptotics
open InformationTheory

/-! ### Section 1: Exact QMV Error Probabilities and Binomial-Tail Formulas -/

/-- Single-qubit QMV error probability `Pr(QMV(v) ≠ b | b, S, p)` under `S` i.i.d. uses of the
binary symmetric channel with flip probability `p`. -/
noncomputable def qmvSingleBitErrorProb (b : Bool) (S : ℕ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  ∑ v : Fin S → Bool,
    if qmvBit v ≠ b then
      (iidShotsChannel S (binarySymmetricChannel p hp0 hp1) b v).toReal
    else 0

/-- Unfolding lemma for `qmvSingleBitErrorProb`. -/
lemma qmvSingleBitErrorProb_def (b : Bool) (S : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    qmvSingleBitErrorProb b S p hp0 hp1 =
      ∑ v : Fin S → Bool,
        if qmvBit v ≠ b then
          (iidShotsChannel S (binarySymmetricChannel p hp0 hp1) b v).toReal
        else 0 := by
  rfl

/-- `qmvSingleBitErrorProb` is nonnegative. -/
theorem qmvSingleBitErrorProb_nonneg (b : Bool) (S : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ qmvSingleBitErrorProb b S p hp0 hp1 := by
  rw [qmvSingleBitErrorProb_def]
  refine Finset.sum_nonneg fun v _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Multi-qubit QMV error probability `Pr(qmv(Y) ≠ x₀ | x₀, S, p)` under `S` i.i.d. shots of the
`n`-qubit symmetric bit-flip channel. -/
noncomputable def qmvErrorProb (n S : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x₀ : Fin n → Bool) : ℝ :=
  ∑ Y : Fin S → Fin n → Bool,
    if qmv Y ≠ x₀ then
      (iidShotsChannel S (symQubitChannel n p hp0 hp1) x₀ Y).toReal
    else 0

/-- Unfolding lemma for `qmvErrorProb`. -/
lemma qmvErrorProb_def (n S : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x₀ : Fin n → Bool) :
    qmvErrorProb n S p hp0 hp1 x₀ =
      ∑ Y : Fin S → Fin n → Bool,
        if qmv Y ≠ x₀ then
          (iidShotsChannel S (symQubitChannel n p hp0 hp1) x₀ Y).toReal
        else 0 := by
  rfl

/-- `qmvErrorProb` is nonnegative. -/
theorem qmvErrorProb_nonneg (n S : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x₀ : Fin n → Bool) :
    0 ≤ qmvErrorProb n S p hp0 hp1 x₀ := by
  rw [qmvErrorProb_def]
  refine Finset.sum_nonneg fun Y _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Binomial probability mass `f(a) = C(S, a) (1 - p)^a p^(S - a)` of observing `a` unflipped
bits among `S` independent binary symmetric channel uses. -/
def binomTerm (S : ℕ) (p : ℝ) (a : ℕ) : ℝ :=
  (Nat.choose S a : ℝ) * (1 - p) ^ a * p ^ (S - a)

/-- Unfolding lemma for `binomTerm`. -/
lemma binomTerm_def (S : ℕ) (p : ℝ) (a : ℕ) :
    binomTerm S p a = (Nat.choose S a : ℝ) * (1 - p) ^ a * p ^ (S - a) := by
  rfl

/-- `binomTerm S p a` is nonnegative for `0 ≤ p ≤ 1`. -/
theorem binomTerm_nonneg {S a : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomTerm S p a := by
  rw [binomTerm_def]
  have h1p : 0 ≤ 1 - p := by linarith
  positivity

/-- `binomTerm S p a` is strictly positive for `a ≤ S` and `0 < p < 1`. -/
theorem binomTerm_pos {S a : ℕ} {p : ℝ} (ha : a ≤ S) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < binomTerm S p a := by
  rw [binomTerm_def]
  have hc : (0 : ℝ) < (Nat.choose S a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ha)
  have h1p : 0 < 1 - p := by linarith
  positivity

/-- Number of coordinates in `v` matching a target bit `b`. -/
private def matchCard {S : ℕ} (b : Bool) (v : Fin S → Bool) : ℕ :=
  (Finset.univ.filter fun s : Fin S ↦ v s = b).card

private lemma matchCard_le {S : ℕ} (b : Bool) (v : Fin S → Bool) :
    matchCard b v ≤ S := by
  unfold matchCard
  calc (Finset.univ.filter fun s : Fin S ↦ v s = b).card
      ≤ (Finset.univ : Finset (Fin S)).card := Finset.card_filter_le _ _
    _ = S := Fintype.card_fin S

private lemma matchCard_add_not {S : ℕ} (b : Bool) (v : Fin S → Bool) :
    matchCard b v + matchCard (!b) v = S := by
  unfold matchCard
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin S)))
    (p := fun s ↦ v s = b)
  have hnot : (Finset.univ.filter fun s : Fin S ↦ ¬ v s = b) =
      (Finset.univ.filter fun s : Fin S ↦ v s = !b) := by
    ext s
    cases b <;> cases v s <;> simp
  rw [hnot, Finset.card_univ, Fintype.card_fin] at h
  exact h

private lemma toReal_iidShots_bsc_eq_pow {S : ℕ} (b : Bool) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : Fin S → Bool) :
    (iidShotsChannel S (binarySymmetricChannel p hp0 hp1) b v).toReal =
      (1 - p) ^ matchCard b v * p ^ (S - matchCard b v) := by
  rw [toReal_iidShotsChannel_apply]
  have hprod : ∏ s : Fin S, (binarySymmetricChannel p hp0 hp1 b (v s)).toReal =
      ∏ s : Fin S, if v s = b then 1 - p else p := by
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    exact toReal_binarySymmetricChannel_apply p hp0 hp1 b (v s)
  rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcompl : (Finset.univ.filter fun s : Fin S ↦ ¬ v s = b).card = S - matchCard b v := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin S)))
      (p := fun s ↦ v s = b)
    rw [Finset.card_univ, Fintype.card_fin] at h
    unfold matchCard
    omega
  rw [hcompl]
  rfl

private lemma card_filter_matchCard_eq (b : Bool) (S a : ℕ) :
    ((Finset.univ : Finset (Fin S → Bool)).filter fun v ↦ matchCard b v = a).card =
      Nat.choose S a := by
  have hcard : (Finset.powersetCard a (Finset.univ : Finset (Fin S))).card = Nat.choose S a := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  refine Finset.card_bij
    (fun (v : Fin S → Bool) _ ↦ Finset.univ.filter fun s : Fin S ↦ v s = b)
    (fun v hv ↦ ?_)
    (fun v₁ _ v₂ _ h ↦ ?_)
    (fun A hA ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact hv
  · funext s
    have hs : s ∈ Finset.univ.filter (fun s : Fin S ↦ v₁ s = b) ↔
        s ∈ Finset.univ.filter (fun s : Fin S ↦ v₂ s = b) := by
      rw [h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    cases b <;> cases h1 : v₁ s <;> cases h2 : v₂ s <;> simp_all
  · refine ⟨fun s ↦ if s ∈ A then b else !b, ?_, ?_⟩
    · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold matchCard
      have hfilt : (Finset.univ.filter fun s : Fin S ↦ (if s ∈ A then b else !b) = b) = A := by
        ext s
        by_cases hs : s ∈ A <;> simp [hs]
      rw [hfilt, hA]
    · ext s
      by_cases hs : s ∈ A <;> simp [hs]

private lemma sum_iidShots_bsc_of_pred (b : Bool) (S : ℕ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : ℕ → Prop) [DecidablePred P] :
    (∑ v : Fin S → Bool,
      if P (matchCard b v) then
        (iidShotsChannel S (binarySymmetricChannel p hp0 hp1) b v).toReal
      else 0) =
    ∑ a ∈ Finset.range (S + 1), if P a then binomTerm S p a else 0 := by
  have hfib : (∑ v : Fin S → Bool,
      if P (matchCard b v) then
        (iidShotsChannel S (binarySymmetricChannel p hp0 hp1) b v).toReal
      else 0) =
      ∑ a ∈ Finset.range (S + 1),
        ∑ v ∈ (Finset.univ : Finset (Fin S → Bool)).filter (fun v ↦ matchCard b v = a),
          if P (matchCard b v) then
            (iidShotsChannel S (binarySymmetricChannel p hp0 hp1) b v).toReal
          else 0 := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun v _ ↦ ?_) _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (matchCard_le b v))
  rw [hfib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hconst : ∀ v ∈ (Finset.univ : Finset (Fin S → Bool)).filter (fun v ↦ matchCard b v = a),
      (if P (matchCard b v) then
        (iidShotsChannel S (binarySymmetricChannel p hp0 hp1) b v).toReal
      else 0) =
      if P a then (1 - p) ^ a * p ^ (S - a) else 0 := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [toReal_iidShots_bsc_eq_pow, hv]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_matchCard_eq, nsmul_eq_mul]
  split_ifs
  · rw [binomTerm_def]; ring
  · ring

private lemma qmvBit_ne_false_iff_matchCard {S : ℕ} (v : Fin S → Bool) :
    qmvBit v ≠ false ↔ 2 * matchCard false v ≤ S := by
  have hsum := matchCard_add_not false v
  change matchCard false v + matchCard true v = S at hsum
  have hiff : qmvBit v ≠ false ↔ qmvBit v = true := by
    cases qmvBit v <;> simp
  rw [hiff, qmvBit_eq_true_iff]
  change matchCard false v ≤ matchCard true v ↔ 2 * matchCard false v ≤ S
  omega

private lemma qmvBit_ne_true_iff_matchCard {S : ℕ} (v : Fin S → Bool) :
    qmvBit v ≠ true ↔ 2 * matchCard true v < S := by
  have hsum := matchCard_add_not true v
  change matchCard true v + matchCard false v = S at hsum
  have hiff : qmvBit v ≠ true ↔ qmvBit v = false := by
    cases qmvBit v <;> simp
  rw [hiff, qmvBit_eq_false_iff]
  change matchCard true v < matchCard false v ↔ 2 * matchCard true v < S
  omega

/-- Exact binomial-tail formula for Type-I QMV error (`Pr(QMV = 1 | 0, 2m, p)`),
corresponding to equation `eq:Pr_bound1`. -/
theorem qmvSingleBitErrorProb_false_even (m : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    qmvSingleBitErrorProb false (2 * m) p hp0 hp1 =
      ∑ a ∈ Finset.range (m + 1), binomTerm (2 * m) p a := by
  rw [qmvSingleBitErrorProb_def]
  have hrew : (∑ v : Fin (2 * m) → Bool,
      if qmvBit v ≠ false then
        (iidShotsChannel (2 * m) (binarySymmetricChannel p hp0 hp1) false v).toReal
      else 0) =
      ∑ v : Fin (2 * m) → Bool,
        if 2 * matchCard false v ≤ 2 * m then
          (iidShotsChannel (2 * m) (binarySymmetricChannel p hp0 hp1) false v).toReal
        else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [qmvBit_ne_false_iff_matchCard]
  rw [hrew, sum_iidShots_bsc_of_pred (P := fun a ↦ 2 * a ≤ 2 * m)]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Exact binomial-tail formula for Type-II QMV error (`Pr(QMV = 0 | 1, 2m, p)`) for even shot
count `S = 2m`: because exact `m`-vs-`m` ties vote `1`, Type-II error sums only over `a < m`. -/
theorem qmvSingleBitErrorProb_true_even (m : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    qmvSingleBitErrorProb true (2 * m) p hp0 hp1 =
      ∑ a ∈ Finset.range m, binomTerm (2 * m) p a := by
  rw [qmvSingleBitErrorProb_def]
  have hrew : (∑ v : Fin (2 * m) → Bool,
      if qmvBit v ≠ true then
        (iidShotsChannel (2 * m) (binarySymmetricChannel p hp0 hp1) true v).toReal
      else 0) =
      ∑ v : Fin (2 * m) → Bool,
        if 2 * matchCard true v < 2 * m then
          (iidShotsChannel (2 * m) (binarySymmetricChannel p hp0 hp1) true v).toReal
        else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [qmvBit_ne_true_iff_matchCard]
  rw [hrew, sum_iidShots_bsc_of_pred (P := fun a ↦ 2 * a < 2 * m)]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Sharp relation between Type-II and Type-I single-qubit error probabilities for even shot
count `S = 2m`: they differ by the central tie probability `binomTerm (2 * m) p m`. -/
theorem qmvSingleBitErrorProb_true_eq_sub_even (m : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    qmvSingleBitErrorProb true (2 * m) p hp0 hp1 =
      qmvSingleBitErrorProb false (2 * m) p hp0 hp1 - binomTerm (2 * m) p m := by
  rw [qmvSingleBitErrorProb_true_even, qmvSingleBitErrorProb_false_even, Finset.sum_range_succ]
  ring

/-- For even `S = 2m`, Type-II QMV error is bounded above by Type-I QMV error. -/
theorem qmvSingleBitErrorProb_true_le_false_even (m : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    qmvSingleBitErrorProb true (2 * m) p hp0 hp1 ≤
      qmvSingleBitErrorProb false (2 * m) p hp0 hp1 := by
  rw [qmvSingleBitErrorProb_true_eq_sub_even]
  have hnn : 0 ≤ binomTerm (2 * m) p m := binomTerm_nonneg hp0 hp1
  linarith

/-- For even `S = 2m` and non-degenerate flip probability `0 < p < 1`, Type-II QMV error is
strictly smaller than Type-I QMV error. -/
theorem qmvSingleBitErrorProb_true_lt_false_even (m : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    qmvSingleBitErrorProb true (2 * m) p hp0.le hp1.le <
      qmvSingleBitErrorProb false (2 * m) p hp0.le hp1.le := by
  rw [qmvSingleBitErrorProb_true_eq_sub_even]
  have hpos : 0 < binomTerm (2 * m) p m := binomTerm_pos (by omega) hp0 hp1
  linarith

/-- Concrete counterexample at `S = 2` (`m = 1`) and `p = 1 / 4` showing that for even `S` under
the deterministic tie-break `N_{0i} ≤ N_{1i} ↦ 1`, Type-I error is `7 / 16` whereas Type-II error
is `1 / 16`. -/
theorem erratum_type2_ne_type1_counterexample :
    qmvSingleBitErrorProb false 2 (1 / 4) (by norm_num) (by norm_num) = 7 / 16 ∧
      qmvSingleBitErrorProb true 2 (1 / 4) (by norm_num) (by norm_num) = 1 / 16 := by
  have h1 := qmvSingleBitErrorProb_false_even 1 (1 / 4) (by norm_num) (by norm_num)
  have h2 := qmvSingleBitErrorProb_true_even 1 (1 / 4) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, binomTerm_def] at h1 h2
  exact ⟨h1, h2⟩

/-- For odd shot counts `S = 2m + 1`, no tie can occur and the Type-II and Type-I single-qubit
QMV error probabilities are strictly equal. -/
theorem qmvSingleBitErrorProb_true_eq_false_odd (m : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    qmvSingleBitErrorProb true (2 * m + 1) p hp0 hp1 =
      qmvSingleBitErrorProb false (2 * m + 1) p hp0 hp1 := by
  rw [qmvSingleBitErrorProb_def, qmvSingleBitErrorProb_def]
  have htrue : (∑ v : Fin (2 * m + 1) → Bool,
      if qmvBit v ≠ true then
        (iidShotsChannel (2 * m + 1) (binarySymmetricChannel p hp0 hp1) true v).toReal
      else 0) =
      ∑ v : Fin (2 * m + 1) → Bool,
        if 2 * matchCard true v < 2 * m + 1 then
          (iidShotsChannel (2 * m + 1) (binarySymmetricChannel p hp0 hp1) true v).toReal
        else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [qmvBit_ne_true_iff_matchCard]
  have hfalse : (∑ v : Fin (2 * m + 1) → Bool,
      if qmvBit v ≠ false then
        (iidShotsChannel (2 * m + 1) (binarySymmetricChannel p hp0 hp1) false v).toReal
      else 0) =
      ∑ v : Fin (2 * m + 1) → Bool,
        if 2 * matchCard false v ≤ 2 * m + 1 then
          (iidShotsChannel (2 * m + 1) (binarySymmetricChannel p hp0 hp1) false v).toReal
        else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [qmvBit_ne_false_iff_matchCard]
  rw [htrue, hfalse,
    sum_iidShots_bsc_of_pred (P := fun a ↦ 2 * a < 2 * m + 1),
    sum_iidShots_bsc_of_pred (P := fun a ↦ 2 * a ≤ 2 * m + 1)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hiff : 2 * a < 2 * m + 1 ↔ 2 * a ≤ 2 * m + 1 := by omega
  simp only [hiff]

/-! ### Section 2: Consecutive-Term Ratios and Geometric Series Upper Bound -/

/-- Central binomial probability mass `f(m) = C(2m, m) ((1 - p) p)^m` (`eq:f(S/2)`). -/
theorem binomTerm_central (m : ℕ) (p : ℝ) :
    binomTerm (2 * m) p m = (Nat.choose (2 * m) m : ℝ) * ((1 - p) * p) ^ m := by
  rw [binomTerm_def]
  have hsub : 2 * m - m = m := by omega
  rw [hsub, mul_pow]
  ring

/-- Consecutive binomial term ratio `f(a - 1) / f(a) = (a / (2m - a + 1)) (p / (1 - p))`. -/
theorem binomTerm_ratio {m a : ℕ} {p : ℝ} (ha1 : 1 ≤ a) (ham : a ≤ m)
    (hp0 : 0 < p) (hp1 : p < 1) :
    binomTerm (2 * m) p (a - 1) / binomTerm (2 * m) p a =
      (a : ℝ) / (2 * (m : ℝ) - (a : ℝ) + 1) * (p / (1 - p)) := by
  rw [binomTerm_def, binomTerm_def]
  have hchoose_nat : Nat.choose (2 * m) a * a = Nat.choose (2 * m) (a - 1) * (2 * m - (a - 1)) := by
    have h := Nat.choose_succ_right_eq (2 * m) (a - 1)
    have ha_eq : a - 1 + 1 = a := by omega
    rw [ha_eq] at h
    exact h
  have hsub_cast : ((2 * m - (a - 1) : ℕ) : ℝ) = 2 * (m : ℝ) - (a : ℝ) + 1 := by
    have h1 : a - 1 ≤ 2 * m := by omega
    rw [Nat.cast_sub h1, Nat.cast_sub ha1]
    push_cast
    ring
  have hchoose : (Nat.choose (2 * m) a : ℝ) * (a : ℝ) =
      (Nat.choose (2 * m) (a - 1) : ℝ) * (2 * (m : ℝ) - (a : ℝ) + 1) := by
    have h := congrArg (fun k : ℕ ↦ (k : ℝ)) hchoose_nat
    push_cast at h
    rw [hsub_cast] at h
    exact h
  have h1p : (1 - p) ^ a = (1 - p) ^ (a - 1) * (1 - p) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
  have hp_pow : p ^ (2 * m - (a - 1)) = p ^ (2 * m - a) * p := by
    rw [show 2 * m - (a - 1) = (2 * m - a) + 1 by omega, pow_succ]
  have h1p_ne : 1 - p ≠ 0 := by linarith
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have hden_ne : (2 * (m : ℝ) - (a : ℝ) + 1) ≠ 0 := by
    have : (a : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr ham
    linarith
  have hc_ne : (Nat.choose (2 * m) a : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have h1p_pow_ne : (1 - p) ^ (a - 1) ≠ 0 := pow_ne_zero _ h1p_ne
  have hp_pow_ne : p ^ (2 * m - a) ≠ 0 := pow_ne_zero _ hp_ne
  rw [h1p, hp_pow]
  field_simp
  linear_combination -hchoose

/-- Monotonicity of consecutive binomial term ratios: every ratio `f(a - 1) / f(a)` for
`1 ≤ a ≤ m` is bounded above by the first ratio `(m / (m + 1)) (p / (1 - p))`. -/
theorem binomTerm_ratio_le_first {m a : ℕ} {p : ℝ} (ha1 : 1 ≤ a) (ham : a ≤ m)
    (hp0 : 0 < p) (hp1 : p < 1) :
    binomTerm (2 * m) p (a - 1) / binomTerm (2 * m) p a ≤
      (m : ℝ) / ((m : ℝ) + 1) * (p / (1 - p)) := by
  rw [binomTerm_ratio ha1 ham hp0 hp1]
  have h1p : 0 < 1 - p := by linarith
  have hpr : 0 < p / (1 - p) := div_pos hp0 h1p
  refine mul_le_mul_of_nonneg_right ?_ hpr.le
  have ham' : (a : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr ham
  have hd1 : 0 < 2 * (m : ℝ) - (a : ℝ) + 1 := by linarith
  have hd2 : 0 < (m : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith

/-- Geometric decay bound `f(m - k) ≤ f(m) * ((m / (m + 1)) * (p / (1 - p)))^k` for `k ≤ m`. -/
theorem binomTerm_le_central_mul_pow {m k : ℕ} {p : ℝ} (hkm : k ≤ m)
    (hp0 : 0 < p) (hp1 : p < 1) :
    binomTerm (2 * m) p (m - k) ≤
      binomTerm (2 * m) p m * ((m : ℝ) / ((m : ℝ) + 1) * (p / (1 - p))) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkm' : k ≤ m := by omega
    have ha1 : 1 ≤ m - k := by omega
    have ham : m - k ≤ m := Nat.sub_le m k
    have hratio := binomTerm_ratio_le_first ha1 ham hp0 hp1
    have hpos : 0 < binomTerm (2 * m) p (m - k) := binomTerm_pos (by omega) hp0 hp1
    have hstep : binomTerm (2 * m) p (m - (k + 1)) ≤
        binomTerm (2 * m) p (m - k) * ((m : ℝ) / ((m : ℝ) + 1) * (p / (1 - p))) := by
      have hsub : m - (k + 1) = (m - k) - 1 := by omega
      rw [hsub]
      exact ((div_le_iff₀ hpos).mp hratio).trans_eq (mul_comm _ _)
    have hr0 : 0 ≤ (m : ℝ) / ((m : ℝ) + 1) * (p / (1 - p)) := by
      have h1p : 0 < 1 - p := by linarith
      positivity
    calc binomTerm (2 * m) p (m - (k + 1))
        ≤ binomTerm (2 * m) p (m - k) * ((m : ℝ) / ((m : ℝ) + 1) * (p / (1 - p))) := hstep
      _ ≤ binomTerm (2 * m) p m * ((m : ℝ) / ((m : ℝ) + 1) * (p / (1 - p))) ^ k *
            ((m : ℝ) / ((m : ℝ) + 1) * (p / (1 - p))) :=
          mul_le_mul_of_nonneg_right (ih hkm') hr0
      _ = binomTerm (2 * m) p m * ((m : ℝ) / ((m : ℝ) + 1) * (p / (1 - p))) ^ (k + 1) := by
          rw [pow_succ]; ring

/-- Geometric-series upper bound on single-qubit QMV error (`eq:expression1`):
`Pr(QMV = 1 | 0, 2m, p) < f(m) * ((1 - p) / (1 - 2p))` for `m ≥ 1` and `0 < p < 1/2`. -/
theorem qmvSingleBitErrorProb_lt_central_mul {m : ℕ} {p : ℝ}
    (hm : 1 ≤ m) (hp0 : 0 < p) (hp : p < 1 / 2) :
    qmvSingleBitErrorProb false (2 * m) p hp0.le (by linarith) <
      binomTerm (2 * m) p m * ((1 - p) / (1 - 2 * p)) := by
  have hp1 : p < 1 := by linarith
  rw [qmvSingleBitErrorProb_false_even]
  have hrefl : ∑ a ∈ Finset.range (m + 1), binomTerm (2 * m) p a =
      ∑ k ∈ Finset.range (m + 1), binomTerm (2 * m) p (m - k) := by
    have h := Finset.sum_range_reflect (fun a ↦ binomTerm (2 * m) p a) (m + 1)
    simpa [Nat.succ_sub_succ] using h.symm
  rw [hrefl]
  set r : ℝ := (m : ℝ) / ((m : ℝ) + 1) * (p / (1 - p))
  set q : ℝ := p / (1 - p)
  have h1p : 0 < 1 - p := by linarith
  have hq0 : 0 < q := div_pos hp0 h1p
  have hq1 : q < 1 := (div_lt_one h1p).mpr (by linarith)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_le_q : r ≤ q := by
    have hm1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc r = (m : ℝ) / ((m : ℝ) + 1) * q := rfl
      _ ≤ 1 * q := mul_le_mul_of_nonneg_right hm1 hq0.le
      _ = q := one_mul q
  have hsum_le : ∑ k ∈ Finset.range (m + 1), binomTerm (2 * m) p (m - k) ≤
      binomTerm (2 * m) p m * ∑ k ∈ Finset.range (m + 1), q ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc binomTerm (2 * m) p (m - k)
        ≤ binomTerm (2 * m) p m * r ^ k := binomTerm_le_central_mul_pow hkm hp0 hp1
      _ ≤ binomTerm (2 * m) p m * q ^ k := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_nonneg hr_le_q k) ?_
          exact binomTerm_nonneg hp0.le hp1.le
  have hgeom : ∑ k ∈ Finset.range (m + 1), q ^ k < (1 - p) / (1 - 2 * p) := by
    have hq_ne : q ≠ 1 := ne_of_lt hq1
    rw [geom_sum_eq hq_ne]
    have h1q : 0 < 1 - q := by linarith
    have hqp : 0 < q ^ (m + 1) := pow_pos hq0 (m + 1)
    have hlt : (q ^ (m + 1) - 1) / (q - 1) < 1 / (1 - q) := by
      have heq : (q ^ (m + 1) - 1) / (q - 1) = (1 - q ^ (m + 1)) / (1 - q) := by
        field_simp
        ring
      rw [heq]
      exact div_lt_div_of_pos_right (by linarith) h1q
    have hinv : 1 / (1 - q) = (1 - p) / (1 - 2 * p) := by
      have h12p : 1 - 2 * p ≠ 0 := by linarith
      have h1p_ne : 1 - p ≠ 0 := ne_of_gt h1p
      dsimp only [q]
      field_simp
      ring
    linarith
  have hfm_pos : 0 < binomTerm (2 * m) p m := binomTerm_pos (by omega) hp0 hp1
  exact lt_of_le_of_lt hsum_le (mul_lt_mul_of_pos_left hgeom hfm_pos)

/-! ### Section 3: Stirling Bounds for the Central Binomial Coefficient -/

/-- Exact logarithmic Stirling identity expressing the normalized central binomial coefficient in
terms of Robbins remainders `Real.robbinsRem`. -/
private lemma centralBinom_div_stirling_eq_exp_robbinsRem {m : ℕ} (hm : 1 ≤ m) :
    (Nat.choose (2 * m) m : ℝ) /
      (Real.sqrt (2 / (Real.pi * (2 * m : ℝ))) * (2 : ℝ) ^ (2 * m)) =
      Real.exp (Real.robbinsRem (2 * m) - 2 * Real.robbinsRem m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hfac_id : (Nat.choose (2 * m) m : ℝ) =
      ((2 * m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2) := by
    have hnat : Nat.choose (2 * m) m * m.factorial * m.factorial = (2 * m).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      simpa [show 2 * m - m = m by omega] using h
    have hreal : (Nat.choose (2 * m) m : ℝ) * (m.factorial : ℝ) ^ 2 = ((2 * m).factorial : ℝ) := by
      have h := congrArg (fun k : ℕ ↦ (k : ℝ)) hnat
      push_cast at h
      linarith
    have hmfac_ne : (m.factorial : ℝ) ^ 2 ≠ 0 :=
      ne_of_gt (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) 2)
    exact eq_div_of_mul_eq hmfac_ne hreal
  have hchoose_pos : (0 : ℝ) < (Nat.choose (2 * m) m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsqrt_pos : 0 < Real.sqrt (2 / (Real.pi * (2 * m : ℝ))) :=
    Real.sqrt_pos.mpr (by positivity)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
  have hratio_pos : 0 < (Nat.choose (2 * m) m : ℝ) /
      (Real.sqrt (2 / (Real.pi * (2 * m : ℝ))) * (2 : ℝ) ^ (2 * m)) :=
    div_pos hchoose_pos (mul_pos hsqrt_pos hpow_pos)
  rw [← Real.exp_log hratio_pos]
  congr 1
  have hlog_fac : Real.log (Nat.choose (2 * m) m : ℝ) =
      Real.log ((2 * m).factorial : ℝ) - 2 * Real.log (m.factorial : ℝ) := by
    rw [hfac_id, Real.log_div (ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos _)))
      (ne_of_gt (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) 2)), Real.log_pow]
    ring
  have hlog_den : Real.log (Real.sqrt (2 / (Real.pi * (2 * m : ℝ))) * (2 : ℝ) ^ (2 * m)) =
      (Real.log (2 / (Real.pi * (2 * m : ℝ)))) / 2 + (2 * m : ℝ) * Real.log 2 := by
    rw [Real.log_mul (ne_of_gt hsqrt_pos) (ne_of_gt hpow_pos), Real.log_sqrt (by positivity),
      Real.log_pow]
    push_cast
    ring
  rw [Real.log_div (ne_of_gt hchoose_pos) (ne_of_gt (mul_pos hsqrt_pos hpow_pos)),
    hlog_fac, hlog_den, Real.robbinsRem_def (2 * m), Real.robbinsRem_def m]
  have h2m_cast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  rw [h2m_cast]
  have hlog_2m : Real.log (2 * (m : ℝ)) = Real.log 2 + Real.log (m : ℝ) :=
    Real.log_mul (by norm_num) (ne_of_gt hm_pos)
  have hlog_4pim : Real.log (2 * Real.pi * (2 * (m : ℝ))) =
      Real.log 2 + Real.log (2 * Real.pi * (m : ℝ)) := by
    have heq : 2 * Real.pi * (2 * (m : ℝ)) = 2 * (2 * Real.pi * (m : ℝ)) := by ring
    rw [heq, Real.log_mul (by norm_num) (by positivity)]
  have hlog_inv : Real.log (2 / (Real.pi * (2 * (m : ℝ)))) =
      Real.log 2 - Real.log (2 * Real.pi * (m : ℝ)) := by
    have heq : 2 / (Real.pi * (2 * (m : ℝ))) = 2 / (2 * Real.pi * (m : ℝ)) := by ring
    rw [heq, Real.log_div (by norm_num) (by positivity)]
  rw [hlog_2m, hlog_4pim, hlog_inv]
  ring

/-- Non-asymptotic Stirling upper bound for the central binomial coefficient for all `m ≥ 1`:
`C(2m, m) < sqrt(2 / (π * 2m)) * 2^(2m)`. -/
theorem centralBinom_lt_stirling {m : ℕ} (hm : 1 ≤ m) :
    (Nat.choose (2 * m) m : ℝ) <
      Real.sqrt (2 / (Real.pi * (2 * m : ℝ))) * (2 : ℝ) ^ (2 * m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < Real.sqrt (2 / (Real.pi * (2 * m : ℝ))) * (2 : ℝ) ^ (2 * m) := by
    have hpi := Real.pi_pos
    positivity
  rw [← div_lt_one hden_pos, centralBinom_div_stirling_eq_exp_robbinsRem hm]
  rw [Real.exp_lt_one_iff]
  have hup := Real.robbinsRem_lt_one_div_twelve_mul (n := 2 * m) (by omega)
  have hlo := Real.one_div_twelve_mul_add_one_lt_robbinsRem (n := m) hm
  have h2m : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  rw [h2m] at hup
  have hdiff : 1 / (12 * (2 * (m : ℝ))) < 2 * (1 / (12 * (m : ℝ) + 1)) := by
    have hd1 : 0 < 12 * (2 * (m : ℝ)) := by positivity
    have hd2 : 0 < 12 * (m : ℝ) + 1 := by positivity
    rw [mul_one_div, div_lt_div_iff₀ hd1 hd2]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    nlinarith
  linarith

/-- Elementary quadratic upper bound for `exp x` on `(-∞, 0]`:
`0 ≤ exp x - (1 + x) ≤ x^2 / 2` for all `x ≤ 0`. -/
private lemma abs_exp_sub_one_add_le_half_sq {x : ℝ} (hx : x ≤ 0) :
    |Real.exp x - (1 + x)| ≤ x ^ 2 / 2 := by
  have hlo : 1 + x ≤ Real.exp x := by
    linarith [Real.add_one_le_exp x]
  have hhi : Real.exp x ≤ 1 + x + x ^ 2 / 2 := by
    let g : ℝ → ℝ := fun t ↦ Real.exp t - (1 + t + t ^ 2 / 2)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp t - (1 + t)) t := by
      intro t
      have h1 := Real.hasDerivAt_exp t
      have h2 : HasDerivAt (fun u : ℝ ↦ 1 + u + u ^ 2 / 2) (1 + t) t := by
        have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) ((2 * t ^ (2 - 1)) / 2) t :=
          (hasDerivAt_pow 2 t).div_const 2
        have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) (0 + 1) t :=
          (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
        convert hlin.add hp using 1
        ring
      exact h1.sub h2
    have hg_mono : Monotone g := by
      refine monotone_of_deriv_nonneg (fun t ↦ (hg_deriv t).differentiableAt) (fun t ↦ ?_)
      rw [(hg_deriv t).deriv]
      linarith [Real.add_one_le_exp t]
    have hle := hg_mono hx
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at hle
    dsimp only [g] at hle
    linarith
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Second-order Stirling asymptotic for the central binomial coefficient (`eqn:Stirling`):
`C(2m, m) / (sqrt(2 / (π * 2m)) * 2^(2m)) = (1 - 1 / (4 * 2m)) + O(1 / (2m)^2)`. -/
theorem centralBinom_stirling_asymptotic :
    (fun m : ℕ ↦
      (Nat.choose (2 * m) m : ℝ) /
        (Real.sqrt (2 / (Real.pi * (2 * m : ℝ))) * (2 : ℝ) ^ (2 * m)) -
        (1 - 1 / (4 * (2 * m : ℝ)))) =O[Filter.atTop]
      (fun m : ℕ ↦ 1 / ((2 * m : ℝ) ^ 2)) := by
  set C : ℝ := |(bernoulli 4 : ℝ)| / 12
  have hC0 : 0 ≤ C := by positivity
  have hrem : ∀ k : ℕ, 1 ≤ k →
      |Real.robbinsRem k - 1 / (12 * (k : ℝ))| ≤ C / (k : ℝ) ^ 3 := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.robbinsRem_eq_binetMu hk]
    have hb := Real.abs_binetMu_sub_sum_le hk_pos 1
    simp only [Finset.sum_range_one] at hb
    norm_num [bernoulli_two] at hb
    have hterm : (1 / 6 : ℝ) / (2 * (k : ℝ)) = 1 / (12 * (k : ℝ)) := by ring
    have hrhs : |(bernoulli 4 : ℝ)| / (12 * (k : ℝ) ^ 3) = C / (k : ℝ) ^ 3 := by
      dsimp only [C]
      ring
    rw [hterm, hrhs] at hb
    exact hb
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * (1 / 72 + 17 / 8 * C), Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩⟩
  rw [centralBinom_div_stirling_eq_exp_robbinsRem hm]
  set δ : ℝ := Real.robbinsRem (2 * m) - 2 * Real.robbinsRem m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hδ_neg : δ ≤ 0 := by
    have hup := Real.robbinsRem_lt_one_div_twelve_mul (n := 2 * m) (by omega)
    have hlo := Real.one_div_twelve_mul_add_one_lt_robbinsRem (n := m) hm
    have h2m : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rw [h2m] at hup
    have hdiff : 1 / (12 * (2 * (m : ℝ))) < 2 * (1 / (12 * (m : ℝ) + 1)) := by
      have hd1 : 0 < 12 * (2 * (m : ℝ)) := by positivity
      have hd2 : 0 < 12 * (m : ℝ) + 1 := by positivity
      rw [mul_one_div, div_lt_div_iff₀ hd1 hd2]
      nlinarith
    dsimp only [δ]
    linarith
  have hδ_abs : |δ| ≤ 1 / (6 * (m : ℝ)) := by
    have hlo1 := Real.one_div_twelve_mul_add_one_lt_robbinsRem (n := 2 * m) (by omega)
    have hup2 := Real.robbinsRem_lt_one_div_twelve_mul (n := m) hm
    have hpos1 : 0 < Real.robbinsRem (2 * m) := lt_trans (by positivity) hlo1
    rw [abs_of_nonpos hδ_neg]
    dsimp only [δ]
    have : 2 * (1 / (12 * (m : ℝ))) = 1 / (6 * (m : ℝ)) := by ring
    linarith
  have hδ_sq : δ ^ 2 / 2 ≤ (1 / 72) / (m : ℝ) ^ 2 := by
    have h1 : δ ^ 2 ≤ (1 / (6 * (m : ℝ))) ^ 2 := by
      rw [← sq_abs δ]
      exact pow_le_pow_left₀ (abs_nonneg δ) hδ_abs 2
    have h2 : (1 / (6 * (m : ℝ))) ^ 2 / 2 = (1 / 72) / (m : ℝ) ^ 2 := by ring
    linarith
  have hδ_lin : |δ + 1 / (4 * (2 * (m : ℝ)))| ≤ (17 / 8 * C) / (m : ℝ) ^ 2 := by
    have h1 := hrem (2 * m) (by omega)
    have h2 := hrem m hm
    have h2m : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rw [h2m] at h1
    have hsplit : δ + 1 / (4 * (2 * (m : ℝ))) =
        (Real.robbinsRem (2 * m) - 1 / (12 * (2 * (m : ℝ)))) -
          2 * (Real.robbinsRem m - 1 / (12 * (m : ℝ))) := by
      dsimp only [δ]
      field_simp
      ring
    rw [hsplit]
    have htri : |(Real.robbinsRem (2 * m) - 1 / (12 * (2 * (m : ℝ)))) -
        2 * (Real.robbinsRem m - 1 / (12 * (m : ℝ)))| ≤
        |Real.robbinsRem (2 * m) - 1 / (12 * (2 * (m : ℝ)))| +
          2 * |Real.robbinsRem m - 1 / (12 * (m : ℝ))| := by
      have := abs_sub (Real.robbinsRem (2 * m) - 1 / (12 * (2 * (m : ℝ))))
        (2 * (Real.robbinsRem m - 1 / (12 * (m : ℝ))))
      simpa [abs_mul] using this
    have hsum_c : C / (2 * (m : ℝ)) ^ 3 + 2 * (C / (m : ℝ) ^ 3) =
        (17 / 8 * C) / (m : ℝ) ^ 3 := by ring
    have hm_cube : (17 / 8 * C) / (m : ℝ) ^ 3 ≤ (17 / 8 * C) / (m : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have hsq : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 * (m : ℝ) :=
        le_mul_of_one_le_right (by positivity) hm1
      linarith [show (m : ℝ) ^ 3 = (m : ℝ) ^ 2 * (m : ℝ) by ring]
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  conv_rhs => rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 / (2 * (m : ℝ)) ^ 2 by positivity)]
  have hdecomp : Real.exp δ - (1 - 1 / (4 * (2 * (m : ℝ)))) =
      (Real.exp δ - (1 + δ)) + (δ + 1 / (4 * (2 * (m : ℝ)))) := by ring
  rw [hdecomp]
  calc |(Real.exp δ - (1 + δ)) + (δ + 1 / (4 * (2 * (m : ℝ))))|
      ≤ |Real.exp δ - (1 + δ)| + |δ + 1 / (4 * (2 * (m : ℝ)))| := abs_add_le _ _
    _ ≤ δ ^ 2 / 2 + (17 / 8 * C) / (m : ℝ) ^ 2 :=
        add_le_add (abs_exp_sub_one_add_le_half_sq hδ_neg) hδ_lin
    _ ≤ (1 / 72) / (m : ℝ) ^ 2 + (17 / 8 * C) / (m : ℝ) ^ 2 := by linarith
    _ = 4 * (1 / 72 + 17 / 8 * C) * (1 / (2 * (m : ℝ)) ^ 2) := by ring

/-- Non-asymptotic Stirling upper bound on single-qubit QMV error (Section IV.B):
`Pr(QMV = 1 | 0, 2m, p) < (4(1 - p)p)^m * sqrt(2 / (π * 2m)) * ((1 - p) / (1 - 2p))`. -/
theorem qmvSingleBitErrorProb_lt_stirling_bound {m : ℕ} {p : ℝ}
    (hm : 1 ≤ m) (hp0 : 0 < p) (hp : p < 1 / 2) :
    qmvSingleBitErrorProb false (2 * m) p hp0.le (by linarith) <
      (4 * (1 - p) * p) ^ m * Real.sqrt (2 / (Real.pi * (2 * m : ℝ))) *
        ((1 - p) / (1 - 2 * p)) := by
  have h1 := qmvSingleBitErrorProb_lt_central_mul hm hp0 hp
  rw [binomTerm_central] at h1
  have h2 := centralBinom_lt_stirling hm
  have h1p : 0 < 1 - p := by linarith
  have h12p : 0 < 1 - 2 * p := by linarith
  have hpow_pos : 0 < ((1 - p) * p) ^ m := pow_pos (mul_pos h1p hp0) m
  have hfac_pos : 0 < (1 - p) / (1 - 2 * p) := div_pos h1p h12p
  have h3 : (Nat.choose (2 * m) m : ℝ) * ((1 - p) * p) ^ m * ((1 - p) / (1 - 2 * p)) <
      Real.sqrt (2 / (Real.pi * (2 * m : ℝ))) * (2 : ℝ) ^ (2 * m) * ((1 - p) * p) ^ m *
        ((1 - p) / (1 - 2 * p)) := by
    refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h2 hpow_pos) hfac_pos
  have hpow_eq : (2 : ℝ) ^ (2 * m) * ((1 - p) * p) ^ m = (4 * (1 - p) * p) ^ m := by
    rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, ← mul_pow]
    ring
  calc qmvSingleBitErrorProb false (2 * m) p hp0.le (by linarith)
      < (Nat.choose (2 * m) m : ℝ) * ((1 - p) * p) ^ m * ((1 - p) / (1 - 2 * p)) := h1
    _ < Real.sqrt (2 / (Real.pi * (2 * m : ℝ))) * (2 : ℝ) ^ (2 * m) * ((1 - p) * p) ^ m *
          ((1 - p) / (1 - 2 * p)) := h3
    _ = (4 * (1 - p) * p) ^ m * Real.sqrt (2 / (Real.pi * (2 * m : ℝ))) *
          ((1 - p) / (1 - 2 * p)) := by
        rw [mul_assoc (Real.sqrt _), hpow_eq]
        ring

/-! ### Section 4: Parametrization `p = 1/2 - ε`, Logarithmic Shot Count, and Union Bound -/

/-- Algebraic identity `4 (1 - (1/2 - ε)) (1/2 - ε) = 1 - 4 ε²` for the exponential base. -/
theorem four_mul_one_sub_mul_eq (ε : ℝ) :
    4 * (1 - (1 / 2 - ε)) * (1 / 2 - ε) = 1 - 4 * ε ^ 2 := by
  ring

/-- Algebraic identity for the polynomial prefactor under `p = 1/2 - ε`:
`sqrt(2 / (π S)) * ((1 - (1/2 - ε)) / (1 - 2(1/2 - ε))) = (1 + 1/(2ε)) / sqrt(2πS)`. -/
theorem stirling_poly_factor_eq {S ε : ℝ} (hS : 0 < S) (hε : 0 < ε) :
    Real.sqrt (2 / (Real.pi * S)) * ((1 - (1 / 2 - ε)) / (1 - 2 * (1 / 2 - ε))) =
      (1 + 1 / (2 * ε)) / Real.sqrt (2 * Real.pi * S) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt_eq : Real.sqrt (2 / (Real.pi * S)) = 2 / Real.sqrt (2 * Real.pi * S) := by
    have hrew : 2 / (Real.pi * S) = 4 / (2 * Real.pi * S) := by
      field_simp
      ring
    rw [hrew, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt_eq]
  have hsq_ne : Real.sqrt (2 * Real.pi * S) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hε_ne : ε ≠ 0 := ne_of_gt hε
  field_simp
  ring

/-- Exponential-decay single-qubit error bound when `S = 2m ≥ c₂ / ε²` and `p = 1/2 - ε`:
`Pr(QMV = 1 | 0, 2m, 1/2 - ε) < ((1/2 + ε) / sqrt(2π c₂)) * exp(-2 c₂)`. -/
theorem qmvSingleBitErrorProb_lt_exp_bound {m : ℕ} {ε c₂ : ℝ}
    (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hc₂ : 0 < c₂)
    (hS : c₂ / ε ^ 2 ≤ (2 * m : ℝ)) :
    qmvSingleBitErrorProb false (2 * m) (1 / 2 - ε) (by linarith) (by linarith) <
      ((1 / 2 + ε) / Real.sqrt (2 * Real.pi * c₂)) * Real.exp (-2 * c₂) := by
  have hp0 : 0 < 1 / 2 - ε := by linarith
  have hp : 1 / 2 - ε < 1 / 2 := by linarith
  have hst := qmvSingleBitErrorProb_lt_stirling_bound hm hp0 hp
  rw [four_mul_one_sub_mul_eq] at hst
  have hm_pos : (0 : ℝ) < (2 * m : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hbase_nn : 0 ≤ 1 - 4 * ε ^ 2 := by nlinarith
  have hexp_le : (1 - 4 * ε ^ 2) ^ m ≤ Real.exp (-2 * c₂) := by
    have h1 : 1 - 4 * ε ^ 2 ≤ Real.exp (-4 * ε ^ 2) := by
      linarith [Real.add_one_le_exp (-4 * ε ^ 2)]
    have h2 : (1 - 4 * ε ^ 2) ^ m ≤ (Real.exp (-4 * ε ^ 2)) ^ m :=
      pow_le_pow_left₀ hbase_nn h1 m
    rw [← Real.exp_nat_mul] at h2
    have h3 : (m : ℝ) * (-4 * ε ^ 2) ≤ -2 * c₂ := by
      have hmul : c₂ ≤ (2 * m : ℝ) * ε ^ 2 := (div_le_iff₀ (pow_pos hε0 2)).mp hS
      nlinarith
    exact le_trans h2 (Real.exp_le_exp.mpr h3)
  have hpoly_le : Real.sqrt (2 / (Real.pi * (2 * m : ℝ))) *
      ((1 - (1 / 2 - ε)) / (1 - 2 * (1 / 2 - ε))) ≤
      (1 / 2 + ε) / Real.sqrt (2 * Real.pi * c₂) := by
    rw [stirling_poly_factor_eq hm_pos hε0]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsqrt_le : Real.sqrt (2 * Real.pi * c₂) / ε ≤ Real.sqrt (2 * Real.pi * (2 * m : ℝ)) := by
      have hrew : Real.sqrt (2 * Real.pi * c₂) / ε =
          Real.sqrt (2 * Real.pi * (c₂ / ε ^ 2)) := by
        rw [← mul_div_assoc, Real.sqrt_div (by positivity), Real.sqrt_sq hε0.le]
      rw [hrew]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hS (by positivity))
    have hdiv_le : (1 + 1 / (2 * ε)) / Real.sqrt (2 * Real.pi * (2 * m : ℝ)) ≤
        (1 + 1 / (2 * ε)) / (Real.sqrt (2 * Real.pi * c₂) / ε) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_le
    have hrew_rhs : (1 + 1 / (2 * ε)) / (Real.sqrt (2 * Real.pi * c₂) / ε) =
        (1 / 2 + ε) / Real.sqrt (2 * Real.pi * c₂) := by
      have hε_ne : ε ≠ 0 := ne_of_gt hε0
      have hsq_ne : Real.sqrt (2 * Real.pi * c₂) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      field_simp
      ring
    linarith
  have hpoly_nn : 0 ≤ Real.sqrt (2 / (Real.pi * (2 * m : ℝ))) *
      ((1 - (1 / 2 - ε)) / (1 - 2 * (1 / 2 - ε))) := by
    have : 0 < (1 - (1 / 2 - ε)) / (1 - 2 * (1 / 2 - ε)) :=
      div_pos (by linarith) (by linarith)
    positivity
  have hprod_le : (1 - 4 * ε ^ 2) ^ m *
      (Real.sqrt (2 / (Real.pi * (2 * m : ℝ))) *
        ((1 - (1 / 2 - ε)) / (1 - 2 * (1 / 2 - ε)))) ≤
      Real.exp (-2 * c₂) * ((1 / 2 + ε) / Real.sqrt (2 * Real.pi * c₂)) :=
    mul_le_mul hexp_le hpoly_le hpoly_nn (Real.exp_pos _).le
  rw [mul_assoc] at hst
  linarith [mul_comm (Real.exp (-2 * c₂)) ((1 / 2 + ε) / Real.sqrt (2 * Real.pi * c₂))]

/-- Single-qubit error bound for logarithmic shot count `S = 2m ≥ ln(n) / (2 ε²)`:
`Pr(QMV = 1 | 0, 2m, 1/2 - ε) < ((1/2 + ε) / sqrt(π ln n)) * (1 / n)`. -/
theorem qmvSingleBitErrorProb_lt_log_bound {n m : ℕ} {ε : ℝ}
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hS : Real.log n / (2 * ε ^ 2) ≤ (2 * m : ℝ)) :
    qmvSingleBitErrorProb false (2 * m) (1 / 2 - ε) (by linarith) (by linarith) <
      ((1 / 2 + ε) / Real.sqrt (Real.pi * Real.log n)) * (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt_one
  have hc₂ : 0 < Real.log (n : ℝ) / 2 := by positivity
  have hS' : (Real.log (n : ℝ) / 2) / ε ^ 2 ≤ (2 * m : ℝ) := by
    have heq : (Real.log (n : ℝ) / 2) / ε ^ 2 = Real.log (n : ℝ) / (2 * ε ^ 2) := by ring
    linarith
  have hbound := qmvSingleBitErrorProb_lt_exp_bound hm hε0 hε1 hc₂ hS'
  have hpi_eq : 2 * Real.pi * (Real.log (n : ℝ) / 2) = Real.pi * Real.log (n : ℝ) := by ring
  have hexp_eq : Real.exp (-2 * (Real.log (n : ℝ) / 2)) = 1 / (n : ℝ) := by
    rw [show -2 * (Real.log (n : ℝ) / 2) = -Real.log (n : ℝ) by ring,
      Real.exp_neg, Real.exp_log hn_pos, one_div]
  rw [hpi_eq, hexp_eq] at hbound
  exact hbound

/-- Marginal distribution identity: summing the `S`-shot `n`-qubit channel probability over all
shot arrays `Y` with a given error event on qubit `i` yields `qmvSingleBitErrorProb (x₀ i)`. -/
private lemma sum_symQubit_marginal_singleBit (n S : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x₀ : Fin n → Bool) (i : Fin n) :
    (∑ Y : Fin S → Fin n → Bool,
      if qmvBit (fun s ↦ Y s i) ≠ x₀ i then
        (iidShotsChannel S (symQubitChannel n p hp0 hp1) x₀ Y).toReal
      else 0) =
    qmvSingleBitErrorProb (x₀ i) S p hp0 hp1 := by
  let q : Fin n → (Fin S → Bool) → ℝ := fun j w ↦
    (iidShotsChannel S (binarySymmetricChannel p hp0 hp1) (x₀ j) w).toReal
  have hfactor : ∀ Y : Fin S → Fin n → Bool,
      (iidShotsChannel S (symQubitChannel n p hp0 hp1) x₀ Y).toReal =
        ∏ j : Fin n, q j (fun s ↦ Y s j) := by
    intro Y
    rw [toReal_iidShotsChannel_apply]
    have h1 : ∏ s : Fin S, (symQubitChannel n p hp0 hp1 x₀ (Y s)).toReal =
        ∏ s : Fin S, ∏ j : Fin n, (binarySymmetricChannel p hp0 hp1 (x₀ j) (Y s j)).toReal := by
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [toReal_symQubitChannel_apply]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact (toReal_binarySymmetricChannel_apply p hp0 hp1 (x₀ j) (Y s j)).symm
    rw [h1, Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact (toReal_iidShotsChannel_apply S (binarySymmetricChannel p hp0 hp1) (x₀ j)
      (fun s ↦ Y s j)).symm
  have hreindex : (∑ Y : Fin S → Fin n → Bool,
      if qmvBit (fun s ↦ Y s i) ≠ x₀ i then
        (iidShotsChannel S (symQubitChannel n p hp0 hp1) x₀ Y).toReal
      else 0) =
      ∑ Z : Fin n → Fin S → Bool,
        if qmvBit (Z i) ≠ x₀ i then ∏ j : Fin n, q j (Z j) else 0 := by
    refine Fintype.sum_equiv (Equiv.piComm fun _ _ ↦ Bool) _ _ fun Y ↦ ?_
    rw [hfactor Y]
    rfl
  rw [hreindex]
  let f : Fin n → (Fin S → Bool) → ℝ := fun j w ↦
    if j = i then (if qmvBit w ≠ x₀ j then q j w else 0) else q j w
  have hprod_eq : ∀ Z : Fin n → Fin S → Bool,
      (if qmvBit (Z i) ≠ x₀ i then ∏ j : Fin n, q j (Z j) else 0) =
        ∏ j : Fin n, f j (Z j) := by
    intro Z
    split_ifs with h
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [f]
      by_cases hj : j = i
      · subst hj; simp [h]
      · simp [hj]
    · symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      dsimp only [f]
      simp [h]
  simp_rw [hprod_eq]
  rw [← Fintype.prod_sum]
  have hsum_j : ∀ j : Fin n,
      (∑ w : Fin S → Bool, f j w) =
        if j = i then qmvSingleBitErrorProb (x₀ i) S p hp0 hp1 else 1 := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [f, ↓reduceIte, qmvSingleBitErrorProb_def, q]
    · simp only [f, hj, ↓reduceIte, q]
      exact PMF.sum_toReal_eq_one
        (iidShotsChannel S (binarySymmetricChannel p hp0 hp1) (x₀ j))
  simp_rw [hsum_j]
  simp

/-- Union bound over all `n` qubits: the multi-qubit QMV error probability is bounded above by
the sum of the `n` single-qubit QMV error probabilities. -/
theorem qmvErrorProb_le_sum_singleBit (n S : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x₀ : Fin n → Bool) :
    qmvErrorProb n S p hp0 hp1 x₀ ≤
      ∑ i : Fin n, qmvSingleBitErrorProb (x₀ i) S p hp0 hp1 := by
  rw [qmvErrorProb_def]
  have hpt : ∀ Y : Fin S → Fin n → Bool,
      (if qmv Y ≠ x₀ then (iidShotsChannel S (symQubitChannel n p hp0 hp1) x₀ Y).toReal else 0) ≤
        ∑ i : Fin n,
          if qmvBit (fun s ↦ Y s i) ≠ x₀ i then
            (iidShotsChannel S (symQubitChannel n p hp0 hp1) x₀ Y).toReal
          else 0 := by
    intro Y
    split_ifs with hne
    · have hex : ∃ i : Fin n, qmvBit (fun s ↦ Y s i) ≠ x₀ i := by
        by_contra hall
        push Not at hall
        apply hne
        funext i
        rw [qmv_apply]
        exact hall i
      rcases hex with ⟨i, hi⟩
      calc (iidShotsChannel S (symQubitChannel n p hp0 hp1) x₀ Y).toReal
          = if qmvBit (fun s ↦ Y s i) ≠ x₀ i then
              (iidShotsChannel S (symQubitChannel n p hp0 hp1) x₀ Y).toReal
            else 0 := by simp [hi]
        _ ≤ ∑ j : Fin n,
              if qmvBit (fun s ↦ Y s j) ≠ x₀ j then
                (iidShotsChannel S (symQubitChannel n p hp0 hp1) x₀ Y).toReal
              else 0 := by
            refine Finset.single_le_sum
              (f := fun j : Fin n ↦
                if qmvBit (fun s ↦ Y s j) ≠ x₀ j then
                  (iidShotsChannel S (symQubitChannel n p hp0 hp1) x₀ Y).toReal
                else 0)
              (fun j _ ↦ ?_) (Finset.mem_univ i)
            split_ifs
            · exact ENNReal.toReal_nonneg
            · exact le_rfl
    · refine Finset.sum_nonneg fun j _ ↦ ?_
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
  calc (∑ Y : Fin S → Fin n → Bool,
          if qmv Y ≠ x₀ then (iidShotsChannel S (symQubitChannel n p hp0 hp1) x₀ Y).toReal
          else 0)
      ≤ ∑ Y : Fin S → Fin n → Bool, ∑ i : Fin n,
          if qmvBit (fun s ↦ Y s i) ≠ x₀ i then
            (iidShotsChannel S (symQubitChannel n p hp0 hp1) x₀ Y).toReal
          else 0 := Finset.sum_le_sum fun Y _ ↦ hpt Y
    _ = ∑ i : Fin n, ∑ Y : Fin S → Fin n → Bool,
          if qmvBit (fun s ↦ Y s i) ≠ x₀ i then
            (iidShotsChannel S (symQubitChannel n p hp0 hp1) x₀ Y).toReal
          else 0 := Finset.sum_comm
    _ = ∑ i : Fin n, qmvSingleBitErrorProb (x₀ i) S p hp0 hp1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact sum_symQubit_marginal_singleBit n S p hp0 hp1 x₀ i

/-- Multi-qubit QMV error bound (Section III.B): using `S = 2m ≥ ln(n) / (2 ε²)` shots with
`p = 1/2 - ε` gives overall error probability `< (1/2 + ε) / sqrt(π ln n)` for every `x₀`. -/
theorem qmvErrorProb_lt_inv_sqrt_log {n m : ℕ} {ε : ℝ}
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hS : Real.log n / (2 * ε ^ 2) ≤ (2 * m : ℝ)) (x₀ : Fin n → Bool) :
    qmvErrorProb n (2 * m) (1 / 2 - ε) (by linarith) (by linarith) x₀ <
      (1 / 2 + ε) / Real.sqrt (Real.pi * Real.log n) := by
  have hunion :=
    qmvErrorProb_le_sum_singleBit n (2 * m) (1 / 2 - ε) (by linarith) (by linarith) x₀
  have hbit := qmvSingleBitErrorProb_lt_log_bound hn hm hε0 hε1 hS
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_lt : (∑ i : Fin n,
        qmvSingleBitErrorProb (x₀ i) (2 * m) (1 / 2 - ε) (by linarith) (by linarith)) <
      ∑ _i : Fin n, ((1 / 2 + ε) / Real.sqrt (Real.pi * Real.log n)) * (1 / (n : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ ?_
    cases hx : x₀ i
    · exact hbit
    · exact lt_of_le_of_lt
        (qmvSingleBitErrorProb_true_le_false_even m (1 / 2 - ε) (by linarith) (by linarith))
        hbit
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_eq : (∑ _i : Fin n,
        ((1 / 2 + ε) / Real.sqrt (Real.pi * Real.log n)) * (1 / (n : ℝ))) =
      (1 / 2 + ε) / Real.sqrt (Real.pi * Real.log n) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  exact lt_of_le_of_lt hunion (hsum_eq ▸ hsum_lt)

/-! ### Section 5: Comparison with M3 and Observing the Ground-Truth Bitstring -/

/-- Single-shot probability of observing the ground-truth bitstring `x₀` directly is `(1 - p)^n`. -/
theorem prob_observe_true_single_shot (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x₀ : Fin n → Bool) :
    (symQubitChannel n p hp0 hp1 x₀ x₀).toReal = (1 - p) ^ n := by
  rw [toReal_symQubitChannel_apply]
  simp

/-- Probability of observing the ground-truth bitstring `x₀` at least once among `S` independent
shots of `symQubitChannel n p`. -/
noncomputable def prob_observe_true_in_shots (n S : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x₀ : Fin n → Bool) : ℝ :=
  ∑ Y : Fin S → Fin n → Bool,
    if (∃ s : Fin S, Y s = x₀) then
      (iidShotsChannel S (symQubitChannel n p hp0 hp1) x₀ Y).toReal
    else 0

/-- Unfolding lemma for `prob_observe_true_in_shots`. -/
lemma prob_observe_true_in_shots_def (n S : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x₀ : Fin n → Bool) :
    prob_observe_true_in_shots n S p hp0 hp1 x₀ =
      ∑ Y : Fin S → Fin n → Bool,
        if (∃ s : Fin S, Y s = x₀) then
          (iidShotsChannel S (symQubitChannel n p hp0 hp1) x₀ Y).toReal
        else 0 := by
  rfl

/-- `prob_observe_true_in_shots` is nonnegative. -/
theorem prob_observe_true_in_shots_nonneg (n S : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x₀ : Fin n → Bool) :
    0 ≤ prob_observe_true_in_shots n S p hp0 hp1 x₀ := by
  rw [prob_observe_true_in_shots_def]
  refine Finset.sum_nonneg fun Y _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Exact probability of observing `x₀` at least once in `S` i.i.d. shots:
`1 - (1 - (1 - p)^n)^S`. -/
theorem prob_observe_true_in_shots_eq (n S : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x₀ : Fin n → Bool) :
    prob_observe_true_in_shots n S p hp0 hp1 x₀ = 1 - (1 - (1 - p) ^ n) ^ S := by
  rw [prob_observe_true_in_shots_def]
  let μ : PMF (Fin S → Fin n → Bool) := iidShotsChannel S (symQubitChannel n p hp0 hp1) x₀
  have htotal : (∑ Y : Fin S → Fin n → Bool, (μ Y).toReal) = 1 := PMF.sum_toReal_eq_one μ
  have hsplit :
      (∑ Y : Fin S → Fin n → Bool, if (∃ s : Fin S, Y s = x₀) then (μ Y).toReal else 0) +
      (∑ Y : Fin S → Fin n → Bool, if ¬ (∃ s : Fin S, Y s = x₀) then (μ Y).toReal else 0) =
      ∑ Y : Fin S → Fin n → Bool, (μ Y).toReal := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    by_cases h : ∃ s : Fin S, Y s = x₀ <;> simp [h]
  have hcompl : (∑ Y : Fin S → Fin n → Bool,
      if ¬ (∃ s : Fin S, Y s = x₀) then (μ Y).toReal else 0) = (1 - (1 - p) ^ n) ^ S := by
    let g : Fin S → (Fin n → Bool) → ℝ := fun _ y ↦
      if y ≠ x₀ then (symQubitChannel n p hp0 hp1 x₀ y).toReal else 0
    have hprod_eq : ∀ Y : Fin S → Fin n → Bool,
        (if ¬ (∃ s : Fin S, Y s = x₀) then (μ Y).toReal else 0) =
          ∏ s : Fin S, g s (Y s) := by
      intro Y
      by_cases h : ∃ s : Fin S, Y s = x₀
      · simp only [h, not_true_eq_false, ↓reduceIte]
        rcases h with ⟨s, hs⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
        simp [g, hs]
      · simp only [h, not_false_eq_true, ↓reduceIte]
        dsimp only [μ, g]
        rw [toReal_iidShotsChannel_apply]
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        have hs : Y s ≠ x₀ := fun heq ↦ h ⟨s, heq⟩
        simp [hs]
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum g]
    have hsingle : ∀ s : Fin S, (∑ y : Fin n → Bool, g s y) = 1 - (1 - p) ^ n := by
      intro _s
      dsimp only [g]
      have htot1 : (∑ y : Fin n → Bool, (symQubitChannel n p hp0 hp1 x₀ y).toReal) = 1 :=
        PMF.sum_toReal_eq_one (symQubitChannel n p hp0 hp1 x₀)
      have hsp1 : (∑ y : Fin n → Bool,
            if y ≠ x₀ then (symQubitChannel n p hp0 hp1 x₀ y).toReal else 0) +
          (symQubitChannel n p hp0 hp1 x₀ x₀).toReal =
          ∑ y : Fin n → Bool, (symQubitChannel n p hp0 hp1 x₀ y).toReal := by
        have hadd := Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin n → Bool)))
          (f := fun y ↦ if y ≠ x₀ then (symQubitChannel n p hp0 hp1 x₀ y).toReal else 0)
          (g := fun y ↦ if y = x₀ then (symQubitChannel n p hp0 hp1 x₀ y).toReal else 0)
        have hg : (∑ y : Fin n → Bool,
            if y = x₀ then (symQubitChannel n p hp0 hp1 x₀ y).toReal else 0) =
            (symQubitChannel n p hp0 hp1 x₀ x₀).toReal := by simp
        rw [← hg, ← hadd]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y = x₀ <;> simp [hy]
      rw [prob_observe_true_single_shot] at hsp1
      linarith
    simp_rw [hsingle]
    simp
  linarith

/-- Union-bound upper estimate `prob_observe_true_in_shots ≤ S * (1 - p)^n`. -/
theorem prob_observe_true_in_shots_le (n S : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x₀ : Fin n → Bool) :
    prob_observe_true_in_shots n S p hp0 hp1 x₀ ≤ (S : ℝ) * (1 - p) ^ n := by
  rw [prob_observe_true_in_shots_eq]
  set q : ℝ := (1 - p) ^ n
  have hq0 : 0 ≤ q := pow_nonneg (by linarith) n
  have hq1 : q ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hbern : ∀ k : ℕ, 1 - (k : ℝ) * q ≤ (1 - q) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1q : 0 ≤ 1 - q := by linarith
      calc 1 - ((k + 1 : ℕ) : ℝ) * q
          ≤ (1 - (k : ℝ) * q) * (1 - q) := by
            push_cast
            nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg q)]
        _ ≤ (1 - q) ^ k * (1 - q) := mul_le_mul_of_nonneg_right ih h1q
        _ = (1 - q) ^ (k + 1) := (pow_succ (1 - q) k).symm
  linarith [hbern S]

/-- Exponential shot lower bound (Section III.B): any method requiring the ground-truth bitstring
`x₀` to be directly observed with probability at least `δ` needs at least `δ * (1 - p)⁻¹ ^ n`
shots. -/
theorem shots_lower_bound_of_observe_prob {n S : ℕ} {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (x₀ : Fin n → Bool)
    (hδ : δ ≤ prob_observe_true_in_shots n S p hp0 hp1.le x₀) :
    δ * (1 - p)⁻¹ ^ n ≤ (S : ℝ) := by
  have hle : δ ≤ (S : ℝ) * (1 - p) ^ n :=
    le_trans hδ (prob_observe_true_in_shots_le n S p hp0 hp1.le x₀)
  have h1p : 0 < 1 - p := by linarith
  have hinv_nn : 0 ≤ (1 - p)⁻¹ ^ n := by positivity
  calc δ * (1 - p)⁻¹ ^ n
      ≤ (S : ℝ) * (1 - p) ^ n * (1 - p)⁻¹ ^ n := mul_le_mul_of_nonneg_right hle hinv_nn
    _ = (S : ℝ) * ((1 - p) * (1 - p)⁻¹) ^ n := by rw [mul_assoc, ← mul_pow]
    _ = (S : ℝ) := by rw [mul_inv_cancel₀ (ne_of_gt h1p), one_pow, mul_one]

end Papers.arxiv_2402_11830
