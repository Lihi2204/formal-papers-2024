module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miłosz Stypiński, Marcin Niemiec, "Weight
   Equalization Algorithm for Tree Parity Machines", arXiv:2406.00802,
   https://arxiv.org/abs/2406.00802. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.MinEntropy
public import Papers.arxiv_2406_00802.Defs
public import Papers.arxiv_2406_00802.TreeParityMachine

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Mathematical Analysis of the Equalization Phase (Algorithm 1)

This module proves the exact combinatorial, distributional, information-theoretic, and algebraic
properties of Phase 1 (the Equalization phase, `algorithm_1`, `main.tex:135-157`) of Miłosz
Stypiński and Marcin Niemiec, *Weight Equalization Algorithm for Tree Parity Machines*
(`arXiv:2406.00802`).

## Main results

* `equalizeList_counts_balanced`: every pair of symbols differs in output count by at most `1`.
* `equalizeList_count_bounds`, `card_filter_equalizeList_count_eq_succ_div`,
  `equalizeList_count_eq_div_of_dvd`: exact quotient-remainder count spectrum `{q, q + 1}` and
  exact uniformity whenever `|α| ∣ W.length`.
* `equalizeList_dist_uniform_eq`, `equalizeList_dist_uniform_le`,
  `equalizeList_statisticallyClose_uniform`: exact closed-form total variation distance
  `r(|α| - r) / (|α| · T) ≤ |α| / (4 T)` to `Cslib.Probability.PMF.uniformOfFintype α`.
* `entropy_le_entropy_equalizeList`, `entropy_lt_entropy_equalizeList_of_unbalanced`,
  `weightEntropy_le_weightEntropy_equalizeTPM`: global Shannon entropy optimality of Algorithm 1
  via strict concavity of `Real.negMulLog`.
* `minEntropy_le_minEntropy_equalizeList`: global min-entropy optimality via
  `Cslib.Probability.PMF.minEntropy`.
* `equalizeList_idempotent`, `equalizeTPM_idempotent`: strict idempotence of Algorithm 1.
* `equalizeList_getElem_mul_card`, `equalizeList_min_count_of_mod_pos`,
  `eval_benchmark_K3_L8_N60`: deterministic tie-breaking bias at `-L` and exact derivation of the
  paper's `(K, L, N) = (3, 8, 60)` benchmark deviation (`7 / 3060 ≈ 0.0023`, `7 / 180 ≈ 3.89%`,
  `main.tex:195, 236`).
-/

public section

namespace Papers.arxiv_2406_00802

open Cslib.Probability
open scoped Cslib.Probability.PMF

/-! ### Frequency Cache Soundness and Balance Invariant -/

/-- `equalizeList W` is nonempty whenever `W` is nonempty. -/
theorem equalizeList_ne_nil {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    {W : List α} (hW : W ≠ []) : equalizeList W ≠ [] := by
  intro h
  apply hW
  apply List.eq_nil_of_length_eq_zero
  rw [← length_equalizeList, h]
  rfl

/-- A frequency table `F : α → ℕ` is balanced if no two counts differ by more than `1`. -/
def IsBalanced {α : Type*} (F : α → ℕ) : Prop :=
  ∀ u v : α, F u ≤ F v + 1

/-- Characterization of `IsBalanced F`. -/
theorem isBalanced_iff {α : Type*} {F : α → ℕ} :
    IsBalanced F ↔ ∀ u v : α, F u ≤ F v + 1 := by
  rfl

/-- On a balanced frequency cache `F`, every step of Algorithm 1 chooses an element of
`argmin F`. -/
theorem equalizeStep_isArgmin_of_balanced {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    {F : α → ℕ} (hF : IsBalanced F) (w : α) :
    IsArgmin F (equalizeStep F w).1 := by
  by_cases hmax : IsArgmax F w
  · rw [equalizeStep_fst_of_isArgmax hmax]
    exact minArgmin_isArgmin F
  · rw [equalizeStep_fst_of_not_isArgmax hmax]
    rw [isArgmax_iff] at hmax
    push Not at hmax
    obtain ⟨b, hb⟩ := hmax
    rw [isArgmin_iff]
    intro c
    have hbc := isBalanced_iff.mp hF b c
    omega

/-- `equalizeStep` preserves the balance invariant `∀ u v, F u ≤ F v + 1`. -/
theorem equalizeStep_preserves_balanced {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    {F : α → ℕ} (hF : IsBalanced F) (w : α) :
    IsBalanced (equalizeStep F w).2 := by
  have hmin := equalizeStep_isArgmin_of_balanced hF w
  rw [equalizeStep_snd, isBalanced_iff]
  intro u v
  set w' := (equalizeStep F w).1
  have hv_le : F v ≤ Function.update F w' (F w' + 1) v := by
    by_cases hvw : v = w'
    · subst hvw
      simp
    · simp [hvw]
  by_cases huw : u = w'
  · subst huw
    simp only [Function.update_self]
    have hle := isArgmin_iff.mp hmin v
    omega
  · simp only [Function.update_of_ne huw]
    have hbal := isBalanced_iff.mp hF u v
    omega

/-- Cache soundness: after processing `W` from initial cache `F`, the final cache equals `F`
plus the output occurrence counts. -/
theorem equalizeListAux_snd_eq_add_count {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    [BEq α] [LawfulBEq α] (F : α → ℕ) (W : List α) (a : α) :
    (equalizeListAux F W).2 a = F a + (equalizeListAux F W).1.count a := by
  induction W generalizing F with
  | nil => simp
  | cons w ws ih =>
    rw [equalizeListAux_cons]
    dsimp only
    rw [ih, equalizeStep_snd, List.count_cons]
    set w' := (equalizeStep F w).1
    by_cases ha : a = w'
    · subst ha
      simp
      omega
    · have hne : w' ≠ a := Ne.symm ha
      simp [ha, hne]

/-- Starting from the zero cache, the final cache of Algorithm 1 equals the output count of each
symbol (`main.tex:142, 150`). -/
theorem equalizeList_count_eq_final_cache {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    [BEq α] [LawfulBEq α] (W : List α) (a : α) :
    (equalizeListAux (fun _ : α ↦ 0) W).2 a = (equalizeList W).count a := by
  rw [equalizeList_eq, equalizeListAux_snd_eq_add_count]
  simp

/-- `equalizeListAux` preserves the balance invariant across any list `W`. -/
theorem equalizeListAux_balanced {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    {F : α → ℕ} (hF : IsBalanced F) (W : List α) :
    IsBalanced (equalizeListAux F W).2 := by
  induction W generalizing F with
  | nil => simpa using hF
  | cons w ws ih =>
    rw [equalizeListAux_cons]
    exact ih (equalizeStep_preserves_balanced hF w)

/-- Core balance theorem for Algorithm 1: in `equalizeList W`, any two symbols differ in count
by at most `1`. -/
theorem equalizeList_counts_balanced {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    [BEq α] [LawfulBEq α] (W : List α) : IsBalanced (fun a : α ↦ (equalizeList W).count a) := by
  have h0 : IsBalanced (fun _ : α ↦ 0) := by
    rw [isBalanced_iff]
    intro _ _
    omega
  have hbal := equalizeListAux_balanced h0 W
  rw [isBalanced_iff] at hbal ⊢
  intro u v
  simpa [equalizeList_count_eq_final_cache] using hbal u v

/-- The sum of symbol counts over a finite type equals the list length. -/
theorem sum_list_count {α : Type*} [Fintype α] [BEq α] [LawfulBEq α] (l : List α) :
    ∑ a : α, l.count a = l.length := by
  classical
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq, Finset.sum_add_distrib, ih]
    have h1 : (∑ a : α, if x = a then 1 else 0) = 1 := by simp
    omega

/-! ### Exact Quotient-Remainder Count Spectrum -/

/-- Exact count bounds for any balanced count function `c : α → ℕ` summing to `T`. -/
theorem balanced_count_bounds {α : Type*} [Fintype α] [Nonempty α]
    {c : α → ℕ} (hbal : IsBalanced c) {T : ℕ} (hsum : ∑ a : α, c a = T) (a : α) :
    T / Fintype.card α ≤ c a ∧ c a ≤ T / Fintype.card α + 1 := by
  have hk : 0 < Fintype.card α := Fintype.card_pos
  have hdiv : Fintype.card α * (T / Fintype.card α) + T % Fintype.card α = T :=
    Nat.div_add_mod T (Fintype.card α)
  have hmod : T % Fintype.card α < Fintype.card α := Nat.mod_lt T hk
  constructor
  · by_contra hlt
    push Not at hlt
    have hall : ∀ b : α, c b ≤ T / Fintype.card α := fun b ↦ by
      have := isBalanced_iff.mp hbal b a
      omega
    have hstrict : ∑ b : α, c b < ∑ _b : α, (T / Fintype.card α) :=
      Finset.sum_lt_sum (fun b _ ↦ hall b) ⟨a, Finset.mem_univ a, hlt⟩
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hstrict
    omega
  · by_contra hgt
    push Not at hgt
    have hall : ∀ b : α, T / Fintype.card α + 1 ≤ c b := fun b ↦ by
      have := isBalanced_iff.mp hbal a b
      omega
    have hge : ∑ _b : α, (T / Fintype.card α + 1) ≤ ∑ b : α, c b :=
      Finset.sum_le_sum fun b _ ↦ hall b
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hge
    have hmul : Fintype.card α * (T / Fintype.card α + 1) =
        Fintype.card α * (T / Fintype.card α) + Fintype.card α := by
      rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Exact multiplicity spectrum of any balanced count function `c : α → ℕ` summing to `T`:
exactly `T % |α|` symbols have count `T / |α| + 1`. -/
theorem balanced_card_filter_eq_succ_div {α : Type*} [Fintype α] [Nonempty α]
    {c : α → ℕ} (hbal : IsBalanced c) {T : ℕ} (hsum : ∑ a : α, c a = T) :
    (Finset.univ.filter fun a : α ↦ c a = T / Fintype.card α + 1).card =
      T % Fintype.card α := by
  have hdiv : Fintype.card α * (T / Fintype.card α) + T % Fintype.card α = T :=
    Nat.div_add_mod T (Fintype.card α)
  have hsplit : ∀ a : α,
      c a = T / Fintype.card α + if c a = T / Fintype.card α + 1 then 1 else 0 := by
    intro a
    obtain ⟨h1, h2⟩ := balanced_count_bounds hbal hsum a
    by_cases h : c a = T / Fintype.card α + 1
    · simp [h]
    · simp [h]
      omega
  have hsum' : ∑ a : α, c a =
      Fintype.card α * (T / Fintype.card α) +
        (Finset.univ.filter fun a : α ↦ c a = T / Fintype.card α + 1).card := by
    calc
      ∑ a : α, c a =
          ∑ a : α, (T / Fintype.card α + if c a = T / Fintype.card α + 1 then 1 else 0) :=
        Finset.sum_congr rfl fun a _ ↦ hsplit a
      _ = (∑ _a : α, (T / Fintype.card α)) +
            ∑ a : α, (if c a = T / Fintype.card α + 1 then 1 else 0) := Finset.sum_add_distrib
      _ = Fintype.card α * (T / Fintype.card α) +
            (Finset.univ.filter fun a : α ↦ c a = T / Fintype.card α + 1).card := by
        simp [Finset.sum_const, smul_eq_mul, Finset.sum_boole]
  omega

/-- Every symbol appears either `⌊T / |α|⌋` or `⌊T / |α|⌋ + 1` times in `equalizeList W`. -/
theorem equalizeList_count_bounds {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    [BEq α] [LawfulBEq α] (W : List α) (a : α) :
    W.length / Fintype.card α ≤ (equalizeList W).count a ∧
      (equalizeList W).count a ≤ W.length / Fintype.card α + 1 := by
  have hsum : ∑ b : α, (equalizeList W).count b = W.length := by
    rw [sum_list_count, length_equalizeList]
  exact balanced_count_bounds (equalizeList_counts_balanced W) hsum a

/-- Exactly `W.length % |α|` symbols achieve the upper count `W.length / |α| + 1` in
`equalizeList W`. -/
theorem card_filter_equalizeList_count_eq_succ_div {α : Type*} [Fintype α] [LinearOrder α]
    [Nonempty α] [BEq α] [LawfulBEq α] (W : List α) :
    (Finset.univ.filter fun a : α ↦
        (equalizeList W).count a = W.length / Fintype.card α + 1).card =
      W.length % Fintype.card α := by
  have hsum : ∑ b : α, (equalizeList W).count b = W.length := by
    rw [sum_list_count, length_equalizeList]
  exact balanced_card_filter_eq_succ_div (equalizeList_counts_balanced W) hsum

/-- Exactly `|α| - W.length % |α|` symbols achieve the lower count `W.length / |α|` in
`equalizeList W`. -/
theorem card_filter_equalizeList_count_eq_div {α : Type*} [Fintype α] [LinearOrder α]
    [Nonempty α] [BEq α] [LawfulBEq α] (W : List α) :
    (Finset.univ.filter fun a : α ↦
        (equalizeList W).count a = W.length / Fintype.card α).card =
      Fintype.card α - W.length % Fintype.card α := by
  have hcompl :
      (Finset.univ.filter fun a : α ↦
          (equalizeList W).count a = W.length / Fintype.card α).card +
        (Finset.univ.filter fun a : α ↦
          (equalizeList W).count a = W.length / Fintype.card α + 1).card = Fintype.card α := by
    have hdisj : Disjoint
        (Finset.univ.filter fun a : α ↦ (equalizeList W).count a = W.length / Fintype.card α)
        (Finset.univ.filter fun a : α ↦
          (equalizeList W).count a = W.length / Fintype.card α + 1) := by
      rw [Finset.disjoint_filter]
      intro a _ h1 h2
      omega
    have hunion :
        (Finset.univ.filter fun a : α ↦ (equalizeList W).count a = W.length / Fintype.card α) ∪
          (Finset.univ.filter fun a : α ↦
            (equalizeList W).count a = W.length / Fintype.card α + 1) = Finset.univ := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨h1, h2⟩ := equalizeList_count_bounds W a
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hhi := card_filter_equalizeList_count_eq_succ_div W
  omega

/-- When `|α| ∣ W.length`, every symbol appears with exact multiplicity `W.length / |α|` in
`equalizeList W`. -/
theorem equalizeList_count_eq_div_of_dvd {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    [BEq α] [LawfulBEq α] (W : List α) (hdvd : Fintype.card α ∣ W.length) (a : α) :
    (equalizeList W).count a = W.length / Fintype.card α := by
  have hcard0 : (Finset.univ.filter fun b : α ↦
      (equalizeList W).count b = W.length / Fintype.card α + 1).card = 0 := by
    rw [card_filter_equalizeList_count_eq_succ_div, Nat.dvd_iff_mod_eq_zero.mp hdvd]
  have hempty := Finset.card_eq_zero.mp hcard0
  have hne : (equalizeList W).count a ≠ W.length / Fintype.card α + 1 := by
    intro h
    have hmem : a ∈ Finset.univ.filter fun b : α ↦
        (equalizeList W).count b = W.length / Fintype.card α + 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty a hmem
  obtain ⟨h1, h2⟩ := equalizeList_count_bounds W a
  omega

/-! ### Exact Pointwise Deviation and Total Variation Distance to Uniform -/

/-- Exact uniformity: when `|α| ∣ W.length`, the empirical distribution after Algorithm 1 is
literally `Cslib.Probability.PMF.uniformOfFintype α`. -/
theorem equalizeList_empiricalPMF_eq_uniform_of_dvd {α : Type*} [Fintype α] [LinearOrder α]
    [Nonempty α] (W : List α) (hW : W ≠ []) (hdvd : Fintype.card α ∣ W.length) :
    empiricalPMF (equalizeList W) (equalizeList_ne_nil hW) = PMF.uniformOfFintype α := by
  ext a
  rw [empiricalPMF_apply, PMF.uniformOfFintype_apply, length_equalizeList,
    equalizeList_count_eq_div_of_dvd W hdvd a]
  have hk : 0 < Fintype.card α := Fintype.card_pos
  have hT : 0 < W.length := List.length_pos_of_ne_nil hW
  have hk_ne : (Fintype.card α : ENNReal) ≠ 0 := by exact_mod_cast hk.ne'
  have hk_top : (Fintype.card α : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hT_ne : (W.length : ENNReal) ≠ 0 := by exact_mod_cast hT.ne'
  have hT_top : (W.length : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmul : (Fintype.card α : ENNReal) * ((W.length / Fintype.card α : ℕ) : ENNReal) =
      (W.length : ENNReal) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  rw [ENNReal.div_eq_inv_mul]
  calc
    (W.length : ENNReal)⁻¹ * ((W.length / Fintype.card α : ℕ) : ENNReal)
        = ((Fintype.card α : ENNReal)⁻¹ * (Fintype.card α : ENNReal)) *
            ((W.length : ENNReal)⁻¹ * ((W.length / Fintype.card α : ℕ) : ENNReal)) := by
          rw [ENNReal.inv_mul_cancel hk_ne hk_top, one_mul]
    _ = (Fintype.card α : ENNReal)⁻¹ *
          ((W.length : ENNReal)⁻¹ *
            ((Fintype.card α : ENNReal) * ((W.length / Fintype.card α : ℕ) : ENNReal))) := by
          ring
    _ = (Fintype.card α : ENNReal)⁻¹ := by
          rw [hmul, ENNReal.inv_mul_cancel hT_ne hT_top, mul_one]

/-- Exact signed deviation from `1 / |α|` for each symbol in `equalizeList W`. -/
theorem equalizeList_prob_sub_uniform {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    [BEq α] [LawfulBEq α] (W : List α) (hW : W ≠ []) (a : α) :
    ((equalizeList W).count a = W.length / Fintype.card α + 1 →
        (empiricalPMF (equalizeList W) (equalizeList_ne_nil hW) a).toReal -
            (PMF.uniformOfFintype α a).toReal =
          ((Fintype.card α - W.length % Fintype.card α : ℕ) : ℝ) /
            ((Fintype.card α : ℝ) * (W.length : ℝ))) ∧
      ((equalizeList W).count a = W.length / Fintype.card α →
        (PMF.uniformOfFintype α a).toReal -
            (empiricalPMF (equalizeList W) (equalizeList_ne_nil hW) a).toReal =
          ((W.length % Fintype.card α : ℕ) : ℝ) /
            ((Fintype.card α : ℝ) * (W.length : ℝ))) := by
  have hk_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have hT_pos : (0 : ℝ) < (W.length : ℝ) := by exact_mod_cast List.length_pos_of_ne_nil hW
  have hmod_le : W.length % Fintype.card α ≤ Fintype.card α :=
    (Nat.mod_lt W.length Fintype.card_pos).le
  have hdiv_real : (Fintype.card α : ℝ) * ((W.length / Fintype.card α : ℕ) : ℝ) +
      ((W.length % Fintype.card α : ℕ) : ℝ) = (W.length : ℝ) := by
    exact_mod_cast Nat.div_add_mod W.length (Fintype.card α)
  have hunif : (PMF.uniformOfFintype α a).toReal = (1 : ℝ) / (Fintype.card α : ℝ) := by
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  rw [empiricalPMF_apply_toReal, length_equalizeList, hunif]
  constructor
  · intro hhi
    rw [hhi, Nat.cast_add, Nat.cast_one, Nat.cast_sub hmod_le]
    field_simp
    linarith
  · intro hlo
    rw [hlo]
    field_simp
    linarith

/-- Pointwise deviation of every symbol probability after Algorithm 1 from `1 / |α|` is strictly
less than `1 / W.length`. -/
theorem equalizeList_pointwise_deviation_lt {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    (W : List α) (hW : W ≠ []) (a : α) :
    |(empiricalPMF (equalizeList W) (equalizeList_ne_nil hW) a).toReal -
        (PMF.uniformOfFintype α a).toReal| <
      1 / (W.length : ℝ) := by
  have hk_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have hT_pos : (0 : ℝ) < (W.length : ℝ) := by exact_mod_cast List.length_pos_of_ne_nil hW
  have hr_lt : W.length % Fintype.card α < Fintype.card α := Nat.mod_lt W.length Fintype.card_pos
  have hdev := equalizeList_prob_sub_uniform W hW a
  obtain ⟨h1, h2⟩ := equalizeList_count_bounds W a
  rcases Nat.lt_or_eq_of_le h1 with hlt | heq
  · have hhi : (equalizeList W).count a = W.length / Fintype.card α + 1 := by omega
    have hdiff := hdev.1 hhi
    have hpos : 0 < W.length % Fintype.card α := by
      by_contra hr0
      have hdvd : Fintype.card α ∣ W.length := Nat.dvd_of_mod_eq_zero (by omega)
      have := equalizeList_count_eq_div_of_dvd W hdvd a
      omega
    have hnn : 0 ≤ ((Fintype.card α - W.length % Fintype.card α : ℕ) : ℝ) /
        ((Fintype.card α : ℝ) * (W.length : ℝ)) := by positivity
    rw [hdiff, abs_of_nonneg hnn]
    rw [div_lt_div_iff₀ (mul_pos hk_pos hT_pos) hT_pos]
    have hsub : ((Fintype.card α - W.length % Fintype.card α : ℕ) : ℝ) < (Fintype.card α : ℝ) := by
      have : Fintype.card α - W.length % Fintype.card α < Fintype.card α := by omega
      exact_mod_cast this
    nlinarith
  · have hlo : (equalizeList W).count a = W.length / Fintype.card α := heq.symm
    have hdiff := hdev.2 hlo
    have hnn : 0 ≤ ((W.length % Fintype.card α : ℕ) : ℝ) /
        ((Fintype.card α : ℝ) * (W.length : ℝ)) := by positivity
    rw [abs_sub_comm, hdiff, abs_of_nonneg hnn]
    rw [div_lt_div_iff₀ (mul_pos hk_pos hT_pos) hT_pos]
    have hr_real : ((W.length % Fintype.card α : ℕ) : ℝ) < (Fintype.card α : ℝ) := by
      exact_mod_cast hr_lt
    nlinarith

/-- Exact closed-form total variation distance (`Cslib.Probability.PMF.dist`) between the
equalized empirical distribution and `PMF.uniformOfFintype α`:
`dist(p_eq, U) = r (|α| - r) / (|α| · T)`, completely independent of the input weights `W`. -/
theorem equalizeList_dist_uniform_eq {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    (W : List α) (hW : W ≠ []) :
    dist (empiricalPMF (equalizeList W) (equalizeList_ne_nil hW)) (PMF.uniformOfFintype α) =
      ((W.length % Fintype.card α : ℕ) : ℝ) *
        ((Fintype.card α - W.length % Fintype.card α : ℕ) : ℝ) /
          ((Fintype.card α : ℝ) * (W.length : ℝ)) := by
  let S_hi := Finset.univ.filter fun a : α ↦
    (equalizeList W).count a = W.length / Fintype.card α + 1
  let S_lo := Finset.univ.filter fun a : α ↦
    (equalizeList W).count a = W.length / Fintype.card α
  have hdisj : Disjoint S_hi S_lo := by
    rw [Finset.disjoint_filter]
    intro a _ h1 h2
    omega
  have hunion : S_hi ∪ S_lo = Finset.univ := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S_hi, S_lo]
    obtain ⟨h1, h2⟩ := equalizeList_count_bounds W a
    omega
  rw [PMF.dist_eq, ← hunion, Finset.sum_union hdisj]
  have hsum_hi :
      ∑ a ∈ S_hi, |(empiricalPMF (equalizeList W) (equalizeList_ne_nil hW) a).toReal -
          (PMF.uniformOfFintype α a).toReal| =
        ((W.length % Fintype.card α : ℕ) : ℝ) *
          (((Fintype.card α - W.length % Fintype.card α : ℕ) : ℝ) /
            ((Fintype.card α : ℝ) * (W.length : ℝ))) := by
    have hterm : ∀ a ∈ S_hi,
        |(empiricalPMF (equalizeList W) (equalizeList_ne_nil hW) a).toReal -
            (PMF.uniformOfFintype α a).toReal| =
          ((Fintype.card α - W.length % Fintype.card α : ℕ) : ℝ) /
            ((Fintype.card α : ℝ) * (W.length : ℝ)) := by
      intro a ha
      have hcnt : (equalizeList W).count a = W.length / Fintype.card α + 1 :=
        (Finset.mem_filter.mp ha).2
      rw [(equalizeList_prob_sub_uniform W hW a).1 hcnt, abs_of_nonneg (by positivity)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : S_hi.card = W.length % Fintype.card α :=
      card_filter_equalizeList_count_eq_succ_div W
    rw [hcard]
  have hsum_lo :
      ∑ a ∈ S_lo, |(empiricalPMF (equalizeList W) (equalizeList_ne_nil hW) a).toReal -
          (PMF.uniformOfFintype α a).toReal| =
        ((Fintype.card α - W.length % Fintype.card α : ℕ) : ℝ) *
          (((W.length % Fintype.card α : ℕ) : ℝ) /
            ((Fintype.card α : ℝ) * (W.length : ℝ))) := by
    have hterm : ∀ a ∈ S_lo,
        |(empiricalPMF (equalizeList W) (equalizeList_ne_nil hW) a).toReal -
            (PMF.uniformOfFintype α a).toReal| =
          ((W.length % Fintype.card α : ℕ) : ℝ) /
            ((Fintype.card α : ℝ) * (W.length : ℝ)) := by
      intro a ha
      have hcnt : (equalizeList W).count a = W.length / Fintype.card α :=
        (Finset.mem_filter.mp ha).2
      rw [abs_sub_comm, (equalizeList_prob_sub_uniform W hW a).2 hcnt,
        abs_of_nonneg (by positivity)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : S_lo.card = Fintype.card α - W.length % Fintype.card α :=
      card_filter_equalizeList_count_eq_div W
    rw [hcard]
  rw [hsum_hi, hsum_lo]
  ring

/-- Worst-case total variation distance upper bound `dist(p_eq, U) ≤ |α| / (4 · W.length)`. -/
theorem equalizeList_dist_uniform_le {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    (W : List α) (hW : W ≠ []) :
    dist (empiricalPMF (equalizeList W) (equalizeList_ne_nil hW)) (PMF.uniformOfFintype α) ≤
      (Fintype.card α : ℝ) / (4 * (W.length : ℝ)) := by
  rw [equalizeList_dist_uniform_eq W hW]
  have hk_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have hT_pos : (0 : ℝ) < (W.length : ℝ) := by exact_mod_cast List.length_pos_of_ne_nil hW
  have hr_le : W.length % Fintype.card α ≤ Fintype.card α :=
    (Nat.mod_lt W.length Fintype.card_pos).le
  rw [Nat.cast_sub hr_le, div_le_div_iff₀ (mul_pos hk_pos hT_pos) (by positivity)]
  have hsq : (0 : ℝ) ≤ (2 * ((W.length % Fintype.card α : ℕ) : ℝ) - (Fintype.card α : ℝ)) ^ 2 :=
    sq_nonneg _
  nlinarith

/-- Statistical closeness certificate in `Cslib.Probability.PMF.StatisticallyClose`: the
equalized empirical distribution is `(|α| / (4 · W.length))`-close to uniform. -/
theorem equalizeList_statisticallyClose_uniform {α : Type*} [Fintype α] [LinearOrder α]
    [Nonempty α] (W : List α) (hW : W ≠ []) :
    PMF.StatisticallyClose (empiricalPMF (equalizeList W) (equalizeList_ne_nil hW))
      (PMF.uniformOfFintype α)
      ⟨(Fintype.card α : ℝ) / (4 * (W.length : ℝ)), by positivity⟩ :=
  equalizeList_dist_uniform_le W hW

/-! ### Global Shannon Entropy Optimality via Concavity of `Real.negMulLog` -/

/-- One unit transfer from a strictly larger count `a` to a smaller count `b` (`b + 2 ≤ a`)
strictly increases `negMulLog(a / T) + negMulLog(b / T)`. -/
private theorem negMulLog_transfer_strict_lt {a b : ℕ} {T : ℝ} (hT : 0 < T) (hab : b + 2 ≤ a) :
    Real.negMulLog ((a : ℝ) / T) + Real.negMulLog ((b : ℝ) / T) <
      Real.negMulLog (((a - 1 : ℕ) : ℝ) / T) + Real.negMulLog (((b + 1 : ℕ) : ℝ) / T) := by
  let x : ℝ := (b : ℝ) / T
  let y : ℝ := (a : ℝ) / T
  let d : ℝ := ((a - b : ℕ) : ℝ)
  have hd_ge : (2 : ℝ) ≤ d := by
    change (2 : ℝ) ≤ ((a - b : ℕ) : ℝ)
    exact_mod_cast (by omega : 2 ≤ a - b)
  have hd_pos : 0 < d := by linarith
  let t : ℝ := 1 / d
  have ht_pos : 0 < t := by positivity
  have h1t_pos : 0 < 1 - t := by
    have : t < 1 := by
      change 1 / d < 1
      rw [div_lt_one hd_pos]
      linarith
    linarith
  have hx_mem : x ∈ Set.Ici (0 : ℝ) := by
    change 0 ≤ (b : ℝ) / T
    positivity
  have hy_mem : y ∈ Set.Ici (0 : ℝ) := by
    change 0 ≤ (a : ℝ) / T
    positivity
  have hxy : x ≠ y := by
    intro heq
    have hmul : ((b : ℝ) / T) * T = ((a : ℝ) / T) * T := congrArg (· * T) heq
    rw [div_mul_cancel₀ _ hT.ne', div_mul_cancel₀ _ hT.ne'] at hmul
    have : b = a := by exact_mod_cast hmul
    omega
  have h1 := Real.strictConcaveOn_negMulLog.2 hx_mem hy_mem hxy h1t_pos ht_pos (by ring)
  have h2 := Real.strictConcaveOn_negMulLog.2 hx_mem hy_mem hxy ht_pos h1t_pos (by ring)
  have hcast_ab : ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub (by omega : b ≤ a)
  have hcast_a1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
  have hsub_ne : (a : ℝ) - (b : ℝ) ≠ 0 := by
    have : (b : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : b < a)
    linarith
  have hcomb1 : (1 - t) • x + t • y = (((b + 1 : ℕ) : ℝ) / T) := by
    simp only [smul_eq_mul, x, y, t, d, hcast_ab, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hcomb2 : t • x + (1 - t) • y = (((a - 1 : ℕ) : ℝ) / T) := by
    simp only [smul_eq_mul, x, y, t, d, hcast_ab, hcast_a1]
    field_simp
    ring
  rw [hcomb1] at h1
  rw [hcomb2] at h2
  simp only [smul_eq_mul] at h1 h2
  linarith

/-- Any two balanced count vectors with the same total `T` yield identical
`∑ negMulLog (c a / T)`. -/
private theorem sum_negMulLog_eq_of_balanced {α : Type*} [Fintype α] [Nonempty α]
    {f g : α → ℕ} (hf : IsBalanced f) (hg : IsBalanced g)
    {T : ℕ} (hsumf : ∑ a : α, f a = T) (hsumg : ∑ a : α, g a = T) :
    ∑ a : α, Real.negMulLog ((f a : ℝ) / (T : ℝ)) =
      ∑ a : α, Real.negMulLog ((g a : ℝ) / (T : ℝ)) := by
  classical
  have eval_bal : ∀ {c : α → ℕ}, IsBalanced c → ∑ a : α, c a = T →
      ∑ a : α, Real.negMulLog ((c a : ℝ) / (T : ℝ)) =
        ((T % Fintype.card α : ℕ) : ℝ) *
            Real.negMulLog (((T / Fintype.card α + 1 : ℕ) : ℝ) / (T : ℝ)) +
          ((Fintype.card α - T % Fintype.card α : ℕ) : ℝ) *
            Real.negMulLog (((T / Fintype.card α : ℕ) : ℝ) / (T : ℝ)) := by
    intro c hc hsumc
    let S_hi := Finset.univ.filter fun a : α ↦ c a = T / Fintype.card α + 1
    let S_lo := Finset.univ.filter fun a : α ↦ c a = T / Fintype.card α
    have hdisj : Disjoint S_hi S_lo := by
      rw [Finset.disjoint_filter]
      intro a _ h1 h2
      omega
    have hunion : S_hi ∪ S_lo = Finset.univ := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        S_hi, S_lo]
      obtain ⟨h1, h2⟩ := balanced_count_bounds hc hsumc a
      omega
    have hcard_hi : S_hi.card = T % Fintype.card α :=
      balanced_card_filter_eq_succ_div hc hsumc
    have hcard_lo : S_lo.card = Fintype.card α - T % Fintype.card α := by
      have htot : S_hi.card + S_lo.card = Fintype.card α := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      omega
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ a ∈ S_hi, Real.negMulLog ((c a : ℝ) / (T : ℝ)) =
        ((T % Fintype.card α : ℕ) : ℝ) *
          Real.negMulLog (((T / Fintype.card α + 1 : ℕ) : ℝ) / (T : ℝ)) := by
      rw [Finset.sum_congr rfl (fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]),
        Finset.sum_const, hcard_hi, nsmul_eq_mul]
    have h2 : ∑ a ∈ S_lo, Real.negMulLog ((c a : ℝ) / (T : ℝ)) =
        ((Fintype.card α - T % Fintype.card α : ℕ) : ℝ) *
          Real.negMulLog (((T / Fintype.card α : ℕ) : ℝ) / (T : ℝ)) := by
      rw [Finset.sum_congr rfl (fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]),
        Finset.sum_const, hcard_lo, nsmul_eq_mul]
    rw [h1, h2]
  rw [eval_bal hf hsumf, eval_bal hg hsumg]

/-- Majorization theorem for discrete counts: any count vector `f` summing to `T > 0` has
`∑ negMulLog(f a / T) ≤ ∑ negMulLog(g a / T)` for any balanced count vector `g` summing to `T`,
with strict inequality whenever `f` is unbalanced. -/
private theorem sum_negMulLog_le_balanced {α : Type*} [Fintype α] [Nonempty α]
    {g : α → ℕ} (hg : IsBalanced g) {T : ℕ} (hT : 0 < T) (hsumg : ∑ a : α, g a = T) :
    ∀ (M : ℕ) (f : α → ℕ), (∑ a : α, (f a) ^ 2 ≤ M) → (∑ a : α, f a = T) →
      (∑ a : α, Real.negMulLog ((f a : ℝ) / (T : ℝ)) ≤
          ∑ a : α, Real.negMulLog ((g a : ℝ) / (T : ℝ))) ∧
        (¬ IsBalanced f →
          ∑ a : α, Real.negMulLog ((f a : ℝ) / (T : ℝ)) <
            ∑ a : α, Real.negMulLog ((g a : ℝ) / (T : ℝ))) := by
  classical
  intro M
  induction M with
  | zero =>
    intro f hsq hsumf
    have hf0 : ∀ a : α, f a = 0 := by
      intro a
      have hle : (f a) ^ 2 ≤ ∑ b : α, (f b) ^ 2 :=
        Finset.single_le_sum (f := fun b : α ↦ (f b) ^ 2) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ a)
      have h0 : (f a) ^ 2 = 0 := by omega
      exact sq_eq_zero_iff.mp h0
    have hT0 : T = 0 := by
      rw [← hsumf]
      exact Finset.sum_eq_zero fun a _ ↦ hf0 a
    omega
  | succ M ih =>
    intro f hsq hsumf
    by_cases hbal : IsBalanced f
    · exact ⟨le_of_eq (sum_negMulLog_eq_of_balanced hbal hg hsumf hsumg), fun h ↦ absurd hbal h⟩
    · have hunb : ∃ u v : α, f v + 2 ≤ f u := by
        rw [isBalanced_iff] at hbal
        push Not at hbal
        obtain ⟨u, v, huv⟩ := hbal
        exact ⟨u, v, by omega⟩
      obtain ⟨u, v, huv⟩ := hunb
      have hne : u ≠ v := by
        intro h
        subst h
        omega
      let f' : α → ℕ := Function.update (Function.update f u (f u - 1)) v (f v + 1)
      have hf'_u : f' u = f u - 1 := by simp [f', hne]
      have hf'_v : f' v = f v + 1 := by simp [f']
      have hf'_other : ∀ a : α, a ≠ u → a ≠ v → f' a = f a := by
        intro a hau hav
        simp [f', hau, hav]
      have hpair : ∀ (F : α → ℝ),
          ∑ a : α, F a = F u + F v + ∑ a ∈ (Finset.univ.erase u).erase v, F a := by
        intro F
        have hv_mem : v ∈ Finset.univ.erase u :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
        rw [← Finset.add_sum_erase Finset.univ F (Finset.mem_univ u),
          ← Finset.add_sum_erase (Finset.univ.erase u) F hv_mem]
        ring
      have hpairNat : ∀ (F : α → ℕ),
          ∑ a : α, F a = F u + F v + ∑ a ∈ (Finset.univ.erase u).erase v, F a := by
        intro F
        have hv_mem : v ∈ Finset.univ.erase u :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
        rw [← Finset.add_sum_erase Finset.univ F (Finset.mem_univ u),
          ← Finset.add_sum_erase (Finset.univ.erase u) F hv_mem]
        omega
      have hsum_f' : ∑ a : α, f' a = T := by
        rw [hpairNat f', ← hsumf, hpairNat f, hf'_u, hf'_v]
        have hrest : ∑ a ∈ (Finset.univ.erase u).erase v, f' a =
            ∑ a ∈ (Finset.univ.erase u).erase v, f a := by
          apply Finset.sum_congr rfl
          intro a ha
          have hav : a ≠ v := (Finset.mem_erase.mp ha).1
          have hau : a ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          exact hf'_other a hau hav
        rw [hrest]
        omega
      have hsq_lt : ∑ a : α, (f' a) ^ 2 < ∑ a : α, (f a) ^ 2 := by
        rw [hpairNat (fun a ↦ (f' a) ^ 2), hpairNat (fun a ↦ (f a) ^ 2), hf'_u, hf'_v]
        have hrest : ∑ a ∈ (Finset.univ.erase u).erase v, (f' a) ^ 2 =
            ∑ a ∈ (Finset.univ.erase u).erase v, (f a) ^ 2 := by
          apply Finset.sum_congr rfl
          intro a ha
          have hav : a ≠ v := (Finset.mem_erase.mp ha).1
          have hau : a ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          rw [hf'_other a hau hav]
        rw [hrest]
        have hstep : (f u - 1) ^ 2 + (f v + 1) ^ 2 < (f u) ^ 2 + (f v) ^ 2 := by
          have ha1 : 1 ≤ f u := by omega
          zify [ha1]
          nlinarith
        omega
      have hsq_le_M : ∑ a : α, (f' a) ^ 2 ≤ M := by omega
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
      have hstrict : ∑ a : α, Real.negMulLog ((f a : ℝ) / (T : ℝ)) <
          ∑ a : α, Real.negMulLog ((f' a : ℝ) / (T : ℝ)) := by
        rw [hpair (fun a ↦ Real.negMulLog ((f a : ℝ) / (T : ℝ))),
          hpair (fun a ↦ Real.negMulLog ((f' a : ℝ) / (T : ℝ))), hf'_u, hf'_v]
        have hrest :
            ∑ a ∈ (Finset.univ.erase u).erase v, Real.negMulLog ((f' a : ℝ) / (T : ℝ)) =
              ∑ a ∈ (Finset.univ.erase u).erase v, Real.negMulLog ((f a : ℝ) / (T : ℝ)) := by
          apply Finset.sum_congr rfl
          intro a ha
          have hav : a ≠ v := (Finset.mem_erase.mp ha).1
          have hau : a ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          rw [hf'_other a hau hav]
        rw [hrest]
        have htr := negMulLog_transfer_strict_lt hT_pos huv
        linarith
      have hih := (ih f' hsq_le_M hsum_f').1
      exact ⟨le_of_lt (lt_of_lt_of_le hstrict hih), fun _ ↦ lt_of_lt_of_le hstrict hih⟩

/-- The Shannon entropy after Algorithm 1 depends only on the list length `W.length`, not on the
entries of `W`. -/
theorem entropy_equalizeList_eq_of_length_eq {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    (W₁ W₂ : List α) (h₁ : W₁ ≠ []) (h₂ : W₂ ≠ []) (hlen : W₁.length = W₂.length) :
    PMF.entropy (empiricalPMF (equalizeList W₁) (equalizeList_ne_nil h₁)) =
      PMF.entropy (empiricalPMF (equalizeList W₂) (equalizeList_ne_nil h₂)) := by
  rw [PMF.entropy_eq_sum, PMF.entropy_eq_sum]
  congr 1
  simp_rw [empiricalPMF_apply_toReal, length_equalizeList, hlen]
  have hsum₁ : ∑ a : α, (equalizeList W₁).count a = W₂.length := by
    rw [sum_list_count, length_equalizeList, hlen]
  have hsum₂ : ∑ a : α, (equalizeList W₂).count a = W₂.length := by
    rw [sum_list_count, length_equalizeList]
  exact sum_negMulLog_eq_of_balanced
    (equalizeList_counts_balanced W₁) (equalizeList_counts_balanced W₂) hsum₁ hsum₂

/-- Global Shannon entropy optimality of Algorithm 1: for any nonempty input `W`, equalization
never decreases Shannon entropy, and in fact maximizes entropy among all same-length sequences. -/
theorem entropy_le_entropy_equalizeList {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    (W : List α) (hW : W ≠ []) :
    PMF.entropy (empiricalPMF W hW) ≤
      PMF.entropy (empiricalPMF (equalizeList W) (equalizeList_ne_nil hW)) := by
  rw [PMF.entropy_eq_sum, PMF.entropy_eq_sum]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_div_iff_of_pos_right hlog2]
  simp_rw [empiricalPMF_apply_toReal, length_equalizeList]
  have hsumW : ∑ a : α, W.count a = W.length := sum_list_count W
  have hsumEq : ∑ a : α, (equalizeList W).count a = W.length := by
    rw [sum_list_count, length_equalizeList]
  exact (sum_negMulLog_le_balanced (equalizeList_counts_balanced W)
    (List.length_pos_of_ne_nil hW) hsumEq (∑ a : α, (W.count a) ^ 2)
    (fun a ↦ W.count a) le_rfl hsumW).1

/-- Whenever the input distribution of `W` is unbalanced (`∃ u v, W.count v + 2 ≤ W.count u`),
Algorithm 1 strictly increases its Shannon entropy. -/
theorem entropy_lt_entropy_equalizeList_of_unbalanced {α : Type*} [Fintype α] [LinearOrder α]
    [Nonempty α] [BEq α] [LawfulBEq α] (W : List α) (hW : W ≠ [])
    (hunb : ¬ IsBalanced (fun a : α ↦ W.count a)) :
    PMF.entropy (empiricalPMF W hW) <
      PMF.entropy (empiricalPMF (equalizeList W) (equalizeList_ne_nil hW)) := by
  rw [PMF.entropy_eq_sum, PMF.entropy_eq_sum]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff_of_pos_right hlog2]
  simp_rw [empiricalPMF_apply_toReal, length_equalizeList]
  have hsumW : ∑ a : α, W.count a = W.length := sum_list_count W
  have hsumEq : ∑ a : α, (equalizeList W).count a = W.length := by
    rw [sum_list_count, length_equalizeList]
  exact (sum_negMulLog_le_balanced (equalizeList_counts_balanced W)
    (List.length_pos_of_ne_nil hW) hsumEq (∑ a : α, (W.count a) ^ 2)
    (fun a ↦ W.count a) le_rfl hsumW).2 hunb

/-- TPM-level Shannon entropy monotonicity under Algorithm 1 (`main.tex:160`). -/
theorem weightEntropy_le_weightEntropy_equalizeTPM {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N) :
    weightEntropy tpm hK hN ≤ weightEntropy (equalizeTPM tpm) hK hN := by
  have : Nonempty (WeightVal L) := weightVal_nonempty L
  rw [weightEntropy_eq, weightEntropy_eq]
  have hne := flattenWeights_ne_nil tpm hK hN
  have h := entropy_le_entropy_equalizeList (flattenWeights tpm) hne
  convert h using 2
  ext a
  simp [empiricalPMF_apply, flattenWeights_equalizeTPM]

/-- TPM-level secret length inflation under Algorithm 1 (`main.tex:160`): the equalized key
always has theoretical entropy length at least that of the original weights. -/
theorem secretLength_le_secretLength_equalizeTPM {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N) :
    secretLength tpm hK hN ≤ secretLength (equalizeTPM tpm) hK hN := by
  rw [secretLength_eq, secretLength_eq]
  exact mul_le_mul_of_nonneg_left (weightEntropy_le_weightEntropy_equalizeTPM tpm hK hN)
    (by positivity)

/-- When `(2 * L + 1) ∣ K * N`, Algorithm 1 achieves the exact uniform maximum entropy
`log₂(2L + 1)` and ideal secret length `K · N · log₂(2L + 1)`. -/
theorem weightEntropy_equalizeTPM_eq_logb_of_dvd {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N) (hdvd : 2 * L + 1 ∣ K * N) :
    weightEntropy (equalizeTPM tpm) hK hN = Real.logb 2 ((2 * L + 1 : ℕ) : ℝ) := by
  have : Nonempty (WeightVal L) := weightVal_nonempty L
  have hne := flattenWeights_ne_nil tpm hK hN
  have hdvd' : Fintype.card (WeightVal L) ∣ (flattenWeights tpm).length := by
    rw [card_weightVal, length_flattenWeights]
    exact hdvd
  have hpmf : empiricalPMF (flattenWeights (equalizeTPM tpm))
      (flattenWeights_ne_nil (equalizeTPM tpm) hK hN) =
      PMF.uniformOfFintype (WeightVal L) := by
    have h := equalizeList_empiricalPMF_eq_uniform_of_dvd (flattenWeights tpm) hne hdvd'
    convert h using 1
    ext a
    simp [empiricalPMF_apply, flattenWeights_equalizeTPM]
  rw [weightEntropy_eq, hpmf]
  have hu := PMF.entropy_uniform (α := WeightVal L)
  rwa [card_weightVal] at hu

/-! ### Global Min-Entropy Optimality -/

/-- Global min-entropy optimality of Algorithm 1 via `Cslib.Probability.PMF.minEntropy`:
equalization never decreases min-entropy. -/
theorem minEntropy_le_minEntropy_equalizeList {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    (W : List α) (hW : W ≠ []) :
    PMF.minEntropy (empiricalPMF W hW) ≤
      PMF.minEntropy (empiricalPMF (equalizeList W) (equalizeList_ne_nil hW)) := by
  rw [PMF.le_minEntropy_iff]
  intro a
  have hmax : ∃ b : α, (equalizeList W).count a ≤ W.count b := by
    by_contra hall
    push Not at hall
    have hlt_all : ∀ b : α, W.count b + 1 ≤ (equalizeList W).count a := fun b ↦ by
      have := hall b
      omega
    have hsumW : ∑ b : α, W.count b = W.length := sum_list_count W
    obtain ⟨h1, h2⟩ := equalizeList_count_bounds W a
    by_cases hdvd : Fintype.card α ∣ W.length
    · have ha_eq : (equalizeList W).count a = W.length / Fintype.card α :=
        equalizeList_count_eq_div_of_dvd W hdvd a
      have hsum_lt : ∑ b : α, W.count b < ∑ _b : α, (W.length / Fintype.card α) := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro b _
        have := hall b
        omega
      rw [hsumW, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_div_cancel' hdvd]
        at hsum_lt
      omega
    · have hsum_le : ∑ b : α, W.count b ≤ ∑ _b : α, (W.length / Fintype.card α) := by
        apply Finset.sum_le_sum
        intro b _
        have := hlt_all b
        omega
      rw [hsumW, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_le
      have hdiv := Nat.div_add_mod W.length (Fintype.card α)
      have hmod_pos : 0 < W.length % Fintype.card α :=
        Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hdvd)
      omega
  obtain ⟨b, hb⟩ := hmax
  have hle_prob : (empiricalPMF (equalizeList W) (equalizeList_ne_nil hW) a).toReal ≤
      (empiricalPMF W hW b).toReal := by
    rw [empiricalPMF_apply_toReal, empiricalPMF_apply_toReal, length_equalizeList]
    have hT_pos : (0 : ℝ) < (W.length : ℝ) := by exact_mod_cast List.length_pos_of_ne_nil hW
    exact div_le_div_of_nonneg_right (by exact_mod_cast hb) hT_pos.le
  exact le_trans hle_prob (PMF.toReal_apply_le_rpow_neg_minEntropy (empiricalPMF W hW) b)

/-! ### Strict Idempotence of Algorithm 1 -/

/-- Applying `equalizeStep` to its own output element under the same cache is a fixed point. -/
theorem equalizeStep_idempotent {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    (F : α → ℕ) (w : α) :
    equalizeStep F (equalizeStep F w).1 = equalizeStep F w := by
  by_cases hmax : IsArgmax F w
  · rw [equalizeStep_fst_of_isArgmax hmax]
    apply Prod.ext
    · by_cases hm : IsArgmax F (minArgmin F)
      · rw [equalizeStep_fst_of_isArgmax hm, equalizeStep_fst_of_isArgmax hmax]
      · rw [equalizeStep_fst_of_not_isArgmax hm, equalizeStep_fst_of_isArgmax hmax]
    · rw [equalizeStep_snd, equalizeStep_snd]
      by_cases hm : IsArgmax F (minArgmin F)
      · rw [equalizeStep_fst_of_isArgmax hm, equalizeStep_fst_of_isArgmax hmax]
      · rw [equalizeStep_fst_of_not_isArgmax hm, equalizeStep_fst_of_isArgmax hmax]
  · rw [equalizeStep_fst_of_not_isArgmax hmax]

/-- `equalizeListAux` is idempotent on its output list for every initial cache `F`. -/
theorem equalizeListAux_idempotent {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    (F : α → ℕ) (W : List α) :
    equalizeListAux F (equalizeListAux F W).1 = equalizeListAux F W := by
  induction W generalizing F with
  | nil => simp
  | cons w ws ih =>
    rw [equalizeListAux_cons]
    dsimp only
    rw [equalizeListAux_cons]
    dsimp only
    rw [equalizeStep_idempotent]
    have hih := ih (equalizeStep F w).2
    rw [hih]

/-- Strict idempotence of Phase 1 (Algorithm 1): running equalization twice produces the exact
same weight list as running it once. -/
theorem equalizeList_idempotent {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    (W : List α) : equalizeList (equalizeList W) = equalizeList W := by
  rw [equalizeList_eq, equalizeList_eq]
  exact congrArg Prod.fst (equalizeListAux_idempotent (fun _ : α ↦ 0) W)

/-- Strict idempotence of Algorithm 1 on `K × N` TPM weight matrices. -/
theorem equalizeTPM_idempotent {K L N : ℕ} (tpm : TreeParityMachine K L N) :
    equalizeTPM (equalizeTPM tpm) = equalizeTPM tpm := by
  have : Nonempty (WeightVal L) := weightVal_nonempty L
  have hflat : flattenWeights (equalizeTPM (equalizeTPM tpm)) =
      flattenWeights (equalizeTPM tpm) := by
    rw [flattenWeights_equalizeTPM, flattenWeights_equalizeTPM]
    exact equalizeList_idempotent (flattenWeights tpm)
  ext k n
  have hidx : k.1 * N + n.1 < K * N := by
    have hk : k.1 + 1 ≤ K := k.2
    have hmul : (k.1 + 1) * N ≤ K * N := Nat.mul_le_mul_right N hk
    have hn : n.1 < N := n.2
    nlinarith
  have h1 := getElem_flattenWeights (equalizeTPM (equalizeTPM tpm)) k n
    (by rw [length_flattenWeights]; exact hidx)
  have h2 := getElem_flattenWeights (equalizeTPM tpm) k n
    (by rw [length_flattenWeights]; exact hidx)
  rw [← h1, ← h2]
  simp only [hflat]

/-! ### Deterministic Tie-Breaking at `-L` and Paper Evaluation Benchmark `(K=3, L=8, N=60)` -/

/-- `equalizeListAux` commutes with list append by threading the intermediate frequency cache. -/
theorem equalizeListAux_append {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    (F : α → ℕ) (W₁ W₂ : List α) :
    equalizeListAux F (W₁ ++ W₂) =
      let r₁ := equalizeListAux F W₁
      let r₂ := equalizeListAux r₁.2 W₂
      (r₁.1 ++ r₂.1, r₂.2) := by
  induction W₁ generalizing F with
  | nil => simp
  | cons w ws ih =>
    rw [List.cons_append, equalizeListAux_cons, equalizeListAux_cons]
    dsimp only
    rw [ih]
    simp

/-- On a constant frequency cache, `minArgmin F` equals the global least element of `α`. -/
theorem minArgmin_of_const {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    {F : α → ℕ} {c : ℕ} (hF : ∀ a : α, F a = c) :
    minArgmin F = Finset.univ.min' (Finset.univ_nonempty (α := α)) := by
  apply le_antisymm
  · apply minArgmin_le_of_isArgmin
    rw [isArgmin_iff]
    intro b
    rw [hF, hF]
  · exact Finset.min'_le _ _ (Finset.mem_univ _)

/-- At every block boundary `i = m * |α| < W.length`, Algorithm 1 unconditionally outputs the
least element of `α` (for `WeightVal L`, this is `-L`), independent of the input weights `W`. -/
theorem equalizeList_getElem_mul_card {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    (W : List α) (m : ℕ) (hm : m * Fintype.card α < W.length) :
    (equalizeList W)[m * Fintype.card α]'(by rw [length_equalizeList]; exact hm) =
      Finset.univ.min' (Finset.univ_nonempty (α := α)) := by
  set idx := m * Fintype.card α
  have hsplit : W = W.take idx ++ W.drop idx := (List.take_append_drop idx W).symm
  have htake_len : (W.take idx).length = idx := List.length_take_of_le hm.le
  have hdrop_ne : W.drop idx ≠ [] := by
    intro h
    have := List.length_drop (i := idx) (l := W)
    rw [h] at this
    simp at this
    omega
  obtain ⟨w, ws, hdrop⟩ := List.exists_cons_of_ne_nil hdrop_ne
  have hconst : ∀ a : α, (equalizeListAux (fun _ : α ↦ 0) (W.take idx)).2 a = m := by
    intro a
    rw [equalizeList_count_eq_final_cache]
    have hdvd : Fintype.card α ∣ (W.take idx).length := ⟨m, by rw [htake_len]; ring⟩
    rw [equalizeList_count_eq_div_of_dvd (W.take idx) hdvd a, htake_len]
    exact Nat.mul_div_cancel m Fintype.card_pos
  have hmax : IsArgmax (equalizeListAux (fun _ : α ↦ 0) (W.take idx)).2 w := by
    rw [isArgmax_iff]
    intro b
    rw [hconst b, hconst w]
  have hmin := minArgmin_of_const hconst
  have heq : equalizeList W =
      (equalizeListAux (fun _ : α ↦ 0) (W.take idx)).1 ++
        (Finset.univ.min' (Finset.univ_nonempty (α := α)) ::
          (equalizeListAux
            (equalizeStep (equalizeListAux (fun _ : α ↦ 0) (W.take idx)).2 w).2 ws).1) := by
    conv_lhs => rw [equalizeList_eq, hsplit, equalizeListAux_append]
    dsimp only
    rw [hdrop, equalizeListAux_cons]
    dsimp only
    rw [equalizeStep_fst_of_isArgmax hmax, hmin]
  have hlen_prefix : (equalizeListAux (fun _ : α ↦ 0) (W.take idx)).1.length = idx := by
    rw [length_equalizeListAux, htake_len]
  have hget : (equalizeList W)[idx]'(by rw [length_equalizeList]; exact hm) =
      ((equalizeListAux (fun _ : α ↦ 0) (W.take idx)).1 ++
        (Finset.univ.min' (Finset.univ_nonempty (α := α)) ::
          (equalizeListAux
            (equalizeStep (equalizeListAux (fun _ : α ↦ 0) (W.take idx)).2 w).2 ws).1))[idx]'(by
              rw [← heq, length_equalizeList]; exact hm) := by
    congr 1
  rw [hget, List.getElem_append_right (by omega)]
  simp [hlen_prefix]

/-- Whenever `|α|` does not divide `W.length`, the least element of `α` always attains the upper
multiplicity `W.length / |α| + 1` in `equalizeList W`. -/
theorem equalizeList_min_count_of_mod_pos {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    [BEq α] [LawfulBEq α] (W : List α) (hmod : 0 < W.length % Fintype.card α) :
    (equalizeList W).count (Finset.univ.min' (Finset.univ_nonempty (α := α))) =
      W.length / Fintype.card α + 1 := by
  let q := W.length / Fintype.card α
  let minA := Finset.univ.min' (Finset.univ_nonempty (α := α))
  have hdiv : Fintype.card α * q + W.length % Fintype.card α = W.length :=
    Nat.div_add_mod W.length (Fintype.card α)
  have hidx_lt : q * Fintype.card α < W.length := by nlinarith
  have hsplit : W = W.take (q * Fintype.card α) ++ W.drop (q * Fintype.card α) :=
    (List.take_append_drop (q * Fintype.card α) W).symm
  have htake_len : (W.take (q * Fintype.card α)).length = q * Fintype.card α :=
    List.length_take_of_le hidx_lt.le
  have hdrop_ne : W.drop (q * Fintype.card α) ≠ [] := by
    intro h
    have := List.length_drop (i := q * Fintype.card α) (l := W)
    rw [h] at this
    simp at this
    omega
  obtain ⟨w, ws, hdrop⟩ := List.exists_cons_of_ne_nil hdrop_ne
  have hconst : ∀ a : α, (equalizeListAux (fun _ : α ↦ 0) (W.take (q * Fintype.card α))).2 a = q :=
    by
      intro a
      rw [equalizeList_count_eq_final_cache]
      have hdvd : Fintype.card α ∣ (W.take (q * Fintype.card α)).length :=
        ⟨q, by rw [htake_len]; ring⟩
      rw [equalizeList_count_eq_div_of_dvd (W.take (q * Fintype.card α)) hdvd a, htake_len]
      exact Nat.mul_div_cancel q Fintype.card_pos
  have hmax : IsArgmax (equalizeListAux (fun _ : α ↦ 0) (W.take (q * Fintype.card α))).2 w := by
    rw [isArgmax_iff]
    intro b
    rw [hconst b, hconst w]
  have hmin := minArgmin_of_const hconst
  have hge : q + 1 ≤ (equalizeList W).count minA := by
    rw [← equalizeList_count_eq_final_cache]
    rw [hsplit, equalizeListAux_append]
    dsimp only
    rw [hdrop, equalizeListAux_cons]
    dsimp only
    rw [equalizeListAux_snd_eq_add_count, equalizeStep_snd, equalizeStep_fst_of_isArgmax hmax,
      hmin]
    dsimp only [minA]
    rw [Function.update_self, hconst]
    omega
  have hle := (equalizeList_count_bounds W minA).2
  exact le_antisymm hle hge

/-- The least element of `WeightVal L` is `minWeightVal L` (`-L`). -/
theorem min'_univ_weightVal (L : ℕ) :
    Finset.univ.min' (@Finset.univ_nonempty (WeightVal L) _ (weightVal_nonempty L)) =
      minWeightVal L := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_univ _)
  · exact minWeightVal_le L _

/-- Exact analytical verification of the paper's evaluation parameters `(K, L, N) = (3, 8, 60)`
(`main.tex:195, 236`): for EVERY input TPM of shape `(3, 8, 60)`, after Algorithm 1:
1. Every weight in `[-8, 8]` occurs `10` or `11` times.
2. The minimum weight `-8` deterministically occurs `11` times.
3. The deviation of `-8` from ideal uniform `1/17` is exactly `7/3060` (`≈ 0.0023`), which is
   `7/180` (`≈ 3.89%`) of `1/17`, matching `main.tex:236`.
4. The exact total variation distance from uniform on `[-8, 8]` is `7/306`. -/
theorem eval_benchmark_K3_L8_N60 (tpm : TreeParityMachine 3 8 60) :
    let hEq : flattenWeights (equalizeTPM tpm) ≠ [] :=
      flattenWeights_ne_nil (equalizeTPM tpm) (by decide) (by decide)
    let p := empiricalPMF (flattenWeights (equalizeTPM tpm)) hEq
    (∀ w : WeightVal 8,
        (flattenWeights (equalizeTPM tpm)).count w = 10 ∨
          (flattenWeights (equalizeTPM tpm)).count w = 11) ∧
      (flattenWeights (equalizeTPM tpm)).count (minWeightVal 8) = 11 ∧
      |(p (minWeightVal 8)).toReal - (1 : ℝ) / 17| = 7 / 3060 ∧
      (|(p (minWeightVal 8)).toReal - (1 : ℝ) / 17| / ((1 : ℝ) / 17) = 7 / 180) ∧
      dist p (@PMF.uniformOfFintype (WeightVal 8) _ (weightVal_nonempty 8)) = 7 / 306 := by
  have : Nonempty (WeightVal 8) := weightVal_nonempty 8
  intro hEq p
  have hlen : (flattenWeights tpm).length = 180 := by
    rw [length_flattenWeights]
  have hcard : Fintype.card (WeightVal 8) = 17 := by
    rw [card_weightVal]
  have hcnt11 : (flattenWeights (equalizeTPM tpm)).count (minWeightVal 8) = 11 := by
    rw [flattenWeights_equalizeTPM, ← min'_univ_weightVal 8]
    have hmod : 0 < (flattenWeights tpm).length % Fintype.card (WeightVal 8) := by
      rw [hlen, hcard]; decide
    have hcnt := equalizeList_min_count_of_mod_pos (flattenWeights tpm) hmod
    rw [hlen, hcard] at hcnt
    exact hcnt
  refine ⟨?_, hcnt11, ?_, ?_, ?_⟩
  · intro w
    rw [flattenWeights_equalizeTPM]
    have hb := equalizeList_count_bounds (flattenWeights tpm) w
    rw [hlen, hcard] at hb
    omega
  · change |(empiricalPMF (flattenWeights (equalizeTPM tpm)) hEq (minWeightVal 8)).toReal -
      (1 : ℝ) / 17| = 7 / 3060
    rw [empiricalPMF_apply_toReal, length_flattenWeights, hcnt11]
    norm_num
  · change |(empiricalPMF (flattenWeights (equalizeTPM tpm)) hEq (minWeightVal 8)).toReal -
      (1 : ℝ) / 17| / ((1 : ℝ) / 17) = 7 / 180
    rw [empiricalPMF_apply_toReal, length_flattenWeights, hcnt11]
    norm_num
  · have hdist := equalizeList_dist_uniform_eq (flattenWeights tpm)
      (flattenWeights_ne_nil tpm (by decide) (by decide))
    have hpmf_eq : p = empiricalPMF
        (@equalizeList (WeightVal 8) _ _ (weightVal_nonempty 8) (flattenWeights tpm))
        (equalizeList_ne_nil (flattenWeights_ne_nil tpm (by decide) (by decide))) := by
      ext a
      simp [p, empiricalPMF_apply, flattenWeights_equalizeTPM]
    rw [hpmf_eq, hdist, hlen, hcard]
    norm_num

end Papers.arxiv_2406_00802
