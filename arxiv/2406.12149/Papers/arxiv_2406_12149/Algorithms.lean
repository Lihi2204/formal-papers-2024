module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichuan Wang, "Tight Streaming Lower Bounds
   for Deterministic Approximate Counting", arXiv:2406.12149, https://arxiv.org/abs/2406.12149,
   DOI: https://doi.org/10.1145/3821634. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12149.Defs

import Papers.arxiv_2406_12149.SimplexCounting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-trivial ROBP Algorithms for Approximate Counting

Explicit deterministic read-once branching program (ROBP) algorithms for approximate counting in
two parameter regimes:

1. **Small-width `{0, 1}`-approximate counting** (`blockStart`, `smallWidthROBP`,
   `exists_approxCount_smallWidth`, `exists_approxCount_smallWidth_asymp`): for `n ≥ 1` and
   `3 ≤ w ≤ n / 10`, partitioning `[0, n)` into `⌊√(n / w)⌋` balanced blocks and checking whether
   every block has weight at least `w - 2` achieves width at most `w` and additive error at most
   `n / 2 - √(n * w) / 20`.
2. **Small-error `k`-counter approximate counting** (`roundCounts`, `smallErrLayerTarget`,
   `smallErrKCounterROBP`, `exists_approxCountK_smallErr`, `exists_approxCountK_smallErr_asymp`):
   for `k ≥ 2`, `n ≥ 10 * k`, and `10 ≤ Δ ≤ n / 10`, tracking exact counts on the first `n - m`
   symbols, rounding by `(l - 1) / l` while preserving the coordinate sum, and tracking exact
   counts on the remaining `m` symbols achieves additive error at most `Δ` with width at most
   `((n + k - 1 - ⌊√(n * Δ) / 3⌋).choose (k - 1))`.

## Main declarations

- `Papers.arxiv_2406_12149.blockStart`,
  `Papers.arxiv_2406_12149.smallWidthROBP`,
`Papers.arxiv_2406_12149.smallWidthROBP_width_le`,
  `Papers.arxiv_2406_12149.computesApproxCount_smallWidthROBP`,
  `Papers.arxiv_2406_12149.exists_approxCount_smallWidth`,
  `Papers.arxiv_2406_12149.exists_approxCount_smallWidth_asymp`.
- `Papers.arxiv_2406_12149.roundCounts`,
  `Papers.arxiv_2406_12149.roundCounts_ge`, `Papers.arxiv_2406_12149.roundCounts_le`,
  `Papers.arxiv_2406_12149.sum_roundCounts`,
  `Papers.arxiv_2406_12149.smallErrLayerTarget`,
  `Papers.arxiv_2406_12149.smallErrLayerTarget_le`,
  `Papers.arxiv_2406_12149.smallErrKCounterROBP`,
  `Papers.arxiv_2406_12149.smallErrKCounterROBP_width_le`,
  `Papers.arxiv_2406_12149.exists_approxCountK_smallErr`,
  `Papers.arxiv_2406_12149.exists_approxCountK_smallErr_asymp`.

## Source correspondence

Corresponds to `main.tex` (Section 6):

- `\label{thm.algo.small-w}`: `Papers.arxiv_2406_12149.smallWidthROBP`,
  `Papers.arxiv_2406_12149.exists_approxCount_smallWidth`,
  `Papers.arxiv_2406_12149.exists_approxCount_smallWidth_asymp`.
- `\label{thm.algo.small-err}`: `Papers.arxiv_2406_12149.roundCounts`,
`Papers.arxiv_2406_12149.smallErrKCounterROBP`,
  `Papers.arxiv_2406_12149.exists_approxCountK_smallErr`,
  `Papers.arxiv_2406_12149.exists_approxCountK_smallErr_asymp`.


-/

public section

namespace Papers.arxiv_2406_12149

open PaperLib.Computability

/-! ### 1. Small-Width Regime of `{0, 1}`-Approximate Counting -/

section SmallWidthAlgorithm

/-- Left endpoint of the `j`-th balanced block when partitioning `[0, n)` into `l` blocks. -/
def blockStart (n l j : ℕ) : ℕ :=
  j * (n / l) + min j (n % l)

private lemma blockStart_zero (n l : ℕ) : blockStart n l 0 = 0 := by
  simp [blockStart]

private lemma blockStart_self {n l : ℕ} (hl : 0 < l) : blockStart n l l = n := by
  rw [blockStart, min_eq_right (Nat.mod_lt n hl).le, Nat.div_add_mod]

private lemma blockStart_mono (n l : ℕ) : Monotone (blockStart n l) := by
  intro a b hab
  simp only [blockStart]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hab) (min_le_min_right _ hab)

private lemma blockStart_strictMono {n l : ℕ} (hq : 1 ≤ n / l) : StrictMono (blockStart n l) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  simp only [blockStart, Nat.succ_mul]
  omega

private lemma blockStart_add_one_sub {n l : ℕ} (j : ℕ) :
    n / l ≤ blockStart n l (j + 1) - blockStart n l j := by
  simp only [blockStart, Nat.succ_mul]
  omega

private lemma exists_block_of_lt {n l t : ℕ} (hl : 0 < l) (ht : t < n) :
    ∃ j < l, blockStart n l j ≤ t ∧ t < blockStart n l (j + 1) := by
  classical
  have hex : ∃ j, t < blockStart n l (j + 1) := by
    refine ⟨l - 1, ?_⟩
    rwa [Nat.sub_add_cancel hl, blockStart_self hl]
  let j := Nat.find hex
  have hj_spec : t < blockStart n l (j + 1) := Nat.find_spec hex
  have hj_le : j ≤ l - 1 := Nat.find_le (by rwa [Nat.sub_add_cancel hl, blockStart_self hl])
  have hj_lt : j < l := Nat.lt_of_le_of_lt hj_le (Nat.sub_lt hl Nat.zero_lt_one)
  have hlo : blockStart n l j ≤ t := by
    cases hj : j with
    | zero =>
      rw [blockStart_zero]
      exact Nat.zero_le t
    | succ j' =>
      have hmin := Nat.find_min hex (show j' < j by omega)
      exact Nat.le_of_not_lt hmin
  exact ⟨j, hj_lt, hlo, hj_spec⟩

/-- Explicit width-at-most-`w` ROBP for `{0, 1}`-approximate counting on length `n`, partitioning
`[0, n)` into `l = ⌊√(n / w)⌋` balanced blocks and checking whether every block contains at least
`w - 2` ones. -/
noncomputable def smallWidthROBP (n w : ℕ) (hw : 3 ≤ w) : ROBP.{0, 0, 0} n (Fin 2) ℝ :=
  let l := Nat.floor (Real.sqrt ((n : ℝ) / (w : ℝ)))
  ROBP.ofLayeredSystem (fun _ : Fin (n + 1) ↦ Option (Fin (w - 1))) (some ⟨0, by omega⟩)
    (fun (t : Fin n) (s : Option (Fin (w - 1))) (b : Fin 2) ↦
      match s with
      | none => none
      | some c =>
        let c' := min (c.1 + b.1) (w - 2)
        if ∃ j : Fin l, t.1 + 1 = blockStart n l (j.1 + 1) then
          if c' = w - 2 then some ⟨0, by omega⟩ else none
        else
          some ⟨c', by omega⟩)
    (fun s ↦
      match s with
      | none => (n : ℝ) / 2 - Real.sqrt ((n : ℝ) * (w : ℝ)) / 20
      | some _ => (n : ℝ) / 2 + Real.sqrt ((n : ℝ) * (w : ℝ)) / 20)

/-- The width of `smallWidthROBP n w hw` is at most `w`. -/
theorem smallWidthROBP_width_le (n w : ℕ) (hw : 3 ≤ w) :
    (smallWidthROBP n w hw).width ≤ w := by
  rw [smallWidthROBP]
  refine (ROBP.ofLayeredSystem_width_le _ _ _ _).trans ?_
  refine Finset.sup_le fun _ _ ↦ ?_
  rw [Fintype.card_option, Fintype.card_fin]
  omega

private def blockWeight {n : ℕ} (x : Fin n → Fin 2) (a b : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico a b, if h : i < n then (x ⟨i, h⟩ : ℕ) else 0

private lemma blockWeight_self {n : ℕ} (x : Fin n → Fin 2) (a : ℕ) :
    blockWeight x a a = 0 := by
  simp [blockWeight]

private lemma blockWeight_succ {n : ℕ} (x : Fin n → Fin 2) {a t : ℕ} (hat : a ≤ t) (ht : t < n) :
    blockWeight x a (t + 1) = blockWeight x a t + (x ⟨t, ht⟩ : ℕ) := by
  rw [blockWeight, Finset.sum_Ico_succ_top hat]
  simp [ht]
  rfl

private lemma blockWeight_le_sub {n : ℕ} (x : Fin n → Fin 2) (a b : ℕ) :
    blockWeight x a b ≤ b - a := by
  calc blockWeight x a b
      ≤ ∑ _ ∈ Finset.Ico a b, 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with h
        · exact Nat.le_of_lt_succ (x ⟨i, h⟩).2
        · exact Nat.zero_le 1
    _ = b - a := by simp

private lemma blockWeight_split {n : ℕ} (x : Fin n → Fin 2) {a b c : ℕ} (hab : a ≤ b)
    (hbc : b ≤ c) :
    blockWeight x a c = blockWeight x a b + blockWeight x b c := by
  simpa [blockWeight] using (Finset.sum_Ico_consecutive
    (fun i ↦ if h : i < n then (x ⟨i, h⟩ : ℕ) else 0) hab hbc).symm

private lemma sum_blockWeight {n : ℕ} (x : Fin n → Fin 2) (p : ℕ → ℕ) (hp : Monotone p) (k : ℕ) :
    ∑ j ∈ Finset.range k, blockWeight x (p j) (p (j + 1)) = blockWeight x (p 0) (p k) := by
  induction k with
  | zero => simp [blockWeight_self]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, blockWeight_split x (hp (Nat.zero_le k)) (hp (Nat.le_succ k))]

private lemma blockWeight_zero_eq {n : ℕ} (x : Fin n → Fin 2) :
    blockWeight x 0 n = binaryWeight x := by
  rw [blockWeight, Nat.Ico_zero_eq_range, binaryWeight_eq_sum]
  refine Finset.sum_bij (fun i hi ↦ ⟨i, Finset.mem_range.mp hi⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using congrArg Fin.val h)
    (fun i _ ↦ ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩) (fun i hi ↦ ?_)
  simp [Finset.mem_range.mp hi]

private lemma smallWidth_l_ge_three {n w : ℕ} (hw : 3 ≤ w) (hwn : (w : ℝ) ≤ (n : ℝ) / 10) :
    3 ≤ Nat.floor (Real.sqrt ((n : ℝ) / (w : ℝ))) := by
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hdiv : (9 : ℝ) ≤ (n : ℝ) / (w : ℝ) := by
    rw [le_div_iff₀ hw_pos]
    linarith
  have hsq : (3 : ℝ) ≤ Real.sqrt ((n : ℝ) / (w : ℝ)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by linarith)
  exact Nat.le_floor hsq

private lemma smallWidth_three_mul_w_le_div {n w : ℕ} (hw : 3 ≤ w)
    (hwn : (w : ℝ) ≤ (n : ℝ) / 10) :
    3 * w ≤ n / Nat.floor (Real.sqrt ((n : ℝ) / (w : ℝ))) := by
  let l := Nat.floor (Real.sqrt ((n : ℝ) / (w : ℝ)))
  have hl3 : 3 ≤ l := smallWidth_l_ge_three hw hwn
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3w_le : (3 * (w : ℝ)) ≤ Real.sqrt ((n : ℝ) * (w : ℝ)) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [show (10 : ℝ) * w ≤ n by linarith]
  have hl_le : (l : ℝ) ≤ Real.sqrt ((n : ℝ) / (w : ℝ)) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hprod : ((3 * w * l : ℕ) : ℝ) ≤ (n : ℝ) := by
    calc ((3 * w * l : ℕ) : ℝ)
        = (3 * (w : ℝ)) * (l : ℝ) := by push_cast; ring
      _ ≤ Real.sqrt ((n : ℝ) * (w : ℝ)) * Real.sqrt ((n : ℝ) / (w : ℝ)) :=
        mul_le_mul h3w_le hl_le (Nat.cast_nonneg l) (Real.sqrt_nonneg _)
      _ = Real.sqrt (((n : ℝ) * (w : ℝ)) * ((n : ℝ) / (w : ℝ))) := by
        rw [← Real.sqrt_mul (by positivity)]
      _ = Real.sqrt ((n : ℝ) ^ 2) := by
        congr 1
        field_simp [hw_pos.ne']
      _ = (n : ℝ) := Real.sqrt_sq hn_nonneg
  have hnat : 3 * w * l ≤ n := by exact_mod_cast hprod
  exact (Nat.le_div_iff_mul_le (by omega : 0 < l)).mpr hnat

private lemma smallWidth_evalAux {n w : ℕ} (hw : 3 ≤ w) (hwn : (w : ℝ) ≤ (n : ℝ) / 10)
    (x : Fin n → Fin 2) :
    let l := Nat.floor (Real.sqrt ((n : ℝ) / (w : ℝ)))
    let start : Option (Fin (w - 1)) := some ⟨0, by omega⟩
    let step : Fin n → Option (Fin (w - 1)) → Fin 2 → Option (Fin (w - 1)) := fun t s b ↦
      match s with
      | none => none
      | some c =>
        let c' := min (c.1 + b.1) (w - 2)
        if ∃ j : Fin l, t.1 + 1 = blockStart n l (j.1 + 1) then
          if c' = w - 2 then some ⟨0, by omega⟩ else none
        else
          some ⟨c', by omega⟩
    ∀ (t : ℕ) (ht : t ≤ n) (j : ℕ), j ≤ l → blockStart n l j ≤ t →
      (j < l → t < blockStart n l (j + 1)) → (j = l → t = n) →
      robpEvalPrefixAux (V := fun _ : Fin (n + 1) ↦ Option (Fin (w - 1)))
          start step t ht (fun i ↦ x ⟨i.1, lt_of_lt_of_le i.2 ht⟩) =
        if ∀ i < j, w - 2 ≤ blockWeight x (blockStart n l i) (blockStart n l (i + 1)) then
          some ⟨min (blockWeight x (blockStart n l j) t) (w - 2),
            Nat.lt_of_le_of_lt (min_le_right _ _) (by omega)⟩
        else
          none := by
  intro l start step
  have hl3 : 3 ≤ l := smallWidth_l_ge_three hw hwn
  have hdiv_ge : 3 * w ≤ n / l := smallWidth_three_mul_w_le_div hw hwn
  have hq : 1 ≤ n / l := by omega
  have hp_sm : StrictMono (blockStart n l) := blockStart_strictMono hq
  intro t
  induction t with
  | zero =>
    intro ht j hj hlo hhi hlast
    have hj0 : j = 0 := by
      by_contra hne
      have hpos : 0 < j := Nat.pos_of_ne_zero hne
      have : blockStart n l 0 < blockStart n l j := hp_sm hpos
      rw [blockStart_zero] at this
      omega
    subst hj0
    have hvac : ∀ i < 0, w - 2 ≤ blockWeight x (blockStart n l i) (blockStart n l (i + 1)) :=
      fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
    rw [robpEvalPrefixAux_zero, ite_eq_left_of_eq_true _ _ (eq_true hvac)]
    refine congrArg some (Fin.ext ?_)
    rw [blockStart_zero, blockWeight_self]
    simp
  | succ t ih =>
    intro ht j' hj' hlo' hhi' hlast'
    have ht_lt : t < n := ht
    obtain ⟨j, hj_lt, hj_lo, hj_hi⟩ := exists_block_of_lt (by omega : 0 < l) ht_lt
    have iht := ih (Nat.le_of_succ_le ht) j hj_lt.le hj_lo (fun _ ↦ hj_hi)
      (fun h ↦ absurd h hj_lt.ne)
    rw [robpEvalPrefixAux_succ]
    change step ⟨t, ht⟩
      (robpEvalPrefixAux (V := fun _ : Fin (n + 1) ↦ Option (Fin (w - 1)))
        start step t (Nat.le_of_succ_le ht)
        (fun i ↦ x ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le ht)⟩)) (x ⟨t, ht⟩) = _
    rw [iht]
    have hbw : blockWeight x (blockStart n l j) (t + 1) =
        blockWeight x (blockStart n l j) t + (x ⟨t, ht⟩ : ℕ) :=
      blockWeight_succ x hj_lo ht
    have hmin_eq : min (min (blockWeight x (blockStart n l j) t) (w - 2) + (x ⟨t, ht⟩ : ℕ))
        (w - 2) = min (blockWeight x (blockStart n l j) (t + 1)) (w - 2) := by
      rw [hbw]
      omega
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj_hi) with hlt_next | heq_next
    · have hj'_eq : j' = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle1 : j' + 1 ≤ j := hlt
          have h1 : blockStart n l (j' + 1) ≤ blockStart n l j := hp_sm.monotone hle1
          have h2 : t + 1 < blockStart n l (j' + 1) := hhi' (lt_trans hlt hj_lt)
          omega
        · have hle1 : j + 1 ≤ j' := hgt
          have h1 : blockStart n l (j + 1) ≤ blockStart n l j' := hp_sm.monotone hle1
          omega
      subst j'
      have hnot_end : ¬ ∃ m : Fin l, t + 1 = blockStart n l (m.1 + 1) := by
        rintro ⟨m, hm⟩
        rcases Nat.lt_or_ge m.1 j with hml | hmr
        · have h1 : blockStart n l (m.1 + 1) ≤ blockStart n l j := hp_sm.monotone hml
          omega
        · have h1 : blockStart n l (j + 1) ≤ blockStart n l (m.1 + 1) :=
            hp_sm.monotone (Nat.succ_le_succ hmr)
          omega
      split_ifs with hgood
      · dsimp only [step]
        split_ifs
        exact congrArg some (Fin.ext hmin_eq)
      · rfl
    · rw [Nat.succ_eq_add_one] at heq_next
      have hj'_eq : j' = j + 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : t + 1 < blockStart n l (j' + 1) := hhi' (lt_of_lt_of_le hlt hj_lt)
          have h2 : blockStart n l (j' + 1) ≤ blockStart n l (j + 1) := hp_sm.monotone hlt
          omega
        · have h1 : blockStart n l (j + 1) < blockStart n l j' := hp_sm hgt
          omega
      subst hj'_eq
      have hex_end : ∃ m : Fin l, t + 1 = blockStart n l (m.1 + 1) :=
        ⟨⟨j, hj_lt⟩, heq_next⟩
      have hgood_succ :
          (∀ i < j + 1, w - 2 ≤ blockWeight x (blockStart n l i) (blockStart n l (i + 1))) ↔
            (∀ i < j, w - 2 ≤ blockWeight x (blockStart n l i) (blockStart n l (i + 1))) ∧
              w - 2 ≤ blockWeight x (blockStart n l j) (blockStart n l (j + 1)) := by
        constructor
        · intro h
          exact ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h j (Nat.lt_succ_self j)⟩
        · rintro ⟨h1, h2⟩ i hi
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
          · exact h1 i hilt
          · exact h2
      by_cases hprev :
          ∀ i < j, w - 2 ≤ blockWeight x (blockStart n l i) (blockStart n l (i + 1))
      · have hcur_iff : min (min (blockWeight x (blockStart n l j) t) (w - 2) + (x ⟨t, ht⟩ : ℕ))
            (w - 2) = w - 2 ↔
            w - 2 ≤ blockWeight x (blockStart n l j) (blockStart n l (j + 1)) := by
          rw [hmin_eq, ← heq_next]
          omega
        by_cases hcur : w - 2 ≤ blockWeight x (blockStart n l j) (blockStart n l (j + 1))
        · have hmin_w : min (min (blockWeight x (blockStart n l j) t) (w - 2) + (x ⟨t, ht⟩ : ℕ))
              (w - 2) = w - 2 := hcur_iff.mpr hcur
          have hgood_all : ∀ i < j + 1,
              w - 2 ≤ blockWeight x (blockStart n l i) (blockStart n l (i + 1)) :=
            hgood_succ.mpr ⟨hprev, hcur⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hprev)]
          dsimp only [step]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hex_end),
            ite_eq_left_of_eq_true _ _ (eq_true hmin_w),
            ite_eq_left_of_eq_true _ _ (eq_true hgood_all), ← heq_next, blockWeight_self]
          rfl
        · have hnot_min : ¬ min (min (blockWeight x (blockStart n l j) t) (w - 2) +
              (x ⟨t, ht⟩ : ℕ)) (w - 2) = w - 2 := fun h ↦ hcur (hcur_iff.mp h)
          have hnot_all : ¬ ∀ i < j + 1,
              w - 2 ≤ blockWeight x (blockStart n l i) (blockStart n l (i + 1)) :=
            fun h ↦ hcur (hgood_succ.mp h).2
          rw [ite_eq_left_of_eq_true _ _ (eq_true hprev)]
          dsimp only [step]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hex_end),
            ite_eq_right_of_eq_false _ _ (eq_false hnot_min),
            ite_eq_right_of_eq_false _ _ (eq_false hnot_all)]
      · have hnot_all : ¬ ∀ i < j + 1,
            w - 2 ≤ blockWeight x (blockStart n l i) (blockStart n l (i + 1)) :=
          fun h ↦ hprev (hgood_succ.mp h).1
        rw [ite_eq_right_of_eq_false _ _ (eq_false hprev),
          ite_eq_right_of_eq_false _ _ (eq_false hnot_all)]

/-- `smallWidthROBP n w hw` computes `{0, 1}`-approximate counting on length `n` with additive
error at most `n / 2 - √(n * w) / 20` whenever `1 ≤ n`, `3 ≤ w`, and `w ≤ n / 10`. -/
theorem computesApproxCount_smallWidthROBP {n w : ℕ} (hn : 1 ≤ n) (hw : 3 ≤ w)
    (hwn : (w : ℝ) ≤ (n : ℝ) / 10) :
    ComputesApproxCount n ((n : ℝ) / 2 - Real.sqrt ((n : ℝ) * (w : ℝ)) / 20)
      (smallWidthROBP n w hw) := by
  rw [computesApproxCount_iff]
  intro x
  let l := Nat.floor (Real.sqrt ((n : ℝ) / (w : ℝ)))
  have hl3 : 3 ≤ l := smallWidth_l_ge_three hw hwn
  have hl_pos : 0 < l := by omega
  have hdiv_ge : 3 * w ≤ n / l := smallWidth_three_mul_w_le_div hw hwn
  have hp_mono : Monotone (blockStart n l) := blockStart_mono n l
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hsqrt_nw_nonneg : 0 ≤ Real.sqrt ((n : ℝ) * (w : ℝ)) := Real.sqrt_nonneg _
  have heval := smallWidth_evalAux hw hwn x n le_rfl l le_rfl
    (by rw [blockStart_self hl_pos]) (fun h ↦ absurd h (lt_irrefl l)) (fun _ ↦ rfl)
  have hrun : (smallWidthROBP n w hw).run x =
      if ∀ i < l, w - 2 ≤ blockWeight x (blockStart n l i) (blockStart n l (i + 1)) then
        (n : ℝ) / 2 + Real.sqrt ((n : ℝ) * (w : ℝ)) / 20
      else
        (n : ℝ) / 2 - Real.sqrt ((n : ℝ) * (w : ℝ)) / 20 := by
    rw [smallWidthROBP, ROBP.ofLayeredSystem_run]
    dsimp only
    have hx_eq : (fun i : Fin n ↦ x ⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩) = x := by rfl
    rw [hx_eq] at heval
    rw [heval]
    split_ifs <;> rfl
  rw [hrun]
  by_cases hgood :
      ∀ i < l, w - 2 ≤ blockWeight x (blockStart n l i) (blockStart n l (i + 1))
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hgood)]
    have hsum : l * (w - 2) ≤ binaryWeight x := by
      calc l * (w - 2)
          = ∑ _ ∈ Finset.range l, (w - 2) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range l, blockWeight x (blockStart n l j) (blockStart n l (j + 1)) := by
          refine Finset.sum_le_sum fun j hj ↦ hgood j (Finset.mem_range.mp hj)
        _ = blockWeight x (blockStart n l 0) (blockStart n l l) :=
          sum_blockWeight x (blockStart n l) hp_mono l
        _ = binaryWeight x := by
          rw [blockStart_zero, blockStart_self hl_pos, blockWeight_zero_eq]
    have hlow_real : Real.sqrt ((n : ℝ) * (w : ℝ)) / 10 ≤ (l : ℝ) * ((w - 2 : ℕ) : ℝ) := by
      have hl_gt : (3 / 4 : ℝ) * Real.sqrt ((n : ℝ) / (w : ℝ)) ≤ (l : ℝ) := by
        have hlt := Nat.lt_floor_add_one (Real.sqrt ((n : ℝ) / (w : ℝ)))
        have hl_r : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl3
        linarith
      have hw_div : (w : ℝ) / 3 ≤ ((w - 2 : ℕ) : ℝ) := by
        have hnat : w ≤ 3 * (w - 2) := by omega
        have hreal : (w : ℝ) ≤ 3 * ((w - 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hmul_div : Real.sqrt ((n : ℝ) / (w : ℝ)) * (w : ℝ) = Real.sqrt ((n : ℝ) * (w : ℝ)) := by
        calc Real.sqrt ((n : ℝ) / (w : ℝ)) * (w : ℝ)
            = Real.sqrt ((n : ℝ) / (w : ℝ)) * Real.sqrt ((w : ℝ) ^ 2) := by
              rw [Real.sqrt_sq hw_pos.le]
          _ = Real.sqrt (((n : ℝ) / (w : ℝ)) * (w : ℝ) ^ 2) := by
              rw [← Real.sqrt_mul (by positivity)]
          _ = Real.sqrt ((n : ℝ) * (w : ℝ)) := by
              congr 1
              field_simp [hw_pos.ne']
      calc Real.sqrt ((n : ℝ) * (w : ℝ)) / 10
          ≤ (1 / 4 : ℝ) * Real.sqrt ((n : ℝ) * (w : ℝ)) := by linarith
        _ = ((3 / 4 : ℝ) * Real.sqrt ((n : ℝ) / (w : ℝ))) * ((w : ℝ) / 3) := by
          rw [← hmul_div]; ring
        _ ≤ (l : ℝ) * ((w - 2 : ℕ) : ℝ) :=
          mul_le_mul hl_gt hw_div (by positivity) (by positivity)
    have hbw_ge : Real.sqrt ((n : ℝ) * (w : ℝ)) / 10 ≤ (binaryWeight x : ℝ) := by
      have h1 : ((l * (w - 2) : ℕ) : ℝ) ≤ (binaryWeight x : ℝ) := by exact_mod_cast hsum
      push_cast at h1
      exact hlow_real.trans h1
    have hbw_le : (binaryWeight x : ℝ) ≤ (n : ℝ) := by exact_mod_cast binaryWeight_le x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hgood)]
    push Not at hgood
    obtain ⟨j, hj_lt, hj_bad⟩ := hgood
    have hpj_le : blockStart n l j ≤ blockStart n l (j + 1) := hp_mono (Nat.le_succ j)
    have hpj1_le : blockStart n l (j + 1) ≤ n :=
      (hp_mono (Nat.succ_le_of_lt hj_lt)).trans_eq (blockStart_self hl_pos)
    have hsplit : binaryWeight x =
        blockWeight x 0 (blockStart n l j) +
          blockWeight x (blockStart n l j) (blockStart n l (j + 1)) +
          blockWeight x (blockStart n l (j + 1)) n := by
      rw [← blockWeight_zero_eq, blockWeight_split x (Nat.zero_le _) (hpj_le.trans hpj1_le),
        blockWeight_split x hpj_le hpj1_le, add_assoc]
    have h1 := blockWeight_le_sub x 0 (blockStart n l j)
    have h2 : blockWeight x (blockStart n l j) (blockStart n l (j + 1)) ≤ w - 3 := by omega
    have h3 := blockWeight_le_sub x (blockStart n l (j + 1)) n
    have hlen := blockStart_add_one_sub (n := n) (l := l) j
    have hbw_nat : binaryWeight x + (n / l - (w - 3)) ≤ n := by omega
    have hsub_le : n / l - (w - 3) ≤ n - binaryWeight x := by omega
    have hlow_real : Real.sqrt ((n : ℝ) * (w : ℝ)) / 10 ≤ ((n / l - (w - 3) : ℕ) : ℝ) := by
      have hw_le_div : w - 3 ≤ n / l := by omega
      have hcast_sub : ((n / l - (w - 3) : ℕ) : ℝ) = ((n / l : ℕ) : ℝ) - ((w : ℝ) - 3) := by
        rw [Nat.cast_sub hw_le_div, Nat.cast_sub hw, Nat.cast_ofNat]
      rw [hcast_sub]
      have hl_real_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_pos
      have hlt_mul : n < (n / l + 1) * l := by
        have hmod := Nat.mod_lt n hl_pos
        have hdm := Nat.div_add_mod n l
        nlinarith
      have hdiv_real : (n : ℝ) / (l : ℝ) - 1 < ((n / l : ℕ) : ℝ) := by
        have h1 : (n : ℝ) < (((n / l : ℕ) : ℝ) + 1) * (l : ℝ) := by exact_mod_cast hlt_mul
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hl_real_pos]
        linarith
      have hsqrt_le_div : Real.sqrt ((n : ℝ) * (w : ℝ)) ≤ (n : ℝ) / (l : ℝ) := by
        have hl_le : (l : ℝ) ≤ Real.sqrt ((n : ℝ) / (w : ℝ)) :=
          Nat.floor_le (Real.sqrt_nonneg _)
        have hmul : Real.sqrt ((n : ℝ) * (w : ℝ)) * (l : ℝ) ≤ (n : ℝ) := by
          calc Real.sqrt ((n : ℝ) * (w : ℝ)) * (l : ℝ)
              ≤ Real.sqrt ((n : ℝ) * (w : ℝ)) * Real.sqrt ((n : ℝ) / (w : ℝ)) :=
                mul_le_mul_of_nonneg_left hl_le hsqrt_nw_nonneg
            _ = Real.sqrt (((n : ℝ) * (w : ℝ)) * ((n : ℝ) / (w : ℝ))) := by
                rw [← Real.sqrt_mul (by positivity)]
            _ = Real.sqrt ((n : ℝ) ^ 2) := by
                congr 1
                field_simp [hw_pos.ne']
            _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
        exact (le_div_iff₀ hl_real_pos).mpr hmul
      have h3w_le : 3 * (w : ℝ) ≤ Real.sqrt ((n : ℝ) * (w : ℝ)) := by
        refine Real.le_sqrt_of_sq_le ?_
        nlinarith [show (10 : ℝ) * w ≤ n by linarith]
      linarith
    have hbw_le : (binaryWeight x : ℝ) ≤ (n : ℝ) - Real.sqrt ((n : ℝ) * (w : ℝ)) / 10 := by
      have h1 : ((n / l - (w - 3) : ℕ) : ℝ) ≤ ((n - binaryWeight x : ℕ) : ℝ) := by
        exact_mod_cast hsub_le
      rw [Nat.cast_sub (binaryWeight_le x)] at h1
      linarith
    have hbw_nonneg : (0 : ℝ) ≤ (binaryWeight x : ℝ) := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Small-width ROBP algorithm for `{0, 1}`-approximate counting: for `n ≥ 1` and
`3 ≤ w ≤ n / 10`, there exists a length-`n` ROBP of width at most `w` computing
`approxCountRel n (n / 2 - √(n * w) / 20)`. -/
theorem exists_approxCount_smallWidth {n w : ℕ} (hn : 1 ≤ n) (hw : 3 ≤ w)
    (hwn : (w : ℝ) ≤ (n : ℝ) / 10) :
    ∃ P : ROBP.{0, 0, 0} n (Fin 2) ℝ,
      P.width ≤ w ∧
        ComputesApproxCount n ((n : ℝ) / 2 - Real.sqrt ((n : ℝ) * w) / 20) P :=
  ⟨smallWidthROBP n w hw, smallWidthROBP_width_le n w hw,
    computesApproxCount_smallWidthROBP hn hw hwn⟩

/-- Asymptotic form of the small-width ROBP algorithm for `{0, 1}`-approximate counting: there is a
constant `c > 0` such that for all `n ≥ 1` and `3 ≤ w ≤ n / 10`, some width-at-most-`w` ROBP
solves `{0, 1}`-approximate counting with error at most `n / 2 - c * √(n * w)`. -/
theorem exists_approxCount_smallWidth_asymp :
    ∃ c : ℝ, 0 < c ∧ ∀ n w : ℕ, 1 ≤ n → 3 ≤ w → (w : ℝ) ≤ (n : ℝ) / 10 →
      ∃ (P : ROBP.{0, 0, 0} n (Fin 2) ℝ) (Δ : ℝ),
        P.width ≤ w ∧ Δ ≤ (n : ℝ) / 2 - c * Real.sqrt ((n : ℝ) * w) ∧
          ComputesApproxCount n Δ P := by
  refine ⟨1 / 20, by norm_num, fun n w hn hw hwn ↦ ?_⟩
  obtain ⟨P, hPw, hP⟩ := exists_approxCount_smallWidth hn hw hwn
  exact ⟨P, (n : ℝ) / 2 - Real.sqrt ((n : ℝ) * w) / 20, hPw, by linarith, hP⟩

end SmallWidthAlgorithm

/-! ### 2. Small-Error Regime of `k`-Counter Approximate Counting -/

section SmallErrorAlgorithm

/-- Sum-preserving rounding of a count vector `a : Fin k → ℕ` by factor `(l - 1) / l` via
prefix-sum differences. -/
def roundCounts (k l : ℕ) (a : Fin k → ℕ) : Fin k → ℕ :=
  fun j ↦
    ((l - 1) * ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j.1), a i) / l -
      ((l - 1) * ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1), a i) / l

private lemma sum_filter_le_eq_add {k : ℕ} (a : Fin k → ℕ) (j : Fin k) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j.1), a i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1), a i) + a j := by
  have hfilt : Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j.1) =
      insert j (Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

/-- Each rounded coordinate `roundCounts k l a j` is at least `⌊(l - 1) * a j / l⌋`. -/
theorem roundCounts_ge {k l : ℕ} (hl : 0 < l) (a : Fin k → ℕ) (j : Fin k) :
    ((l - 1) * a j) / l ≤ roundCounts k l a j := by
  rw [roundCounts, sum_filter_le_eq_add]
  set x := ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1), a i
  have h1 : (((l - 1) * x) / l + ((l - 1) * a j) / l) * l ≤ (l - 1) * (x + a j) := by
    have hx := Nat.div_mul_le_self ((l - 1) * x) l
    have ha := Nat.div_mul_le_self ((l - 1) * a j) l
    nlinarith
  have h2 := (Nat.le_div_iff_mul_le hl).mpr h1
  omega

/-- Each rounded coordinate `roundCounts k l a j` is at most `⌈(l - 1) * a j / l⌉`. -/
theorem roundCounts_le {k l : ℕ} (hl : 0 < l) (a : Fin k → ℕ) (j : Fin k) :
    roundCounts k l a j ≤ ((l - 1) * a j + (l - 1)) / l := by
  rw [roundCounts, sum_filter_le_eq_add]
  set x := ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1), a i
  have hx_le : (l - 1) * x ≤ l * (((l - 1) * x) / l) + (l - 1) := by
    have hmod := Nat.mod_lt ((l - 1) * x) hl
    have hdm := Nat.div_add_mod ((l - 1) * x) l
    omega
  have ha_lt : (l - 1) * a j + (l - 1) < l * (((l - 1) * a j + (l - 1)) / l) + l := by
    have hmod := Nat.mod_lt ((l - 1) * a j + (l - 1)) hl
    have hdm := Nat.div_add_mod ((l - 1) * a j + (l - 1)) l
    omega
  have hlt_sum : (l - 1) * x + (l - 1) * a j <
      l * (((l - 1) * x) / l) + l * (((l - 1) * a j + (l - 1)) / l) + l := by
    have hadd := Nat.add_lt_add_of_le_of_lt hx_le ha_lt
    omega
  have hlt : (l - 1) * (x + a j) <
      (((l - 1) * x) / l + ((l - 1) * a j + (l - 1)) / l + 1) * l := by
    calc (l - 1) * (x + a j) = (l - 1) * x + (l - 1) * a j := Nat.mul_add _ _ _
      _ < l * (((l - 1) * x) / l) + l * (((l - 1) * a j + (l - 1)) / l) + l := hlt_sum
      _ = (((l - 1) * x) / l + ((l - 1) * a j + (l - 1)) / l + 1) * l := by ring
  have h2 := (Nat.div_lt_iff_lt_mul hl).mpr hlt
  exact Nat.sub_le_iff_le_add.mpr
    (by rw [add_comm (((l - 1) * a j + (l - 1)) / l)]; exact Nat.lt_succ_iff.mp h2)

/-- The sum of `roundCounts k l a` equals `((l - 1) * ∑ j, a j) / l`. -/
theorem sum_roundCounts (k l : ℕ) (a : Fin k → ℕ) :
    ∑ j : Fin k, roundCounts k l a j = ((l - 1) * ∑ j : Fin k, a j) / l := by
  let P : ℕ → ℕ := fun t ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < t), a i
  let g : ℕ → ℕ := fun t ↦ ((l - 1) * P t) / l
  have hg_mono : ∀ t, g t ≤ g (t + 1) := fun t ↦ by
    apply Nat.div_le_div_right
    apply Nat.mul_le_mul_left
    apply Finset.sum_le_sum_of_subset
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  have hterm : ∀ j : Fin k, roundCounts k l a j = g (j.1 + 1) - g j.1 := fun j ↦ by
    simp only [roundCounts, g, P, Nat.lt_succ_iff]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ g (t + 1) - g t)]
  have hint : ((∑ t ∈ Finset.range k, (g (t + 1) - g t) : ℕ) : ℤ) =
      ((g k : ℤ) - (g 0 : ℤ)) := by
    push_cast
    have hsub : ∑ t ∈ Finset.range k, ((g (t + 1) - g t : ℕ) : ℤ) =
        ∑ t ∈ Finset.range k, ((g (t + 1) : ℤ) - (g t : ℤ)) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Nat.cast_sub (hg_mono t)]
    rw [hsub, Finset.sum_range_sub (fun t ↦ (g t : ℤ))]
  have hg0 : g 0 = 0 := by simp [g, P]
  have hPk : P k = ∑ j : Fin k, a j := by
    simp only [P]
    have hfilt : Finset.univ.filter (fun i : Fin k ↦ i.1 < k) = Finset.univ := by
      ext i
      simp
    rw [hfilt]
  have hnat : ∑ t ∈ Finset.range k, (g (t + 1) - g t) = g k := by
    rw [hg0] at hint
    omega
  rw [hnat]
  simp [g, hPk]

/-- Target coordinate sum at layer `t` for `smallErrKCounterROBP`. -/
def smallErrLayerTarget (n m l t : ℕ) : ℕ :=
  if t ≤ n - m then t else ((l - 1) * (n - m)) / l + (t - (n - m))

/-- For `t ≤ n`, `smallErrLayerTarget n m l t` is at most `n`. -/
lemma smallErrLayerTarget_le {n m l t : ℕ} (ht : t ≤ n) :
    smallErrLayerTarget n m l t ≤ n := by
  rw [smallErrLayerTarget]
  split_ifs with h
  · exact ht
  · have hdiv : ((l - 1) * (n - m)) / l ≤ n - m := by
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp
      · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (Nat.sub_le l 1))
    omega

private lemma div_mul_sub_add_ceil_div {S l : ℕ} (hl : 1 ≤ l) :
    ((l - 1) * S) / l + (S + l - 1) / l = S := by
  have hl_pos : 0 < l := hl
  have hmod : S % l < l := Nat.mod_lt S hl_pos
  have hdm : l * (S / l) + S % l = S := Nat.div_add_mod S l
  set q := S / l
  set r := S % l
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hS : S = l * q := by omega
    have h1 : ((l - 1) * S) / l = (l - 1) * q := by
      rw [hS, mul_comm l q, ← mul_assoc, Nat.mul_div_left _ hl_pos]
    have h2 : (S + l - 1) / l = q := by
      rw [hS, show l * q + l - 1 = (l - 1) + l * q by omega,
        Nat.add_mul_div_left _ _ hl_pos, Nat.div_eq_of_lt (by omega : l - 1 < l), zero_add]
    rw [h1, h2]
    zify [hl]
    rw [hS]
    push_cast
    ring
  · have h1_pos : 1 ≤ (l - 1) * q + r := by omega
    have h1_eq : (l - 1) * S = (l - r) + l * ((l - 1) * q + r - 1) := by
      have h1_aux : (l - 1) * (l * q + r) = (l - r) + l * ((l - 1) * q + r - 1) := by
        zify [hl, hmod.le, hr_pos, h1_pos]
        ring
      rwa [hdm] at h1_aux
    have h1 : ((l - 1) * S) / l = (l - 1) * q + r - 1 := by
      rw [h1_eq, Nat.add_mul_div_left _ _ hl_pos, Nat.div_eq_of_lt (by omega : l - r < l), zero_add]
    have h2_eq : S + l - 1 = (r - 1) + l * (q + 1) := by
      rw [Nat.mul_succ]
      omega
    have h2 : (S + l - 1) / l = q + 1 := by
      rw [h2_eq, Nat.add_mul_div_left _ _ hl_pos, Nat.div_eq_of_lt (by omega : r - 1 < l), zero_add]
    rw [h1, h2]
    zify [hl, hr_pos, h1_pos]
    rw [← hdm]
    push_cast
    ring

private lemma sum_fin_eq_sum_pred_add_last {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℕ) :
    ∑ j : Fin k, f j = (∑ j : Fin (k - 1), f ⟨j.1, by omega⟩) + f ⟨k - 1, by omega⟩ := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨d, rfl⟩
  simp only [Nat.succ_sub_one, Fin.sum_univ_castSucc]
  rfl

private lemma card_subtype_sum_eq {k n S : ℕ} (hk : 1 ≤ k) (hSn : S ≤ n) :
    Fintype.card {s : Fin k → Fin (n + 1) // ∑ j : Fin k, (s j).1 = S} =
      (S + k - 1).choose (k - 1) := by
  classical
  let e : {s : Fin k → Fin (n + 1) // ∑ j : Fin k, (s j).1 = S} ≃
      ↥(simplexFinset (k - 1) S) :=
    { toFun := fun s ↦
        ⟨fun j : Fin (k - 1) ↦ (s.1 ⟨j.1, by omega⟩).1, by
          rw [mem_simplexFinset]
          have hs := s.2
          rw [sum_fin_eq_sum_pred_add_last hk (fun j ↦ (s.1 j).1)] at hs
          omega⟩
      invFun := fun x ↦
        ⟨fun j : Fin k ↦
          if hj : j.1 < k - 1 then
            ⟨x.1 ⟨j.1, hj⟩, by
              have hx := mem_simplexFinset.mp x.2
              have hle : x.1 ⟨j.1, hj⟩ ≤ ∑ i : Fin (k - 1), x.1 i :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
              omega⟩
          else
            ⟨S - ∑ i : Fin (k - 1), x.1 i, by omega⟩, by
          have hx := mem_simplexFinset.mp x.2
          rw [sum_fin_eq_sum_pred_add_last hk]
          have hfirst : (∑ j : Fin (k - 1),
              (if hj : (⟨j.1, by omega⟩ : Fin k).1 < k - 1 then
                (⟨x.1 ⟨j.1, hj⟩, by
                  have hle : x.1 ⟨j.1, hj⟩ ≤ ∑ i : Fin (k - 1), x.1 i :=
                    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
                  omega⟩ : Fin (n + 1))
              else
                ⟨S - ∑ i : Fin (k - 1), x.1 i, by omega⟩).1) =
              ∑ j : Fin (k - 1), x.1 j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [j.2]
          have hlast : (if hj : (⟨k - 1, by omega⟩ : Fin k).1 < k - 1 then
              (⟨x.1 ⟨k - 1, by have hbad : k - 1 < k - 1 := hj; omega⟩, by
                have hbad : k - 1 < k - 1 := hj; omega⟩ : Fin (n + 1))
            else
              ⟨S - ∑ i : Fin (k - 1), x.1 i, by omega⟩).1 = S - ∑ i : Fin (k - 1), x.1 i := by
            simp
          rw [hfirst, hlast]
          omega⟩
      left_inv := fun s ↦ by
        apply Subtype.ext
        ext j
        by_cases hj : j.1 < k - 1
        · simp [hj]
        · have hs := s.2
          rw [sum_fin_eq_sum_pred_add_last hk (fun i ↦ (s.1 i).1)] at hs
          have hjk : j.1 = k - 1 := by omega
          simp only [hj, ↓reduceDIte]
          have hlast : (s.1 ⟨k - 1, by omega⟩).1 = (s.1 j).1 :=
            congrArg (fun idx ↦ (s.1 idx).1) (Fin.ext hjk.symm)
          omega
      right_inv := fun x ↦ by
        apply Subtype.ext
        ext j
        simp [j.2] }
  rw [Fintype.card_congr e, Fintype.card_coe, simplexFinset_card,
    show S + (k - 1) = S + k - 1 by omega]

/-- Explicit ROBP for `k`-counter approximate counting in the small-error regime: tracks exact
counts for the first `n - m` symbols, applies `roundCounts` at step `n - m` to shrink the
coordinate sum to `((l - 1) * (n - m)) / l`, and tracks exact counts for the remaining `m`
symbols before rescaling by `l / (l - 1)`. -/
noncomputable def smallErrKCounterROBP (k n l m : ℕ) :
    ROBP.{0, 0, 0} n (Fin k) (Fin k → ℝ) :=
  ROBP.ofLayeredSystem
    (fun t : Fin (n + 1) ↦
      {s : Fin k → Fin (n + 1) // ∑ j : Fin k, (s j).1 = smallErrLayerTarget n m l t.1})
    ⟨fun _ ↦ 0, by simp [smallErrLayerTarget]⟩
    (fun i s a ↦
      let base : Fin k → ℕ :=
        if i.1 = n - m then roundCounts k l (fun j ↦ (s.1 j).1) else fun j ↦ (s.1 j).1
      let next : Fin k → ℕ := fun j ↦ base j + if j = a then 1 else 0
      have hsum_next : ∑ j : Fin k, next j = smallErrLayerTarget n m l i.succ.1 := by
        have hs : ∑ j : Fin k, (s.1 j).1 = smallErrLayerTarget n m l i.castSucc.1 := s.2
        have hsum_base : ∑ j : Fin k, base j =
            if i.1 = n - m then ((l - 1) * (n - m)) / l else smallErrLayerTarget n m l i.1 := by
          dsimp only [base]
          split_ifs with heq
          · rw [sum_roundCounts, hs]
            simp [smallErrLayerTarget, heq]
          · exact hs
        have hnext_add : ∑ j : Fin k, next j = (∑ j : Fin k, base j) + 1 := by
          simp only [next, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hnext_add, hsum_base, Fin.val_succ, smallErrLayerTarget, smallErrLayerTarget]
        split_ifs with h1 h2 <;> omega
      ⟨fun j ↦ ⟨next j, Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)).trans (hsum_next.le.trans
            (smallErrLayerTarget_le (Nat.lt_succ_iff.mp i.succ.2))))⟩,
        hsum_next⟩)
    (fun s j ↦ ((l : ℝ) / ((l : ℝ) - 1)) * ((s.1 j).1 : ℝ))

/-- Width upper bound for `smallErrKCounterROBP`: when `1 ≤ k`, `1 ≤ l`, `m ≤ n`, and `M` is at
most both `m` and `⌈(n - m) / l⌉`, the width is at most `((n + k - 1 - M).choose (k - 1))`. -/
theorem smallErrKCounterROBP_width_le {k n l m M : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : m ≤ n)
    (hMm : M ≤ m) (hMceil : M ≤ (n - m + l - 1) / l) :
    (smallErrKCounterROBP k n l m).width ≤ (n + k - 1 - M).choose (k - 1) := by
  rw [smallErrKCounterROBP]
  refine (ROBP.ofLayeredSystem_width_le _ _ _ _).trans ?_
  refine Finset.sup_le fun t _ ↦ ?_
  have ht_le : t.1 ≤ n := Nat.lt_succ_iff.mp t.2
  have htarget_le_n : smallErrLayerTarget n m l t.1 ≤ n := smallErrLayerTarget_le ht_le
  rw [card_subtype_sum_eq hk htarget_le_n]
  have htarget_le : smallErrLayerTarget n m l t.1 ≤ n - M := by
    rw [smallErrLayerTarget]
    split_ifs with ht
    · omega
    · have hdiv_add := div_mul_sub_add_ceil_div (S := n - m) hl
      omega
  refine Nat.choose_le_choose (k - 1) ?_
  omega

private def intervalFreq {k n : ℕ} (a b : ℕ) (x : Fin n → Fin k) (j : Fin k) : ℕ :=
  ∑ i ∈ Finset.Ico a b, if h : i < n then (if j = x ⟨i, h⟩ then 1 else 0) else 0

private lemma intervalFreq_self {k n : ℕ} (a : ℕ) (x : Fin n → Fin k) (j : Fin k) :
    intervalFreq a a x j = 0 := by
  simp [intervalFreq]

private lemma intervalFreq_succ {k n : ℕ} (x : Fin n → Fin k) {a t : ℕ} (hat : a ≤ t)
    (ht : t < n) (j : Fin k) :
    intervalFreq a (t + 1) x j = intervalFreq a t x j + (if j = x ⟨t, ht⟩ then 1 else 0) := by
  rw [intervalFreq, Finset.sum_Ico_succ_top hat]
  simp [ht]
  rfl

private lemma intervalFreq_split {k n : ℕ} (x : Fin n → Fin k) {a b c : ℕ} (hab : a ≤ b)
    (hbc : b ≤ c) (j : Fin k) :
    intervalFreq a c x j = intervalFreq a b x j + intervalFreq b c x j := by
  simpa [intervalFreq] using (Finset.sum_Ico_consecutive
    (fun i ↦ if h : i < n then (if j = x ⟨i, h⟩ then 1 else 0) else 0) hab hbc).symm

private lemma intervalFreq_zero_eq {k n : ℕ} (x : Fin n → Fin k) (j : Fin k) :
    intervalFreq 0 n x j = letterFreq j x := by
  rw [intervalFreq, Nat.Ico_zero_eq_range, letterFreq_eq_card_filter, Finset.card_filter]
  refine Finset.sum_bij (fun i hi ↦ ⟨i, Finset.mem_range.mp hi⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using congrArg Fin.val h)
    (fun i _ ↦ ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩) (fun i hi ↦ ?_)
  simp only [Finset.mem_range.mp hi, ↓reduceDIte]
  by_cases h : j = x ⟨i, Finset.mem_range.mp hi⟩ <;> simp [h, eq_comm]

private lemma intervalFreq_le_sub {k n : ℕ} (x : Fin n → Fin k) (a b : ℕ) (j : Fin k) :
    intervalFreq a b x j ≤ b - a := by
  calc intervalFreq a b x j
      ≤ ∑ _ ∈ Finset.Ico a b, 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs <;> omega
    _ = b - a := by simp

private lemma smallErr_evalAux {k n l m : ℕ} (x : Fin n → Fin k) :
    let U : Fin (n + 1) → Type := fun t ↦
      {s : Fin k → Fin (n + 1) // ∑ j : Fin k, (s j).1 = smallErrLayerTarget n m l t.1}
    let start : U 0 := ⟨fun _ ↦ 0, by simp [smallErrLayerTarget]⟩
    let step : ∀ i : Fin n, U i.castSucc → Fin k → U i.succ := fun i s a ↦
      let base : Fin k → ℕ :=
        if i.1 = n - m then roundCounts k l (fun j ↦ (s.1 j).1) else fun j ↦ (s.1 j).1
      let next : Fin k → ℕ := fun j ↦ base j + if j = a then 1 else 0
      have hsum_next : ∑ j : Fin k, next j = smallErrLayerTarget n m l i.succ.1 := by
        have hs : ∑ j : Fin k, (s.1 j).1 = smallErrLayerTarget n m l i.castSucc.1 := s.2
        have hsum_base : ∑ j : Fin k, base j =
            if i.1 = n - m then ((l - 1) * (n - m)) / l else smallErrLayerTarget n m l i.1 := by
          dsimp only [base]
          split_ifs with heq
          · rw [sum_roundCounts, hs]
            simp [smallErrLayerTarget, heq]
          · exact hs
        have hnext_add : ∑ j : Fin k, next j = (∑ j : Fin k, base j) + 1 := by
          simp only [next, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hnext_add, hsum_base, Fin.val_succ, smallErrLayerTarget, smallErrLayerTarget]
        split_ifs with h1 h2 <;> omega
      ⟨fun j ↦ ⟨next j, Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)).trans (hsum_next.le.trans
            (smallErrLayerTarget_le (Nat.lt_succ_iff.mp i.succ.2))))⟩,
        hsum_next⟩
    ∀ (t : ℕ) (ht : t ≤ n) (j : Fin k),
      ((robpEvalPrefixAux start step t ht (fun i ↦ x ⟨i.1, lt_of_lt_of_le i.2 ht⟩)).1 j).1 =
        if t ≤ n - m then intervalFreq 0 t x j
        else roundCounts k l (intervalFreq 0 (n - m) x) j + intervalFreq (n - m) t x j := by
  intro U start step t
  induction t with
  | zero =>
    intro ht j
    rw [robpEvalPrefixAux_zero]
    simp [start, intervalFreq_self]
  | succ t ih =>
    intro ht j
    rw [robpEvalPrefixAux_succ]
    change (((step ⟨t, ht⟩
      (robpEvalPrefixAux start step t (Nat.le_of_succ_le ht)
        (fun i ↦ x ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le ht)⟩))
      (x ⟨t, ht⟩)).1 j).1) = _
    have hstep_val : ∀ (s : U ⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht)⟩) (a : Fin k),
        ((step ⟨t, ht⟩ s a).1 j).1 =
          (if t = n - m then roundCounts k l (fun j' ↦ (s.1 j').1) else fun j' ↦ (s.1 j').1) j +
            (if j = a then 1 else 0) :=
      fun _ _ ↦ rfl
    rw [hstep_val]
    rcases lt_trichotomy t (n - m) with hlt | heq | hgt
    · have hih_fun : (fun j' : Fin k ↦
          ((robpEvalPrefixAux start step t (Nat.le_of_succ_le ht)
            (fun i ↦ x ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le ht)⟩)).1 j').1) =
          intervalFreq 0 t x := by
        ext j'
        have h1 := ih (Nat.le_of_succ_le ht) j'
        simp only [hlt.le, ↓reduceIte] at h1
        exact h1
      have hne : t ≠ n - m := hlt.ne
      have hle1 : t + 1 ≤ n - m := hlt
      simp only [hne, ↓reduceIte, hle1]
      rw [congrFun hih_fun j, intervalFreq_succ x (Nat.zero_le t) ht j]
    · have hih_fun : (fun j' : Fin k ↦
          ((robpEvalPrefixAux start step t (Nat.le_of_succ_le ht)
            (fun i ↦ x ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le ht)⟩)).1 j').1) =
          intervalFreq 0 (n - m) x := by
        ext j'
        have h1 := ih (Nat.le_of_succ_le ht) j'
        simp only [heq.le, ↓reduceIte] at h1
        exact h1.trans (congrArg (fun s ↦ intervalFreq 0 s x j') heq)
      have hgt1 : ¬ (t + 1 ≤ n - m) := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true heq),
        ite_eq_right_of_eq_false _ _ (eq_false hgt1)]
      rw [hih_fun, intervalFreq_succ x heq.ge ht j,
        show intervalFreq (n - m) t x j = 0 by rw [heq, intervalFreq_self], zero_add]
    · have hih_j := ih (Nat.le_of_succ_le ht) j
      have hnot_le : ¬ (t ≤ n - m) := by omega
      have hnot_le1 : ¬ (t + 1 ≤ n - m) := by omega
      have hne : t ≠ n - m := hgt.ne'
      simp only [hnot_le, ↓reduceIte] at hih_j
      simp only [hne, ↓reduceIte, hnot_le1]
      rw [hih_j, intervalFreq_succ x hgt.le ht j, add_assoc]

private lemma smallErr_l_ge_five {n : ℕ} {Δ : ℝ} (hΔ_ge : 10 ≤ Δ) (hΔ_le : Δ ≤ (n : ℝ) / 10) :
    5 ≤ Nat.ceil (Real.sqrt ((n : ℝ) / (Δ - 1))) + 1 := by
  have hΔ1_pos : (0 : ℝ) < Δ - 1 := by linarith
  have hdiv_gt : (9 : ℝ) < (n : ℝ) / (Δ - 1) := by
    rw [lt_div_iff₀ hΔ1_pos]
    linarith
  have hsqrt_gt : (3 : ℝ) < Real.sqrt ((n : ℝ) / (Δ - 1)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hceil_gt : 3 < Nat.ceil (Real.sqrt ((n : ℝ) / (Δ - 1))) := Nat.lt_ceil.mpr hsqrt_gt
  omega

private lemma smallErr_m_bounds {n : ℕ} {Δ : ℝ} (hΔ_ge : 10 ≤ Δ) (hΔ_le : Δ ≤ (n : ℝ) / 10) :
    let m := Nat.floor (Real.sqrt ((n : ℝ) * (Δ - 1))) - 1
    29 ≤ m ∧ (m : ℝ) < (n : ℝ) / 3 ∧ m < n := by
  have hn100 : (100 : ℝ) ≤ (n : ℝ) := by linarith
  have hprod_ge : (900 : ℝ) ≤ (n : ℝ) * (Δ - 1) := by nlinarith
  have hsqrt_ge : (30 : ℝ) ≤ Real.sqrt ((n : ℝ) * (Δ - 1)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 30)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hfl_ge : 30 ≤ Nat.floor (Real.sqrt ((n : ℝ) * (Δ - 1))) := Nat.le_floor hsqrt_ge
  have hm_ge : 29 ≤ Nat.floor (Real.sqrt ((n : ℝ) * (Δ - 1))) - 1 := by omega
  have hprod_lt : (n : ℝ) * (Δ - 1) < ((n : ℝ) / 3) ^ 2 := by
    nlinarith
  have hsqrt_lt : Real.sqrt ((n : ℝ) * (Δ - 1)) < (n : ℝ) / 3 := by
    have h := Real.sqrt_lt_sqrt (by positivity) hprod_lt
    rwa [Real.sqrt_sq (by positivity)] at h
  have hfl_le : (Nat.floor (Real.sqrt ((n : ℝ) * (Δ - 1))) : ℝ) ≤
      Real.sqrt ((n : ℝ) * (Δ - 1)) := Nat.floor_le (Real.sqrt_nonneg _)
  have hm_lt_div : ((Nat.floor (Real.sqrt ((n : ℝ) * (Δ - 1))) - 1 : ℕ) : ℝ) < (n : ℝ) / 3 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor (Real.sqrt ((n : ℝ) * (Δ - 1)))), Nat.cast_one]
    linarith
  have hm_lt_n : Nat.floor (Real.sqrt ((n : ℝ) * (Δ - 1))) - 1 < n := by
    have hreal : ((Nat.floor (Real.sqrt ((n : ℝ) * (Δ - 1))) - 1 : ℕ) : ℝ) < (n : ℝ) := by
      linarith
    exact_mod_cast hreal
  exact ⟨hm_ge, hm_lt_div, hm_lt_n⟩

private lemma smallErr_M_le_m {n : ℕ} {Δ : ℝ} (hΔ_ge : 10 ≤ Δ) (hΔ_le : Δ ≤ (n : ℝ) / 10) :
    Nat.floor (Real.sqrt ((n : ℝ) * Δ) / 3) ≤ Nat.floor (Real.sqrt ((n : ℝ) * (Δ - 1))) - 1 := by
  have hn100 : (100 : ℝ) ≤ (n : ℝ) := by linarith
  have hΔ4 : Δ / 4 ≤ Δ - 1 := by linarith
  have hsqrt1 : Real.sqrt ((n : ℝ) * Δ) / 2 ≤ Real.sqrt ((n : ℝ) * (Δ - 1)) := by
    have hsq : (Real.sqrt ((n : ℝ) * Δ) / 2) ^ 2 ≤ (n : ℝ) * (Δ - 1) := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  have hsqrt2 : (12 : ℝ) ≤ Real.sqrt ((n : ℝ) * Δ) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hfl_lt := Nat.lt_floor_add_one (Real.sqrt ((n : ℝ) * (Δ - 1)))
  have hm_ge := (smallErr_m_bounds hΔ_ge hΔ_le).1
  have hfl1 : 1 ≤ Nat.floor (Real.sqrt ((n : ℝ) * (Δ - 1))) := by omega
  have hreal : (Nat.floor (Real.sqrt ((n : ℝ) * Δ) / 3) : ℝ) ≤
      ((Nat.floor (Real.sqrt ((n : ℝ) * (Δ - 1))) - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hfl1, Nat.cast_one]
    have hfl_le := Nat.floor_le (by positivity : 0 ≤ Real.sqrt ((n : ℝ) * Δ) / 3)
    linarith
  exact_mod_cast hreal

private lemma smallErr_M_le_ceil {n : ℕ} {Δ : ℝ} (hΔ_ge : 10 ≤ Δ) (hΔ_le : Δ ≤ (n : ℝ) / 10) :
    let l := Nat.ceil (Real.sqrt ((n : ℝ) / (Δ - 1))) + 1
    let m := Nat.floor (Real.sqrt ((n : ℝ) * (Δ - 1))) - 1
    Nat.floor (Real.sqrt ((n : ℝ) * Δ) / 3) ≤ (n - m + l - 1) / l := by
  intro l m
  have hl5 : 5 ≤ l := smallErr_l_ge_five hΔ_ge hΔ_le
  have hl_pos : 0 < l := by omega
  have hm_bounds := smallErr_m_bounds hΔ_ge hΔ_le
  have hm_lt_n : m < n := hm_bounds.2.2
  have hm_lt_div : (m : ℝ) < (n : ℝ) / 3 := hm_bounds.2.1
  have hΔ1_pos : (0 : ℝ) < Δ - 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsqrt_gt : (3 : ℝ) < Real.sqrt ((n : ℝ) / (Δ - 1)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by rw [lt_div_iff₀ hΔ1_pos]; linarith)
  have hl_lt : (l : ℝ) < (5 / 3 : ℝ) * Real.sqrt ((n : ℝ) / (Δ - 1)) := by
    have hceil_lt := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((n : ℝ) / (Δ - 1)))
    have hcast : (l : ℝ) = (Nat.ceil (Real.sqrt ((n : ℝ) / (Δ - 1))) : ℝ) + 1 := by
      simp [l]
    linarith
  have hl_real_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_pos
  have hsqrt_prod : Real.sqrt ((n : ℝ) * (Δ - 1)) * Real.sqrt ((n : ℝ) / (Δ - 1)) = (n : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : (n : ℝ) * (Δ - 1) * ((n : ℝ) / (Δ - 1)) = (n : ℝ) ^ 2 := by
      field_simp [hΔ1_pos.ne']
    rw [heq, Real.sqrt_sq hn_pos.le]
  have hnm_div : (2 / 5 : ℝ) * Real.sqrt ((n : ℝ) * (Δ - 1)) < ((n - m : ℕ) : ℝ) / (l : ℝ) := by
    rw [lt_div_iff₀ hl_real_pos, Nat.cast_sub hm_lt_n.le]
    have h1 : (2 / 5 : ℝ) * Real.sqrt ((n : ℝ) * (Δ - 1)) * (l : ℝ) ≤
        (2 / 5 : ℝ) * Real.sqrt ((n : ℝ) * (Δ - 1)) *
          ((5 / 3 : ℝ) * Real.sqrt ((n : ℝ) / (Δ - 1))) :=
      mul_le_mul_of_nonneg_left hl_lt.le (by positivity)
    have h2 : (2 / 5 : ℝ) * Real.sqrt ((n : ℝ) * (Δ - 1)) *
          ((5 / 3 : ℝ) * Real.sqrt ((n : ℝ) / (Δ - 1))) = (2 / 3 : ℝ) * (n : ℝ) := by
      calc (2 / 5 : ℝ) * Real.sqrt ((n : ℝ) * (Δ - 1)) *
            ((5 / 3 : ℝ) * Real.sqrt ((n : ℝ) / (Δ - 1)))
          = (2 / 3 : ℝ) * (Real.sqrt ((n : ℝ) * (Δ - 1)) * Real.sqrt ((n : ℝ) / (Δ - 1))) := by
            ring
        _ = (2 / 3 : ℝ) * (n : ℝ) := by rw [hsqrt_prod]
    linarith
  have hsqrt_cmp : Real.sqrt ((n : ℝ) * Δ) / 3 ≤ (2 / 5 : ℝ) * Real.sqrt ((n : ℝ) * (Δ - 1)) := by
    have hsq : (Real.sqrt ((n : ℝ) * Δ) / 3) ^ 2 ≤
        ((2 / 5 : ℝ) * Real.sqrt ((n : ℝ) * (Δ - 1))) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hle
  have hdiv_le_ceil : ((n - m : ℕ) : ℝ) / (l : ℝ) ≤ (((n - m + l - 1) / l : ℕ) : ℝ) := by
    have hnat : n - m ≤ (((n - m + l - 1) / l) : ℕ) * l := by
      have hmod := Nat.mod_lt (n - m + l - 1) hl_pos
      have hdm := Nat.div_add_mod (n - m + l - 1) l
      rw [Nat.mul_comm _ l]
      omega
    have hreal : ((n - m : ℕ) : ℝ) ≤ (((n - m + l - 1) / l : ℕ) : ℝ) * (l : ℝ) := by
      exact_mod_cast hnat
    exact (div_le_iff₀ hl_real_pos).mpr hreal
  have hfl_le := Nat.floor_le (by positivity : 0 ≤ Real.sqrt ((n : ℝ) * Δ) / 3)
  have hreal : (Nat.floor (Real.sqrt ((n : ℝ) * Δ) / 3) : ℝ) ≤
      (((n - m + l - 1) / l : ℕ) : ℝ) := by
    linarith
  exact_mod_cast hreal

/-- Small-error ROBP algorithm for `k`-counter approximate counting: for `k ≥ 2`, `n ≥ 10 * k`,
and `10 ≤ Δ ≤ n / 10`, there exists a length-`n` ROBP computing `approxCountKRel k n Δ` with
width at most `((n + k - 1 - ⌊√(n * Δ) / 3⌋).choose (k - 1))`, and `⌊√(n * Δ) / 3⌋ ≤ n`. -/
theorem exists_approxCountK_smallErr {k n : ℕ} {Δ : ℝ} (hk : 2 ≤ k) (hn : 10 * k ≤ n)
    (hΔ_ge : 10 ≤ Δ) (hΔ_le : Δ ≤ (n : ℝ) / 10) :
    ∃ P : ROBP.{0, 0, 0} n (Fin k) (Fin k → ℝ),
      ComputesApproxCountK k n Δ P ∧
        P.width ≤
          (n + k - 1 - Nat.floor (Real.sqrt ((n : ℝ) * Δ) / 3)).choose (k - 1) ∧
        Nat.floor (Real.sqrt ((n : ℝ) * Δ) / 3) ≤ n := by
  let l := Nat.ceil (Real.sqrt ((n : ℝ) / (Δ - 1))) + 1
  let m := Nat.floor (Real.sqrt ((n : ℝ) * (Δ - 1))) - 1
  have hl5 : 5 ≤ l := smallErr_l_ge_five hΔ_ge hΔ_le
  have hl_pos : 0 < l := by omega
  have hm_bounds := smallErr_m_bounds hΔ_ge hΔ_le
  have hm_ge : 29 ≤ m := hm_bounds.1
  have hm_lt_n : m < n := hm_bounds.2.2
  have hm_le_n : m ≤ n := hm_lt_n.le
  have hk1 : 1 ≤ k := by omega
  have hn_pos_nat : 0 < n := lt_of_lt_of_le (by omega : 0 < 10 * k) hn
  let P := smallErrKCounterROBP k n l m
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [computesApproxCountK_iff]
    intro x j
    have heval := smallErr_evalAux (l := l) (m := m) x n le_rfl j
    have hnm_lt : n - m < n := by omega
    have hnot_le : ¬ (n ≤ n - m) := by omega
    have hrun : P.run x j = ((l : ℝ) / ((l : ℝ) - 1)) *
        (((roundCounts k l (intervalFreq 0 (n - m) x) j +
          intervalFreq (n - m) n x j : ℕ) : ℝ)) := by
      dsimp only [P]
      rw [smallErrKCounterROBP, ROBP.ofLayeredSystem_run]
      dsimp only
      have hx_eq : (fun i : Fin n ↦ x ⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩) = x := by rfl
      rw [hx_eq] at heval
      simp only [hnot_le, ↓reduceIte] at heval
      rw [heval]
    rw [hrun]
    set a := intervalFreq 0 (n - m) x j
    set b := roundCounts k l (intervalFreq 0 (n - m) x) j
    set c := intervalFreq (n - m) n x j
    have hfreq_split : a + c = letterFreq j x := by
      rw [← intervalFreq_zero_eq x j]
      exact (intervalFreq_split x (Nat.zero_le (n - m)) (Nat.sub_le n m) j).symm
    have hc_le : c ≤ m := by
      have h1 := intervalFreq_le_sub x (n - m) n j
      omega
    have hb_ge : ((l - 1) * a) / l ≤ b := roundCounts_ge hl_pos (intervalFreq 0 (n - m) x) j
    have hb_le : b ≤ ((l - 1) * a + (l - 1)) / l :=
      roundCounts_le hl_pos (intervalFreq 0 (n - m) x) j
    have hl1_pos : (0 : ℝ) < (l : ℝ) - 1 := by
      have : (5 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl5
      linarith
    have hb_mul_ge : ((l - 1 : ℕ) : ℝ) * (a : ℝ) - ((l - 1 : ℕ) : ℝ) ≤ (l : ℝ) * (b : ℝ) := by
      have hdm := Nat.div_add_mod ((l - 1) * a) l
      have hmod := Nat.mod_lt ((l - 1) * a) hl_pos
      have hmul : l * (((l - 1) * a) / l) ≤ l * b := Nat.mul_le_mul_left l hb_ge
      have hnat : (l - 1) * a ≤ l * b + (l - 1) := by omega
      have hreal : (((l - 1) * a : ℕ) : ℝ) ≤ ((l * b + (l - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hreal
      linarith
    have hb_mul_le : (l : ℝ) * (b : ℝ) ≤ ((l - 1 : ℕ) : ℝ) * (a : ℝ) + ((l - 1 : ℕ) : ℝ) := by
      have hmul : l * b ≤ l * (((l - 1) * a + (l - 1)) / l) := Nat.mul_le_mul_left l hb_le
      have hdiv_le : l * (((l - 1) * a + (l - 1)) / l) ≤ (l - 1) * a + (l - 1) := by
        rw [Nat.mul_comm]
        exact Nat.div_mul_le_self _ l
      have hnat : l * b ≤ (l - 1) * a + (l - 1) := hmul.trans hdiv_le
      have hreal : ((l * b : ℕ) : ℝ) ≤ (((l - 1) * a + (l - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hreal
      exact hreal
    have hl1_cast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
    rw [hl1_cast] at hb_mul_ge hb_mul_le
    have hb_err : |((l : ℝ) / ((l : ℝ) - 1)) * (b : ℝ) - (a : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor
      · have h1 : -((l : ℝ) - 1) ≤ (l : ℝ) * (b : ℝ) - ((l : ℝ) - 1) * (a : ℝ) := by linarith
        have h2 := div_le_div_of_nonneg_right h1 hl1_pos.le
        have heq1 : -((l : ℝ) - 1) / ((l : ℝ) - 1) = -1 := by field_simp [hl1_pos.ne']
        have heq2 : ((l : ℝ) * (b : ℝ) - ((l : ℝ) - 1) * (a : ℝ)) / ((l : ℝ) - 1) =
            ((l : ℝ) / ((l : ℝ) - 1)) * (b : ℝ) - (a : ℝ) := by
          field_simp [hl1_pos.ne']
        linarith
      · have h1 : (l : ℝ) * (b : ℝ) - ((l : ℝ) - 1) * (a : ℝ) ≤ (l : ℝ) - 1 := by linarith
        have h2 := div_le_div_of_nonneg_right h1 hl1_pos.le
        have heq1 : ((l : ℝ) - 1) / ((l : ℝ) - 1) = 1 := by field_simp [hl1_pos.ne']
        have heq2 : ((l : ℝ) * (b : ℝ) - ((l : ℝ) - 1) * (a : ℝ)) / ((l : ℝ) - 1) =
            ((l : ℝ) / ((l : ℝ) - 1)) * (b : ℝ) - (a : ℝ) := by
          field_simp [hl1_pos.ne']
        linarith
    have hc_div : (c : ℝ) / ((l : ℝ) - 1) ≤ Δ - 1 := by
      have hΔ1_pos : (0 : ℝ) < Δ - 1 := by linarith
      have hhn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ Real.sqrt ((n : ℝ) * (Δ - 1)) := by
        have hfl_eq : m + 1 = Nat.floor (Real.sqrt ((n : ℝ) * (Δ - 1))) := by omega
        rw [hfl_eq]
        exact Nat.floor_le (Real.sqrt_nonneg _)
      have hl1_ge : Real.sqrt ((n : ℝ) / (Δ - 1)) ≤ (l : ℝ) - 1 := by
        have h1 : l - 1 = Nat.ceil (Real.sqrt ((n : ℝ) / (Δ - 1))) := by omega
        have h2 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
        rw [← h2, h1]
        exact Nat.le_ceil _
      have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) / (Δ - 1)) := by positivity
      have hdiv_eq : Real.sqrt ((n : ℝ) * (Δ - 1)) / Real.sqrt ((n : ℝ) / (Δ - 1)) = Δ - 1 := by
        have hnsq : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hhn_pos).ne'
        calc Real.sqrt ((n : ℝ) * (Δ - 1)) / Real.sqrt ((n : ℝ) / (Δ - 1))
            = (Real.sqrt (n : ℝ) * Real.sqrt (Δ - 1)) /
                (Real.sqrt (n : ℝ) / Real.sqrt (Δ - 1)) := by
              rw [Real.sqrt_mul hhn_pos.le, Real.sqrt_div hhn_pos.le]
          _ = Real.sqrt (Δ - 1) * Real.sqrt (Δ - 1) := by field_simp [hnsq]
          _ = Δ - 1 := Real.mul_self_sqrt hΔ1_pos.le
      have hc_le_m1 : (c : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (hc_le.trans (Nat.le_succ m))
      calc (c : ℝ) / ((l : ℝ) - 1)
          ≤ ((m + 1 : ℕ) : ℝ) / ((l : ℝ) - 1) := div_le_div_of_nonneg_right hc_le_m1 hl1_pos.le
        _ ≤ Real.sqrt ((n : ℝ) * (Δ - 1)) / Real.sqrt ((n : ℝ) / (Δ - 1)) :=
          div_le_div₀ (Real.sqrt_nonneg _) hm1_le hsqrt_pos hl1_ge
        _ = Δ - 1 := hdiv_eq
    have herr_eq : ((l : ℝ) / ((l : ℝ) - 1)) * ((b + c : ℕ) : ℝ) - (letterFreq j x : ℝ) =
        (((l : ℝ) / ((l : ℝ) - 1)) * (b : ℝ) - (a : ℝ)) + (c : ℝ) / ((l : ℝ) - 1) := by
      rw [← hfreq_split]
      push_cast
      field_simp [hl1_pos.ne']
      ring
    rw [herr_eq]
    calc |(((l : ℝ) / ((l : ℝ) - 1)) * (b : ℝ) - (a : ℝ)) + (c : ℝ) / ((l : ℝ) - 1)|
        ≤ |((l : ℝ) / ((l : ℝ) - 1)) * (b : ℝ) - (a : ℝ)| + |(c : ℝ) / ((l : ℝ) - 1)| :=
          abs_add_le _ _
      _ = |((l : ℝ) / ((l : ℝ) - 1)) * (b : ℝ) - (a : ℝ)| + (c : ℝ) / ((l : ℝ) - 1) := by
          rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hl1_pos.le)]
      _ ≤ 1 + (Δ - 1) := add_le_add hb_err hc_div
      _ = Δ := by ring
  · exact smallErrKCounterROBP_width_le hk1 hl_pos hm_le_n
      (smallErr_M_le_m hΔ_ge hΔ_le) (smallErr_M_le_ceil hΔ_ge hΔ_le)
  · exact (smallErr_M_le_m hΔ_ge hΔ_le).trans hm_le_n

/-- Asymptotic form of the small-error ROBP algorithm for `k`-counter approximate counting: there
is a constant `c > 0` such that for all `k ≥ 2`, `n ≥ 10 * k`, and `10 ≤ Δ ≤ n / 10`, some
length-`n` ROBP computes `approxCountKRel k n Δ` with width at most
`((n + k - 1 - ⌊c * √(n * Δ)⌋).choose (k - 1))`. -/
theorem exists_approxCountK_smallErr_asymp :
    ∃ c : ℝ, 0 < c ∧ ∀ (k n : ℕ) (Δ : ℝ),
      2 ≤ k → 10 * k ≤ n → 10 ≤ Δ → Δ ≤ (n : ℝ) / 10 →
      ∃ P : ROBP.{0, 0, 0} n (Fin k) (Fin k → ℝ),
        ComputesApproxCountK k n Δ P ∧
          P.width ≤
            (n + k - 1 - Nat.floor (c * Real.sqrt ((n : ℝ) * Δ))).choose (k - 1) := by
  refine ⟨1 / 3, by norm_num, fun k n Δ hk hn hΔ_ge hΔ_le ↦ ?_⟩
  obtain ⟨P, hP, hPw, _⟩ := exists_approxCountK_smallErr hk hn hΔ_ge hΔ_le
  refine ⟨P, hP, ?_⟩
  simpa [div_eq_mul_inv, mul_comm] using hPw

end SmallErrorAlgorithm

end Papers.arxiv_2406_12149
