module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Zhiyu Zhang, Yunbum Kook, Yan
   Dai, "Understanding Adam Optimizer via Online Learning of Updates: Adam is FTRL in Disguise",
   arXiv:2402.01567 (v2), https://arxiv.org/abs/2402.01567. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01567.Defs
public import Papers.arxiv_2402_01567.Partitions
public import Papers.arxiv_2402_01567.AdamFtrl

/-!
# Baseline Dynamic-Regret Lower Bounds (`arXiv:2402.01567v2`)

Formalizes the 2D online linear optimization lower-bound construction on `[-1, 1]^2` separating
non-momentum online learners (including SGD and AdaGrad) and undiscounted clipped scale-free FTRL
(`β = 1`, `D = 1`) from discounted FTRL, together with the resulting OLU optimization-objective
lower bounds and a genuine-carrier counterexample to the literal path-length `≤ 1` bound, from Ahn,
Zhang, Kook, and Dai (`arXiv:2402.01567v2`), proved under standard Lean axioms.

## Main declarations

- **Bounded 2D domain and construction**: `unitBox2D`, `mem_unitBox2D_iff`, `lowerBoundLoss`,
  `lowerBoundComp`, `lowerBoundLoss_norm_eq_one`, `lowerBoundComp_mem_unitBox2D`,
  `lowerBoundComp_coord_pathLength_le_two`, `lowerBoundComp_isMinOn`,
  `sum_inner_lowerBoundLoss_lowerBoundComp`.
- **Non-momentum baseline lower bounds**: `sum_inner_lowerBoundLoss_noMomentumUpdate_eq_zero`,
  `lowerBound_noMomentum_dynamicRegret_eq`, `lowerBound_noMomentum_oluObjective_eq_zero`,
  `lowerBound_sgd_dynamicRegret_eq`, `lowerBound_adagrad_dynamicRegret_eq`, `cor_opt_noMomentum`.
- **Undiscounted clipped FTRL baseline lower bounds**: `sum_inner_lowerBoundLoss_dftrlClipVec_ge`,
  `lowerBound_dftrlClip_dynamicRegret_ge`, `lowerBound_dftrlClip_oluObjective_ge`,
  `cor_opt_noDiscounting`.
- **Combined lower-bound theorems and path-length counterexample**: `thm_lower`, `thm_lower_sgd`,
  `thm_lower_adagrad`, `thm_lower_dftrlClip_one`, `counterexample_thm_lower_pathLength_one`.

## Source correspondence

- `main_ICML.tex` `\label{thm:lower}` (L413–421) and `\label{pf:lower}` (L1069–1105): `unitBox2D`,
  `lowerBoundLoss`, `lowerBoundComp`, `lowerBoundLoss_norm_eq_one`, `lowerBoundComp_mem_unitBox2D`,
  `lowerBoundComp_coord_pathLength_le_two`, `lowerBoundComp_isMinOn`,
  `sum_inner_lowerBoundLoss_lowerBoundComp`, `sum_inner_lowerBoundLoss_noMomentumUpdate_eq_zero`,
  `lowerBound_noMomentum_dynamicRegret_eq`, `sum_inner_lowerBoundLoss_dftrlClipVec_ge`,
  `lowerBound_dftrlClip_dynamicRegret_ge`, `thm_lower`, `thm_lower_sgd`, `thm_lower_adagrad`,
  `thm_lower_dftrlClip_one`.
- `main_ICML.tex` `\label{cor:opt}` (L525–545, Bullets 2 and 3):
  `lowerBound_noMomentum_oluObjective_eq_zero`, `cor_opt_noMomentum`,
  `lowerBound_dftrlClip_oluObjective_ge`, `cor_opt_noDiscounting`.
- `main_ICML.tex` `\label{thm:lower}` (L415) path-length discrepancy counterexample:
  `counterexample_thm_lower_pathLength_one`.

## Formalization Notes

- On `main_ICML.tex` L415 (`arXiv:2402.01567v2`), the comparator sequence is
  stated with coordinate-wise path length `≤ 1`, whereas the proof construction (`main_ICML.tex`
  L1087) jumps once from `(-1, -1)` to `(1, 1)` with coordinate-wise path length `2` for `T ≥ 4`.
  `counterexample_thm_lower_pathLength_one` proves at `T = 8` that no unit-norm loss sequence and
  pointwise-minimizing comparator sequence in `[-1, 1]^2` with coordinate-wise path length `≤ 1`
  can attain dynamic regret `≥ (8 - 3) / 2` for undiscounted clipped FTRL (`β = 1`, `α = 1`,
  `D = 1`). Replacing `≤ 1` by `≤ 2` (`lowerBoundComp_coord_pathLength_le_two`, `thm_lower`)
  recovers all claimed lower bounds for every `T : ℕ`.
- On `main_ICML.tex` L1104 (`arXiv:2402.01567v2`), padding remainder rounds
  `4 ⌊T / 4⌋ < t ≤ T` with `v_t = (0, 0)` violates `‖v_t‖ = 1` on L415; continuing `lowerBoundLoss`
  through `t = T` preserves `‖v_t‖ = 1` for every `t ≥ 1` while establishing dynamic regret `T`
  (no-momentum) and `≥ T / 2` (`β = 1`, `D = 1`).
-/

public section

namespace Papers.arxiv_2402_01567

open scoped BigOperators InnerProductSpace

/-! ### Bounded 2D hypercube domain `[-1, 1]^2` -/

/-- The compact 2D hypercube `[-1, 1]^2` inside `EuclideanSpace ℝ (Fin 2)`. -/
def unitBox2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  { u | ∀ i : Fin 2, u i ∈ Set.Icc (-1 : ℝ) 1 }

theorem unitBox2D_def : unitBox2D = { u | ∀ i : Fin 2, u i ∈ Set.Icc (-1 : ℝ) 1 } := by rfl

@[simp, grind =]
theorem mem_unitBox2D_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ unitBox2D ↔ ∀ i : Fin 2, u i ∈ Set.Icc (-1 : ℝ) 1 := by rfl

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]; ring

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

/-! ### Explicit 2D unit-norm loss and comparator construction -/

/-- Explicit 2D unit-norm alternating loss sequence for horizon `T : ℕ`: alternates between `(1, 0)`
(even `t`) and `(0, 1)` (odd `t`) on `1 ≤ t ≤ 2 * (T / 4)`, and between `(-1, 0)` (even `t`) and
`(0, -1)` (odd `t`) on `t > 2 * (T / 4)`, with `lowerBoundLoss T 0 = 0`. -/
noncomputable def lowerBoundLoss (T : ℕ) (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if t = 0 then 0
  else if t ≤ 2 * (T / 4) then
    if Even t then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]
  else
    if Even t then WithLp.toLp 2 ![-1, 0] else WithLp.toLp 2 ![0, -1]

theorem lowerBoundLoss_def :
    lowerBoundLoss = fun T t ↦
      if t = 0 then 0
      else if t ≤ 2 * (T / 4) then
        if Even t then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]
      else
        if Even t then WithLp.toLp 2 ![-1, 0] else WithLp.toLp 2 ![0, -1] := by rfl

theorem lowerBoundLoss_eq (T t : ℕ) :
    lowerBoundLoss T t =
      if t = 0 then 0
      else if t ≤ 2 * (T / 4) then
        if Even t then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]
      else
        if Even t then WithLp.toLp 2 ![-1, 0] else WithLp.toLp 2 ![0, -1] := by rfl

@[simp, grind =]
theorem lowerBoundLoss_zero (T : ℕ) : lowerBoundLoss T 0 = 0 := by simp [lowerBoundLoss]

private lemma lowerBoundLoss_coord_zero {T t : ℕ} (ht : 1 ≤ t) :
    lowerBoundLoss T t 0 = if Even t then (if t ≤ 2 * (T / 4) then 1 else -1) else 0 := by
  have ht0 : t ≠ 0 := by omega
  rw [lowerBoundLoss_eq]; simp only [ht0, ↓reduceIte]; split_ifs <;> simp

private lemma lowerBoundLoss_coord_one {T t : ℕ} (ht : 1 ≤ t) :
    lowerBoundLoss T t 1 = if Even t then 0 else (if t ≤ 2 * (T / 4) then 1 else -1) := by
  have ht0 : t ≠ 0 := by omega
  rw [lowerBoundLoss_eq]; simp only [ht0, ↓reduceIte]; split_ifs <;> simp

/-- Explicit 2D comparator sequence on `[-1, 1]^2` for horizon `T : ℕ`: equals `(-1, -1)` for
`t < 2 * (T / 4)` and `(1, 1)` for `t ≥ 2 * (T / 4)`. -/
noncomputable def lowerBoundComp (T : ℕ) (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if t < 2 * (T / 4) then WithLp.toLp 2 ![-1, -1] else WithLp.toLp 2 ![1, 1]

theorem lowerBoundComp_def :
    lowerBoundComp = fun T t ↦
      if t < 2 * (T / 4) then WithLp.toLp 2 ![-1, -1] else WithLp.toLp 2 ![1, 1] := by rfl

theorem lowerBoundComp_eq (T t : ℕ) :
    lowerBoundComp T t =
      if t < 2 * (T / 4) then WithLp.toLp 2 ![-1, -1] else WithLp.toLp 2 ![1, 1] := by rfl

private lemma lowerBoundComp_coord (T t : ℕ) (i : Fin 2) :
    lowerBoundComp T t i = if t < 2 * (T / 4) then -1 else 1 := by
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> (rw [lowerBoundComp_eq]; split_ifs <;> simp)

/-- Every loss vector `lowerBoundLoss T t` for `t ≥ 1` has Euclidean norm `1`. -/
theorem lowerBoundLoss_norm_eq_one {T t : ℕ} (ht : 1 ≤ t) :
    ‖lowerBoundLoss T t‖ = 1 := by
  have hsq : ‖lowerBoundLoss T t‖ ^ 2 = 1 := by
    rw [norm_sq_fin2, lowerBoundLoss_coord_zero ht, lowerBoundLoss_coord_one ht]
    split_ifs <;> norm_num
  nlinarith [norm_nonneg (lowerBoundLoss T t)]

/-- Every comparator vector `lowerBoundComp T t` lies in `[-1, 1]^2`. -/
theorem lowerBoundComp_mem_unitBox2D (T t : ℕ) : lowerBoundComp T t ∈ unitBox2D := by
  rw [mem_unitBox2D_iff]; intro i; rw [lowerBoundComp_coord]; split_ifs <;> simp

/-- Coordinate-wise path length of `lowerBoundComp T` over `T` rounds is at most `2` for both
coordinates `i : Fin 2`. -/
theorem lowerBoundComp_coord_pathLength_le_two (T : ℕ) (i : Fin 2) :
    Optimization.pathLength (fun t ↦ lowerBoundComp T t i) T ≤ 2 := by
  rw [Optimization.pathLength_def]
  by_cases hk : T / 4 = 0
  · have hzero : ∑ t ∈ Finset.range (T - 1),
        ‖lowerBoundComp T (t + 1) i - lowerBoundComp T t i‖ = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by simp [lowerBoundComp_coord, hk]
    linarith
  · have h4 : 4 * (T / 4) ≤ T := Nat.mul_div_le T 4
    let m : ℕ := 2 * (T / 4) - 1
    have hm_mem : m ∈ Finset.range (T - 1) := Finset.mem_range.mpr (by omega)
    have hsum : ∑ t ∈ Finset.range (T - 1),
        ‖lowerBoundComp T (t + 1) i - lowerBoundComp T t i‖ =
        ‖lowerBoundComp T (m + 1) i - lowerBoundComp T m i‖ := by
      refine Finset.sum_eq_single m (fun t _ hne ↦ ?_) (fun hnot ↦ absurd hm_mem hnot)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : t < 2 * (T / 4) := by omega
        have h2 : t + 1 < 2 * (T / 4) := by omega
        simp [lowerBoundComp_coord, h1, h2]
      · have h1 : ¬ (t < 2 * (T / 4)) := by omega
        have h2 : ¬ (t + 1 < 2 * (T / 4)) := by omega
        simp [lowerBoundComp_coord, h1, h2]
    have hm_lt : m < 2 * (T / 4) := by omega
    have hm1_nlt : ¬ (m + 1 < 2 * (T / 4)) := by omega
    rw [hsum, lowerBoundComp_coord, lowerBoundComp_coord]
    simp only [hm_lt, hm1_nlt, ↓reduceIte]; norm_num

private lemma inner_lowerBoundLoss_lowerBoundComp {T t : ℕ} (ht : 1 ≤ t) :
    ⟪lowerBoundLoss T t, lowerBoundComp T (t - 1)⟫_ℝ = -1 := by
  rw [inner_fin2, lowerBoundLoss_coord_zero ht, lowerBoundLoss_coord_one ht,
    lowerBoundComp_coord, lowerBoundComp_coord]
  by_cases hle : t ≤ 2 * (T / 4)
  · have hlt : t - 1 < 2 * (T / 4) := by omega
    simp only [hle, hlt, ↓reduceIte]; split_ifs <;> ring
  · have hnlt : ¬ (t - 1 < 2 * (T / 4)) := by omega
    simp only [hle, hnlt, ↓reduceIte]; split_ifs <;> ring

/-- For each round `t ∈ [1, T]`, `lowerBoundComp T (t - 1)` minimizes `w ↦ ⟪lowerBoundLoss T t, w⟫`
over `[-1, 1]^2`. -/
theorem lowerBoundComp_isMinOn {T t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    IsMinOn (fun w ↦ ⟪lowerBoundLoss T t, w⟫_ℝ) unitBox2D (lowerBoundComp T (t - 1)) := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  rw [isMinOn_iff]
  intro w hw
  rw [inner_lowerBoundLoss_lowerBoundComp ht1, inner_fin2,
    lowerBoundLoss_coord_zero ht1, lowerBoundLoss_coord_one ht1]
  have hw0 := Set.mem_Icc.mp (mem_unitBox2D_iff.mp hw 0)
  have hw1 := Set.mem_Icc.mp (mem_unitBox2D_iff.mp hw 1)
  split_ifs <;> linarith

/-- Exact cumulative comparator loss `∑_{t = 1}^T ⟪v_t, u_{t - 1}⟫ = -T` on `(lowerBoundLoss T,
lowerBoundComp T)`. -/
theorem sum_inner_lowerBoundLoss_lowerBoundComp (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, ⟪lowerBoundLoss T t, lowerBoundComp T (t - 1)⟫_ℝ = -(T : ℝ) := by
  have hcongr : ∑ t ∈ Finset.Icc 1 T, ⟪lowerBoundLoss T t, lowerBoundComp T (t - 1)⟫_ℝ =
      ∑ _t ∈ Finset.Icc 1 T, (-1 : ℝ) :=
    Finset.sum_congr rfl fun t ht ↦
      inner_lowerBoundLoss_lowerBoundComp (Finset.mem_Icc.mp ht).1
  rw [hcongr, Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul]; ring

/-! ### Non-momentum baseline lower bounds -/

private lemma lowerBoundLoss_mul_succ_eq_zero (T m : ℕ) (i : Fin 2) :
    lowerBoundLoss T (m + 2) i * lowerBoundLoss T (m + 1) i = 0 := by
  have hpar : Even (m + 2) ↔ ¬ Even (m + 1) := by
    rw [show m + 2 = (m + 1) + 1 by omega, Nat.even_add_one]
  rcases fin2_eq_zero_or_one i with rfl | rfl
  · rw [lowerBoundLoss_coord_zero (by omega), lowerBoundLoss_coord_zero (by omega)]
    by_cases hev : Even (m + 1)
    · have hnev : ¬ Even (m + 2) := by simp [hpar, hev]
      simp [hev, hnev]
    · simp [hev]
  · rw [lowerBoundLoss_coord_one (by omega), lowerBoundLoss_coord_one (by omega)]
    by_cases hev : Even (m + 1)
    · simp [hev]
    · simp [hev, hpar.mpr hev]

/-- Every non-momentum online learner accumulates zero inner-product loss against `lowerBoundLoss T`
because consecutive loss vectors have disjoint coordinate support. -/
theorem sum_inner_lowerBoundLoss_noMomentumUpdate_eq_zero (T : ℕ)
    (αVec : ℕ → Fin 2 → ℝ) :
    ∑ t ∈ Finset.Icc 1 T,
      ⟪lowerBoundLoss T t, noMomentumUpdate αVec (lowerBoundLoss T) (t - 1)⟫_ℝ = 0 := by
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rcases eq_or_lt_of_le (Finset.mem_Icc.mp ht).1 with rfl | hgt
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega, inner_fin2,
      noMomentumUpdate_succ_apply, noMomentumUpdate_succ_apply]
    linear_combination
      -αVec (m + 1) 0 * lowerBoundLoss_mul_succ_eq_zero T m 0 -
      αVec (m + 1) 1 * lowerBoundLoss_mul_succ_eq_zero T m 1

/-- Exact linear dynamic regret `dynamicRegret = T` for every non-momentum online learner on
`(lowerBoundLoss T, lowerBoundComp T)`. -/
theorem lowerBound_noMomentum_dynamicRegret_eq (T : ℕ) (αVec : ℕ → Fin 2 → ℝ) :
    dynamicRegret (lowerBoundLoss T) (noMomentumUpdate αVec (lowerBoundLoss T))
      (lowerBoundComp T) T = (T : ℝ) := by
  rw [dynamicRegret_eq_sum]
  have hsplit : (∑ t ∈ Finset.Icc 1 T,
      ⟪lowerBoundLoss T t,
        noMomentumUpdate αVec (lowerBoundLoss T) (t - 1) - lowerBoundComp T (t - 1)⟫_ℝ) =
      (∑ t ∈ Finset.Icc 1 T,
        ⟪lowerBoundLoss T t, noMomentumUpdate αVec (lowerBoundLoss T) (t - 1)⟫_ℝ) -
      (∑ t ∈ Finset.Icc 1 T, ⟪lowerBoundLoss T t, lowerBoundComp T (t - 1)⟫_ℝ) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ inner_sub_right _ _ _
  rw [hsplit, sum_inner_lowerBoundLoss_noMomentumUpdate_eq_zero,
    sum_inner_lowerBoundLoss_lowerBoundComp]; ring

/-- Exact OLU optimization objective `oluObjective = 0` for every non-momentum online learner on
`(lowerBoundLoss T, lowerBoundComp T)`. -/
theorem lowerBound_noMomentum_oluObjective_eq_zero (T : ℕ) (αVec : ℕ → Fin 2 → ℝ) :
    oluObjective (lowerBoundLoss T) (noMomentumUpdate αVec (lowerBoundLoss T))
      (lowerBoundComp T) T = 0 := by
  rw [oluObjective_eq_sum_inner]; exact sum_inner_lowerBoundLoss_noMomentumUpdate_eq_zero T αVec

/-- OLU optimization-objective lower bound `oluObjective ≥ -3` for every non-momentum learner on
`(lowerBoundLoss T, lowerBoundComp T)`. -/
theorem cor_opt_noMomentum (T : ℕ) (αVec : ℕ → Fin 2 → ℝ) :
    -3 ≤ oluObjective (lowerBoundLoss T) (noMomentumUpdate αVec (lowerBoundLoss T))
      (lowerBoundComp T) T := by
  rw [lowerBound_noMomentum_oluObjective_eq_zero]; norm_num

/-- Exact linear dynamic regret `dynamicRegret = T` for coordinate-independent `sgdUpdate` on
`(lowerBoundLoss T, lowerBoundComp T)`. -/
theorem lowerBound_sgd_dynamicRegret_eq (T : ℕ) (α : ℕ → ℝ) :
    dynamicRegret (lowerBoundLoss T) (sgdUpdate α (lowerBoundLoss T))
      (lowerBoundComp T) T = (T : ℝ) := by
  rw [show sgdUpdate α (lowerBoundLoss T) =
      noMomentumUpdate (fun k _ ↦ α k) (lowerBoundLoss T) from
    funext fun t ↦ sgdUpdate_eq_noMomentumUpdate α (lowerBoundLoss T) t]
  exact lowerBound_noMomentum_dynamicRegret_eq T _

/-- Exact linear dynamic regret `dynamicRegret = T` for `adagradUpdate` on
`(lowerBoundLoss T, lowerBoundComp T)`. -/
theorem lowerBound_adagrad_dynamicRegret_eq (T : ℕ) (α : ℕ → ℝ) :
    dynamicRegret (lowerBoundLoss T) (adagradUpdate α (lowerBoundLoss T))
      (lowerBoundComp T) T = (T : ℝ) := by
  rw [show adagradUpdate α (lowerBoundLoss T) =
      noMomentumUpdate
        (fun k i ↦ α k / Real.sqrt (∑ s ∈ Finset.Icc 1 k, (lowerBoundLoss T s i) ^ 2))
        (lowerBoundLoss T) from
    funext fun t ↦ adagradUpdate_eq_noMomentumUpdate α (lowerBoundLoss T) t]
  exact lowerBound_noMomentum_dynamicRegret_eq T _

/-! ### Undiscounted clipped FTRL baseline (`β = 1`, `D = 1`) -/

private lemma lowerBoundLoss_pair_sum (T q : ℕ) (i : Fin 2) :
    lowerBoundLoss T (2 * q + 1) i + lowerBoundLoss T (2 * q + 2) i =
      if q < T / 4 then 1 else -1 := by
  have hodd : ¬ Even (2 * q + 1) := by simp
  have heven : Even (2 * q + 2) := ⟨q + 1, by omega⟩
  by_cases hq : q < T / 4
  · have hle1 : 2 * q + 1 ≤ 2 * (T / 4) := by omega
    have hle2 : 2 * q + 2 ≤ 2 * (T / 4) := by omega
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · rw [lowerBoundLoss_coord_zero (by omega), lowerBoundLoss_coord_zero (by omega)]
      simp [hq, hodd, heven, hle2]
    · rw [lowerBoundLoss_coord_one (by omega), lowerBoundLoss_coord_one (by omega)]
      simp [hq, hodd, heven, hle1]
  · have hnle1 : ¬ (2 * q + 1 ≤ 2 * (T / 4)) := by omega
    have hnle2 : ¬ (2 * q + 2 ≤ 2 * (T / 4)) := by omega
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · rw [lowerBoundLoss_coord_zero (by omega), lowerBoundLoss_coord_zero (by omega)]
      simp [hq, hodd, heven, hnle2]
    · rw [lowerBoundLoss_coord_one (by omega), lowerBoundLoss_coord_one (by omega)]
      simp [hq, hodd, heven, hnle1]

private lemma sum_lowerBoundLoss_two_mul (T : ℕ) :
    ∀ (q : ℕ) (i : Fin 2),
      ∑ s ∈ Finset.Icc 1 (2 * q), lowerBoundLoss T s i =
        ((min q (T / 4) : ℕ) : ℝ) - ((q - T / 4 : ℕ) : ℝ)
  | 0, _ => by simp
  | q + 1, i => by
    rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      sum_lowerBoundLoss_two_mul T q i, add_assoc,
      show 2 * q + 1 + 1 = 2 * q + 2 by omega, lowerBoundLoss_pair_sum T q i]
    by_cases hq : q < T / 4
    · have hm1 : min q (T / 4) = q := min_eq_left hq.le
      have hm2 : min (q + 1) (T / 4) = q + 1 := min_eq_left (by omega)
      have hs1 : q - T / 4 = 0 := by omega
      have hs2 : q + 1 - T / 4 = 0 := by omega
      simp only [hq, ↓reduceIte, hm1, hm2, hs1, hs2, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
      ring
    · have hm1 : min q (T / 4) = T / 4 := min_eq_right (by omega)
      have hm2 : min (q + 1) (T / 4) = T / 4 := min_eq_right (by omega)
      have hs2 : q + 1 - T / 4 = (q - T / 4) + 1 := by omega
      simp only [hq, ↓reduceIte, hm1, hm2, hs2, Nat.cast_add, Nat.cast_one]
      ring

private lemma sum_lowerBoundLoss_nonneg_of_le_four_div (T : ℕ) {m : ℕ}
    (hm : m ≤ 4 * (T / 4)) (i : Fin 2) :
    0 ≤ ∑ s ∈ Finset.Icc 1 m, lowerBoundLoss T s i := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · rw [sum_lowerBoundLoss_two_mul T q i]
    by_cases hq : q ≤ T / 4
    · rw [min_eq_left hq, show q - T / 4 = 0 by omega, Nat.cast_zero, sub_zero]; positivity
    · rw [min_eq_right (by omega)]
      have hcast : ((q - T / 4 : ℕ) : ℝ) ≤ ((T / 4 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
  · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * q + 1), sum_lowerBoundLoss_two_mul T q i]
    have hodd : ¬ Even (2 * q + 1) := by simp
    by_cases hq : q < T / 4
    · have hle : 2 * q + 1 ≤ 2 * (T / 4) := by omega
      rw [min_eq_left hq.le, show q - T / 4 = 0 by omega, Nat.cast_zero, sub_zero]
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · rw [lowerBoundLoss_coord_zero (by omega)]; simp only [hodd, ↓reduceIte]; positivity
      · rw [lowerBoundLoss_coord_one (by omega)]; simp only [hodd, hle, ↓reduceIte]; positivity
    · have hnle : ¬ (2 * q + 1 ≤ 2 * (T / 4)) := by omega
      have hcast : ((q - T / 4 : ℕ) : ℝ) + 1 ≤ ((T / 4 : ℕ) : ℝ) := by
        exact_mod_cast (show q - T / 4 + 1 ≤ T / 4 by omega)
      rw [min_eq_right (by omega)]
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · rw [lowerBoundLoss_coord_zero (by omega)]; simp only [hodd, ↓reduceIte]; linarith
      · rw [lowerBoundLoss_coord_one (by omega)]; simp only [hodd, hnle, ↓reduceIte]; linarith

private lemma sum_lowerBoundLoss_four_div_eq_zero (T : ℕ) (i : Fin 2) :
    ∑ s ∈ Finset.Icc 1 (4 * (T / 4)), lowerBoundLoss T s i = 0 := by
  rw [show 4 * (T / 4) = 2 * (2 * (T / 4)) by omega, sum_lowerBoundLoss_two_mul T (2 * (T / 4)) i,
    min_eq_right (by omega), show 2 * (T / 4) - T / 4 = T / 4 by omega, sub_self]

private lemma sum_lowerBoundLoss_four_div_add_one_coord_zero (T : ℕ) :
    ∑ s ∈ Finset.Icc 1 (4 * (T / 4) + 1), lowerBoundLoss T s 0 = 0 := by
  rw [Finset.sum_Icc_succ_top (by omega), sum_lowerBoundLoss_four_div_eq_zero T 0,
    lowerBoundLoss_coord_zero (by omega)]
  have hodd : ¬ Even (4 * (T / 4) + 1) := by
    rw [show 4 * (T / 4) + 1 = 2 * (2 * (T / 4)) + 1 by omega]; simp
  simp [hodd]

private lemma dftrlClip_one_beta_nonpos_of_sum_nonneg {α : ℝ} (hα : 0 ≤ α) (v : ℕ → ℝ) (m : ℕ)
    (hsum : 0 ≤ ∑ s ∈ Finset.Icc 1 m, v s) :
    dftrlClip 1 α 1 v m ≤ 0 := by
  rw [dftrlClip_eq, clip_eq]; simp only [one_pow, one_mul]
  have hx : 0 ≤ α * (∑ s ∈ Finset.Icc 1 m, v s) / Real.sqrt (∑ s ∈ Finset.Icc 1 m, v s ^ 2) :=
    div_nonneg (mul_nonneg hα hsum) (Real.sqrt_nonneg _)
  have hmin : 0 ≤ min (1 / |α * (∑ s ∈ Finset.Icc 1 m, v s) /
      Real.sqrt (∑ s ∈ Finset.Icc 1 m, v s ^ 2)|) 1 :=
    le_min (div_nonneg zero_le_one (abs_nonneg _)) zero_le_one
  linarith [mul_nonneg hx hmin]

private lemma dftrlClip_one_beta_eq_zero_of_sum_eq_zero (α : ℝ) (v : ℕ → ℝ) (m : ℕ)
    (hsum : ∑ s ∈ Finset.Icc 1 m, v s = 0) :
    dftrlClip 1 α 1 v m = 0 := by rw [dftrlClip_eq]; simp [hsum]

private lemma inner_lowerBoundLoss_dftrlClipVec_ge_neg_one (T : ℕ) (α : ℝ) {t : ℕ}
    (ht : 1 ≤ t) :
    -1 ≤ ⟪lowerBoundLoss T t, dftrlClipVec 1 α 1 (lowerBoundLoss T) (t - 1)⟫_ℝ := by
  have hb0 := abs_le.mp (abs_dftrlClip_le zero_le_one α 1 (fun s ↦ lowerBoundLoss T s 0) (t - 1))
  have hb1 := abs_le.mp (abs_dftrlClip_le zero_le_one α 1 (fun s ↦ lowerBoundLoss T s 1) (t - 1))
  rw [inner_fin2, dftrlClipVec_apply, dftrlClipVec_apply,
    lowerBoundLoss_coord_zero ht, lowerBoundLoss_coord_one ht]
  split_ifs <;> linarith

private lemma inner_lowerBoundLoss_dftrlClipVec_nonneg_second_half (T : ℕ) {α : ℝ}
    (hα : 0 ≤ α) {t : ℕ} (ht_lo : 2 * (T / 4) + 1 ≤ t) (ht_hi : t ≤ 4 * (T / 4) + 2) :
    0 ≤ ⟪lowerBoundLoss T t, dftrlClipVec 1 α 1 (lowerBoundLoss T) (t - 1)⟫_ℝ := by
  have ht1 : 1 ≤ t := by omega
  have hnle : ¬ (t ≤ 2 * (T / 4)) := by omega
  rw [inner_fin2, dftrlClipVec_apply, dftrlClipVec_apply,
    lowerBoundLoss_coord_zero ht1, lowerBoundLoss_coord_one ht1]
  by_cases ht_le : t ≤ 4 * (T / 4)
  · have hm : t - 1 ≤ 4 * (T / 4) := by omega
    have h0 := dftrlClip_one_beta_nonpos_of_sum_nonneg hα _ (t - 1)
      (sum_lowerBoundLoss_nonneg_of_le_four_div T hm 0)
    have h1 := dftrlClip_one_beta_nonpos_of_sum_nonneg hα _ (t - 1)
      (sum_lowerBoundLoss_nonneg_of_le_four_div T hm 1)
    split_ifs <;> linarith
  · rcases (by omega : t = 4 * (T / 4) + 1 ∨ t = 4 * (T / 4) + 2) with rfl | rfl
    · have hodd : ¬ Even (4 * (T / 4) + 1) := by
        rw [show 4 * (T / 4) + 1 = 2 * (2 * (T / 4)) + 1 by omega]; simp
      have hz := dftrlClip_one_beta_eq_zero_of_sum_eq_zero α _ (4 * (T / 4))
        (sum_lowerBoundLoss_four_div_eq_zero T 1)
      simp [hodd, hnle, hz]
    · have hev : Even (4 * (T / 4) + 2) := ⟨2 * (T / 4) + 1, by omega⟩
      have hz := dftrlClip_one_beta_eq_zero_of_sum_eq_zero α _ (4 * (T / 4) + 1)
        (sum_lowerBoundLoss_four_div_add_one_coord_zero T)
      simp [hev, hnle, show 4 * (T / 4) + 2 - 1 = 4 * (T / 4) + 1 by omega, hz]

/-- For every `T : ℕ` and `α ≥ 0`, undiscounted clipped FTRL (`β = 1`, `D = 1`) satisfies
`∑_{t = 1}^T ⟪v_t, Δ_{t - 1}⟫ ≥ -T / 2` on `lowerBoundLoss T`. -/
theorem sum_inner_lowerBoundLoss_dftrlClipVec_ge (T : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    -(T : ℝ) / 2 ≤
      ∑ t ∈ Finset.Icc 1 T,
        ⟪lowerBoundLoss T t, dftrlClipVec 1 α 1 (lowerBoundLoss T) (t - 1)⟫_ℝ := by
  let k := T / 4
  let f : ℕ → ℝ := fun t ↦
    ⟪lowerBoundLoss T t, dftrlClipVec 1 α 1 (lowerBoundLoss T) (t - 1)⟫_ℝ
  have h4k_le : 4 * k ≤ T := Nat.mul_div_le T 4
  have hdisj : Disjoint (Finset.Icc 1 (2 * k)) (Finset.Icc (2 * k + 1) T) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have := (Finset.mem_Icc.mp hx1).2; have := (Finset.mem_Icc.mp hx2).1; omega
  have hunion : Finset.Icc 1 (2 * k) ∪ Finset.Icc (2 * k + 1) T = Finset.Icc 1 T := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hfirst : -(2 * (k : ℝ)) ≤ ∑ t ∈ Finset.Icc 1 (2 * k), f t := by
    have hle : ∑ _t ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ≤ ∑ t ∈ Finset.Icc 1 (2 * k), f t :=
      Finset.sum_le_sum fun t ht ↦
        inner_lowerBoundLoss_dftrlClipVec_ge_neg_one T α (Finset.mem_Icc.mp ht).1
    rw [Finset.sum_const, Nat.card_Icc, show 2 * k + 1 - 1 = 2 * k by omega, nsmul_eq_mul] at hle
    push_cast at hle; linarith
  change -(T : ℝ) / 2 ≤ ∑ t ∈ Finset.Icc 1 T, f t
  rw [← hunion, Finset.sum_union hdisj]
  by_cases hrem : T ≤ 4 * k + 2
  · have hsecond : 0 ≤ ∑ t ∈ Finset.Icc (2 * k + 1) T, f t :=
      Finset.sum_nonneg fun t ht ↦
        inner_lowerBoundLoss_dftrlClipVec_nonneg_second_half T hα
          (Finset.mem_Icc.mp ht).1 ((Finset.mem_Icc.mp ht).2.trans hrem)
    have hcast : 4 * (k : ℝ) ≤ (T : ℝ) := by exact_mod_cast h4k_le
    linarith
  · have hTeq : T = 4 * k + 3 := by omega
    have hIcc : Finset.Icc (2 * k + 1) T = Finset.Icc (2 * k + 1) ((4 * k + 2) + 1) := by
      rw [hTeq]
    rw [hIcc, Finset.sum_Icc_succ_top (by omega : 2 * k + 1 ≤ 4 * k + 2 + 1)]
    have hmid : 0 ≤ ∑ t ∈ Finset.Icc (2 * k + 1) (4 * k + 2), f t :=
      Finset.sum_nonneg fun t ht ↦
        inner_lowerBoundLoss_dftrlClipVec_nonneg_second_half T hα
          (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2
    have hlast : -1 ≤ f (4 * k + 2 + 1) :=
      inner_lowerBoundLoss_dftrlClipVec_ge_neg_one T α (by omega)
    have hcast : (T : ℝ) = 4 * (k : ℝ) + 3 := by exact_mod_cast hTeq
    linarith

/-- Linear dynamic-regret lower bound `dynamicRegret ≥ T / 2` for undiscounted clipped FTRL
(`β = 1`, `D = 1`, `α ≥ 0`) on `(lowerBoundLoss T, lowerBoundComp T)`. -/
theorem lowerBound_dftrlClip_dynamicRegret_ge (T : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (T : ℝ) / 2 ≤
      dynamicRegret (lowerBoundLoss T) (dftrlClipVec 1 α 1 (lowerBoundLoss T))
        (lowerBoundComp T) T := by
  rw [dynamicRegret_eq_sum]
  have hsplit : (∑ t ∈ Finset.Icc 1 T,
      ⟪lowerBoundLoss T t,
        dftrlClipVec 1 α 1 (lowerBoundLoss T) (t - 1) - lowerBoundComp T (t - 1)⟫_ℝ) =
      (∑ t ∈ Finset.Icc 1 T,
        ⟪lowerBoundLoss T t, dftrlClipVec 1 α 1 (lowerBoundLoss T) (t - 1)⟫_ℝ) -
      (∑ t ∈ Finset.Icc 1 T, ⟪lowerBoundLoss T t, lowerBoundComp T (t - 1)⟫_ℝ) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ inner_sub_right _ _ _
  rw [hsplit, sum_inner_lowerBoundLoss_lowerBoundComp]
  linarith [sum_inner_lowerBoundLoss_dftrlClipVec_ge T hα]

/-- OLU optimization-objective lower bound `oluObjective ≥ -T / 2` for undiscounted clipped FTRL
(`β = 1`, `D = 1`, `α ≥ 0`) on `(lowerBoundLoss T, lowerBoundComp T)`. -/
theorem lowerBound_dftrlClip_oluObjective_ge (T : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    -(T : ℝ) / 2 ≤
      oluObjective (lowerBoundLoss T) (dftrlClipVec 1 α 1 (lowerBoundLoss T))
        (lowerBoundComp T) T := by
  rw [oluObjective_eq_sum_inner]; exact sum_inner_lowerBoundLoss_dftrlClipVec_ge T hα

/-- OLU optimization-objective lower bound `oluObjective ≥ -T / 2 - 3 / 2` for undiscounted clipped
FTRL (`β = 1`, `D = 1`, `α ≥ 0`) on `(lowerBoundLoss T, lowerBoundComp T)`. -/
theorem cor_opt_noDiscounting (T : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    -(T : ℝ) / 2 - 3 / 2 ≤
      oluObjective (lowerBoundLoss T) (dftrlClipVec 1 α 1 (lowerBoundLoss T))
        (lowerBoundComp T) T := by
  linarith [lowerBound_dftrlClip_oluObjective_ge T hα]

/-! ### Combined baseline lower-bound theorem and specializations -/

/-- **Baseline dynamic-regret lower bounds on `[-1, 1]^2`**: for every horizon `T : ℕ`, there exist
unit-norm losses `v_1, ..., v_T ∈ ℝ^2` and comparators `u_0, ..., u_{T - 1} ∈ [-1, 1]^2` with
coordinate-wise path length at most `2` and `u_{t - 1} ∈ argmin_{w ∈ [-1, 1]^2} ⟪v_t, w⟫` such that
every non-momentum learner incurs dynamic regret at least `T - 3` and undiscounted clipped FTRL
(`β = 1`, `D = 1`, `α > 0`) incurs dynamic regret at least `(T - 3) / 2`. -/
theorem thm_lower (T : ℕ) :
    ∃ (v u : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ t ∈ Finset.Icc 1 T, ‖v t‖ = 1) ∧
      (∀ t < T, u t ∈ unitBox2D) ∧
      (∀ i : Fin 2, Optimization.pathLength (fun t ↦ u t i) T ≤ 2) ∧
      (∀ t ∈ Finset.Icc 1 T, IsMinOn (fun w ↦ ⟪v t, w⟫_ℝ) unitBox2D (u (t - 1))) ∧
      (∀ αVec : ℕ → Fin 2 → ℝ, (∀ t i, 0 < αVec t i) →
        (T : ℝ) - 3 ≤ dynamicRegret v (noMomentumUpdate αVec v) u T) ∧
      (∀ α : ℝ, 0 < α →
        ((T : ℝ) - 3) / 2 ≤ dynamicRegret v (dftrlClipVec 1 α 1 v) u T) := by
  refine ⟨lowerBoundLoss T, lowerBoundComp T,
    fun t ht ↦ lowerBoundLoss_norm_eq_one (Finset.mem_Icc.mp ht).1,
    fun t _ ↦ lowerBoundComp_mem_unitBox2D T t,
    lowerBoundComp_coord_pathLength_le_two T,
    fun t ht ↦ lowerBoundComp_isMinOn ht, ?_, ?_⟩
  · intro αVec _; rw [lowerBound_noMomentum_dynamicRegret_eq]; linarith
  · intro α hα; linarith [lowerBound_dftrlClip_dynamicRegret_ge T hα.le]

/-- Specialization of `thm_lower` to coordinate-independent `sgdUpdate` learners. -/
theorem thm_lower_sgd (T : ℕ) :
    ∃ (v u : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ t ∈ Finset.Icc 1 T, ‖v t‖ = 1) ∧
      (∀ t < T, u t ∈ unitBox2D) ∧
      (∀ i : Fin 2, Optimization.pathLength (fun t ↦ u t i) T ≤ 2) ∧
      (∀ t ∈ Finset.Icc 1 T, IsMinOn (fun w ↦ ⟪v t, w⟫_ℝ) unitBox2D (u (t - 1))) ∧
      (∀ α : ℕ → ℝ, (∀ t, 0 < α t) →
        (T : ℝ) - 3 ≤ dynamicRegret v (sgdUpdate α v) u T) := by
  obtain ⟨v, u, hv, hu, hp, hmin, hnoMom, _⟩ := thm_lower T
  refine ⟨v, u, hv, hu, hp, hmin, fun α hα ↦ ?_⟩
  rw [show sgdUpdate α v = noMomentumUpdate (fun k _ ↦ α k) v from
    funext fun t ↦ sgdUpdate_eq_noMomentumUpdate α v t]
  exact hnoMom _ fun t _ ↦ hα t

/-- Specialization of `thm_lower` to variance-preconditioned `adagradUpdate` learners. -/
theorem thm_lower_adagrad (T : ℕ) :
    ∃ (v u : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ t ∈ Finset.Icc 1 T, ‖v t‖ = 1) ∧
      (∀ t < T, u t ∈ unitBox2D) ∧
      (∀ i : Fin 2, Optimization.pathLength (fun t ↦ u t i) T ≤ 2) ∧
      (∀ t ∈ Finset.Icc 1 T, IsMinOn (fun w ↦ ⟪v t, w⟫_ℝ) unitBox2D (u (t - 1))) ∧
      (∀ α : ℕ → ℝ, (∀ t, 0 < α t) →
        (T : ℝ) - 3 ≤ dynamicRegret v (adagradUpdate α v) u T) := by
  refine ⟨lowerBoundLoss T, lowerBoundComp T,
    fun t ht ↦ lowerBoundLoss_norm_eq_one (Finset.mem_Icc.mp ht).1,
    fun t _ ↦ lowerBoundComp_mem_unitBox2D T t,
    lowerBoundComp_coord_pathLength_le_two T,
    fun t ht ↦ lowerBoundComp_isMinOn ht, fun α _ ↦ ?_⟩
  rw [lowerBound_adagrad_dynamicRegret_eq]; linarith

/-- Specialization of `thm_lower` to parameter-free undiscounted clipped FTRL (`β = 1`, `α = 1`,
`D = 1`). -/
theorem thm_lower_dftrlClip_one (T : ℕ) :
    ∃ (v u : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ t ∈ Finset.Icc 1 T, ‖v t‖ = 1) ∧
      (∀ t < T, u t ∈ unitBox2D) ∧
      (∀ i : Fin 2, Optimization.pathLength (fun t ↦ u t i) T ≤ 2) ∧
      (∀ t ∈ Finset.Icc 1 T, IsMinOn (fun w ↦ ⟪v t, w⟫_ℝ) unitBox2D (u (t - 1))) ∧
      ((T : ℝ) - 3) / 2 ≤ dynamicRegret v (dftrlClipVec 1 1 1 v) u T := by
  obtain ⟨v, u, hv, hu, hp, hmin, _, hdftrl⟩ := thm_lower T
  exact ⟨v, u, hv, hu, hp, hmin, hdftrl 1 zero_lt_one⟩

/-! ### Genuine-carrier counterexample to literal coordinate path length `≤ 1` -/

private lemma mul_coord_le_of_isMinOn_unitBox2D {x u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ unitBox2D) (hmin : IsMinOn (fun w ↦ ⟪x, w⟫_ℝ) unitBox2D u)
    (i : Fin 2) {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    x i * u i ≤ x i * c := by
  rw [isMinOn_iff] at hmin
  rcases fin2_eq_zero_or_one i with rfl | rfl
  · let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c, u 1]
    have hw : w ∈ unitBox2D := mem_unitBox2D_iff.mpr fun j ↦ by
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · simpa [w] using hc
      · simpa [w] using mem_unitBox2D_iff.mp hu 1
    have hle := hmin w hw; rw [inner_fin2, inner_fin2] at hle
    change x 0 * u 0 + x 1 * u 1 ≤ x 0 * c + x 1 * u 1 at hle; linarith
  · let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u 0, c]
    have hw : w ∈ unitBox2D := mem_unitBox2D_iff.mpr fun j ↦ by
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · simpa [w] using mem_unitBox2D_iff.mp hu 0
      · simpa [w] using hc
    have hle := hmin w hw; rw [inner_fin2, inner_fin2] at hle
    change x 0 * u 0 + x 1 * u 1 ≤ x 0 * u 0 + x 1 * c at hle; linarith

private lemma abs_sub_le_pathLength_real (y : ℕ → ℝ) {T a b : ℕ}
    (ha : a < T) (hb : b < T) :
    |y b - y a| ≤ Optimization.pathLength y T := by
  have hordered : ∀ {p q : ℕ}, p ≤ q → q < T → |y q - y p| ≤ Optimization.pathLength y T := by
    intro p q hpq hqT
    rw [Optimization.pathLength_def, ← Finset.sum_Ico_sub y hpq]
    have hsub : Finset.Ico p q ⊆ Finset.range (T - 1) := fun t ht ↦
      Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp ht).2; omega)
    calc
      |∑ t ∈ Finset.Ico p q, (y (t + 1) - y t)|
          ≤ ∑ t ∈ Finset.Ico p q, |y (t + 1) - y t| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t ∈ Finset.Ico p q, ‖y (t + 1) - y t‖ := by simp only [Real.norm_eq_abs]
      _ ≤ ∑ t ∈ Finset.range (T - 1), ‖y (t + 1) - y t‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
  rcases le_total a b with hab | hba
  · exact hordered hab hb
  · rw [abs_sub_comm]; exact hordered hba ha

private lemma abs_coord_le_one_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ = 1) (i : Fin 2) :
    |x i| ≤ 1 := by
  have hsq : (x 0) ^ 2 + (x 1) ^ 2 = 1 := by rw [← norm_sq_fin2, hx, one_pow]
  have hi_sq : (x i) ^ 2 ≤ 1 := by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x i + 1)], by nlinarith [sq_nonneg (x i - 1)]⟩

private lemma sum_sq_le_sq_sum_of_nonneg {s : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    (∑ x ∈ s, f x ^ 2) ≤ (∑ x ∈ s, f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith [ih hfs, mul_nonneg hfa (Finset.sum_nonneg hfs)]

private lemma dynamicRegret1D_dftrlClip_le_one_of_nonneg {w q : ℕ → ℝ} {T : ℕ}
    (hw0 : ∀ t ∈ Finset.Icc 1 T, 0 ≤ w t) (hw1 : ∀ t ∈ Finset.Icc 1 T, w t ≤ 1)
    (hq : ∀ t < T, -1 ≤ q t) :
    dynamicRegret1D w (dftrlClip 1 1 1 w) q T ≤ 1 := by
  classical
  rw [dynamicRegret1D_eq_sum]
  by_cases hex : ∃ t, t ∈ Finset.Icc 1 T ∧ 0 < w t
  · let t₀ := Nat.find hex
    rcases Nat.find_spec hex with ⟨ht₀_mem, hwt₀_pos⟩
    have ht₀1 : 1 ≤ t₀ := (Finset.mem_Icc.mp ht₀_mem).1
    have ht₀T : t₀ ≤ T := (Finset.mem_Icc.mp ht₀_mem).2
    have hzero_lt : ∀ s, 1 ≤ s → s < t₀ → w s = 0 := fun s hs1 hslt ↦ by
      have hs_mem : s ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hs1, hslt.le.trans ht₀T⟩
      exact le_antisymm (not_lt.mp fun hp ↦ Nat.find_min hex hslt ⟨hs_mem, hp⟩) (hw0 s hs_mem)
    rw [← Finset.add_sum_erase _ _ ht₀_mem]
    have hterm_t₀ : w t₀ * (dftrlClip 1 1 1 w (t₀ - 1) - q (t₀ - 1)) ≤ 1 := by
      have hsum0 : ∑ s ∈ Finset.Icc 1 (t₀ - 1), w s = 0 :=
        Finset.sum_eq_zero fun s hs ↦
          hzero_lt s (Finset.mem_Icc.mp hs).1 (by have := (Finset.mem_Icc.mp hs).2; omega)
      rw [dftrlClip_one_beta_eq_zero_of_sum_eq_zero 1 w (t₀ - 1) hsum0]
      nlinarith [hq (t₀ - 1) (by omega), hw0 t₀ ht₀_mem, hw1 t₀ ht₀_mem]
    have herase : ∑ t ∈ (Finset.Icc 1 T).erase t₀,
        w t * (dftrlClip 1 1 1 w (t - 1) - q (t - 1)) ≤ 0 := by
      refine Finset.sum_nonpos fun t ht ↦ ?_
      rcases Finset.mem_erase.mp ht with ⟨hne, ht_mem⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hzero_lt t (Finset.mem_Icc.mp ht_mem).1 hlt, zero_mul]
      · let m := t - 1
        have htT : t ≤ T := (Finset.mem_Icc.mp ht_mem).2
        have ht₀_in_m : t₀ ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨ht₀1, by omega⟩
        have hm_nonneg : ∀ s ∈ Finset.Icc 1 m, 0 ≤ w s := fun s hs ↦
          hw0 s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
            (Finset.mem_Icc.mp hs).2.trans (by omega)⟩)
        have hS2_pos : 0 < ∑ s ∈ Finset.Icc 1 m, w s ^ 2 :=
          lt_of_lt_of_le (sq_pos_of_pos hwt₀_pos)
            (Finset.single_le_sum (f := fun s ↦ w s ^ 2) (fun _ _ ↦ sq_nonneg _) ht₀_in_m)
        have hsqrt_le : Real.sqrt (∑ s ∈ Finset.Icc 1 m, w s ^ 2) ≤ ∑ s ∈ Finset.Icc 1 m, w s :=
          (Real.sqrt_le_sqrt (sum_sq_le_sq_sum_of_nonneg hm_nonneg)).trans_eq
            (Real.sqrt_sq (Finset.sum_nonneg hm_nonneg))
        have hrat : 1 ≤ (∑ s ∈ Finset.Icc 1 m, w s) / Real.sqrt (∑ s ∈ Finset.Icc 1 m, w s ^ 2) :=
          (one_le_div (Real.sqrt_pos.mpr hS2_pos)).mpr hsqrt_le
        have hclip : dftrlClip 1 1 1 w m = -1 := by
          rw [dftrlClip_eq, clip_eq_max_min zero_le_one]; simp only [one_pow, one_mul]
          rw [min_eq_left hrat, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
        change w t * (dftrlClip 1 1 1 w m - q m) ≤ 0
        rw [hclip]; nlinarith [hq m (by omega), hw0 t ht_mem]
    linarith
  · push Not at hex
    have hzero : ∑ t ∈ Finset.Icc 1 T, w t * (dftrlClip 1 1 1 w (t - 1) - q (t - 1)) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by simp [le_antisymm (hex t ht) (hw0 t ht)]
    linarith

private lemma dftrlClip_neg_seq (D α β : ℝ) (w : ℕ → ℝ) (m : ℕ) :
    dftrlClip D α β (fun s ↦ -w s) m = -dftrlClip D α β w m := by
  have hnum : (∑ s ∈ Finset.Icc 1 m, β ^ (m - s) * (-w s)) =
      -(∑ s ∈ Finset.Icc 1 m, β ^ (m - s) * w s) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hden : (∑ s ∈ Finset.Icc 1 m, (β ^ (m - s) * (-w s)) ^ 2) =
      ∑ s ∈ Finset.Icc 1 m, (β ^ (m - s) * w s) ^ 2 :=
    Finset.sum_congr rfl fun s _ ↦ by ring
  rw [dftrlClip_eq, dftrlClip_eq, hnum, hden, mul_neg, neg_div, clip_neg, neg_neg]

private lemma dynamicRegret1D_dftrlClip_le_one_of_nonpos {w q : ℕ → ℝ} {T : ℕ}
    (hw0 : ∀ t ∈ Finset.Icc 1 T, w t ≤ 0) (hw1 : ∀ t ∈ Finset.Icc 1 T, -1 ≤ w t)
    (hq : ∀ t < T, q t ≤ 1) :
    dynamicRegret1D w (dftrlClip 1 1 1 w) q T ≤ 1 := by
  have h := dynamicRegret1D_dftrlClip_le_one_of_nonneg (w := fun t ↦ -w t) (q := fun t ↦ -q t)
    (fun t ht ↦ neg_nonneg.mpr (hw0 t ht)) (fun t ht ↦ neg_le.mp (hw1 t ht))
    (fun t ht ↦ neg_le_neg (hq t ht))
  have heq : dynamicRegret1D (fun t ↦ -w t) (dftrlClip 1 1 1 (fun t ↦ -w t))
      (fun t ↦ -q t) T = dynamicRegret1D w (dftrlClip 1 1 1 w) q T := by
    rw [dynamicRegret1D_eq_sum, dynamicRegret1D_eq_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [dftrlClip_neg_seq]; ring
  rwa [heq] at h

/-- **Counterexample to literal coordinate-wise path length `≤ 1` at `T = 8`**: no unit-norm 2D loss
sequence `v` and comparator sequence `u` in `[-1, 1]^2` with coordinate-wise path length `≤ 1` and
pointwise optimality `u_{t - 1} ∈ argmin_{w ∈ [-1, 1]^2} ⟪v_t, w⟫` can force dynamic regret at least
`(8 - 3) / 2 = 5 / 2` against parameter-free undiscounted clipped FTRL (`β = 1`, `α = 1`, `D = 1`),
because path length `≤ 1` prevents any coordinate of `v_t` from reversing strict sign and caps 2D
dynamic regret at `2`. -/
theorem counterexample_thm_lower_pathLength_one :
    ¬ ∃ (v u : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ t ∈ Finset.Icc 1 8, ‖v t‖ = 1) ∧
      (∀ t < 8, u t ∈ unitBox2D) ∧
      (∀ i : Fin 2, Optimization.pathLength (fun t ↦ u t i) 8 ≤ 1) ∧
      (∀ t ∈ Finset.Icc 1 8, IsMinOn (fun w ↦ ⟪v t, w⟫_ℝ) unitBox2D (u (t - 1))) ∧
      (((8 : ℝ) - 3) / 2 ≤ dynamicRegret v (dftrlClipVec 1 1 1 v) u 8) := by
  rintro ⟨v, u, hv_norm, hu_box, hu_path, hu_min, hreg⟩
  have hcoord_le : ∀ i : Fin 2,
      dynamicRegret1D (fun t ↦ v t i) (fun t ↦ dftrlClipVec 1 1 1 v t i)
        (fun t ↦ u t i) 8 ≤ 1 := by
    intro i
    have hsign : (∀ t ∈ Finset.Icc 1 8, 0 ≤ v t i) ∨ (∀ t ∈ Finset.Icc 1 8, v t i ≤ 0) := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨⟨t₂, ht₂, hneg⟩, ⟨t₁, ht₁, hpos⟩⟩
      have ht₁_lt : t₁ - 1 < 8 := by have := (Finset.mem_Icc.mp ht₁).2; omega
      have ht₂_lt : t₂ - 1 < 8 := by have := (Finset.mem_Icc.mp ht₂).2; omega
      have hu₁ : u (t₁ - 1) i = -1 := by
        have hle := mul_coord_le_of_isMinOn_unitBox2D (hu_box _ ht₁_lt) (hu_min t₁ ht₁) i
          (by simp : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
        nlinarith [(Set.mem_Icc.mp (mem_unitBox2D_iff.mp (hu_box _ ht₁_lt) i)).1]
      have hu₂ : u (t₂ - 1) i = 1 := by
        have hle := mul_coord_le_of_isMinOn_unitBox2D (hu_box _ ht₂_lt) (hu_min t₂ ht₂) i
          (by simp : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
        nlinarith [(Set.mem_Icc.mp (mem_unitBox2D_iff.mp (hu_box _ ht₂_lt) i)).2]
      have hdiff := abs_sub_le_pathLength_real (fun t ↦ u t i) ht₁_lt ht₂_lt
      rw [hu₂, hu₁] at hdiff; norm_num at hdiff; linarith [hu_path i]
    rw [show (fun t ↦ dftrlClipVec 1 1 1 v t i) = dftrlClip 1 1 1 (fun t ↦ v t i) from
      funext fun t ↦ dftrlClipVec_apply 1 1 1 v t i]
    rcases hsign with hnn | hnp
    · exact dynamicRegret1D_dftrlClip_le_one_of_nonneg hnn
        (fun t ht ↦ (abs_le.mp (abs_coord_le_one_of_norm_eq_one (hv_norm t ht) i)).2)
        (fun t ht ↦ (Set.mem_Icc.mp (mem_unitBox2D_iff.mp (hu_box t ht) i)).1)
    · exact dynamicRegret1D_dftrlClip_le_one_of_nonpos hnp
        (fun t ht ↦ (abs_le.mp (abs_coord_le_one_of_norm_eq_one (hv_norm t ht) i)).1)
        (fun t ht ↦ (Set.mem_Icc.mp (mem_unitBox2D_iff.mp (hu_box t ht) i)).2)
  rw [dynamicRegret_eq_sum_coords, Fin.sum_univ_two] at hreg
  linarith [hcoord_le 0, hcoord_le 1]

end Papers.arxiv_2402_01567
