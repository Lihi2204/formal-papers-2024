

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On the class of almost
   subadditive weight functions", arXiv:2401.10933, https://arxiv.org/abs/2401.10933, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128682. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10933.AssociatedWeight

/-!
# Dyadic Weight-Sequence Template for Counterexamples

Unified dyadic weight-sequence template `(dyadicA, dyadicB, stepFactor, dyadicQuot, dyadicSeq)`,
exact blockwise quotient evaluations, membership in `ℒ𝒞`, moderate growth `(mg)`, `(β_3)`, the
explicit exponent `schindlBeta ∈ (0, 1)` bounding `liminf_{k → +∞} μ_{ℓ k} / μ_k ≤ ℓ ^ β`,
parameter-separation of quotient ratios, and blockwise estimates for `μ_k / k`.

## Main declarations

* `Ultradifferentiable.dyadicA`, `Ultradifferentiable.dyadicB`: 1-indexed dyadic block breakpoints
  `a_j` and `b_j = 2^{d_j} * a_j` with `a_{j + 1} = 2^{c_j} * b_j`.
* `Ultradifferentiable.stepFactor`, `Ultradifferentiable.dyadicQuot`,
  `Ultradifferentiable.dyadicSeq`: one-step quotient multipliers, quotient sequence `μ_k`, and
  product weight sequence `M_j = ∏_{1 ≤ k ≤ j} μ_k`.
* `Ultradifferentiable.schindlBeta`: explicit exponent `β = 1 / 2 + (1 / 2) * (log 2 / log 3)` in
  `(0, 1)`.
* `Ultradifferentiable.weightQuot_dyadicSeq`, `Ultradifferentiable.dyadicQuot_of_mem_Ioc_dyadicA`,
  `Ultradifferentiable.dyadicQuot_dyadicB`, `Ultradifferentiable.dyadicQuot_add_of_le_dyadicB`,
  `Ultradifferentiable.dyadicQuot_two_pow_succ_mul_dyadicB`,
  `Ultradifferentiable.dyadicQuot_dyadicA_succ`: exact quotient evaluations across dyadic blocks.
* `Ultradifferentiable.isLCWeightSeq_dyadicSeq`,
  `Ultradifferentiable.hasSeqModerateGrowth_dyadicSeq`,
  `Ultradifferentiable.hasBeta3_dyadicSeq`, `Ultradifferentiable.liminf_weightQuot_dyadicSeq_le`,
  `Ultradifferentiable.exists_gt_weightQuot_div_dyadicSeq`,
  `Ultradifferentiable.exists_gt_rpow_div_of_exists_gt_weightQuot_div`: membership in `ℒ𝒞`,
  `(mg)`, `(β_3)`, sub-power quotient `liminf` bound, and divergence of ratios as `A` varies.
* `Ultradifferentiable.antitoneOn_dyadicQuot_div_Ioc_dyadicA`,
  `Ultradifferentiable.antitoneOn_dyadicQuot_div_Icc_dyadicB`,
  `Ultradifferentiable.dyadicQuot_dyadicB_div`,
  `Ultradifferentiable.dyadicQuot_dyadicA_succ_div`,
  `Ultradifferentiable.dyadicQuot_div_le_of_le_two`,
  `Ultradifferentiable.min_le_dyadicQuot_div_of_two_le`: blockwise monotonicity and two-sided
  estimates for `μ_k / k`.

## Source correspondence

Corresponds to the shared dyadic template underlying Sections 3.2 and 3.3 of
`Comparisonweightfunction.tex`
(`\label{nonquasianalyticweightsequsect}`, `\label{quasianalyticweightsequsect}`).

-/

open Filter Topology
open Ultradifferentiable

namespace Papers.arxiv_2401_10933

namespace Ultradifferentiable

@[expose] public section

/-! ### Dyadic breakpoints, step factors, quotients, and weight sequences -/

/-- Left dyadic block breakpoints `a_j`, normalized by `a_0 = a_1 = 1` and satisfying
`a_{j + 1} = 2^{c_j} * (2^{d_j} * a_j)` for all `j ≥ 1`. -/
def dyadicA (d c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | j + 2 => 2 ^ c (j + 1) * (2 ^ d (j + 1) * dyadicA d c (j + 1))

theorem dyadicA_def (d c : ℕ → ℕ) :
    ∀ n, dyadicA d c n = match n with
      | 0 => 1 | 1 => 1 | j + 2 => 2 ^ c (j + 1) * (2 ^ d (j + 1) * dyadicA d c (j + 1)) := by
  rintro (_ | _ | _) <;> rfl

@[simp, grind =] theorem dyadicA_zero (d c : ℕ → ℕ) : dyadicA d c 0 = 1 := rfl
@[simp, grind =] theorem dyadicA_one (d c : ℕ → ℕ) : dyadicA d c 1 = 1 := rfl

@[simp, grind =]
theorem dyadicA_add_two (d c : ℕ → ℕ) (j : ℕ) :
    dyadicA d c (j + 2) = 2 ^ c (j + 1) * (2 ^ d (j + 1) * dyadicA d c (j + 1)) := rfl

/-- Midpoint dyadic block breakpoints `b_j = 2^{d_j} * a_j`. -/
def dyadicB (d c : ℕ → ℕ) (j : ℕ) : ℕ := 2 ^ d j * dyadicA d c j

theorem dyadicB_def (d c : ℕ → ℕ) (j : ℕ) : dyadicB d c j = 2 ^ d j * dyadicA d c j := rfl

@[simp, grind =]
theorem dyadicB_apply (d c : ℕ → ℕ) (j : ℕ) : dyadicB d c j = 2 ^ d j * dyadicA d c j := rfl

/-- For `j ≥ 1`, the next breakpoint satisfies `a_{j + 1} = 2^{c_j} * b_j`. -/
theorem dyadicA_succ_eq_two_pow_mul_dyadicB (d c : ℕ → ℕ) {j : ℕ} (hj : 1 ≤ j) :
    dyadicA d c (j + 1) = 2 ^ c j * dyadicB d c j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj; rfl

private lemma two_pow_succ_mul (i m : ℕ) : 2 ^ (i + 1) * m = 2 * (2 ^ i * m) := by
  rw [pow_succ', mul_assoc]

private def expA (d c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | j + 2 => c (j + 1) + (d (j + 1) + expA d c (j + 1))

private lemma dyadicA_eq_two_pow (d c : ℕ → ℕ) : ∀ j, dyadicA d c j = 2 ^ expA d c j
  | 0 | 1 => rfl
  | j + 2 => by rw [dyadicA_add_two, dyadicA_eq_two_pow d c (j + 1), ← pow_add, ← pow_add]; rfl

private lemma dyadicB_eq_two_pow (d c : ℕ → ℕ) (j : ℕ) :
    dyadicB d c j = 2 ^ (d j + expA d c j) := by
  rw [dyadicB_apply, dyadicA_eq_two_pow, ← pow_add]

/-- Every breakpoint `a_j` is strictly positive. -/
theorem dyadicA_pos (d c : ℕ → ℕ) (j : ℕ) : 0 < dyadicA d c j := by
  rw [dyadicA_eq_two_pow]; positivity

/-- Every midpoint breakpoint `b_j` is strictly positive. -/
theorem dyadicB_pos (d c : ℕ → ℕ) (j : ℕ) : 0 < dyadicB d c j := by
  rw [dyadicB_eq_two_pow]; positivity

/-- `a_j ≤ b_j` for all `j`. -/
theorem dyadicA_le_dyadicB (d c : ℕ → ℕ) (j : ℕ) : dyadicA d c j ≤ dyadicB d c j :=
  Nat.le_mul_of_pos_left _ (by positivity)

/-- `b_j ≤ a_{j + 1}` for all `j ≥ 1`. -/
theorem dyadicB_le_dyadicA_succ (d c : ℕ → ℕ) {j : ℕ} (hj : 1 ≤ j) :
    dyadicB d c j ≤ dyadicA d c (j + 1) := by
  rw [dyadicA_succ_eq_two_pow_mul_dyadicB d c hj]; exact Nat.le_mul_of_pos_left _ (by positivity)

/-- `j ↦ a_j` is monotone on `[1, +∞)`. -/
theorem monotoneOn_dyadicA (d c : ℕ → ℕ) : MonotoneOn (dyadicA d c) (Set.Ici 1) := by
  intro i hi j hj hij; clear hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact ih.trans ((dyadicA_le_dyadicB d c k).trans (dyadicB_le_dyadicA_succ d c (hi.trans hk)))

/-- `j ↦ b_j` is monotone on `[1, +∞)`. -/
theorem monotoneOn_dyadicB (d c : ℕ → ℕ) : MonotoneOn (dyadicB d c) (Set.Ici 1) := by
  intro i hi j hj hij; clear hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact ih.trans ((dyadicB_le_dyadicA_succ d c (hi.trans hk)).trans (dyadicA_le_dyadicB d c _))

/-- When `1 ≤ d_r` for all `r ≥ 1`, `j ≤ a_j` for all `j ≥ 1`. -/
theorem le_dyadicA_of_one_le {d c : ℕ → ℕ} (hd : ∀ j ≥ 1, 1 ≤ d j) :
    ∀ j ≥ 1, j ≤ dyadicA d c j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h2 : 2 ≤ 2 ^ d k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (hd k hk)
    rw [dyadicA_succ_eq_two_pow_mul_dyadicB d c hk, dyadicB_apply]
    exact (by omega : k + 1 ≤ 2 * dyadicA d c k).trans
      ((Nat.mul_le_mul_right _ h2).trans (Nat.le_mul_of_pos_left _ (by positivity)))

/-- When `1 ≤ d_r` for all `r ≥ 1`, `j ≤ b_j` for all `j ≥ 1`. -/
theorem le_dyadicB_of_one_le {d c : ℕ → ℕ} (hd : ∀ j ≥ 1, 1 ≤ d j) {j : ℕ} (hj : 1 ≤ j) :
    j ≤ dyadicB d c j :=
  (le_dyadicA_of_one_le hd j hj).trans (dyadicA_le_dyadicB d c j)

private lemma exists_mem_Ico_two_pow_mul {N m k : ℕ} (hk : k ∈ Set.Ico N (2 ^ m * N)) :
    ∃ i < m, k ∈ Set.Ico (2 ^ i * N) (2 ^ (i + 1) * N) := by
  induction m with
  | zero => simp at hk
  | succ m ih =>
    by_cases hlt : k < 2 ^ m * N
    · obtain ⟨i, hi, hmem⟩ := ih ⟨hk.1, hlt⟩; exact ⟨i, Nat.lt_succ_of_lt hi, hmem⟩
    · push Not at hlt; exact ⟨m, Nat.lt_succ_self m, hlt, hk.2⟩

private lemma exists_mem_Ioc_two_pow_mul {N m k : ℕ} (hk : k ∈ Set.Ioc N (2 ^ m * N)) :
    ∃ i < m, k ∈ Set.Ioc (2 ^ i * N) (2 ^ (i + 1) * N) := by
  induction m with
  | zero => simp at hk
  | succ m ih =>
    by_cases hle : k ≤ 2 ^ m * N
    · obtain ⟨i, hi, hmem⟩ := ih ⟨hk.1, hle⟩; exact ⟨i, Nat.lt_succ_of_lt hi, hmem⟩
    · push Not at hle; exact ⟨m, Nat.lt_succ_self m, hle, hk.2⟩

/-- Every `k ≥ 2` lies in `(a_j, a_{j + 1}]` for some `j ≥ 1`. -/
theorem exists_mem_Ioc_dyadicA {d c : ℕ → ℕ} (hd : ∀ j ≥ 1, 1 ≤ d j) {k : ℕ} (hk : 2 ≤ k) :
    ∃ j ≥ 1, k ∈ Set.Ioc (dyadicA d c j) (dyadicA d c (j + 1)) := by
  suffices ∀ n : ℕ, ∀ k ≤ dyadicA d c (n + 1), 2 ≤ k →
      ∃ j ≥ 1, k ∈ Set.Ioc (dyadicA d c j) (dyadicA d c (j + 1)) from
    this k k ((le_dyadicA_of_one_le hd (k + 1) (by omega)).trans' (by omega)) hk
  intro n
  induction n with
  | zero => intro k hk_le hk2; simp at hk_le; omega
  | succ n ih =>
    intro k hk_le hk2
    by_cases hle : k ≤ dyadicA d c (n + 1)
    · exact ih k hle hk2
    · push Not at hle; exact ⟨n + 1, by omega, hle, hk_le⟩

/-- Every `k ≥ 1` lies in `[a_j, a_{j + 1}]` for some `j ≥ 1`. -/
theorem exists_mem_Icc_dyadicA {d c : ℕ → ℕ} (hd : ∀ j ≥ 1, 1 ≤ d j) {k : ℕ} (hk : 1 ≤ k) :
    ∃ j ≥ 1, k ∈ Set.Icc (dyadicA d c j) (dyadicA d c (j + 1)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact ⟨1, le_rfl, by simp,
      (dyadicA_le_dyadicB d c 1).trans (dyadicB_le_dyadicA_succ d c le_rfl)⟩
  · obtain ⟨j, hj, hmem⟩ := exists_mem_Ioc_dyadicA hd hk2
    exact ⟨j, hj, hmem.1.le, hmem.2⟩

/-- One-step quotient multiplier `μ_{m + 1} / μ_m` for the dyadic weight template with jump
parameter `A` and block-exponent sequences `d, c`. -/
noncomputable def stepFactor (A : ℝ) (d c : ℕ → ℕ) (m : ℕ) : ℝ :=
  if ∃ j ∈ Finset.Icc 1 m, dyadicA d c j ≤ m ∧ m < dyadicB d c j then
    if m = 2 ^ Nat.log 2 m then A else 1
  else
    (Real.sqrt 2) ^ (1 / ((2 ^ Nat.log 2 m : ℕ) : ℝ))

theorem stepFactor_def (A : ℝ) (d c : ℕ → ℕ) (m : ℕ) :
    stepFactor A d c m =
      if ∃ j ∈ Finset.Icc 1 m, dyadicA d c j ≤ m ∧ m < dyadicB d c j then
        if m = 2 ^ Nat.log 2 m then A else 1
      else (Real.sqrt 2) ^ (1 / ((2 ^ Nat.log 2 m : ℕ) : ℝ)) := rfl

@[simp, grind =]
theorem stepFactor_apply (A : ℝ) (d c : ℕ → ℕ) (m : ℕ) :
    stepFactor A d c m =
      if ∃ j ∈ Finset.Icc 1 m, dyadicA d c j ≤ m ∧ m < dyadicB d c j then
        if m = 2 ^ Nat.log 2 m then A else 1
      else (Real.sqrt 2) ^ (1 / ((2 ^ Nat.log 2 m : ℕ) : ℝ)) := rfl

private lemma two_pow_log_eq_of_mem_Ico_two_pow_mul {i e m : ℕ}
    (hm : m ∈ Set.Ico (2 ^ i * 2 ^ e) (2 ^ (i + 1) * 2 ^ e)) :
    2 ^ Nat.log 2 m = 2 ^ i * 2 ^ e := by
  have h1 : 2 ^ (i + e) ≤ m := by rw [pow_add]; exact hm.1
  have h2 : m < 2 ^ (i + e + 1) := by
    rw [show 2 ^ (i + e + 1) = 2 ^ (i + 1) * 2 ^ e by rw [← pow_add, add_right_comm]]
    exact hm.2
  rw [Nat.log_eq_of_pow_le_of_lt_pow h1 h2, pow_add]

/-- On `[2^i * a_j, 2^{i + 1} * a_j)` (`0 ≤ i < d_j`), `stepFactor` equals `A` at `m = 2^i * a_j`
and `1` everywhere else on the subinterval. -/
theorem stepFactor_of_mem_Ico_dyadicA (A : ℝ) {d c : ℕ → ℕ} (hd : ∀ r ≥ 1, 1 ≤ d r) {j i m : ℕ}
    (hj : 1 ≤ j) (hi : i < d j)
    (hm : m ∈ Set.Ico (2 ^ i * dyadicA d c j) (2 ^ (i + 1) * dyadicA d c j)) :
    stepFactor A d c m = if m = 2 ^ i * dyadicA d c j then A else 1 := by
  rw [stepFactor_def]
  have haj_le : dyadicA d c j ≤ m := (Nat.le_mul_of_pos_left _ (by positivity)).trans hm.1
  have hm_lt_bj : m < dyadicB d c j :=
    hm.2.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi))
  have hex : ∃ j' ∈ Finset.Icc 1 m, dyadicA d c j' ≤ m ∧ m < dyadicB d c j' :=
    ⟨j, Finset.mem_Icc.mpr ⟨hj, (le_dyadicA_of_one_le hd j hj).trans haj_le⟩, haj_le, hm_lt_bj⟩
  have hlog : 2 ^ Nat.log 2 m = 2 ^ i * dyadicA d c j := by
    rw [dyadicA_eq_two_pow] at hm ⊢; exact two_pow_log_eq_of_mem_Ico_two_pow_mul hm
  simp only [hex, ↓reduceIte, hlog]

/-- On `[2^i * b_j, 2^{i + 1} * b_j)` (`0 ≤ i < c_j`), `stepFactor` equals
`√2 ^ (1 / (2^i * b_j))`. -/
theorem stepFactor_of_mem_Ico_dyadicB (A : ℝ) (d c : ℕ → ℕ) {j i m : ℕ} (hj : 1 ≤ j)
    (hi : i < c j) (hm : m ∈ Set.Ico (2 ^ i * dyadicB d c j) (2 ^ (i + 1) * dyadicB d c j)) :
    stepFactor A d c m = (Real.sqrt 2) ^ (1 / ((2 ^ i * dyadicB d c j : ℕ) : ℝ)) := by
  rw [stepFactor_def]
  have hbj_le : dyadicB d c j ≤ m := (Nat.le_mul_of_pos_left _ (by positivity)).trans hm.1
  have hm_lt_aj1 : m < dyadicA d c (j + 1) := by
    rw [dyadicA_succ_eq_two_pow_mul_dyadicB d c hj]
    exact hm.2.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi))
  have hno : ¬ ∃ j' ∈ Finset.Icc 1 m, dyadicA d c j' ≤ m ∧ m < dyadicB d c j' := by
    rintro ⟨j', hj'_mem, haj', hbj'⟩
    have hj'1 : 1 ≤ j' := (Finset.mem_Icc.mp hj'_mem).1
    rcases le_or_gt j' j with hle | hgt
    · exact not_lt_of_ge ((monotoneOn_dyadicB d c hj'1 hj hle).trans hbj_le) hbj'
    · exact not_lt_of_ge
        ((monotoneOn_dyadicA d c (Set.mem_Ici.mpr (by omega)) hj'1 hgt).trans haj') hm_lt_aj1
  have hlog : 2 ^ Nat.log 2 m = 2 ^ i * dyadicB d c j := by
    rw [dyadicB_eq_two_pow] at hm ⊢; exact two_pow_log_eq_of_mem_Ico_two_pow_mul hm
  simp only [hno, ↓reduceIte, hlog]

private lemma one_le_sqrt_two : (1 : ℝ) ≤ Real.sqrt 2 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)

private lemma sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two

private lemma stepFactor_pos {A : ℝ} (hA : 0 < A) (d c : ℕ → ℕ) (m : ℕ) :
    0 < stepFactor A d c m := by
  rw [stepFactor_def]; split_ifs
  · exact hA
  · exact zero_lt_one
  · exact Real.rpow_pos_of_pos sqrt_two_pos _

private lemma one_le_stepFactor {A : ℝ} (hA : 1 ≤ A) (d c : ℕ → ℕ) (m : ℕ) :
    1 ≤ stepFactor A d c m := by
  rw [stepFactor_def]; split_ifs
  · exact hA
  · exact le_rfl
  · exact Real.one_le_rpow one_le_sqrt_two (by positivity)

/-- Quotient sequence `μ_k` of the dyadic weight template, normalized by `μ_0 = 1`, `μ_1 = μ₁`, and
`μ_{m + 1} = stepFactor A d c m * μ_m` for all `m ≥ 1`. -/
noncomputable def dyadicQuot (μ₁ A : ℝ) (d c : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => μ₁
  | m + 2 => stepFactor A d c (m + 1) * dyadicQuot μ₁ A d c (m + 1)

theorem dyadicQuot_def (μ₁ A : ℝ) (d c : ℕ → ℕ) :
    ∀ n, dyadicQuot μ₁ A d c n = match n with
      | 0 => 1 | 1 => μ₁ | m + 2 => stepFactor A d c (m + 1) * dyadicQuot μ₁ A d c (m + 1) := by
  rintro (_ | _ | _) <;> rfl

@[simp, grind =] theorem dyadicQuot_zero (μ₁ A : ℝ) (d c : ℕ → ℕ) : dyadicQuot μ₁ A d c 0 = 1 := rfl
@[simp, grind =] theorem dyadicQuot_one (μ₁ A : ℝ) (d c : ℕ → ℕ) : dyadicQuot μ₁ A d c 1 = μ₁ := rfl

@[simp, grind =]
theorem dyadicQuot_add_two (μ₁ A : ℝ) (d c : ℕ → ℕ) (m : ℕ) :
    dyadicQuot μ₁ A d c (m + 2) = stepFactor A d c (m + 1) * dyadicQuot μ₁ A d c (m + 1) := rfl

/-- One-step recurrence `μ_{m + 1} = stepFactor A d c m * μ_m` for `m ≥ 1`. -/
theorem dyadicQuot_succ_of_pos (μ₁ A : ℝ) (d c : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    dyadicQuot μ₁ A d c (m + 1) = stepFactor A d c m * dyadicQuot μ₁ A d c m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm; rfl

/-- Positivity of `dyadicQuot μ₁ A d c k` for all `k` when `μ₁ > 0` and `A > 0`. -/
theorem dyadicQuot_pos {μ₁ A : ℝ} (hμ₁ : 0 < μ₁) (hA : 0 < A) (d c : ℕ → ℕ) :
    ∀ k, 0 < dyadicQuot μ₁ A d c k
  | 0 => zero_lt_one
  | 1 => hμ₁
  | m + 2 => mul_pos (stepFactor_pos hA d c (m + 1)) (dyadicQuot_pos hμ₁ hA d c (m + 1))

/-- Monotonicity of `dyadicQuot μ₁ A d c` on `ℕ` when `1 ≤ μ₁` and `1 ≤ A`. -/
theorem dyadicQuot_mono {μ₁ A : ℝ} (hμ₁ : 1 ≤ μ₁) (hA : 1 ≤ A) (d c : ℕ → ℕ) :
    Monotone (dyadicQuot μ₁ A d c) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rcases k with _ | m
  · simpa using hμ₁
  · rw [dyadicQuot_add_two]
    exact le_mul_of_one_le_left
      (dyadicQuot_pos (zero_lt_one.trans_le hμ₁) (zero_lt_one.trans_le hA) d c (m + 1)).le
      (one_le_stepFactor hA d c (m + 1))

/-- Dyadic weight sequence `M_j = ∏_{1 ≤ k ≤ j} μ_k` built from `dyadicQuot μ₁ A d c`. -/
noncomputable def dyadicSeq (μ₁ A : ℝ) (d c : ℕ → ℕ) (j : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 j, dyadicQuot μ₁ A d c k

theorem dyadicSeq_def (μ₁ A : ℝ) (d c : ℕ → ℕ) (j : ℕ) :
    dyadicSeq μ₁ A d c j = ∏ k ∈ Finset.Icc 1 j, dyadicQuot μ₁ A d c k := rfl

@[simp, grind =]
theorem dyadicSeq_apply (μ₁ A : ℝ) (d c : ℕ → ℕ) (j : ℕ) :
    dyadicSeq μ₁ A d c j = ∏ k ∈ Finset.Icc 1 j, dyadicQuot μ₁ A d c k := rfl

private lemma dyadicSeq_succ (μ₁ A : ℝ) (d c : ℕ → ℕ) (j : ℕ) :
    dyadicSeq μ₁ A d c (j + 1) = dyadicSeq μ₁ A d c j * dyadicQuot μ₁ A d c (j + 1) := by
  simp only [dyadicSeq_apply]
  rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by ext k; simp; omega,
    Finset.prod_insert (by simp), mul_comm]

/-- Positivity of `dyadicSeq μ₁ A d c j` for all `j` when `μ₁ > 0` and `A > 0`. -/
theorem dyadicSeq_pos {μ₁ A : ℝ} (hμ₁ : 0 < μ₁) (hA : 0 < A) (d c : ℕ → ℕ) (j : ℕ) :
    0 < dyadicSeq μ₁ A d c j :=
  Finset.prod_pos fun k _ ↦ dyadicQuot_pos hμ₁ hA d c k

/-- The successive quotients `weightQuot (dyadicSeq μ₁ A d c)` coincide with `dyadicQuot μ₁ A d c`
at every index `k ∈ ℕ` when `μ₁ > 0` and `A > 0`. -/
theorem weightQuot_dyadicSeq {μ₁ A : ℝ} (hμ₁ : 0 < μ₁) (hA : 0 < A) (d c : ℕ → ℕ) (k : ℕ) :
    weightQuot (dyadicSeq μ₁ A d c) k = dyadicQuot μ₁ A d c k := by
  rcases k with _ | n
  · simp [weightQuot_def]
  · rw [weightQuot_succ, dyadicSeq_succ, mul_div_cancel_left₀ _ (dyadicSeq_pos hμ₁ hA d c n).ne']

private lemma dyadicQuot_eq_mul_of_mem_Ioc_dyadicA (μ₁ A : ℝ) {d c : ℕ → ℕ}
    (hd : ∀ r ≥ 1, 1 ≤ d r) {j i k : ℕ} (hj : 1 ≤ j) (hi : i < d j)
    (hk : k ∈ Set.Ioc (2 ^ i * dyadicA d c j) (2 ^ (i + 1) * dyadicA d c j)) :
    dyadicQuot μ₁ A d c k = A * dyadicQuot μ₁ A d c (2 ^ i * dyadicA d c j) := by
  set N := 2 ^ i * dyadicA d c j
  have hN_pos : 1 ≤ N := Nat.mul_pos (by positivity) (dyadicA_pos d c j)
  have h2N : 2 ^ (i + 1) * dyadicA d c j = 2 * N := two_pow_succ_mul i _
  obtain ⟨s, rfl⟩ : ∃ s, k = N + (s + 1) := ⟨k - N - 1, by have := hk.1; omega⟩
  have hs_lt : s < N := by have := hk.2; omega
  induction s with
  | zero =>
    have hm_mem : N ∈ Set.Ico N (2 ^ (i + 1) * dyadicA d c j) := ⟨le_rfl, by omega⟩
    rw [Nat.add_zero, dyadicQuot_succ_of_pos _ _ _ _ hN_pos,
      stepFactor_of_mem_Ico_dyadicA A hd hj hi hm_mem]
    split_ifs with heq
    · rfl
    · exact absurd rfl heq
  | succ s ih =>
    have hm_mem : N + (s + 1) ∈ Set.Ico N (2 ^ (i + 1) * dyadicA d c j) := ⟨by omega, by omega⟩
    have hne : N + (s + 1) ≠ N := by omega
    rw [show N + (s + 1 + 1) = (N + (s + 1)) + 1 by omega,
      dyadicQuot_succ_of_pos _ _ _ _ (by omega),
      stepFactor_of_mem_Ico_dyadicA A hd hj hi hm_mem, ite_eq_right (fun h ↦ (hne h).elim),
      one_mul]
    exact ih ⟨by omega, by omega⟩ (by omega)

private lemma dyadicQuot_two_pow_mul_dyadicA (μ₁ A : ℝ) {d c : ℕ → ℕ} (hd : ∀ r ≥ 1, 1 ≤ d r)
    {j i : ℕ} (hj : 1 ≤ j) (hi : i ≤ d j) :
    dyadicQuot μ₁ A d c (2 ^ i * dyadicA d c j) = A ^ i * dyadicQuot μ₁ A d c (dyadicA d c j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hpos : 0 < 2 ^ i * dyadicA d c j := Nat.mul_pos (by positivity) (dyadicA_pos d c j)
    have hmem : 2 ^ (i + 1) * dyadicA d c j ∈
        Set.Ioc (2 ^ i * dyadicA d c j) (2 ^ (i + 1) * dyadicA d c j) :=
      ⟨by rw [two_pow_succ_mul]; omega, le_rfl⟩
    rw [dyadicQuot_eq_mul_of_mem_Ioc_dyadicA μ₁ A hd hj hi hmem, ih (Nat.le_of_lt hi),
      ← mul_assoc, ← pow_succ']

/-- For `j ≥ 1`, `0 ≤ i < d_j`, and `k ∈ (2^i * a_j, 2^{i + 1} * a_j]`,
`μ_k = A^{i + 1} * μ_{a_j}`. -/
theorem dyadicQuot_of_mem_Ioc_dyadicA (μ₁ A : ℝ) {d c : ℕ → ℕ} (hd : ∀ r ≥ 1, 1 ≤ d r)
    {j i k : ℕ} (hj : 1 ≤ j) (hi : i < d j)
    (hk : k ∈ Set.Ioc (2 ^ i * dyadicA d c j) (2 ^ (i + 1) * dyadicA d c j)) :
    dyadicQuot μ₁ A d c k = A ^ (i + 1) * dyadicQuot μ₁ A d c (dyadicA d c j) := by
  rw [dyadicQuot_eq_mul_of_mem_Ioc_dyadicA μ₁ A hd hj hi hk,
    dyadicQuot_two_pow_mul_dyadicA μ₁ A hd hj hi.le, ← mul_assoc, ← pow_succ']

/-- For `j ≥ 1`, `μ_{b_j} = A^{d_j} * μ_{a_j}`. -/
theorem dyadicQuot_dyadicB (μ₁ A : ℝ) {d c : ℕ → ℕ} (hd : ∀ r ≥ 1, 1 ≤ d r) {j : ℕ} (hj : 1 ≤ j) :
    dyadicQuot μ₁ A d c (dyadicB d c j) = A ^ d j * dyadicQuot μ₁ A d c (dyadicA d c j) :=
  dyadicQuot_two_pow_mul_dyadicA μ₁ A hd hj le_rfl

/-- For `j ≥ 1`, `0 ≤ i < c_j`, and `0 ≤ s ≤ 2^i * b_j`,
`μ_{2^i * b_j + s} = √2 ^ (s / (2^i * b_j)) * μ_{2^i * b_j}`. -/
theorem dyadicQuot_add_of_le_dyadicB (μ₁ A : ℝ) (d c : ℕ → ℕ) {j i s : ℕ} (hj : 1 ≤ j)
    (hi : i < c j) (hs : s ≤ 2 ^ i * dyadicB d c j) :
    dyadicQuot μ₁ A d c (2 ^ i * dyadicB d c j + s) =
      (Real.sqrt 2) ^ ((s : ℝ) / ((2 ^ i * dyadicB d c j : ℕ) : ℝ)) *
        dyadicQuot μ₁ A d c (2 ^ i * dyadicB d c j) := by
  set N := 2 ^ i * dyadicB d c j
  have hN_pos : 1 ≤ N := Nat.mul_pos (by positivity) (dyadicB_pos d c j)
  have h2N : 2 ^ (i + 1) * dyadicB d c j = 2 * N := two_pow_succ_mul i _
  induction s with
  | zero => simp
  | succ s ih =>
    have hm_mem : N + s ∈ Set.Ico N (2 ^ (i + 1) * dyadicB d c j) := ⟨by omega, by omega⟩
    have hexp : 1 / ((2 ^ i * dyadicB d c j : ℕ) : ℝ) + (s : ℝ) / (N : ℝ) =
        ((s + 1 : ℕ) : ℝ) / (N : ℝ) := by
      change 1 / (N : ℝ) + (s : ℝ) / (N : ℝ) = ((s + 1 : ℕ) : ℝ) / (N : ℝ)
      push_cast; ring
    rw [show N + (s + 1) = (N + s) + 1 by omega, dyadicQuot_succ_of_pos _ _ _ _ (by omega),
      stepFactor_of_mem_Ico_dyadicB A d c hj hi hm_mem, ih (Nat.le_of_succ_le hs),
      ← mul_assoc, ← Real.rpow_add sqrt_two_pos, hexp]

/-- For `j ≥ 1` and `0 ≤ i < c_j`, `μ_{2^{i + 1} * b_j} = √2 * μ_{2^i * b_j}`. -/
theorem dyadicQuot_two_pow_succ_mul_dyadicB_step (μ₁ A : ℝ) (d c : ℕ → ℕ) {j i : ℕ} (hj : 1 ≤ j)
    (hi : i < c j) :
    dyadicQuot μ₁ A d c (2 ^ (i + 1) * dyadicB d c j) =
      Real.sqrt 2 * dyadicQuot μ₁ A d c (2 ^ i * dyadicB d c j) := by
  have hN_pos : (0 : ℝ) < ((2 ^ i * dyadicB d c j : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by positivity) (dyadicB_pos d c j))
  have hrw : 2 ^ (i + 1) * dyadicB d c j = 2 ^ i * dyadicB d c j + 2 ^ i * dyadicB d c j := by
    rw [two_pow_succ_mul, two_mul]
  rw [hrw, dyadicQuot_add_of_le_dyadicB μ₁ A d c hj hi le_rfl, div_self hN_pos.ne', Real.rpow_one]

private lemma sqrt_two_pow_eq_two_rpow (n : ℕ) :
    (Real.sqrt 2) ^ n = (2 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) n,
    ← Real.rpow_mul zero_le_two, one_div_mul_eq_div]

private lemma dyadicQuot_two_pow_mul_dyadicB (μ₁ A : ℝ) (d c : ℕ → ℕ) {j i : ℕ} (hj : 1 ≤ j)
    (hi : i ≤ c j) :
    dyadicQuot μ₁ A d c (2 ^ i * dyadicB d c j) =
      (2 : ℝ) ^ ((i : ℝ) / 2) * dyadicQuot μ₁ A d c (dyadicB d c j) := by
  rw [← sqrt_two_pow_eq_two_rpow]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [dyadicQuot_two_pow_succ_mul_dyadicB_step μ₁ A d c hj hi, ih (Nat.le_of_lt hi),
      ← mul_assoc, ← pow_succ']

/-- For `j ≥ 1` and `0 ≤ i < c_j`, `μ_{2^{i + 1} * b_j} = 2^{(i + 1) / 2} * μ_{b_j}`. -/
theorem dyadicQuot_two_pow_succ_mul_dyadicB (μ₁ A : ℝ) (d c : ℕ → ℕ) {j i : ℕ} (hj : 1 ≤ j)
    (hi : i < c j) :
    dyadicQuot μ₁ A d c (2 ^ (i + 1) * dyadicB d c j) =
      (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) / 2) * dyadicQuot μ₁ A d c (dyadicB d c j) :=
  dyadicQuot_two_pow_mul_dyadicB μ₁ A d c hj hi

/-- For `j ≥ 1`, `μ_{a_{j + 1}} = 2^{c_j / 2} * μ_{b_j}`. -/
theorem dyadicQuot_dyadicA_succ (μ₁ A : ℝ) (d c : ℕ → ℕ) {j : ℕ} (hj : 1 ≤ j) :
    dyadicQuot μ₁ A d c (dyadicA d c (j + 1)) =
      (2 : ℝ) ^ ((c j : ℝ) / 2) * dyadicQuot μ₁ A d c (dyadicB d c j) := by
  rw [dyadicA_succ_eq_two_pow_mul_dyadicB d c hj]
  exact dyadicQuot_two_pow_mul_dyadicB μ₁ A d c hj le_rfl

/-! ### General template properties: `ℒ𝒞`, `(mg)`, `(β_3)`, growth index, and `μ_k / k` bounds -/

/-- When `1 ≤ μ₁`, `1 < A`, and `1 ≤ d_j` for all `j ≥ 1`, `dyadicSeq μ₁ A d c` belongs to `ℒ𝒞`. -/
theorem isLCWeightSeq_dyadicSeq {μ₁ A : ℝ} {d : ℕ → ℕ} (c : ℕ → ℕ) (hμ₁ : 1 ≤ μ₁) (hA : 1 < A)
    (hd : ∀ j ≥ 1, 1 ≤ d j) : IsLCWeightSeq (dyadicSeq μ₁ A d c) := by
  have hμ₁_pos : 0 < μ₁ := zero_lt_one.trans_le hμ₁
  have hA_pos : 0 < A := zero_lt_one.trans hA
  have hq_mono : Monotone (dyadicQuot μ₁ A d c) := dyadicQuot_mono hμ₁ hA.le d c
  have hW : IsWeightSeq (dyadicSeq μ₁ A d c) := by
    rw [isWeightSeq_iff]
    refine ⟨by simp, monotone_nat_of_le_succ fun k ↦ ?_, fun k _ ↦ ?_⟩
    · rw [dyadicSeq_succ]
      exact le_mul_of_one_le_right (dyadicSeq_pos hμ₁_pos hA_pos d c k).le
        (by simpa using hq_mono (Nat.zero_le (k + 1)))
    · have hle : weightQuot (dyadicSeq μ₁ A d c) k ≤ weightQuot (dyadicSeq μ₁ A d c) (k + 1) := by
        rw [weightQuot_dyadicSeq hμ₁_pos hA_pos, weightQuot_dyadicSeq hμ₁_pos hA_pos]
        exact hq_mono (Nat.le_succ k)
      rw [weightQuot_def, weightQuot_succ,
        div_le_div_iff₀ (dyadicSeq_pos hμ₁_pos hA_pos d c (k - 1))
          (dyadicSeq_pos hμ₁_pos hA_pos d c k)] at hle
      nlinarith
  have hpow_le : ∀ j : ℕ, A ^ j ≤ dyadicQuot μ₁ A d c (dyadicA d c (j + 1)) := fun j ↦ by
    induction j with
    | zero => simpa using hμ₁
    | succ j ih =>
      rw [pow_succ']
      refine (mul_le_mul_of_nonneg_left ih hA_pos.le).trans ?_
      calc
        A * dyadicQuot μ₁ A d c (dyadicA d c (j + 1))
            ≤ A ^ d (j + 1) * dyadicQuot μ₁ A d c (dyadicA d c (j + 1)) :=
              mul_le_mul_of_nonneg_right
                (by simpa using pow_le_pow_right₀ hA.le (hd (j + 1) (by omega)))
                (dyadicQuot_pos hμ₁_pos hA_pos d c _).le
        _ = dyadicQuot μ₁ A d c (dyadicB d c (j + 1)) :=
              (dyadicQuot_dyadicB μ₁ A hd (by omega)).symm
        _ ≤ dyadicQuot μ₁ A d c (dyadicA d c (j + 2)) :=
              hq_mono (dyadicB_le_dyadicA_succ d c (by omega))
  have hprop : IsProperWeight (dyadicSeq μ₁ A d c) := by
    rw [hW.isProperWeight_iff_tendsto_weightQuot, tendsto_atTop_atTop]
    intro B
    obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hA).eventually_ge_atTop B).exists
    refine ⟨dyadicA d c (j + 1), fun k hk ↦ ?_⟩
    rw [← weightQuot_succ, weightQuot_dyadicSeq hμ₁_pos hA_pos]
    exact (hj.trans (hpow_le j)).trans (hq_mono (by omega))
  exact isLCWeightSeq_iff_isWeightSeq_and_isProperWeight.mpr ⟨hW, hprop⟩

private lemma dyadicQuot_two_and_four_mul_bounds {μ₁ A : ℝ} {d c : ℕ → ℕ} (hμ₁ : 1 ≤ μ₁)
    (hA : 1 < A) (hd : ∀ j ≥ 1, 1 ≤ d j) (hc : ∀ j ≥ 1, 1 ≤ c j) {k : ℕ} (hk : 1 ≤ k) :
    dyadicQuot μ₁ A d c (2 * k) ≤ (Real.sqrt 2 * A) * dyadicQuot μ₁ A d c k ∧
      min A ((2 : ℝ) ^ (1 / 4 : ℝ)) * dyadicQuot μ₁ A d c k ≤ dyadicQuot μ₁ A d c (4 * k) := by
  have hμ₁_pos : 0 < μ₁ := zero_lt_one.trans_le hμ₁
  have hA_pos : 0 < A := zero_lt_one.trans hA
  have hq_mono : Monotone (dyadicQuot μ₁ A d c) := dyadicQuot_mono hμ₁ hA.le d c
  have hqk_nn : 0 ≤ dyadicQuot μ₁ A d c k := (dyadicQuot_pos hμ₁_pos hA_pos d c k).le
  have hA_le : A ≤ Real.sqrt 2 * A := le_mul_of_one_le_left hA_pos.le one_le_sqrt_two
  have hsqrt_le : Real.sqrt 2 ≤ Real.sqrt 2 * A := le_mul_of_one_le_right sqrt_two_pos.le hA.le
  have hminA : min A ((2 : ℝ) ^ (1 / 4 : ℝ)) ≤ A := min_le_left _ _
  have hmin_sqrt : min A ((2 : ℝ) ^ (1 / 4 : ℝ)) ≤ Real.sqrt 2 :=
    (min_le_right _ _).trans (Real.sqrt_eq_rpow 2 ▸
      Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num))
  have h2k_le_4k : dyadicQuot μ₁ A d c (2 * k) ≤ dyadicQuot μ₁ A d c (4 * k) := hq_mono (by omega)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hmem : (2 : ℕ) ∈ Set.Ioc (2 ^ 0 * dyadicA d c 1) (2 ^ (0 + 1) * dyadicA d c 1) := by simp
    have hμ2 : dyadicQuot μ₁ A d c (2 * 1) = A * dyadicQuot μ₁ A d c 1 := by
      simpa using dyadicQuot_of_mem_Ioc_dyadicA μ₁ A hd le_rfl (hd 1 le_rfl) hmem
    exact ⟨hμ2.trans_le (mul_le_mul_of_nonneg_right hA_le hqk_nn),
      ((mul_le_mul_of_nonneg_right hminA hqk_nn).trans_eq hμ2.symm).trans h2k_le_4k⟩
  · obtain ⟨j, hj, hk_mem⟩ := exists_mem_Ioc_dyadicA hd hk2
    by_cases hkb : k ≤ dyadicB d c j
    · obtain ⟨i, hi, hki⟩ := exists_mem_Ioc_two_pow_mul ⟨hk_mem.1, hkb⟩
      by_cases hi1 : i + 1 < d j
      · have h2k : 2 * k ∈
            Set.Ioc (2 ^ (i + 1) * dyadicA d c j) (2 ^ ((i + 1) + 1) * dyadicA d c j) := by
          have h1 := hki.1; have h2 := hki.2
          have hr1 := two_pow_succ_mul i (dyadicA d c j)
          have hr2 := two_pow_succ_mul (i + 1) (dyadicA d c j)
          exact ⟨by omega, by omega⟩
        have hμ2k : dyadicQuot μ₁ A d c (2 * k) = A * dyadicQuot μ₁ A d c k := by
          rw [dyadicQuot_of_mem_Ioc_dyadicA μ₁ A hd hj hi1 h2k,
            dyadicQuot_of_mem_Ioc_dyadicA μ₁ A hd hj hi hki, pow_succ' A (i + 1), mul_assoc]
        exact ⟨hμ2k.trans_le (mul_le_mul_of_nonneg_right hA_le hqk_nn),
          ((mul_le_mul_of_nonneg_right hminA hqk_nn).trans_eq hμ2k.symm).trans h2k_le_4k⟩
      · have hi_eq : i + 1 = d j := by omega
        have hμk : dyadicQuot μ₁ A d c k = dyadicQuot μ₁ A d c (dyadicB d c j) := by
          rw [dyadicQuot_of_mem_Ioc_dyadicA μ₁ A hd hj hi hki, hi_eq,
            dyadicQuot_dyadicB μ₁ A hd hj]
        have hbj_eq : 2 * (2 ^ i * dyadicA d c j) = dyadicB d c j := by
          rw [← two_pow_succ_mul, hi_eq, dyadicB_apply]
        have h2bj : dyadicQuot μ₁ A d c (2 ^ (0 + 1) * dyadicB d c j) =
            Real.sqrt 2 * dyadicQuot μ₁ A d c k := by
          rw [dyadicQuot_two_pow_succ_mul_dyadicB_step μ₁ A d c hj (hc j hj), pow_zero, one_mul,
            ← hμk]
        have h2k_le : 2 * k ≤ 2 ^ (0 + 1) * dyadicB d c j := by
          have := hki.2; rw [hi_eq] at this; simpa [dyadicB_apply] using Nat.mul_le_mul_left 2 this
        have h2bj_le : 2 ^ (0 + 1) * dyadicB d c j ≤ 4 * k := by
          have := hki.1; change 2 * dyadicB d c j ≤ 4 * k; omega
        exact ⟨(hq_mono h2k_le).trans (h2bj.trans_le (mul_le_mul_of_nonneg_right hsqrt_le hqk_nn)),
          ((mul_le_mul_of_nonneg_right hmin_sqrt hqk_nn).trans_eq h2bj.symm).trans
            (hq_mono h2bj_le)⟩
    · push Not at hkb
      have hk_memB : k ∈ Set.Ioc (dyadicB d c j) (2 ^ c j * dyadicB d c j) :=
        ⟨hkb, by simpa only [dyadicA_succ_eq_two_pow_mul_dyadicB d c hj] using hk_mem.2⟩
      obtain ⟨i, hi, hki⟩ := exists_mem_Ioc_two_pow_mul hk_memB
      by_cases hi1 : i + 1 < c j
      · set N := 2 ^ i * dyadicB d c j
        have hN_pos : (0 : ℝ) < (N : ℝ) :=
          Nat.cast_pos.mpr (Nat.mul_pos (by positivity) (dyadicB_pos d c j))
        have h2N : 2 ^ (i + 1) * dyadicB d c j = 2 * N := two_pow_succ_mul i _
        obtain ⟨s, rfl⟩ : ∃ s, k = N + s := ⟨k - N, by have := hki.1; omega⟩
        have hs_le : s ≤ N := by have := hki.2; omega
        have h2k_eq : dyadicQuot μ₁ A d c (2 * (N + s)) =
            Real.sqrt 2 * dyadicQuot μ₁ A d c (N + s) := by
          rw [show 2 * (N + s) = 2 ^ (i + 1) * dyadicB d c j + 2 * s by omega,
            dyadicQuot_add_of_le_dyadicB μ₁ A d c hj hi1 (by omega),
            dyadicQuot_two_pow_succ_mul_dyadicB_step μ₁ A d c hj hi,
            dyadicQuot_add_of_le_dyadicB μ₁ A d c hj hi hs_le, h2N]
          have hdiv : ((2 * s : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) = (s : ℝ) / (N : ℝ) := by
            push_cast; field_simp [hN_pos.ne']
          rw [hdiv]; ring
        exact ⟨h2k_eq.trans_le (mul_le_mul_of_nonneg_right hsqrt_le hqk_nn),
          ((mul_le_mul_of_nonneg_right hmin_sqrt hqk_nn).trans_eq h2k_eq.symm).trans h2k_le_4k⟩
      · have hi_eq : i + 1 = c j := by omega
        have haj1 : 2 ^ (i + 1) * dyadicB d c j = dyadicA d c (j + 1) := by
          rw [hi_eq, dyadicA_succ_eq_two_pow_mul_dyadicB d c hj]
        have h2N : 2 * (2 ^ i * dyadicB d c j) = dyadicA d c (j + 1) := by
          rw [← two_pow_succ_mul, haj1]
        have h2k_mem : 2 * k ∈
            Set.Ioc (2 ^ 0 * dyadicA d c (j + 1)) (2 ^ (0 + 1) * dyadicA d c (j + 1)) := by
          have h1 := hki.1; have h2 := hki.2
          rw [Set.mem_Ioc, pow_zero, one_mul, zero_add, pow_one]
          omega
        have hμ2k : dyadicQuot μ₁ A d c (2 * k) =
            A * dyadicQuot μ₁ A d c (dyadicA d c (j + 1)) := by
          simpa using dyadicQuot_of_mem_Ioc_dyadicA μ₁ A hd (by omega) (hd (j + 1) (by omega))
            h2k_mem
        have hμaj1 : dyadicQuot μ₁ A d c (dyadicA d c (j + 1)) ≤
            Real.sqrt 2 * dyadicQuot μ₁ A d c k := by
          rw [← haj1, dyadicQuot_two_pow_succ_mul_dyadicB_step μ₁ A d c hj hi]
          exact mul_le_mul_of_nonneg_left (hq_mono hki.1.le) sqrt_two_pos.le
        refine ⟨?_, ?_⟩
        · rw [hμ2k]
          exact (mul_le_mul_of_nonneg_left hμaj1 hA_pos.le).trans_eq (by ring)
        · exact (mul_le_mul hminA (hq_mono (haj1 ▸ hki.2)) hqk_nn hA_pos.le).trans
            (hμ2k.symm.trans_le h2k_le_4k)

/-- Doubling quotient bound `μ_{2k} ≤ max (√2 * A) 2 * μ_k` for all `k ≥ 1`. -/
theorem weightQuot_two_mul_dyadicSeq_le {μ₁ A : ℝ} {d c : ℕ → ℕ} (hμ₁ : 1 ≤ μ₁) (hA : 1 < A)
    (hd : ∀ j ≥ 1, 1 ≤ d j) (hc : ∀ j ≥ 1, 1 ≤ c j) {k : ℕ} (hk : 1 ≤ k) :
    weightQuot (dyadicSeq μ₁ A d c) (2 * k) ≤
      max (Real.sqrt 2 * A) 2 * weightQuot (dyadicSeq μ₁ A d c) k := by
  have hμ₁_pos : 0 < μ₁ := zero_lt_one.trans_le hμ₁
  have hA_pos : 0 < A := zero_lt_one.trans hA
  rw [weightQuot_dyadicSeq hμ₁_pos hA_pos, weightQuot_dyadicSeq hμ₁_pos hA_pos]
  exact (dyadicQuot_two_and_four_mul_bounds hμ₁ hA hd hc hk).1.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (dyadicQuot_pos hμ₁_pos hA_pos d c k).le)

/-- When `1 ≤ μ₁`, `1 < A`, `1 ≤ d_j`, and `1 ≤ c_j` for all `j ≥ 1`, `dyadicSeq μ₁ A d c`
satisfies moderate growth `(mg)`. -/
theorem hasSeqModerateGrowth_dyadicSeq {μ₁ A : ℝ} {d c : ℕ → ℕ} (hμ₁ : 1 ≤ μ₁) (hA : 1 < A)
    (hd : ∀ j ≥ 1, 1 ≤ d j) (hc : ∀ j ≥ 1, 1 ≤ c j) :
    HasSeqModerateGrowth (dyadicSeq μ₁ A d c) := by
  rw [(isLCWeightSeq_dyadicSeq c hμ₁ hA hd).hasSeqModerateGrowth_iff_bdd_quot_two]
  refine ⟨max (Real.sqrt 2 * A) 2, by positivity, fun k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [mul_zero, weightQuot_dyadicSeq (zero_lt_one.trans_le hμ₁) (zero_lt_one.trans hA)]
    simp only [dyadicQuot_zero, mul_one]
    exact (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _)
  · exact weightQuot_two_mul_dyadicSeq_le hμ₁ hA hd hc hk

/-- Quadrupling quotient lower bound `min A (2^{1 / 4}) * μ_k ≤ μ_{4k}` for all `k ≥ 1`. -/
theorem le_weightQuot_four_mul_dyadicSeq {μ₁ A : ℝ} {d c : ℕ → ℕ} (hμ₁ : 1 ≤ μ₁) (hA : 1 < A)
    (hd : ∀ j ≥ 1, 1 ≤ d j) (hc : ∀ j ≥ 1, 1 ≤ c j) {k : ℕ} (hk : 1 ≤ k) :
    min A ((2 : ℝ) ^ (1 / 4 : ℝ)) * weightQuot (dyadicSeq μ₁ A d c) k ≤
      weightQuot (dyadicSeq μ₁ A d c) (4 * k) := by
  have hμ₁_pos : 0 < μ₁ := zero_lt_one.trans_le hμ₁
  have hA_pos : 0 < A := zero_lt_one.trans hA
  rw [weightQuot_dyadicSeq hμ₁_pos hA_pos, weightQuot_dyadicSeq hμ₁_pos hA_pos]
  exact (dyadicQuot_two_and_four_mul_bounds hμ₁ hA hd hc hk).2

/-- When `1 ≤ μ₁`, `1 < A`, `1 ≤ d_j`, and `1 ≤ c_j` for all `j ≥ 1`, `dyadicSeq μ₁ A d c`
satisfies `(β_3)` (witnessed by `Q = 4`). -/
theorem hasBeta3_dyadicSeq {μ₁ A : ℝ} {d c : ℕ → ℕ} (hμ₁ : 1 ≤ μ₁) (hA : 1 < A)
    (hd : ∀ j ≥ 1, 1 ≤ d j) (hc : ∀ j ≥ 1, 1 ≤ c j) :
    HasBeta3 (dyadicSeq μ₁ A d c) := by
  rw [hasBeta3_iff]
  set r := min A ((2 : ℝ) ^ (1 / 4 : ℝ))
  have hr1 : 1 < r := lt_min hA (Real.one_lt_rpow one_lt_two (by norm_num))
  refine ⟨4, by decide, lt_of_lt_of_le (b := ENNReal.ofReal r) ?_ ?_⟩
  · rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr1)]
  · rw [Filter.liminf_eq]
    refine le_sSup (eventually_atTop.mpr ⟨1, fun k hk ↦ ENNReal.ofReal_le_ofReal ?_⟩)
    have hpos : 0 < weightQuot (dyadicSeq μ₁ A d c) k := by
      rw [weightQuot_dyadicSeq (zero_lt_one.trans_le hμ₁) (zero_lt_one.trans hA)]
      exact dyadicQuot_pos (zero_lt_one.trans_le hμ₁) (zero_lt_one.trans hA) d c k
    exact (le_div_iff₀ hpos).mpr (le_weightQuot_four_mul_dyadicSeq hμ₁ hA hd hc hk)

/-- Explicit exponent `β = 1 / 2 + (1 / 2) * (log 2 / log 3) ∈ (0, 1)` bounding the quotient growth
index of the dyadic weight sequences. -/
noncomputable def schindlBeta : ℝ :=
  1 / 2 + (1 / 2) * (Real.log 2 / Real.log 3)

theorem schindlBeta_def :
    schindlBeta = 1 / 2 + (1 / 2) * (Real.log 2 / Real.log 3) := rfl

/-- `schindlBeta` is strictly positive (`0 < schindlBeta`). -/
theorem schindlBeta_pos : 0 < schindlBeta := by
  rw [schindlBeta_def]
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  positivity

/-- `schindlBeta` is strictly less than `1` (`schindlBeta < 1`). -/
theorem schindlBeta_lt_one : schindlBeta < 1 := by
  rw [schindlBeta_def]
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith [(div_lt_one h3).mpr (Real.log_lt_log zero_lt_two (by norm_num))]

/-- For `1 ≤ μ₁`, `1 < A`, `1 ≤ d_j`, and `j ≤ c_j` (`j ≥ 1`), every multiplier `ℓ ≥ 2` satisfies
`liminf_{k → +∞} μ_{ℓ k} / μ_k ≤ ℓ ^ schindlBeta`. -/
theorem liminf_weightQuot_dyadicSeq_le {μ₁ A : ℝ} {d c : ℕ → ℕ} (hμ₁ : 1 ≤ μ₁) (hA : 1 < A)
    (hd : ∀ j ≥ 1, 1 ≤ d j) (hc : ∀ j ≥ 1, j ≤ c j) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Filter.liminf
        (fun k : ℕ ↦ ENNReal.ofReal
          (weightQuot (dyadicSeq μ₁ A d c) (ℓ * k) / weightQuot (dyadicSeq μ₁ A d c) k))
        atTop ≤
      ENNReal.ofReal ((ℓ : ℝ) ^ schindlBeta) := by
  have hμ₁_pos : 0 < μ₁ := zero_lt_one.trans_le hμ₁
  have hA_pos : 0 < A := zero_lt_one.trans hA
  have hq_mono : Monotone (dyadicQuot μ₁ A d c) := dyadicQuot_mono hμ₁ hA.le d c
  set n := Nat.log 2 ℓ
  have hn1 : 1 ≤ n := Nat.le_log_of_pow_le one_lt_two (by simpa using hℓ)
  have h2n_le : 2 ^ n ≤ ℓ := Nat.pow_log_le_self 2 (by omega)
  have hℓ_lt : ℓ < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self one_lt_two ℓ
  have hsubseq : ∀ j ≥ n + 1,
      weightQuot (dyadicSeq μ₁ A d c) (ℓ * dyadicB d c j) /
        weightQuot (dyadicSeq μ₁ A d c) (dyadicB d c j) ≤ (ℓ : ℝ) ^ schindlBeta := by
    intro j hj
    have hj1 : 1 ≤ j := by omega
    have hnc : n < c j := lt_of_lt_of_le (Nat.lt_succ_self n) (hj.trans (hc j hj1))
    rw [weightQuot_dyadicSeq hμ₁_pos hA_pos, weightQuot_dyadicSeq hμ₁_pos hA_pos]
    have hbj_pos : 0 < dyadicQuot μ₁ A d c (dyadicB d c j) := dyadicQuot_pos hμ₁_pos hA_pos d c _
    have hhalf_le : 1 / 2 ≤ schindlBeta := by
      rw [schindlBeta_def]
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (div_nonneg (Real.log_nonneg one_le_two) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)))]
    rcases eq_or_lt_of_le h2n_le with h_eq | h_gt
    · have hℓ_mul : ℓ * dyadicB d c j = 2 ^ ((n - 1) + 1) * dyadicB d c j := by
        rw [← h_eq, show (n - 1) + 1 = n by omega]
      rw [hℓ_mul, dyadicQuot_two_pow_succ_mul_dyadicB μ₁ A d c hj1 (by omega),
        mul_div_cancel_right₀ _ hbj_pos.ne', show (n - 1) + 1 = n by omega]
      have h1 : (2 : ℝ) ^ ((n : ℝ) / 2) = (ℓ : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← h_eq]; push_cast
        rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul zero_le_two, mul_one_div]
      rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) hhalf_le
    · have hℓ3 : 3 ≤ ℓ := by
        have : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn1
        omega
      have hμ_le : dyadicQuot μ₁ A d c (ℓ * dyadicB d c j) /
          dyadicQuot μ₁ A d c (dyadicB d c j) ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
        rw [div_le_iff₀ hbj_pos, ← dyadicQuot_two_pow_succ_mul_dyadicB μ₁ A d c hj1 hnc]
        exact hq_mono (Nat.mul_le_mul_right _ hℓ_lt.le)
      refine hμ_le.trans ?_
      have hsplit : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) =
          ((2 ^ n : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) := by
        push_cast
        rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_add zero_lt_two]
        congr 1; ring
      have hpart1 : ((2 ^ n : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (ℓ : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2n_le) (by norm_num)
      have hpart2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤
          (ℓ : ℝ) ^ ((1 / 2) * (Real.log 2 / Real.log 3)) := by
        have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
        have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
        rw [Real.rpow_def_of_pos zero_lt_two, Real.rpow_def_of_pos hℓ_pos]
        refine Real.exp_le_exp.mpr ?_
        have hdiv_ge : 1 ≤ Real.log (ℓ : ℝ) / Real.log 3 :=
          (one_le_div hlog3_pos).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast hℓ3))
        have hmul := mul_le_mul_of_nonneg_left hdiv_ge
          (mul_nonneg (Real.log_nonneg one_le_two) (by norm_num : (0 : ℝ) ≤ 1 / 2))
        calc
          Real.log 2 * (1 / 2) ≤ Real.log 2 * (1 / 2) * (Real.log (ℓ : ℝ) / Real.log 3) := by
            simpa using hmul
          _ = Real.log (ℓ : ℝ) * (1 / 2 * (Real.log 2 / Real.log 3)) := by ring
      rw [hsplit, schindlBeta_def, Real.rpow_add (by positivity : (0 : ℝ) < (ℓ : ℝ))]
      exact mul_le_mul hpart1 hpart2 (by positivity) (by positivity)
  rw [Filter.liminf_eq]
  refine sSup_le fun a ha ↦ ?_
  obtain ⟨K, hK⟩ := eventually_atTop.mp ha
  let j := max K (n + 1)
  have hbj_ge : K ≤ dyadicB d c j :=
    (le_max_left K (n + 1)).trans (le_dyadicB_of_one_le hd (by omega))
  exact (hK (dyadicB d c j) hbj_ge).trans
    (ENNReal.ofReal_le_ofReal (hsubseq j (le_max_right K (n + 1))))

private lemma dyadicQuot_div_dyadicA_succ {μ₁ : ℝ} (A A' : ℝ) {d : ℕ → ℕ} (c : ℕ → ℕ)
    (hμ₁ : 0 < μ₁) (hd : ∀ j ≥ 1, 1 ≤ d j) (j : ℕ) :
    dyadicQuot μ₁ A' d c (dyadicA d c (j + 1)) / dyadicQuot μ₁ A d c (dyadicA d c (j + 1)) =
      (A' / A) ^ (∑ r ∈ Finset.Icc 1 j, d r) := by
  induction j with
  | zero => simp [div_self hμ₁.ne']
  | succ j ih =>
    have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
    have h2_ne : ((2 : ℝ) ^ ((c (j + 1) : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
    rw [dyadicQuot_dyadicA_succ μ₁ A' d c hj1, dyadicQuot_dyadicA_succ μ₁ A d c hj1,
      mul_div_mul_left _ _ h2_ne, dyadicQuot_dyadicB μ₁ A' hd hj1,
      dyadicQuot_dyadicB μ₁ A hd hj1, mul_div_mul_comm, ← div_pow, ih,
      show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by ext r; simp; omega,
      Finset.sum_insert (by simp), add_comm (d (j + 1)), pow_add, mul_comm]

/-- For fixed `d, c` (`1 ≤ d_j` for `j ≥ 1`), `μ₁ > 0`, and `1 < A < A'`, the quotient ratio
`weightQuot (dyadicSeq μ₁ A' d c) k / weightQuot (dyadicSeq μ₁ A d c) k` is unbounded above. -/
theorem exists_gt_weightQuot_div_dyadicSeq {μ₁ A A' : ℝ} {d : ℕ → ℕ} (c : ℕ → ℕ) (hμ₁ : 0 < μ₁)
    (hA : 1 < A) (hAA' : A < A') (hd : ∀ j ≥ 1, 1 ≤ d j) (K : ℝ) :
    ∃ k ≥ 1,
      K < weightQuot (dyadicSeq μ₁ A' d c) k / weightQuot (dyadicSeq μ₁ A d c) k := by
  have hA_pos : 0 < A := zero_lt_one.trans hA
  have hA'_pos : 0 < A' := hA_pos.trans hAA'
  have hq1 : 1 < A' / A := (one_lt_div hA_pos).mpr hAA'
  obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq1).eventually_gt_atTop K).exists
  refine ⟨dyadicA d c (j + 1), dyadicA_pos d c (j + 1), ?_⟩
  rw [weightQuot_dyadicSeq hμ₁ hA'_pos, weightQuot_dyadicSeq hμ₁ hA_pos,
    dyadicQuot_div_dyadicA_succ A A' c hμ₁ hd j]
  have hsum_ge : j ≤ ∑ r ∈ Finset.Icc 1 j, d r := by
    calc
      j = ∑ _r ∈ Finset.Icc 1 j, 1 := by simp
      _ ≤ ∑ r ∈ Finset.Icc 1 j, d r := Finset.sum_le_sum fun r hr ↦ hd r (Finset.mem_Icc.mp hr).1
  exact hj.trans_le (pow_le_pow_right₀ hq1.le hsum_ge)

/-- Under `M, N ∈ ℒ𝒞` and `HasSeqModerateGrowth N`, unbounded quotient ratios `μ^N_k / μ^M_k`
imply unbounded root ratios `(N_j / M_j)^{1 / j}`. -/
theorem exists_gt_rpow_div_of_exists_gt_weightQuot_div {M N : ℕ → ℝ} (hM : IsLCWeightSeq M)
    (hN : IsLCWeightSeq N) (hmgN : HasSeqModerateGrowth N)
    (hunb : ∀ K : ℝ, ∃ k ≥ 1, K < weightQuot N k / weightQuot M k) (K : ℝ) :
    ∃ j ≥ 1, K < (N j / M j) ^ (1 / (j : ℝ)) := by
  obtain ⟨H, hH_pos, hH⟩ := hN.hasSeqModerateGrowth_iff_bdd_quot_div_rpow.mp hmgN
  obtain ⟨j, hj1, hj_gt⟩ := hunb (H * max K 0)
  refine ⟨j, hj1, lt_of_le_of_lt (le_max_left K 0) ?_⟩
  have hMj_rpow_pos : 0 < (M j) ^ (1 / (j : ℝ)) := Real.rpow_pos_of_pos (hM.pos j) _
  have hub : weightQuot N j / weightQuot M j ≤ H * ((N j / M j) ^ (1 / (j : ℝ))) := by
    rw [Real.div_rpow (hN.pos j).le (hM.pos j).le, mul_div_assoc']
    exact div_le_div₀ (mul_nonneg hH_pos.le (Real.rpow_nonneg (hN.pos j).le _)) (hH j hj1)
      hMj_rpow_pos (hM.rpow_div_le_weightQuot hj1)
  exact lt_of_mul_lt_mul_left (hj_gt.trans_le hub) hH_pos.le

/-- On `(2^i * a_j, 2^{i + 1} * a_j]` (`0 ≤ i < d_j`), `k ↦ μ_k / k` is antitone. -/
theorem antitoneOn_dyadicQuot_div_Ioc_dyadicA {μ₁ A : ℝ} {d : ℕ → ℕ} (c : ℕ → ℕ)
    (hμ₁ : 0 < μ₁) (hA : 0 < A) (hd : ∀ r ≥ 1, 1 ≤ d r) {j i : ℕ} (hj : 1 ≤ j) (hi : i < d j) :
    AntitoneOn (fun k : ℕ ↦ dyadicQuot μ₁ A d c k / (k : ℝ))
      (Set.Ioc (2 ^ i * dyadicA d c j) (2 ^ (i + 1) * dyadicA d c j)) := by
  intro k₁ hk₁ k₂ hk₂ hle; dsimp only
  rw [dyadicQuot_of_mem_Ioc_dyadicA μ₁ A hd hj hi hk₁,
    dyadicQuot_of_mem_Ioc_dyadicA μ₁ A hd hj hi hk₂]
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hk₁.1)
  exact div_le_div_of_nonneg_left
    (mul_nonneg (pow_nonneg hA.le _) (dyadicQuot_pos hμ₁ hA d c _).le) hk₁_pos
    (Nat.cast_le.mpr hle)

private lemma one_add_nat_mul_le_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast; rw [pow_succ]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)) hx,
      one_add_nat_mul_le_pow hx n]

/-- On `[b_j, a_{j + 1}]` (`j ≥ 1`), `k ↦ μ_k / k` is antitone. -/
theorem antitoneOn_dyadicQuot_div_Icc_dyadicB {μ₁ A : ℝ} (d c : ℕ → ℕ) (hμ₁ : 0 < μ₁)
    (hA : 0 < A) {j : ℕ} (hj : 1 ≤ j) :
    AntitoneOn (fun k : ℕ ↦ dyadicQuot μ₁ A d c k / (k : ℝ))
      (Set.Icc (dyadicB d c j) (dyadicA d c (j + 1))) := by
  have hstep : ∀ k : ℕ, dyadicB d c j ≤ k → k < dyadicA d c (j + 1) →
      dyadicQuot μ₁ A d c (k + 1) / ((k + 1 : ℕ) : ℝ) ≤ dyadicQuot μ₁ A d c k / (k : ℝ) := by
    intro k hbk hka
    have hk_memB : k ∈ Set.Ico (dyadicB d c j) (2 ^ c j * dyadicB d c j) :=
      ⟨hbk, by rwa [← dyadicA_succ_eq_two_pow_mul_dyadicB d c hj]⟩
    obtain ⟨i, hi, hki⟩ := exists_mem_Ico_two_pow_mul hk_memB
    set N := 2 ^ i * dyadicB d c j
    set M := 2 ^ (i + 1) * dyadicB d c j
    have hMN : M = 2 * N := two_pow_succ_mul i _
    have hk1 : 1 ≤ k := (dyadicB_pos d c j).trans_le hbk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (hk1.trans_lt hki.2))
    have hbern : (2 : ℝ) ≤ (1 + 1 / (k : ℝ)) ^ M := by
      have h1 := one_add_nat_mul_le_pow (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ)) M
      have h2 : (1 : ℝ) ≤ (M : ℝ) * (1 / (k : ℝ)) := by
        rw [mul_one_div, one_le_div hk_pos]; exact Nat.cast_le.mpr hki.2.le
      linarith
    have hsf_le : stepFactor A d c k ≤ ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
      rw [stepFactor_of_mem_Ico_dyadicB A d c hj hi hki]
      have hlhs : (Real.sqrt 2) ^ (1 / (N : ℝ)) = (2 : ℝ) ^ (1 / (M : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two, hMN]; congr 1; push_cast; ring
      have hrhs : (((1 + 1 / (k : ℝ)) ^ M) ^ (1 / (M : ℝ))) = ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
        rw [← Real.rpow_natCast (1 + 1 / (k : ℝ)) M,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + 1 / (k : ℝ)),
          mul_one_div_cancel hM_pos.ne', Real.rpow_one]
        push_cast; field_simp [hk_pos.ne']
      rw [hlhs, ← hrhs]
      exact Real.rpow_le_rpow zero_le_two hbern (by positivity)
    rw [dyadicQuot_succ_of_pos _ _ _ _ hk1]
    have hmul := mul_le_mul_of_nonneg_right hsf_le (dyadicQuot_pos hμ₁ hA d c k).le
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    exact (div_le_div_of_nonneg_right hmul hk1_pos.le).trans_eq
      (by field_simp [hk_pos.ne', hk1_pos.ne'])
  intro k₁ hk₁ k₂ hk₂ hle; dsimp only
  induction k₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact (hstep k (hk₁.1.trans hk) hk₂.2).trans (ih ⟨hk₁.1.trans hk, Nat.le_of_succ_le hk₂.2⟩)

/-- Exact midpoint quotient-to-index identity `μ_{b_j} / b_j = (A / 2)^{d_j} * (μ_{a_j} / a_j)`. -/
theorem dyadicQuot_dyadicB_div (μ₁ A : ℝ) {d : ℕ → ℕ} (c : ℕ → ℕ) (hd : ∀ r ≥ 1, 1 ≤ d r)
    {j : ℕ} (hj : 1 ≤ j) :
    dyadicQuot μ₁ A d c (dyadicB d c j) / (dyadicB d c j : ℝ) =
      (A / 2) ^ d j * (dyadicQuot μ₁ A d c (dyadicA d c j) / (dyadicA d c j : ℝ)) := by
  rw [dyadicQuot_dyadicB μ₁ A hd hj, dyadicB_apply, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    div_pow]; ring

/-- Exact right-endpoint identity
`μ_{a_{j + 1}} / a_{j + 1} = (1 / 2^{c_j / 2}) * (μ_{b_j} / b_j)`. -/
theorem dyadicQuot_dyadicA_succ_div (μ₁ A : ℝ) (d c : ℕ → ℕ) {j : ℕ} (hj : 1 ≤ j) :
    dyadicQuot μ₁ A d c (dyadicA d c (j + 1)) / (dyadicA d c (j + 1) : ℝ) =
      (1 / (2 : ℝ) ^ ((c j : ℝ) / 2)) *
        (dyadicQuot μ₁ A d c (dyadicB d c j) / (dyadicB d c j : ℝ)) := by
  rw [dyadicQuot_dyadicA_succ μ₁ A d c hj, dyadicA_succ_eq_two_pow_mul_dyadicB d c hj,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2pow : ((2 : ℝ) ^ c j) = ((2 : ℝ) ^ ((c j : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((c j : ℝ) / 2)) 2, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast (2 : ℝ) (c j)]
    congr 1; ring
  have hne : ((2 : ℝ) ^ ((c j : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hb_ne : (dyadicB d c j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dyadicB_pos d c j).ne'
  rw [h2pow]; field_simp [hne, hb_ne]

/-- Block-wide upper bound on `[a_j, a_{j + 1}]` when `1 < A ≤ 2`:
`μ_k / k ≤ A * (μ_{a_j} / a_j)`. -/
theorem dyadicQuot_div_le_of_le_two {μ₁ A : ℝ} {d : ℕ → ℕ} (c : ℕ → ℕ) (hμ₁ : 0 < μ₁)
    (hA1 : 1 < A) (hA2 : A ≤ 2) (hd : ∀ r ≥ 1, 1 ≤ d r) {j k : ℕ} (hj : 1 ≤ j)
    (hk : k ∈ Set.Icc (dyadicA d c j) (dyadicA d c (j + 1))) :
    dyadicQuot μ₁ A d c k / (k : ℝ) ≤
      A * (dyadicQuot μ₁ A d c (dyadicA d c j) / (dyadicA d c j : ℝ)) := by
  have hA_pos : 0 < A := zero_lt_one.trans hA1
  have haj_nn : 0 ≤ dyadicQuot μ₁ A d c (dyadicA d c j) / (dyadicA d c j : ℝ) :=
    div_nonneg (dyadicQuot_pos hμ₁ hA_pos d c _).le (Nat.cast_nonneg _)
  rcases eq_or_lt_of_le hk.1 with rfl | hgt
  · exact le_mul_of_one_le_left haj_nn hA1.le
  · by_cases hkb : k ≤ dyadicB d c j
    · obtain ⟨i, hi, hki⟩ := exists_mem_Ioc_two_pow_mul ⟨hgt, hkb⟩
      rw [dyadicQuot_of_mem_Ioc_dyadicA μ₁ A hd hj hi hki]
      have hden_pos : (0 : ℝ) < ((2 ^ i * dyadicA d c j : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (by positivity) (dyadicA_pos d c j))
      have hle1 : A ^ (i + 1) * dyadicQuot μ₁ A d c (dyadicA d c j) / (k : ℝ) ≤
          A ^ (i + 1) * dyadicQuot μ₁ A d c (dyadicA d c j) /
            ((2 ^ i * dyadicA d c j : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (pow_nonneg hA_pos.le _) (dyadicQuot_pos hμ₁ hA_pos d c _).le) hden_pos
          (Nat.cast_le.mpr hki.1.le)
      have hrw : A ^ (i + 1) * dyadicQuot μ₁ A d c (dyadicA d c j) /
          ((2 ^ i * dyadicA d c j : ℕ) : ℝ) =
          A * (A / 2) ^ i * (dyadicQuot μ₁ A d c (dyadicA d c j) / (dyadicA d c j : ℝ)) := by
        rw [pow_succ' A i, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow]
        have h2ne : ((2 : ℝ) ^ i) ≠ 0 := by positivity
        have hane : (dyadicA d c j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dyadicA_pos d c j).ne'
        field_simp [h2ne, hane]
      have hpow_le : (A / 2) ^ i ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
      exact hle1.trans (hrw.trans_le
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hA_pos.le)
          haj_nn).trans_eq (by ring)))
    · push Not at hkb
      have hanti : dyadicQuot μ₁ A d c k / (k : ℝ) ≤
          dyadicQuot μ₁ A d c (dyadicB d c j) / (dyadicB d c j : ℝ) :=
        antitoneOn_dyadicQuot_div_Icc_dyadicB d c hμ₁ hA_pos hj
          ⟨le_rfl, dyadicB_le_dyadicA_succ d c hj⟩ ⟨hkb.le, hk.2⟩ hkb.le
      rw [dyadicQuot_dyadicB_div μ₁ A c hd hj] at hanti
      have hpow_le : (A / 2) ^ d j ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
      exact hanti.trans ((mul_le_mul_of_nonneg_right hpow_le haj_nn).trans
        (by linarith [mul_le_mul_of_nonneg_right hA1.le haj_nn]))

/-- Block-wide lower bound on `[a_j, a_{j + 1}]` when `2 ≤ A`:
`min (μ_{a_j} / a_j) (μ_{a_{j + 1}} / a_{j + 1}) ≤ μ_k / k`. -/
theorem min_le_dyadicQuot_div_of_two_le {μ₁ A : ℝ} {d : ℕ → ℕ} (c : ℕ → ℕ) (hμ₁ : 0 < μ₁)
    (hA2 : 2 ≤ A) (hd : ∀ r ≥ 1, 1 ≤ d r) {j k : ℕ} (hj : 1 ≤ j)
    (hk : k ∈ Set.Icc (dyadicA d c j) (dyadicA d c (j + 1))) :
    min (dyadicQuot μ₁ A d c (dyadicA d c j) / (dyadicA d c j : ℝ))
        (dyadicQuot μ₁ A d c (dyadicA d c (j + 1)) / (dyadicA d c (j + 1) : ℝ)) ≤
      dyadicQuot μ₁ A d c k / (k : ℝ) := by
  have hA_pos : 0 < A := zero_lt_two.trans_le hA2
  rcases eq_or_lt_of_le hk.1 with rfl | hgt
  · exact min_le_left _ _
  · by_cases hkb : k ≤ dyadicB d c j
    · obtain ⟨i, hi, hki⟩ := exists_mem_Ioc_two_pow_mul ⟨hgt, hkb⟩
      have hpos : 0 < 2 ^ i * dyadicA d c j := Nat.mul_pos (by positivity) (dyadicA_pos d c j)
      have hmem_end : 2 ^ (i + 1) * dyadicA d c j ∈
          Set.Ioc (2 ^ i * dyadicA d c j) (2 ^ (i + 1) * dyadicA d c j) :=
        ⟨by rw [two_pow_succ_mul]; omega, le_rfl⟩
      have hanti : dyadicQuot μ₁ A d c (2 ^ (i + 1) * dyadicA d c j) /
            ((2 ^ (i + 1) * dyadicA d c j : ℕ) : ℝ) ≤
          dyadicQuot μ₁ A d c k / (k : ℝ) :=
        antitoneOn_dyadicQuot_div_Ioc_dyadicA c hμ₁ hA_pos hd hj hi hki hmem_end hki.2
      rw [dyadicQuot_of_mem_Ioc_dyadicA μ₁ A hd hj hi hmem_end] at hanti
      have hrw : A ^ (i + 1) * dyadicQuot μ₁ A d c (dyadicA d c j) /
          ((2 ^ (i + 1) * dyadicA d c j : ℕ) : ℝ) =
          (A / 2) ^ (i + 1) * (dyadicQuot μ₁ A d c (dyadicA d c j) / (dyadicA d c j : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow]; ring
      have hpow_ge : 1 ≤ (A / 2) ^ (i + 1) := one_le_pow₀ (by linarith)
      have haj_nn : 0 ≤ dyadicQuot μ₁ A d c (dyadicA d c j) / (dyadicA d c j : ℝ) :=
        div_nonneg (dyadicQuot_pos hμ₁ hA_pos d c _).le (Nat.cast_nonneg _)
      exact (min_le_left _ _).trans ((le_mul_of_one_le_left haj_nn hpow_ge).trans
        (hrw.symm.trans_le hanti))
    · push Not at hkb
      have hanti : dyadicQuot μ₁ A d c (dyadicA d c (j + 1)) / (dyadicA d c (j + 1) : ℝ) ≤
          dyadicQuot μ₁ A d c k / (k : ℝ) :=
        antitoneOn_dyadicQuot_div_Icc_dyadicB d c hμ₁ hA_pos hj
          ⟨hkb.le, hk.2⟩ ⟨dyadicB_le_dyadicA_succ d c hj, le_rfl⟩ hk.2
      exact (min_le_right _ _).trans hanti

end

end Ultradifferentiable

end Papers.arxiv_2401_10933
