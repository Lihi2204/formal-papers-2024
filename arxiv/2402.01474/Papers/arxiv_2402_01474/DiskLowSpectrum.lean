module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Baur, Timo Weidl, "Eigenvalues of
   the magnetic Dirichlet Laplacian with constant magnetic field on disks in the strong field
   limit", arXiv:2402.01474, https://arxiv.org/abs/2402.01474v1, DOI:
   https://doi.org/10.1007/s13324-024-01008-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01474.BranchAsymptotics

/-!
# Disk Line Intersections, Branch Ordering, and Kummer Estimates (`arXiv:2402.01474v1`)

This module formalizes the explicit line intersections, lowest-branch ordering below `3 B`, and
uniform negative Kummer estimates from Matthias Baur and Timo Weidl, *"Eigenvalues of the
magnetic Dirichlet Laplacian with constant magnetic field on disks in the strong field limit"*,
`arXiv:2402.01474v1` (`sn-article.tex`,
`NOTICE`), under standard Lean axioms:

1. **Line intersections and lowest-branch ordering below `3 B`**:
   `magnetic_disk_lambda_explicit`, `diskBranch_one_eq_three_mul_iff`, `diskBranch_three_mul_lt`,
   `diskBranch_one_strictAnti_nonpos`, `diskBranch_one_at_threshold`,
   `diskBranch_one_le_three_mul`, and `diskBranch_lowest_lt_other`.
2. **Uniform negative Kummer estimate and strong-field branch excess bounds**:
   `kummer_M_delta_eps`, `kummerParamRoot_one_gt_neg_of_kummerM_neg`,
   `exists_kummerParamRoot_one_gt_neg`, `exists_diskBranch_one_div_le`,
   `exists_diskBranch_interval_excess_le`, and `exists_diskBranch_excess_le`.

## Source correspondence

Corresponds to `sn-article.tex` (`arXiv:2402.01474v1`):
* `\label{cor:magnetic_disk_lambda_explicit}`: `magnetic_disk_lambda_explicit`,
  `diskBranch_one_eq_three_mul_iff`, `diskBranch_three_mul_lt`,
  `diskBranch_one_strictAnti_nonpos`, `diskBranch_one_at_threshold`,
  `diskBranch_one_le_three_mul`, `diskBranch_lowest_lt_other`.
* `\label{lem:kummer_M_delta_eps}`, `\label{eq:polya_disk_proof_eventually}`:
  `kummer_M_delta_eps`, `kummerParamRoot_one_gt_neg_of_kummerM_neg`,
  `exists_kummerParamRoot_one_gt_neg`, `exists_diskBranch_one_div_le`,
  `exists_diskBranch_interval_excess_le`, `exists_diskBranch_excess_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01474

open Polynomial
open scoped Nat

/-! ### 1. Line intersections and lowest-branch ordering -/

/-- **Explicit line-intersection characterization**: for `1 ≤ m ≤ k`, `l : ℤ`, `0 < R`, `0 < B`,
`λ_{m, l}(B) = (l + |l| + 1 + 2 k) B` iff `B = 2 z_m(-k, |l| + 1) / R²`. -/
theorem magnetic_disk_lambda_explicit {R B : ℝ} {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (l : ℤ) (hR : 0 < R) (hB : 0 < B) :
    diskBranch R m l B = ((l : ℝ) + |(l : ℝ)| + 1 + 2 * (k : ℝ)) * B ↔
      B = 2 * Real.kummerPosRoot (-(k : ℝ)) (|(l : ℝ)| + 1) m / R ^ 2 := by
  have hk_lt : -(k : ℝ) < -((m : ℝ) - 1) := by
    have hmk' : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
    linarith
  have h1 : diskBranch R m l B = ((l : ℝ) + |(l : ℝ)| + 1 + 2 * (k : ℝ)) * B ↔
      Real.kummerParamRoot (|(l : ℝ)| + 1) m (B * R ^ 2 / 2) = -(k : ℝ) := by
    rw [diskBranch_def, mul_eq_mul_right_iff, or_iff_left hB.ne']
    constructor <;> intro h <;> linarith
  rw [h1, Real.kummerParamRoot_eq_iff_kummerPosRoot_eq hm hk_lt
    (by positivity) (by positivity)]
  have hR2 : R ^ 2 ≠ 0 := (sq_pos_of_pos hR).ne'
  constructor <;> intro h
  · rw [h]
    field_simp [hR2]
  · rw [h]
    field_simp [hR2]

/-- Explicit `3 B` crossing for `m = 1` and `l ≤ 0`: `λ_{1, l}(B) = 3 B ↔ B = 2 (|l| + 1) / R²`. -/
theorem diskBranch_one_eq_three_mul_iff {R B : ℝ} {l : ℤ} (hl : l ≤ 0)
    (hR : 0 < R) (hB : 0 < B) :
    diskBranch R 1 l B = 3 * B ↔ B = 2 * (|(l : ℝ)| + 1) / R ^ 2 := by
  have hl' : (l : ℝ) ≤ 0 := by exact_mod_cast hl
  have hcoef : ((l : ℝ) + |(l : ℝ)| + 1 + 2 * ((1 : ℕ) : ℝ)) * B = 3 * B := by
    rw [abs_of_nonpos hl']
    ring
  rw [← hcoef, magnetic_disk_lambda_explicit le_rfl le_rfl l hR hB, Nat.cast_one,
    Real.kummerPosRoot_neg_one (by positivity)]

/-- Every branch with `2 ≤ m` or `0 < l` lies strictly above `3 B` for all `0 < R` and `0 < B`. -/
theorem diskBranch_three_mul_lt {R B : ℝ} {m : ℕ} {l : ℤ} (hm : 1 ≤ m)
    (hml : 2 ≤ m ∨ 0 < l) (hR : 0 < R) (hB : 0 < B) :
    3 * B < diskBranch R m l B := by
  have hlow := eigenvalue_lower_bound_disk hm l hR hB
  have hthree : 3 ≤ (l : ℝ) + |(l : ℝ)| + 1 + 2 * ((m : ℝ) - 1) := by
    rcases hml with hm2 | hlpos
    · have hm2' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have habs : 0 ≤ (l : ℝ) + |(l : ℝ)| := by linarith [neg_abs_le (l : ℝ)]
      linarith
    · have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hlpos
      have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [abs_of_pos (by linarith)]
      linarith
  exact (lt_div_iff₀ hB).mp (hthree.trans_lt hlow)

/-- Strict angular ordering of `m = 1` branches for nonpositive `l`: if `l₂ < l₁ ≤ 0`, then
`λ_{1, l₁}(B) < λ_{1, l₂}(B)`. -/
theorem diskBranch_one_strictAnti_nonpos {R B : ℝ} {l₁ l₂ : ℤ}
    (hlt : l₂ < l₁) (hl₁ : l₁ ≤ 0) (hR : 0 < R) (hB : 0 < B) :
    diskBranch R 1 l₁ B < diskBranch R 1 l₂ B := by
  have hl₁' : (l₁ : ℝ) ≤ 0 := by exact_mod_cast hl₁
  have hl₂' : (l₂ : ℝ) < (l₁ : ℝ) := by exact_mod_cast hlt
  rw [diskBranch_def, diskBranch_def, abs_of_nonpos hl₁', abs_of_nonpos (hl₂'.le.trans hl₁')]
  have hroot := Real.kummerParamRoot_one_strictAnti_left
    (by linarith : 0 < -(l₁ : ℝ) + 1) (by linarith : -(l₁ : ℝ) + 1 < -(l₂ : ℝ) + 1)
    (by positivity : 0 < B * R ^ 2 / 2)
  exact mul_lt_mul_of_pos_right (by linarith) hB

/-- Explicit value `λ_{1, l}(B) = 3 B` at the threshold field `B = 2 (|l| + 1) / R²` (`l ≤ 0`). -/
theorem diskBranch_one_at_threshold {R : ℝ} {l : ℤ} (hl : l ≤ 0) (hR : 0 < R) :
    diskBranch R 1 l (2 * (|(l : ℝ)| + 1) / R ^ 2) = 3 * (2 * (|(l : ℝ)| + 1) / R ^ 2) := by
  exact (diskBranch_one_eq_three_mul_iff hl hR (by positivity)).mpr rfl

/-- For `1 ≤ n` and `B ≥ 2 n / R²`, the branch `λ_{1, -(n - 1)}(B)` satisfies `λ ≤ 3 B`. -/
theorem diskBranch_one_le_three_mul {R B : ℝ} {n : ℕ} (hn : 1 ≤ n) (hR : 0 < R)
    (hB : 2 * (n : ℝ) / R ^ 2 ≤ B) :
    diskBranch R 1 (-((n : ℤ) - 1)) B ≤ 3 * B := by
  have hl : -((n : ℤ) - 1) ≤ 0 := by omega
  have habs : |((-((n : ℤ) - 1) : ℤ) : ℝ)| + 1 = (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast
    rw [abs_of_nonpos (by linarith)]
    ring
  set B₀ : ℝ := 2 * (n : ℝ) / R ^ 2
  have hB₀_pos : 0 < B₀ := by
    dsimp only [B₀]
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hB_pos : 0 < B := hB₀_pos.trans_le hB
  have hanti := diskBranch_div_anti_field le_rfl (-((n : ℤ) - 1)) hR hB₀_pos hB
  have hthresh : diskBranch R 1 (-((n : ℤ) - 1)) B₀ = 3 * B₀ := by
    simpa only [B₀, habs] using diskBranch_one_at_threshold hl hR
  rw [hthresh, mul_div_cancel_right₀ _ hB₀_pos.ne'] at hanti
  exact (div_le_iff₀ hB_pos).mp hanti

/-- Lowest-branch separation: for `1 ≤ n`, `1 ≤ m`, `0 < R`, and `B ≥ 2 n / R²`, every branch
`(m, l)` outside `{1} × [-(n - 1), 0]` strictly exceeds `λ_{1, -(n - 1)}(B)`. -/
theorem diskBranch_lowest_lt_other {R B : ℝ} {n m : ℕ} {l : ℤ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hnot : ¬(m = 1 ∧ -((n : ℤ) - 1) ≤ l ∧ l ≤ 0))
    (hR : 0 < R) (hB : 2 * (n : ℝ) / R ^ 2 ≤ B) :
    diskBranch R 1 (-((n : ℤ) - 1)) B < diskBranch R m l B := by
  have hB_pos : 0 < B := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    exact (by positivity : 0 < 2 * (n : ℝ) / R ^ 2).trans_le hB
  have hle3 := diskBranch_one_le_three_mul hn hR hB
  by_cases hml : 2 ≤ m ∨ 0 < l
  · exact hle3.trans_lt (diskBranch_three_mul_lt hm hml hR hB_pos)
  · have hm1 : m = 1 := by omega
    have hl0 : l ≤ 0 := by omega
    have hlt : l < -((n : ℤ) - 1) := by omega
    rw [hm1]
    exact diskBranch_one_strictAnti_nonpos hlt (by omega) hR hB_pos

/-! ### 2. Uniform negative Kummer estimates and branch excess bounds -/

private lemma one_add_mul_le_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : (1 + (k : ℝ) * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) :=
      mul_le_mul_of_nonneg_right ih (by positivity)
    have h2 : 1 + ((k : ℝ) + 1) * x ≤ (1 + (k : ℝ) * x) * (1 + x) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg x]
    exact h2.trans h1

private lemma one_sub_mul_le_pow_of_le_one {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 1 - ((k : ℝ) + 1) * x ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg x]
    exact h2.trans h1

private lemma ascPochhammer_eval_le_add_pow {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (ascPochhammer ℝ n).eval b ≤ (b + n) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, pow_succ]
    have h1 : (ascPochhammer ℝ k).eval b ≤ (b + ((k + 1 : ℕ) : ℝ)) ^ k :=
      ih.trans (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k)
    exact mul_le_mul h1 (by push_cast; linarith) (by positivity) (by positivity)

private lemma eval_ascPochhammer_succ_left (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer ℝ n).eval (a + 1) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
  simp

private lemma ascPochhammer_eval_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; positivity

private lemma ascPochhammer_eval_mono {a a' : ℝ} (ha : 0 ≤ a) (hle : a ≤ a') (n : ℕ) :
    (ascPochhammer ℝ n).eval a ≤ (ascPochhammer ℝ n).eval a' := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity) (ascPochhammer_eval_nonneg (ha.trans hle) k)

private lemma ascPochhammer_eval_neg_delta_nonpos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    (ascPochhammer ℝ k).eval (-δ) ≤ 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [eval_ascPochhammer_succ_left j (-δ)]
  have hp : 0 < (ascPochhammer ℝ j).eval (-δ + 1) := ascPochhammer_pos j (-δ + 1) (by linarith)
  nlinarith

private lemma neg_ascPochhammer_eval_neg_delta_div_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (m : ℕ) :
    δ * (1 - δ) / ((m + 2 : ℕ) : ℝ) ^ 2 ≤
      -((ascPochhammer ℝ (m + 2)).eval (-δ) / ((m + 2)! : ℝ)) := by
  have hm2 : (m + 2 : ℕ) = (m + 1) + 1 := rfl
  rw [hm2, eval_ascPochhammer_succ_left (m + 1) (-δ), eval_ascPochhammer_succ_left m (-δ + 1)]
  have hpm : (m ! : ℝ) ≤ (ascPochhammer ℝ m).eval (-δ + 1 + 1) := by
    rw [← ascPochhammer_eval_one ℝ m]
    exact ascPochhammer_eval_mono zero_le_one (by linarith) m
  have hnum : δ * (1 - δ) * (m ! : ℝ) ≤
      -(-δ * ((-δ + 1) * (ascPochhammer ℝ m).eval (-δ + 1 + 1))) := by
    have hd : 0 < δ * (1 - δ) := mul_pos hδ0 (by linarith)
    have hrew : -(-δ * ((-δ + 1) * (ascPochhammer ℝ m).eval (-δ + 1 + 1))) =
        δ * (1 - δ) * (ascPochhammer ℝ m).eval (-δ + 1 + 1) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hpm hd.le
  have hfac : ((m + 2)! : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 * (m ! : ℝ) := by
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m, Nat.cast_mul, Nat.cast_mul]
    have hle : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hmf : 0 ≤ (m ! : ℝ) := by positivity
    calc
      ((m + 2 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * (m ! : ℝ)) =
          (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * (m ! : ℝ) := by ring
      _ ≤ ((m + 2 : ℕ) : ℝ) ^ 2 * (m ! : ℝ) := mul_le_mul_of_nonneg_right hle hmf
  have hmf_pos : 0 < (m ! : ℝ) := by positivity
  have hm2_pos : 0 < ((m + 2 : ℕ) : ℝ) ^ 2 := by positivity
  have hfac_pos : 0 < ((m + 2)! : ℝ) := by positivity
  calc
    δ * (1 - δ) / ((m + 2 : ℕ) : ℝ) ^ 2 =
        (δ * (1 - δ) * (m ! : ℝ)) / (((m + 2 : ℕ) : ℝ) ^ 2 * (m ! : ℝ)) := by
      field_simp [hmf_pos.ne', hm2_pos.ne']
    _ ≤ (δ * (1 - δ) * (m ! : ℝ)) / ((m + 2)! : ℝ) := by
      gcongr
    _ ≤ -(-δ * ((-δ + 1) * (ascPochhammer ℝ m).eval (-δ + 1 + 1))) / ((m + 2)! : ℝ) :=
      div_le_div_of_nonneg_right hnum hfac_pos.le
    _ = -((-δ * ((-δ + 1) * (ascPochhammer ℝ m).eval (-δ + 1 + 1))) / ((m + 2)! : ℝ)) :=
      neg_div _ _

/-- **Uniform negativity of `M(-δ, b, (1 + ε) b)` for large `b`**: for `0 < δ < 1` and `0 < ε`,
there exists `b₀ > 0` such that `M(-δ, b, (1 + ε) b) < 0` for all `b > b₀`. -/
theorem kummer_M_delta_eps {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) :
    ∃ b₀ > 0, ∀ b > b₀, Real.kummerM (-δ) b ((1 + ε) * b) < 0 := by
  have hd_pos : 0 < δ * (1 - δ) * ε ^ 3 := mul_pos (mul_pos hδ0 (by linarith)) (by positivity)
  obtain ⟨r, hr⟩ := exists_nat_gt (max 1 (36 / (δ * (1 - δ) * ε ^ 3)))
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) < (r : ℝ) := (le_max_left _ _).trans_lt hr
    exact_mod_cast this.le
  have hr_big : 36 / (δ * (1 - δ) * ε ^ 3) < (r : ℝ) := (le_max_right _ _).trans_lt hr
  set N : ℕ := 3 * r
  have hN2 : 2 ≤ N := by omega
  have hN0 : N ≠ 0 := by omega
  set b₀ : ℝ := 2 * (N : ℝ) ^ 2 + 1
  refine ⟨b₀, by positivity, fun b hb ↦ ?_⟩
  have hb_pos : 0 < b := (by positivity : 0 < b₀).trans hb
  have hsum := Real.hasSum_kummerM_of_pos (-δ) hb_pos ((1 + ε) * b)
  set f : ℕ → ℝ := fun k ↦
    (ascPochhammer ℝ k).eval (-δ) / ((ascPochhammer ℝ k).eval b * (k ! : ℝ)) * ((1 + ε) * b) ^ k
  set g : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = N then f N else 0
  have hg_sum : HasSum g (1 + f N) := by
    have h0 : HasSum (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
    have hN : HasSum (fun k : ℕ ↦ if k = N then f N else 0) (f N) := hasSum_ite_eq N (f N)
    refine (h0.add hN).congr_fun fun k ↦ ?_
    dsimp only [g]
    split_ifs <;> first | omega | ring
  have hfg_le : ∀ k : ℕ, f k ≤ g k := fun k ↦ by
    dsimp only [f, g]
    split_ifs with hk0 hkN
    · subst hk0
      simp
    · rw [hkN]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hnum := ascPochhammer_eval_neg_delta_nonpos hδ0 hδ1 hk1
      have hden : 0 < (ascPochhammer ℝ k).eval b * (k ! : ℝ) := by
        have := ascPochhammer_pos k b hb_pos
        positivity
      have hpow : 0 ≤ ((1 + ε) * b) ^ k := by positivity
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum hden.le) hpow
  have hM_le : Real.kummerM (-δ) b ((1 + ε) * b) ≤ 1 + f N := hasSum_le hfg_le hsum hg_sum
  suffices hfN : f N < -1 by linarith
  have hb_ratio : 1 / 2 ≤ b ^ N / (ascPochhammer ℝ N).eval b := by
    have hpoch_le := ascPochhammer_eval_le_add_pow hb_pos N
    have hpoch_pos := ascPochhammer_pos N b hb_pos
    have hdiv_ge : (b / (b + (N : ℝ))) ^ N ≤ b ^ N / (ascPochhammer ℝ N).eval b := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) hpoch_pos hpoch_le
    refine le_trans ?_ hdiv_ge
    have hx1 : (N : ℝ) / (b + (N : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hsub : b / (b + (N : ℝ)) = 1 - (N : ℝ) / (b + (N : ℝ)) := by
      field_simp [(by positivity : b + (N : ℝ) ≠ 0)]
      ring
    rw [hsub]
    have hbern := one_sub_mul_le_pow_of_le_one hx1 N
    have hsmall : (N : ℝ) * ((N : ℝ) / (b + (N : ℝ))) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      dsimp only [b₀] at hb
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    linarith
  obtain ⟨m, hmN⟩ : ∃ m : ℕ, N = m + 2 := ⟨N - 2, by omega⟩
  have hcoef_ge : δ * (1 - δ) / (N : ℝ) ^ 2 ≤
      -((ascPochhammer ℝ N).eval (-δ) / (N ! : ℝ)) := by
    rw [hmN]
    exact neg_ascPochhammer_eval_neg_delta_div_ge hδ0 hδ1 m
  have hpow_ge : (r : ℝ) ^ 3 * ε ^ 3 ≤ (1 + ε) ^ N := by
    have h1 : (r : ℝ) * ε ≤ (1 + ε) ^ r := by
      linarith [one_add_mul_le_pow_nonneg hε.le r]
    have h3 : ((r : ℝ) * ε) ^ 3 ≤ ((1 + ε) ^ r) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    dsimp only [N]
    rw [mul_comm 3 r, pow_mul]
    linarith [show ((r : ℝ) * ε) ^ 3 = (r : ℝ) ^ 3 * ε ^ 3 by ring]
  have hprod_gt : 2 < (1 / 2) * (δ * (1 - δ) / (N : ℝ) ^ 2) * (1 + ε) ^ N := by
    have hr_pos : 0 < (r : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hr1).bot_lt
    have hN_eq : (N : ℝ) ^ 2 = 9 * (r : ℝ) ^ 2 := by
      dsimp only [N]
      push_cast
      ring
    have h1 : 2 < (1 / 2) * (δ * (1 - δ) / (9 * (r : ℝ) ^ 2)) * ((r : ℝ) ^ 3 * ε ^ 3) := by
      have hsimp : (1 / 2 : ℝ) * (δ * (1 - δ) / (9 * (r : ℝ) ^ 2)) * ((r : ℝ) ^ 3 * ε ^ 3) =
          (r : ℝ) * (δ * (1 - δ) * ε ^ 3) / 18 := by
        field_simp [hr_pos.ne']
        ring
      rw [hsimp, lt_div_iff₀ (by norm_num : (0 : ℝ) < 18)]
      have h36 := (div_lt_iff₀ hd_pos).mp hr_big
      linarith
    rw [hN_eq]
    refine h1.trans_le ?_
    gcongr
  have hfN_eq : -f N =
      (-((ascPochhammer ℝ N).eval (-δ) / (N ! : ℝ))) *
        (b ^ N / (ascPochhammer ℝ N).eval b) * (1 + ε) ^ N := by
    dsimp only [f]
    rw [mul_pow]
    have hbN_ne : (ascPochhammer ℝ N).eval b ≠ 0 := (ascPochhammer_pos N b hb_pos).ne'
    have hNf_ne : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
    field_simp [hbN_ne, hNf_ne]
  have hneg_ge : (1 / 2) * (δ * (1 - δ) / (N : ℝ) ^ 2) * (1 + ε) ^ N ≤ -f N := by
    rw [hfN_eq, show (1 / 2 : ℝ) * (δ * (1 - δ) / (N : ℝ) ^ 2) * (1 + ε) ^ N =
      (δ * (1 - δ) / (N : ℝ) ^ 2) * (1 / 2) * (1 + ε) ^ N by ring]
    have hc_nonneg : 0 ≤ -((ascPochhammer ℝ N).eval (-δ) / (N ! : ℝ)) :=
      (by positivity : 0 ≤ δ * (1 - δ) / (N : ℝ) ^ 2).trans hcoef_ge
    have hmul1 : (δ * (1 - δ) / (N : ℝ) ^ 2) * (1 / 2) ≤
        (-((ascPochhammer ℝ N).eval (-δ) / (N ! : ℝ))) * (b ^ N / (ascPochhammer ℝ N).eval b) :=
      mul_le_mul hcoef_ge hb_ratio (by norm_num) hc_nonneg
    exact mul_le_mul_of_nonneg_right hmul1 (by positivity)
  linarith

/-- Lower bound `-δ < a₁(b, (1 + ε) b) < 0` whenever `M(-δ, b, (1 + ε) b) < 0` (`0 < δ, ε, b`). -/
theorem kummerParamRoot_one_gt_neg_of_kummerM_neg {δ ε b : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hb : 0 < b)
    (hneg : Real.kummerM (-δ) b ((1 + ε) * b) < 0) :
    -δ < Real.kummerParamRoot b 1 ((1 + ε) * b) ∧
      Real.kummerParamRoot b 1 ((1 + ε) * b) < 0 := by
  have hz : 0 < (1 + ε) * b := by positivity
  have hδ' : -δ < -(((1 : ℕ) : ℝ) - 1) := by simpa using hδ
  refine ⟨?_, Real.kummerParamRoot_neg le_rfl hb hz⟩
  have hlt_z : Real.kummerPosRoot (-δ) b 1 < (1 + ε) * b := by
    by_contra! hge
    rcases hge.eq_or_lt with heq | hgt
    · have h0 := Real.kummerM_kummerPosRoot (m := 1) le_rfl hδ' hb
      rw [← heq] at h0
      linarith
    · have hpos := Real.kummerM_pos_of_lt_kummerPosRoot_one (by linarith : -δ < 0) hb hz.le hgt
      linarith
  have hmono := Real.kummerParamRoot_strictMono_right le_rfl hb
    (Real.kummerPosRoot_pos le_rfl hδ' hb) hlt_z
  rwa [Real.kummerParamRoot_kummerPosRoot le_rfl hδ' hb] at hmono

/-- Eventual bound `-δ < a₁(b, (1 + ε) b) < 0` for `0 < δ < 1`, `0 < ε`, and `b > b₀`. -/
theorem exists_kummerParamRoot_one_gt_neg {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) :
    ∃ b₀ > 0, ∀ b > b₀,
      -δ < Real.kummerParamRoot b 1 ((1 + ε) * b) ∧
        Real.kummerParamRoot b 1 ((1 + ε) * b) < 0 := by
  obtain ⟨b₀, hb₀, hM⟩ := kummer_M_delta_eps hδ0 hδ1 hε
  exact ⟨b₀, hb₀, fun b hb ↦
    kummerParamRoot_one_gt_neg_of_kummerM_neg hδ0 hε (hb₀.trans hb) (hM b hb)⟩

/-- Normalized branch upper bound: for `0 < δ < 1` and `0 < ε`, there exists `b₀ > 0` such that
for all `0 < R`, `l ≤ 0` with `b₀ < |l| + 1`, and `B ≥ 2 (1 + ε)(|l| + 1) / R²`,
`λ_{1, l}(B) / B ≤ 1 + 2 δ`. -/
theorem exists_diskBranch_one_div_le {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) :
    ∃ b₀ > 0, ∀ {R B : ℝ} {l : ℤ}, 0 < R → l ≤ 0 → b₀ < |(l : ℝ)| + 1 →
      2 * (1 + ε) * (|(l : ℝ)| + 1) / R ^ 2 ≤ B →
      diskBranch R 1 l B / B ≤ 1 + 2 * δ := by
  obtain ⟨b₀, hb₀, ha⟩ := exists_kummerParamRoot_one_gt_neg hδ0 hδ1 hε
  refine ⟨b₀, hb₀, fun {R B l} hR hl hbl hB ↦ ?_⟩
  set b : ℝ := |(l : ℝ)| + 1
  have hb_pos : 0 < b := hb₀.trans hbl
  set B_b : ℝ := 2 * (1 + ε) * b / R ^ 2
  have hBb_pos : 0 < B_b := by
    dsimp only [B_b]
    positivity
  have hanti := diskBranch_div_anti_field le_rfl l hR hBb_pos hB
  refine hanti.trans ?_
  rw [diskBranch_div_field R 1 l hBb_pos.ne']
  have hl' : (l : ℝ) ≤ 0 := by exact_mod_cast hl
  have hz_eq : B_b * R ^ 2 / 2 = (1 + ε) * b := by
    dsimp only [B_b]
    field_simp [(sq_pos_of_pos hR).ne']
  rw [abs_of_nonpos hl', show (l : ℝ) + -(l : ℝ) = 0 by ring, zero_add]
  have hb_eq : -(l : ℝ) + 1 = b := by
    dsimp only [b]
    rw [abs_of_nonpos hl']
  rw [hb_eq, hz_eq]
  linarith [(ha b hbl).1]

/-- Radius-uniform interval excess bound on disks: for every `η > 0`, there exist `ε > 0` and
`N₀ ≥ 1` such that for all `R > 0`, `n ≥ N₀`, and
`B ∈ [2(1 + ε) n / R², 2(1 + ε)(n + 1) / R²]`, one has `B ≥ 2 n / R²` and
`λ_{1, -(n - 1)}(B) ≤ (1 / 2 + η) (4 π n / (π R²))`. -/
theorem exists_diskBranch_interval_excess_le {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {R B : ℝ} {n : ℕ}, 0 < R → N₀ ≤ n →
        2 * (1 + ε) * (n : ℝ) / R ^ 2 ≤ B →
        B ≤ 2 * (1 + ε) * ((n : ℝ) + 1) / R ^ 2 →
        2 * (n : ℝ) / R ^ 2 ≤ B ∧
          diskBranch R 1 (-((n : ℤ) - 1)) B ≤
            (1 / 2 + η) * (4 * Real.pi * (n : ℝ) / (Real.pi * R ^ 2)) := by
  set s : ℝ := min (1 / 2) (η / 3)
  have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
  have hs_half : s ≤ 1 / 2 := min_le_left _ _
  have hs_eta : s ≤ η / 3 := min_le_right _ _
  set δ : ℝ := s / 2
  set ε : ℝ := s / 2
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    dsimp only [δ]
    linarith
  have hε : 0 < ε := by positivity
  set q : ℝ := (1 + 2 * δ) * (1 + ε)
  have hq_pos : 0 < q := by positivity
  have hq_lt : q < 1 + 2 * η := by
    dsimp only [q, δ, ε]
    nlinarith
  obtain ⟨b₀, hb₀, hdiv⟩ := exists_diskBranch_one_div_le hδ0 hδ1 hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (max 1 b₀) (q / (1 + 2 * η - q)))
  have hN₀_1 : 1 ≤ N₀ := by
    have : (1 : ℝ) < (N₀ : ℝ) := ((le_max_left 1 b₀).trans (le_max_left _ _)).trans_lt hN₀
    exact_mod_cast this.le
  have hN₀_b₀ : b₀ < (N₀ : ℝ) := ((le_max_right 1 b₀).trans (le_max_left _ _)).trans_lt hN₀
  have hN₀_q : q / (1 + 2 * η - q) < (N₀ : ℝ) := (le_max_right _ _).trans_lt hN₀
  refine ⟨ε, hε, N₀, hN₀_1, fun {R B n} hR hn hB_lo hB_hi ↦ ?_⟩
  have hn1 : 1 ≤ n := hN₀_1.trans hn
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn1).bot_lt
  have h2n_le : 2 * (n : ℝ) / R ^ 2 ≤ B := by
    refine le_trans ?_ hB_lo
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg R)
  refine ⟨h2n_le, ?_⟩
  have hl : -((n : ℤ) - 1) ≤ 0 := by omega
  have habs : |((-((n : ℤ) - 1) : ℤ) : ℝ)| + 1 = (n : ℝ) := by
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    push_cast
    rw [abs_of_nonpos (by linarith)]
    ring
  have hbn : b₀ < |((-((n : ℤ) - 1) : ℤ) : ℝ)| + 1 := by
    rw [habs]
    exact hN₀_b₀.trans_le (by exact_mod_cast hn)
  have hB_pos : 0 < B := (by positivity : 0 < 2 * (n : ℝ) / R ^ 2).trans_le h2n_le
  have hd_le := hdiv (B := B) hR hl hbn (by rw [habs]; exact hB_lo)
  have hbr_le : diskBranch R 1 (-((n : ℤ) - 1)) B ≤ (1 + 2 * δ) * B :=
    (div_le_iff₀ hB_pos).mp hd_le
  have hq_step : q * (1 + 1 / (n : ℝ)) ≤ 1 + 2 * η := by
    have hN₀_pos : 0 < (N₀ : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hN₀_1).bot_lt
    have hinv_le : 1 / (n : ℝ) ≤ 1 / (N₀ : ℝ) :=
      one_div_le_one_div_of_le hN₀_pos (by exact_mod_cast hn)
    have hqN : q / (N₀ : ℝ) ≤ 1 + 2 * η - q := by
      have h1 := (div_lt_iff₀ (by linarith : 0 < 1 + 2 * η - q)).mp hN₀_q
      exact (div_le_iff₀ hN₀_pos).mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hinv_le hq_pos.le,
      show q * (1 / (N₀ : ℝ)) = q / (N₀ : ℝ) by ring]
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR
  calc
    diskBranch R 1 (-((n : ℤ) - 1)) B ≤
        (1 + 2 * δ) * (2 * (1 + ε) * ((n : ℝ) + 1) / R ^ 2) :=
      hbr_le.trans (mul_le_mul_of_nonneg_left hB_hi (by positivity))
    _ = q * (1 + 1 / (n : ℝ)) * (2 * (n : ℝ) / R ^ 2) := by
      dsimp only [q]
      field_simp [hn_pos.ne', hR2_pos.ne']
    _ ≤ (1 + 2 * η) * (2 * (n : ℝ) / R ^ 2) :=
      mul_le_mul_of_nonneg_right hq_step (by positivity)
    _ = (1 / 2 + η) * (4 * Real.pi * (n : ℝ) / (Real.pi * R ^ 2)) := by
      field_simp [Real.pi_ne_zero, hR2_pos.ne']
      ring

/-- Single-disk strong-field Pólya excess bound on branches: for any `0 < R` and `0 < η`, there
exists `B₀ > 0` such that for all `B ≥ B₀`, some `n ≥ 1` satisfies `B ≥ 2 n / R²` and
`λ_{1, -(n - 1)}(B) ≤ (1 / 2 + η) (4 π n / (π R²))`. -/
theorem exists_diskBranch_excess_le {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ∃ B₀ > 0, ∀ B ≥ B₀, ∃ n : ℕ, 1 ≤ n ∧
      2 * (n : ℝ) / R ^ 2 ≤ B ∧
      diskBranch R 1 (-((n : ℤ) - 1)) B ≤
        (1 / 2 + η) * (4 * Real.pi * (n : ℝ) / (Real.pi * R ^ 2)) := by
  obtain ⟨ε, hε, N₀, hN₀_1, hint⟩ := exists_diskBranch_interval_excess_le hη
  have hN₀_pos : 0 < (N₀ : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hN₀_1).bot_lt
  set B₀ : ℝ := 2 * (1 + ε) * (N₀ : ℝ) / R ^ 2
  have hB₀_pos : 0 < B₀ := by
    dsimp only [B₀]
    positivity
  refine ⟨B₀, hB₀_pos, fun B hB ↦ ?_⟩
  set x : ℝ := B * R ^ 2 / (2 * (1 + ε))
  have hx_ge : (N₀ : ℝ) ≤ x := by
    dsimp only [x]
    rw [le_div_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (sq_pos_of_pos hR)).mp hB
    linarith
  have hx_nonneg : 0 ≤ x := hN₀_pos.le.trans hx_ge
  set n : ℕ := ⌊x⌋₊
  have hn_N₀ : N₀ ≤ n := (Nat.le_floor_iff hx_nonneg).mpr hx_ge
  have hn_lo : (n : ℝ) ≤ x := Nat.floor_le hx_nonneg
  have hn_hi : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hB_lo : 2 * (1 + ε) * (n : ℝ) / R ^ 2 ≤ B := by
    rw [div_le_iff₀ (sq_pos_of_pos hR)]
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * (1 + ε))).mp hn_lo
    linarith
  have hB_hi : B ≤ 2 * (1 + ε) * ((n : ℝ) + 1) / R ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hR)]
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * (1 + ε))).mp hn_hi
    linarith
  obtain ⟨h2n, hexcess⟩ := hint hR hn_N₀ hB_lo hB_hi
  exact ⟨n, hN₀_1.trans hn_N₀, h2n, hexcess⟩

end Papers.arxiv_2402_01474

end
