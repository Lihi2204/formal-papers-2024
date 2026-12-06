module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Zhang, David M. Cerna, Cezary
   Kaliszyk, "Learning Rules Explaining Interactive Theorem Proving Tactic Prediction",
   arXiv:2411.01188, https://arxiv.org/abs/2411.01188. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2411_01188.ILPSemantics
public import Papers.arxiv_2411_01188.PreselectionReorder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Confusion Matrices, Class Imbalance, F-1 Score & Rule Optimization

This module formalizes the evaluation metrics and validation-based rule pruning procedure from
Sections 4.3, 4.4, and 5.1 (`main.tex:278-283, 304-328, 377-390`) of Zhang–Cerna–Kaliszyk,
*Learning Rules Explaining Interactive Theorem Proving Tactic Prediction* (`arXiv:2411.01188`).

## Main definitions

- `ConfusionCounts`, `evalInstance`, `evalDataset`: confusion-matrix counts (`TP`, `FP`, `FN`,
  `TN`) produced by comparing learned-rule acceptance against expected tactics over $k$-NN
  preselections (`main.tex:279-282`).
- `precision`, `recallScore`, `f1Score`: single-rule precision $\frac{TP}{TP + FP}$
  (`main.tex:325`), recall $\frac{TP}{TP + FN}$, and F-1 score $\frac{2TP}{2TP + FP + FN}$
  (`main.tex:307`).
- `pruneByThreshold`: validation precision-threshold pruning (`qualt`, `main.tex:321-327`).

## Main results

- `evalInstance_total`, `evalInstance_pos_le_one_of_nodup`,
  `evalDataset_pos_le_length_of_nodup`: confusion-matrix partition identity and the class-imbalance
  bound from `main.tex:308` (at most one expected tactic among 50 distinct preselected tactics).
- `f1Score_eq_harmonic_mean`, `f1Score_nonneg`, `f1Score_le_one`, `f1Score_strictMono_tp`,
  `f1Score_strictAnti_fp`, `f1Score_strictAnti_fn`: algebraic properties of the F-1 score.
- `f1Score_remove_gt_iff_mul` and `f1Score_remove_gt_iff_precision`: **exact rule-removal F-1
  improvement criterion** making precise `main.tex:309`: removing a rule with unique contributions
  $(\Delta_{TP}, \Delta_{FP})$ strictly increases overall $F_1$ if and only if
  $\mathrm{precision}(\Delta_{TP}, \Delta_{FP}) < F_1 / 2$ (equivalently
  $\Delta_{TP}(TP + FP + FN) < \Delta_{FP}\cdot TP$).
- `f1Score_remove_zero_tp_gt`: removing any pure-false-positive rule ($\Delta_{TP} = 0,
  \Delta_{FP} > 0$) strictly increases $F_1$ whenever $TP > 0$.
- `pruneByThreshold_subset_of_le`, `evalDataset_mono_of_accept_le`: monotonicity of threshold
  pruning explaining the high-`qualt` TP drop in Section 5.1 (`main.tex:388-389`).
- `pipeline_pruning_improves_f1_and_top1`: concrete end-to-end witness on the paper's
  `overlyGeneralReflRule` and `trivialRule` demonstrating simultaneous strict F-1 improvement and
  strict top-1 accuracy improvement under Algorithm 1.
-/

public section

universe u v

namespace Papers.arxiv_2411_01188

/-! ### Confusion Matrix & Class Imbalance (`main.tex:278-283, 308`) -/

/-- Confusion-matrix counts `(TP, FP, FN, TN)` for rule evaluation (`main.tex:279-282`). -/
@[ext]
structure ConfusionCounts : Type where
  /-- True positives: expected tactic accepted by learned rules. -/
  tp : ℕ
  /-- False positives: unexpected tactic accepted by learned rules. -/
  fp : ℕ
  /-- False negatives: expected tactic rejected by learned rules. -/
  fn : ℕ
  /-- True negatives: unexpected tactic rejected by learned rules. -/
  tn : ℕ
  deriving DecidableEq, Repr

/-- Zero confusion counts. -/
@[expose]
def ConfusionCounts.zero : ConfusionCounts := ⟨0, 0, 0, 0⟩

/-- Componentwise addition of confusion counts. -/
@[expose]
def ConfusionCounts.add (c₁ c₂ : ConfusionCounts) : ConfusionCounts where
  tp := c₁.tp + c₂.tp
  fp := c₁.fp + c₂.fp
  fn := c₁.fn + c₂.fn
  tn := c₁.tn + c₂.tn

/-- Total number of evaluated predictions `TP + FP + FN + TN`. -/
@[expose]
def ConfusionCounts.total (c : ConfusionCounts) : ℕ :=
  c.tp + c.fp + c.fn + c.tn

/-- Confusion counts produced by evaluating an acceptance predicate `accept` on a single
proof-state instance `(expected, preselected)` (`main.tex:278-282`). -/
@[expose]
def evalInstance {α : Type u} [DecidableEq α] (expected : α) (preselected : List α)
    (accept : α → Bool) : ConfusionCounts where
  tp := preselected.countP (fun c ↦ decide (c = expected) && accept c)
  fp := preselected.countP (fun c ↦ decide (c ≠ expected) && accept c)
  fn := preselected.countP (fun c ↦ decide (c = expected) && !accept c)
  tn := preselected.countP (fun c ↦ decide (c ≠ expected) && !accept c)

/-- Aggregate confusion counts over an evaluation dataset of `(proofState, expected, preselected)`
triples. -/
@[expose]
def evalDataset {σ : Type u} {α : Type v} [DecidableEq α] (accept : σ → α → Bool)
    (dataset : List (σ × α × List α)) : ConfusionCounts :=
  dataset.foldr (fun e acc ↦ (evalInstance e.2.1 e.2.2 (accept e.1)).add acc) ConfusionCounts.zero

/-- **Partition identity**: `TP + FP + FN + TN` on a single preselection equals its length. -/
theorem evalInstance_total {α : Type u} [DecidableEq α] (expected : α) (preselected : List α)
    (accept : α → Bool) :
    (evalInstance expected preselected accept).total = preselected.length := by
  unfold ConfusionCounts.total evalInstance
  dsimp only
  induction preselected with
  | nil => rfl
  | cons x rest ih =>
    by_cases h : x = expected
    · subst h
      have hne_self : (decide (x ≠ x)) = false := decide_eq_false (not_not.mpr rfl)
      cases hacc : accept x <;>
        simp only [List.countP_cons, decide_true, hne_self,
          hacc, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    · have hne : x ≠ expected := h
      cases hacc : accept x <;>
        simp only [List.countP_cons, decide_eq_false h, decide_eq_true hne,
          hacc, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- Number of actual positive entries (`TP + FN`) on a single instance equals the multiplicity of
`expected` in `preselected`. -/
theorem evalInstance_tp_add_fn {α : Type u} [DecidableEq α] (expected : α) (preselected : List α)
    (accept : α → Bool) :
    (evalInstance expected preselected accept).tp +
      (evalInstance expected preselected accept).fn =
    preselected.countP (fun c ↦ decide (c = expected)) := by
  unfold evalInstance
  dsimp only
  induction preselected with
  | nil => rfl
  | cons x rest ih =>
    by_cases h : x = expected
    · subst h
      cases hacc : accept x <;>
        simp only [List.countP_cons, decide_true, hacc, Bool.true_and, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega
    · cases hacc : accept x <;>
        simp only [List.countP_cons, decide_eq_false h, hacc, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] <;> omega

/-- **Single-instance class-imbalance bound (`main.tex:308`)**: if the preselected tactics are
pairwise distinct (`Nodup`, e.g., $tac_{1..50}$), at most one equals the expected tactic, so
`TP + FN ≤ 1` and `FP + TN ≥ preselected.length - 1`. -/
theorem evalInstance_pos_le_one_of_nodup {α : Type u} [DecidableEq α] (expected : α)
    {preselected : List α} (hnodup : preselected.Nodup) (accept : α → Bool) :
    (evalInstance expected preselected accept).tp +
      (evalInstance expected preselected accept).fn ≤ 1 := by
  rw [evalInstance_tp_add_fn]
  induction preselected with
  | nil => simp only [List.countP_nil, Nat.zero_le]
  | cons x rest ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hxnot, hrest⟩
    by_cases h : x = expected
    · subst h
      have hzero : rest.countP (fun c ↦ decide (c = x)) = 0 := by
        rw [List.countP_eq_zero]
        intro y hy
        simp only [decide_eq_true_eq]
        intro hyx
        exact hxnot (hyx ▸ hy)
      simp only [List.countP_cons, decide_true, ↓reduceIte, hzero, Nat.zero_add, le_refl]
    · simp only [List.countP_cons, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih hrest

/-- **Dataset-level class-imbalance bound (`main.tex:308`)**: over a dataset of $N$ proof states
each with `Nodup` preselections of length $m$ (e.g. $m = 50$), `TP + FN ≤ N` while total
evaluated predictions equal $m \cdot N$. -/
theorem evalDataset_imbalance_of_nodup {σ : Type u} {α : Type v} [DecidableEq α] (m : ℕ)
    (accept : σ → α → Bool) (dataset : List (σ × α × List α))
    (hNodup : ∀ e ∈ dataset, e.2.2.Nodup)
    (hLen : ∀ e ∈ dataset, e.2.2.length = m) :
    (evalDataset accept dataset).tp + (evalDataset accept dataset).fn ≤ dataset.length ∧
    (evalDataset accept dataset).total = m * dataset.length := by
  induction dataset with
  | nil =>
    simp only [evalDataset, List.foldr_nil, ConfusionCounts.zero, ConfusionCounts.total,
      List.length_nil, Nat.mul_zero, Nat.add_zero, le_refl, and_self]
  | cons e rest ih =>
    have hrest := ih (fun x hx ↦ hNodup x (List.mem_cons_of_mem e hx))
      (fun x hx ↦ hLen x (List.mem_cons_of_mem e hx))
    have hePos := evalInstance_pos_le_one_of_nodup e.2.1
      (hNodup e (List.mem_cons_self ..)) (accept e.1)
    have heTot : (evalInstance e.2.1 e.2.2 (accept e.1)).total = m := by
      rw [evalInstance_total, hLen e (List.mem_cons_self ..)]
    simp only [evalDataset, List.foldr_cons, ConfusionCounts.add, ConfusionCounts.total,
      List.length_cons] at hrest hePos heTot ⊢
    constructor
    · omega
    · have hmul : m * (rest.length + 1) = m + m * rest.length := by ring
      omega

/-! ### Precision, Recall & F-1 Score (`main.tex:307, 325`) -/

/-- Precision metric $\frac{TP}{TP + FP}$ (`main.tex:325`). -/
@[expose]
noncomputable def precision (tp fp : ℕ) : ℝ :=
  (tp : ℝ) / ((tp : ℝ) + (fp : ℝ))

/-- Definitional unfolding lemma for `precision`. -/
theorem precision_def (tp fp : ℕ) :
    precision tp fp = (tp : ℝ) / ((tp : ℝ) + (fp : ℝ)) := rfl

/-- Recall metric $\frac{TP}{TP + FN}$. -/
@[expose]
noncomputable def recallScore (tp fn : ℕ) : ℝ :=
  (tp : ℝ) / ((tp : ℝ) + (fn : ℝ))

/-- Definitional unfolding lemma for `recallScore`. -/
theorem recallScore_def (tp fn : ℕ) :
    recallScore tp fn = (tp : ℝ) / ((tp : ℝ) + (fn : ℝ)) := rfl

/-- F-1 score $\frac{2TP}{2TP + FP + FN}$ (`main.tex:307`). -/
@[expose]
noncomputable def f1Score (tp fp fn : ℕ) : ℝ :=
  (2 * (tp : ℝ)) / (2 * (tp : ℝ) + (fp : ℝ) + (fn : ℝ))

/-- Definitional unfolding lemma for `f1Score`. -/
theorem f1Score_def (tp fp fn : ℕ) :
    f1Score tp fp fn = (2 * (tp : ℝ)) / (2 * (tp : ℝ) + (fp : ℝ) + (fn : ℝ)) := rfl

/-- Precision is non-negative. -/
theorem precision_nonneg (tp fp : ℕ) : 0 ≤ precision tp fp :=
  div_nonneg (Nat.cast_nonneg tp) (by positivity)

/-- Precision is at most `1`. -/
theorem precision_le_one (tp fp : ℕ) : precision tp fp ≤ 1 := by
  unfold precision
  exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) fp]) (by positivity)

/-- Recall is non-negative. -/
theorem recallScore_nonneg (tp fn : ℕ) : 0 ≤ recallScore tp fn :=
  div_nonneg (Nat.cast_nonneg tp) (by positivity)

/-- Recall is at most `1`. -/
theorem recallScore_le_one (tp fn : ℕ) : recallScore tp fn ≤ 1 := by
  unfold recallScore
  exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) fn]) (by positivity)

/-- F-1 score is non-negative. -/
theorem f1Score_nonneg (tp fp fn : ℕ) : 0 ≤ f1Score tp fp fn :=
  div_nonneg (by positivity) (by positivity)

/-- F-1 score is at most `1`. -/
theorem f1Score_le_one (tp fp fn : ℕ) : f1Score tp fp fn ≤ 1 := by
  unfold f1Score
  exact div_le_one_of_le₀
    (by linarith [Nat.cast_nonneg (α := ℝ) fp, Nat.cast_nonneg (α := ℝ) fn]) (by positivity)

/-- **Harmonic-mean identity**: for `0 < tp`, the F-1 score equals the harmonic mean of precision
and recall, $F_1 = \frac{2 P R}{P + R}$. -/
theorem f1Score_eq_harmonic_mean {tp fp fn : ℕ} (htp : 0 < tp) :
    f1Score tp fp fn =
      2 * precision tp fp * recallScore tp fn / (precision tp fp + recallScore tp fn) := by
  unfold f1Score precision recallScore
  have htpR : (0 : ℝ) < (tp : ℝ) := Nat.cast_pos.mpr htp
  have hpf : (0 : ℝ) < (tp : ℝ) + (fp : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) fp]
  have hpn : (0 : ℝ) < (tp : ℝ) + (fn : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) fn]
  have hd : (0 : ℝ) < 2 * (tp : ℝ) + (fp : ℝ) + (fn : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) fp, Nat.cast_nonneg (α := ℝ) fn]
  have hsum : (tp : ℝ) / ((tp : ℝ) + (fp : ℝ)) + (tp : ℝ) / ((tp : ℝ) + (fn : ℝ)) ≠ 0 := by
    positivity
  field_simp
  ring

/-- F-1 score strictly decreases when `fp` increases (for `0 < tp`). -/
theorem f1Score_strictAnti_fp {tp fp₁ fp₂ fn : ℕ} (htp : 0 < tp) (hfp : fp₁ < fp₂) :
    f1Score tp fp₂ fn < f1Score tp fp₁ fn := by
  unfold f1Score
  have htpR : (0 : ℝ) < (tp : ℝ) := Nat.cast_pos.mpr htp
  have hfpR : (fp₁ : ℝ) < (fp₂ : ℝ) := Nat.cast_lt.mpr hfp
  have hd₁ : (0 : ℝ) < 2 * (tp : ℝ) + (fp₁ : ℝ) + (fn : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) fp₁, Nat.cast_nonneg (α := ℝ) fn]
  have hd₂ : (0 : ℝ) < 2 * (tp : ℝ) + (fp₂ : ℝ) + (fn : ℝ) := by linarith
  rw [div_lt_div_iff₀ hd₂ hd₁]
  nlinarith

/-- F-1 score strictly decreases when `fn` increases (for `0 < tp`). -/
theorem f1Score_strictAnti_fn {tp fp fn₁ fn₂ : ℕ} (htp : 0 < tp) (hfn : fn₁ < fn₂) :
    f1Score tp fp fn₂ < f1Score tp fp fn₁ := by
  unfold f1Score
  have htpR : (0 : ℝ) < (tp : ℝ) := Nat.cast_pos.mpr htp
  have hfnR : (fn₁ : ℝ) < (fn₂ : ℝ) := Nat.cast_lt.mpr hfn
  have hd₁ : (0 : ℝ) < 2 * (tp : ℝ) + (fp : ℝ) + (fn₁ : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) fp, Nat.cast_nonneg (α := ℝ) fn₁]
  have hd₂ : (0 : ℝ) < 2 * (tp : ℝ) + (fp : ℝ) + (fn₂ : ℝ) := by linarith
  rw [div_lt_div_iff₀ hd₂ hd₁]
  nlinarith

/-- F-1 score strictly increases when `tp` increases (when `0 < fp + fn`). -/
theorem f1Score_strictMono_tp {tp₁ tp₂ fp fn : ℕ} (htp : tp₁ < tp₂) (hpos : 0 < fp + fn) :
    f1Score tp₁ fp fn < f1Score tp₂ fp fn := by
  unfold f1Score
  have htpR : (tp₁ : ℝ) < (tp₂ : ℝ) := Nat.cast_lt.mpr htp
  have hfnR : (0 : ℝ) < (fp : ℝ) + (fn : ℝ) := by exact_mod_cast hpos
  have hd₁ : (0 : ℝ) < 2 * (tp₁ : ℝ) + (fp : ℝ) + (fn : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) tp₁]
  have hd₂ : (0 : ℝ) < 2 * (tp₂ : ℝ) + (fp : ℝ) + (fn : ℝ) := by linarith
  rw [div_lt_div_iff₀ hd₁ hd₂]
  nlinarith

/-! ### Exact Rule-Removal F-1 Improvement Criterion (`main.tex:309, 325-327`) -/

/-- **Exact algebraic rule-removal criterion (`main.tex:309`)**:
suppose removing an overly general rule from a rule set drops `dtp ≤ tp` unique true positives
(which become `dtp` new false negatives, preserving `tp + fn`) and drops `dfp ≤ fp` unique false
positives, while the post-removal denominator remains positive. Then removing the rule strictly
increases the overall F-1 score if and only if `dtp * (tp + fp + fn) < dfp * tp`. -/
theorem f1Score_remove_gt_iff_mul {tp fp fn dtp dfp : ℕ}
    (hdtp : dtp ≤ tp) (hdfp : dfp ≤ fp)
    (hd' : 0 < 2 * (tp - dtp) + (fp - dfp) + (fn + dtp)) :
    f1Score tp fp fn < f1Score (tp - dtp) (fp - dfp) (fn + dtp) ↔
      dtp * (tp + fp + fn) < dfp * tp := by
  unfold f1Score
  have hd : 0 < 2 * tp + fp + fn := by omega
  have hdR : (0 : ℝ) < 2 * (tp : ℝ) + (fp : ℝ) + (fn : ℝ) := by exact_mod_cast hd
  have hsub_tp : ((tp - dtp : ℕ) : ℝ) = (tp : ℝ) - (dtp : ℝ) := Nat.cast_sub hdtp
  have hsub_fp : ((fp - dfp : ℕ) : ℝ) = (fp : ℝ) - (dfp : ℝ) := Nat.cast_sub hdfp
  have hd'R : (0 : ℝ) <
      2 * ((tp - dtp : ℕ) : ℝ) + ((fp - dfp : ℕ) : ℝ) + ((fn + dtp : ℕ) : ℝ) := by
    exact_mod_cast hd'
  rw [div_lt_div_iff₀ hdR hd'R, hsub_tp, hsub_fp, Nat.cast_add]
  have hreal :
      2 * (tp : ℝ) * (2 * ((tp : ℝ) - (dtp : ℝ)) + ((fp : ℝ) - (dfp : ℝ)) +
        ((fn : ℝ) + (dtp : ℝ))) <
      2 * ((tp : ℝ) - (dtp : ℝ)) * (2 * (tp : ℝ) + (fp : ℝ) + (fn : ℝ)) ↔
      (dtp : ℝ) * ((tp : ℝ) + (fp : ℝ) + (fn : ℝ)) < (dfp : ℝ) * (tp : ℝ) := by
    constructor <;> intro h <;> nlinarith
  rw [hreal]
  exact_mod_cast Iff.rfl

/-- **Exact precision-threshold rule-removal criterion (`main.tex:309, 325-327`)**:
when a rule contributes `dtp + dfp > 0` unique predicted positives (with `dtp ≤ tp`, `dfp ≤ fp`,
and positive post-removal denominator), removing it strictly increases the overall F-1 score if
and only if its unique-contribution precision is strictly below `F₁ / 2`. -/
theorem f1Score_remove_gt_iff_precision {tp fp fn dtp dfp : ℕ}
    (hdtp : dtp ≤ tp) (hdfp : dfp ≤ fp) (hpos : 0 < dtp + dfp)
    (hd' : 0 < 2 * (tp - dtp) + (fp - dfp) + (fn + dtp)) :
    f1Score tp fp fn < f1Score (tp - dtp) (fp - dfp) (fn + dtp) ↔
      precision dtp dfp < f1Score tp fp fn / 2 := by
  rw [f1Score_remove_gt_iff_mul hdtp hdfp hd']
  unfold precision f1Score
  have hd : 0 < 2 * tp + fp + fn := by omega
  have hdR : (0 : ℝ) < 2 * (tp : ℝ) + (fp : ℝ) + (fn : ℝ) := by exact_mod_cast hd
  have hsumR : (0 : ℝ) < (dtp : ℝ) + (dfp : ℝ) := by exact_mod_cast hpos
  have hdiv2 : (2 * (tp : ℝ)) / (2 * (tp : ℝ) + (fp : ℝ) + (fn : ℝ)) / 2 =
      (tp : ℝ) / (2 * (tp : ℝ) + (fp : ℝ) + (fn : ℝ)) := by
    field_simp
  rw [hdiv2, div_lt_div_iff₀ hsumR hdR]
  have hreal :
      (dtp : ℝ) * ((tp : ℝ) + (fp : ℝ) + (fn : ℝ)) < (dfp : ℝ) * (tp : ℝ) ↔
      (dtp : ℝ) * (2 * (tp : ℝ) + (fp : ℝ) + (fn : ℝ)) < (tp : ℝ) * ((dtp : ℝ) + (dfp : ℝ)) := by
    constructor <;> intro h <;> nlinarith
  rw [← hreal]
  exact_mod_cast Iff.rfl

/-- **Pure false-positive removal (`main.tex:309, 381-387`)**: removing a rule that introduces
zero unique true positives (`dtp = 0`) and `dfp > 0` unique false positives strictly increases the
overall F-1 score whenever `tp > 0`. -/
theorem f1Score_remove_zero_tp_gt {tp fp fn dfp : ℕ}
    (htp : 0 < tp) (hdfp : 0 < dfp) (hle : dfp ≤ fp) :
    f1Score tp fp fn < f1Score tp (fp - dfp) fn := by
  have hd' : 0 < 2 * (tp - 0) + (fp - dfp) + (fn + 0) := by omega
  have h := (f1Score_remove_gt_iff_mul (Nat.zero_le tp) hle hd').mpr
    (by simp only [Nat.zero_mul]; exact Nat.mul_pos hdfp htp)
  simpa only [Nat.sub_zero, Nat.add_zero] using h

/-! ### Validation Threshold Pruning & Monotonicity (`main.tex:321-327, 388-389`) -/

/-- Precision-threshold pruning (`main.tex:321-327`): retains all rules whose validation precision
is at least `qualt`. -/
@[expose]
noncomputable def pruneByThreshold {ρ : Type u} (rules : List ρ) (valPrecision : ρ → ℝ)
    (qualt : ℝ) : List ρ :=
  rules.filter (fun r ↦ @decide (qualt ≤ valPrecision r) (Classical.propDecidable _))

/-- Definitional unfolding lemma for `pruneByThreshold`. -/
theorem pruneByThreshold_def {ρ : Type u} (rules : List ρ) (valPrecision : ρ → ℝ)
    (qualt : ℝ) :
    pruneByThreshold rules valPrecision qualt =
      rules.filter (fun r ↦ @decide (qualt ≤ valPrecision r) (Classical.propDecidable _)) := rfl

/-- Increasing the quality threshold `qualt` yields a subset of retained rules. -/
theorem pruneByThreshold_subset_of_le {ρ : Type u} (rules : List ρ) (valPrecision : ρ → ℝ)
    {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) {r : ρ} (hr : r ∈ pruneByThreshold rules valPrecision q₂) :
    r ∈ pruneByThreshold rules valPrecision q₁ := by
  unfold pruneByThreshold at hr ⊢
  simp only [List.mem_filter, decide_eq_true_eq] at hr ⊢
  exact ⟨hr.1, le_trans hq hr.2⟩

/-- Pointwise acceptance monotonicity on a single instance: if `accept₁` accepts a subset of the
tactics accepted by `accept₂`, then `TP` and `FP` decrease while `FN` and `TN` increase, and
`TP + FN` is invariant. -/
theorem evalInstance_mono_of_accept_le {α : Type u} [DecidableEq α] (expected : α)
    (preselected : List α) {accept₁ accept₂ : α → Bool}
    (hle : ∀ x, accept₁ x = true → accept₂ x = true) :
    (evalInstance expected preselected accept₁).tp ≤
      (evalInstance expected preselected accept₂).tp ∧
    (evalInstance expected preselected accept₁).fp ≤
      (evalInstance expected preselected accept₂).fp ∧
    (evalInstance expected preselected accept₂).fn ≤
      (evalInstance expected preselected accept₁).fn ∧
    (evalInstance expected preselected accept₂).tn ≤
      (evalInstance expected preselected accept₁).tn := by
  unfold evalInstance
  dsimp only
  induction preselected with
  | nil => simp only [List.countP_nil, le_refl, and_self]
  | cons x rest ih =>
    rcases ih with ⟨htp, hfp, hfn, htn⟩
    by_cases h : x = expected
    · subst h
      have hne_self : (decide (x ≠ x)) = false := decide_eq_false (not_not.mpr rfl)
      cases h1 : accept₁ x with
      | true =>
        have h2 : accept₂ x = true := hle x h1
        simp only [List.countP_cons, decide_true, hne_self,
          h1, h2, Bool.true_and, Bool.false_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        omega
      | false =>
        cases h2 : accept₂ x <;>
          simp only [List.countP_cons, decide_true, hne_self,
            h1, h2, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, ↓reduceIte] <;> omega
    · have hne : x ≠ expected := h
      cases h1 : accept₁ x with
      | true =>
        have h2 : accept₂ x = true := hle x h1
        simp only [List.countP_cons, decide_eq_false h, decide_eq_true hne,
          h1, h2, Bool.true_and, Bool.false_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        omega
      | false =>
        cases h2 : accept₂ x <;>
          simp only [List.countP_cons, decide_eq_false h, decide_eq_true hne,
            h1, h2, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, ↓reduceIte] <;> omega

/-- **Dataset-level pruning monotonicity (`main.tex:388-389`)**: tightening the acceptance
predicate (for instance, by raising `qualt` in `pruneByThreshold`) monotonically decreases `TP`
and `FP` while increasing `FN` and `TN`, preserving `TP + FN`. -/
theorem evalDataset_mono_of_accept_le {σ : Type u} {α : Type v} [DecidableEq α]
    (dataset : List (σ × α × List α)) {accept₁ accept₂ : σ → α → Bool}
    (hle : ∀ s x, accept₁ s x = true → accept₂ s x = true) :
    (evalDataset accept₁ dataset).tp ≤ (evalDataset accept₂ dataset).tp ∧
    (evalDataset accept₁ dataset).fp ≤ (evalDataset accept₂ dataset).fp ∧
    (evalDataset accept₂ dataset).fn ≤ (evalDataset accept₁ dataset).fn ∧
    (evalDataset accept₂ dataset).tn ≤ (evalDataset accept₁ dataset).tn ∧
    (evalDataset accept₁ dataset).tp + (evalDataset accept₁ dataset).fn =
      (evalDataset accept₂ dataset).tp + (evalDataset accept₂ dataset).fn := by
  induction dataset with
  | nil =>
    simp only [evalDataset, List.foldr_nil, ConfusionCounts.zero, le_refl, and_self]
  | cons e rest ih =>
    rcases ih with ⟨htp, hfp, hfn, htn, hpos⟩
    have he := evalInstance_mono_of_accept_le e.2.1 e.2.2 (hle e.1)
    have hePos :
        (evalInstance e.2.1 e.2.2 (accept₁ e.1)).tp +
          (evalInstance e.2.1 e.2.2 (accept₁ e.1)).fn =
        (evalInstance e.2.1 e.2.2 (accept₂ e.1)).tp +
          (evalInstance e.2.1 e.2.2 (accept₂ e.1)).fn := by
      rw [evalInstance_tp_add_fn, evalInstance_tp_add_fn]
    have hcons₁ : evalDataset accept₁ (e :: rest) =
        (evalInstance e.2.1 e.2.2 (accept₁ e.1)).add (evalDataset accept₁ rest) := rfl
    have hcons₂ : evalDataset accept₂ (e :: rest) =
        (evalInstance e.2.1 e.2.2 (accept₂ e.1)).add (evalDataset accept₂ rest) := rfl
    rw [hcons₁, hcons₂]
    simp only [ConfusionCounts.add]
    omega

/-! ### End-to-End Concrete Witness Connecting ILP Rules, Pruning, F-1 & Algorithm 1 -/

/-- **End-to-end concrete pipeline witness (`main.tex:285-327, 381-387`)**:
on the 2-state dataset `ds` consisting of `zeroEqOneProofState` (expected `"omega"`,
preselected `["reflexivity", "omega"]`) and `impEqReflProofState` (expected `"trivial"`,
preselected `["reflexivity", "trivial"]`):
1. Under the unpruned rule set `[overlyGeneralReflRule, trivialRule]`, the acceptance oracle
   agrees with `EntailsTactic` on every `(ps, tac)` pair, yielding `(TP=1, FP=2, FN=1, TN=0)`,
   `F₁ = 2/5`, and `topKHits 1 = 0`.
2. Computing single-rule validation precision on `ds` via `evalDataset` gives precision `0 < 0.18`
   for `overlyGeneralReflRule` and `1 ≥ 0.18` for `trivialRule`, so `pruneByThreshold` at
   `qualt = 0.18` removes `overlyGeneralReflRule` and retains `[trivialRule]`, yielding
   `(TP=1, FP=0, FN=1, TN=2)`, strictly higher `F₁ = 2/3 > 2/5`, and strictly higher top-1 hits
   (`1 > 0`) under Algorithm 1 (`preselectionReorder`). -/
theorem pipeline_pruning_improves_f1_and_top1 :
    let ds : List (ProofState × String × List String) :=
      [ (zeroEqOneProofState, "omega", ["reflexivity", "omega"]),
        (impEqReflProofState, "trivial", ["reflexivity", "trivial"]) ]
    let ruleAccept (r : TacticRule) (ps : ProofState) (tac : String) : Bool :=
      @decide (EntailsTactic [ps] tac [r] ps) (Classical.propDecidable _)
    let valPrecision (r : TacticRule) : ℝ :=
      let c := evalDataset (ruleAccept r) ds
      precision c.tp c.fp
    let rulesAfter := pruneByThreshold [overlyGeneralReflRule, trivialRule] valPrecision (0.18 : ℝ)
    let acceptBefore : ProofState → String → Bool := fun ps tac ↦
      if tac == "reflexivity" then true
      else if tac == "trivial" then ps == impEqReflProofState
      else false
    let acceptAfter : ProofState → String → Bool := fun ps tac ↦
      if tac == "trivial" then ps == impEqReflProofState else false
    let cBefore := evalDataset acceptBefore ds
    let cAfter := evalDataset acceptAfter ds
    valPrecision overlyGeneralReflRule = 0 ∧
    valPrecision trivialRule = 1 ∧
    rulesAfter = [trivialRule] ∧
    (∀ e ∈ ds, ∀ tac ∈ e.2.2,
      (acceptBefore e.1 tac = true ↔
        EntailsTactic [e.1] tac [overlyGeneralReflRule, trivialRule] e.1) ∧
      (acceptAfter e.1 tac = true ↔
        EntailsTactic [e.1] tac rulesAfter e.1)) ∧
    f1Score cBefore.tp cBefore.fp cBefore.fn < f1Score cAfter.tp cAfter.fp cAfter.fn ∧
    topKHits 1 (reorderDataset acceptBefore ds) < topKHits 1 (reorderDataset acceptAfter ds) := by
  intro ds ruleAccept valPrecision rulesAfter acceptBefore acceptAfter cBefore cAfter
  have hneqState : (zeroEqOneProofState == impEqReflProofState) = false :=
    beq_eq_false_iff_ne.mpr zeroEqOneProofState_ne_impEqReflProofState
  have hReflZero : ruleAccept overlyGeneralReflRule zeroEqOneProofState "reflexivity" = true := by
    simp only [ruleAccept, decide_eq_true_eq]
    exact overlyGeneralReflRule_matches_zeroEqOne
  have hReflImp : ruleAccept overlyGeneralReflRule impEqReflProofState "reflexivity" = true := by
    simp only [ruleAccept, decide_eq_true_eq]
    exact overlyGeneralReflRule_matches_impEqRefl
  have hReflOmega : ruleAccept overlyGeneralReflRule zeroEqOneProofState "omega" = false := by
    simp only [ruleAccept, decide_eq_false_iff_not]
    exact not_entailsTactic_of_forall_tactic_ne (fun r hr ↦ by
      simp only [List.mem_singleton] at hr; subst hr; decide)
  have hReflTriv : ruleAccept overlyGeneralReflRule impEqReflProofState "trivial" = false := by
    simp only [ruleAccept, decide_eq_false_iff_not]
    exact not_entailsTactic_of_forall_tactic_ne (fun r hr ↦ by
      simp only [List.mem_singleton] at hr; subst hr; decide)
  have hTrivZeroRefl : ruleAccept trivialRule zeroEqOneProofState "reflexivity" = false := by
    simp only [ruleAccept, decide_eq_false_iff_not]
    exact not_entailsTactic_of_forall_tactic_ne (fun r hr ↦ by
      simp only [List.mem_singleton] at hr; subst hr; decide)
  have hTrivZeroOmega : ruleAccept trivialRule zeroEqOneProofState "omega" = false := by
    simp only [ruleAccept, decide_eq_false_iff_not]
    exact not_entailsTactic_of_forall_tactic_ne (fun r hr ↦ by
      simp only [List.mem_singleton] at hr; subst hr; decide)
  have hTrivImpRefl : ruleAccept trivialRule impEqReflProofState "reflexivity" = false := by
    simp only [ruleAccept, decide_eq_false_iff_not]
    exact not_entailsTactic_of_forall_tactic_ne (fun r hr ↦ by
      simp only [List.mem_singleton] at hr; subst hr; decide)
  have hTrivImpTriv : ruleAccept trivialRule impEqReflProofState "trivial" = true := by
    simp only [ruleAccept, decide_eq_true_eq]
    exact trivialRule_matches_impEqRefl
  have hcRefl : evalDataset (ruleAccept overlyGeneralReflRule) ds = ⟨0, 2, 2, 0⟩ := by
    simp only [evalDataset, ds, evalInstance, ConfusionCounts.add, ConfusionCounts.zero,
      List.foldr_cons, List.foldr_nil, List.countP_cons, List.countP_nil,
      hReflZero, hReflOmega, hReflImp, hReflTriv]
    decide
  have hcTriv : evalDataset (ruleAccept trivialRule) ds = ⟨1, 0, 1, 2⟩ := by
    simp only [evalDataset, ds, evalInstance, ConfusionCounts.add, ConfusionCounts.zero,
      List.foldr_cons, List.foldr_nil, List.countP_cons, List.countP_nil,
      hTrivZeroRefl, hTrivZeroOmega, hTrivImpRefl, hTrivImpTriv]
    decide
  have hPrecRefl : valPrecision overlyGeneralReflRule = 0 := by
    change precision (evalDataset (ruleAccept overlyGeneralReflRule) ds).tp
        (evalDataset (ruleAccept overlyGeneralReflRule) ds).fp = 0
    rw [hcRefl]
    unfold precision
    norm_num
  have hPrecTriv : valPrecision trivialRule = 1 := by
    change precision (evalDataset (ruleAccept trivialRule) ds).tp
        (evalDataset (ruleAccept trivialRule) ds).fp = 1
    rw [hcTriv]
    unfold precision
    norm_num
  have hPrune : rulesAfter = [trivialRule] := by
    change pruneByThreshold [overlyGeneralReflRule, trivialRule] valPrecision (0.18 : ℝ) =
      [trivialRule]
    unfold pruneByThreshold
    have hlt : ¬ ((0.18 : ℝ) ≤ valPrecision overlyGeneralReflRule) := by
      rw [hPrecRefl]; norm_num
    have hge : (0.18 : ℝ) ≤ valPrecision trivialRule := by
      rw [hPrecTriv]; norm_num
    simp only [List.filter_cons, List.filter_nil, decide_eq_false hlt, decide_eq_true hge,
      Bool.false_eq_true, ↓reduceIte]
  have h1 : ∀ e ∈ ds, ∀ tac ∈ e.2.2,
      (acceptBefore e.1 tac = true ↔
        EntailsTactic [e.1] tac [overlyGeneralReflRule, trivialRule] e.1) ∧
      (acceptAfter e.1 tac = true ↔
        EntailsTactic [e.1] tac rulesAfter e.1) := by
    rw [hPrune]
    intro e he tac htac
    simp only [ds, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at htac
      rcases htac with rfl | rfl
      · constructor
        · refine ⟨fun _ ↦ entailsTactic_mono_rules (fun r hr ↦ ?_)
            overlyGeneralReflRule_matches_zeroEqOne, fun _ ↦ rfl⟩
          simp only [List.mem_singleton] at hr
          subst hr
          exact List.mem_cons_self ..
        · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h ?_⟩
          exact not_entailsTactic_of_forall_tactic_ne (fun r hr ↦ by
            simp only [List.mem_singleton] at hr; subst hr; decide)
      · constructor
        · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h ?_⟩
          exact not_entailsTactic_of_forall_tactic_ne (fun r hr ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> decide)
        · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h ?_⟩
          exact not_entailsTactic_of_forall_tactic_ne (fun r hr ↦ by
            simp only [List.mem_singleton] at hr; subst hr; decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at htac
      rcases htac with rfl | rfl
      · constructor
        · refine ⟨fun _ ↦ entailsTactic_mono_rules (fun r hr ↦ ?_)
            overlyGeneralReflRule_matches_impEqRefl, fun _ ↦ rfl⟩
          simp only [List.mem_singleton] at hr
          subst hr
          exact List.mem_cons_self ..
        · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h ?_⟩
          exact not_entailsTactic_of_forall_tactic_ne (fun r hr ↦ by
            simp only [List.mem_singleton] at hr; subst hr; decide)
      · constructor
        · have htr : acceptBefore impEqReflProofState "trivial" = true := by
            simp only [acceptBefore, beq_self_eq_true, ↓reduceIte]
            decide
          refine ⟨fun _ ↦ entailsTactic_mono_rules (fun r hr ↦ ?_)
            trivialRule_matches_impEqRefl, fun _ ↦ htr⟩
          simp only [List.mem_singleton] at hr
          subst hr
          exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · have htr : acceptAfter impEqReflProofState "trivial" = true := by
            simp only [acceptAfter, beq_self_eq_true, ↓reduceIte]
          exact ⟨fun _ ↦ trivialRule_matches_impEqRefl, fun _ ↦ htr⟩
  have hcB : cBefore = ⟨1, 2, 1, 0⟩ := by
    change evalDataset acceptBefore ds = ⟨1, 2, 1, 0⟩
    simp only [evalDataset, ds, evalInstance, acceptBefore, ConfusionCounts.add,
      ConfusionCounts.zero, List.foldr_cons, List.foldr_nil, List.countP_cons, List.countP_nil,
      beq_self_eq_true, hneqState, ↓reduceIte]
    decide
  have hcA : cAfter = ⟨1, 0, 1, 2⟩ := by
    change evalDataset acceptAfter ds = ⟨1, 0, 1, 2⟩
    simp only [evalDataset, ds, evalInstance, acceptAfter, ConfusionCounts.add,
      ConfusionCounts.zero, List.foldr_cons, List.foldr_nil, List.countP_cons, List.countP_nil,
      beq_self_eq_true, hneqState, ↓reduceIte]
    decide
  have hf1 : f1Score cBefore.tp cBefore.fp cBefore.fn < f1Score cAfter.tp cAfter.fp cAfter.fn := by
    rw [hcB, hcA]
    unfold f1Score
    norm_num
  have htop :
      topKHits 1 (reorderDataset acceptBefore ds) < topKHits 1 (reorderDataset acceptAfter ds) := by
    have hrt : ("reflexivity" == "trivial") = false := rfl
    have hot : ("omega" == "trivial") = false := rfl
    have hor : ("omega" == "reflexivity") = false := rfl
    have htr : ("trivial" == "reflexivity") = false := rfl
    have hB : reorderDataset acceptBefore ds =
        [ (zeroEqOneProofState, "omega", ["reflexivity", "omega"]),
          (impEqReflProofState, "trivial", ["reflexivity", "trivial"]) ] := by
      simp only [ds, reorderDataset_cons, reorderDataset_nil, preselectionReorder_eq_filter_append,
        acceptBefore, beq_self_eq_true, hot, hor, htr, List.filter_cons, List.filter_nil,
        List.nil_append, List.append_nil, List.cons_append, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte]
    have hA : reorderDataset acceptAfter ds =
        [ (zeroEqOneProofState, "omega", ["reflexivity", "omega"]),
          (impEqReflProofState, "trivial", ["trivial", "reflexivity"]) ] := by
      simp only [ds, reorderDataset_cons, reorderDataset_nil, preselectionReorder_eq_filter_append,
        acceptAfter, beq_self_eq_true, hrt, hot, List.filter_cons, List.filter_nil,
        List.nil_append, List.cons_append, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte]
    rw [hB, hA]
    simp only [topKHits_cons, topKHits_nil, inTopK_iff_mem_and_idxOf_lt]
    decide
  exact ⟨hPrecRefl, hPrecTriv, hPrune, h1, hf1, htop⟩

end Papers.arxiv_2411_01188
