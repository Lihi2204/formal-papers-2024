module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyan Qi, Rundong Li, Pinghui Wang, Yufang
   Sun, Rui Xing, "QSketch: An Efficient Sketch for Weighted Cardinality Estimation in Streams",
   arXiv:2406.19143, https://arxiv.org/abs/2406.19143. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19143.Defs

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2406_19143.QSketch
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# QSketch-Dyn: Online Estimation, Histogram Formula, and Theorem 4 Core (§4.3, Appendix A.3)

Formalization of QSketch-Dyn (§4.3), the register-change probability $q_R^{(t)}$, the histogram
identity for $q_R^{(t)}$, duplicate invariance, and the core induction of **Theorem 4**:
unbiasedness ($\mathbb{E}[\hat{C}^{(t)}_\Pi] = C^{(t)}_\Pi$) and the exact
`ENNReal` variance identity for all register counts $m \ge 1$ in `arXiv:2406.19143`.

Finite $L^2$ integrability, the real-valued variance formula for $m \ge 2$, the Appendix A.3
variance upper bound, sharpness at $m = 1$, and an unconditional product-space joint-hypothesis
witness are established in `Papers.arxiv_2406_19143.QSketchDynVariance`.

## Main definitions

* `Papers.arxiv_2406_19143.qsketchDynChangeProb`: state-change probability
  $q_R^{(t)} = 1 - \frac{1}{m} \sum_{j=1}^m e^{-w \cdot 2^{-(R[j]+1)}}$ (§4.3).
* `Papers.arxiv_2406_19143.registerHistogram`: tabular $T$ counting occurrences of register
  values in `[rMin, rMin + 2^b)` (§4.3, Algorithm 3).
* `Papers.arxiv_2406_19143.qsketchDynStepReg`, `Papers.arxiv_2406_19143.qsketchDynReg`,
  `Papers.arxiv_2406_19143.qsketchDynEst`: recursive register state $R^{(t)}$ and online
  weighted cardinality estimator $\hat{C}^{(t)}_\Pi$ (§4.3, eq. `eq:est_card`).

## Main results

* `qsketchDynChangeProb_eq_histogram`: exact histogram computation of $q_R^{(t)}$ (§4.3).
* `qsketchDynReg_eq_of_mem`, `qsketchDynEst_eq_of_mem`: duplicate invariance for repeated stream
  elements.
* `theorem4_expectation`: $\mathbb{E}[\hat{C}^{(t)}_\Pi] = C^{(t)}_\Pi$ for all $m \ge 1$
  (Theorem 4, Part 1).
* `integrable_qsketchDynEst`: integrability of $\hat{C}^{(t)}_\Pi$ for all $m \ge 1$.
* `theorem4_evariance`: exact `ENNReal` variance identity for all $m \ge 1$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_19143

/-! ### Deterministic QSketch-Dyn Dynamics and Histogram Identity (§4.3) -/

section Deterministic

variable {α : Type*}

/-- Conditional state-change probability
$q_R(w) = 1 - \frac{1}{m}\sum_{j=1}^m e^{-w \cdot 2^{-(R[j]+1)}}$
for a fresh element of weight $w$ against register state `R` (§4.3). -/
def qsketchDynChangeProb (m : ℕ) (w : ℝ) (R : Fin m → ℤ) : ℝ :=
  1 - (∑ j : Fin m, Real.exp (-w * (2 : ℝ) ^ (-(R j + 1)))) / (m : ℝ)

/-- Histogram tabular $T[k]$ counting how many registers equal `rMin + k` (§4.3, Algorithm 3). -/
def registerHistogram {m : ℕ} (rMin : ℤ) (b : ℕ) (R : Fin m → ℤ) (k : Fin (2 ^ b)) : ℕ :=
  (Finset.univ.filter (fun j : Fin m ↦ R j = rMin + (k.1 : ℤ))).card

/-- Average form of `qsketchDynChangeProb`:
$q_R(w) = \frac{1}{m} \sum_{j=1}^m (1 - e^{-w \cdot 2^{-(R[j]+1)}})$. -/
theorem qsketchDynChangeProb_eq_avg {m : ℕ} (hm : 0 < m) (w : ℝ) (R : Fin m → ℤ) :
    qsketchDynChangeProb m w R =
      (∑ j : Fin m, (1 - Real.exp (-w * (2 : ℝ) ^ (-(R j + 1))))) / (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  unfold qsketchDynChangeProb
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sub_div, div_self hm0]

/-- Single-register specialization of `qsketchDynChangeProb`. -/
theorem qsketchDynChangeProb_one (w : ℝ) (R : Fin 1 → ℤ) :
    qsketchDynChangeProb 1 w R = 1 - Real.exp (-w * (2 : ℝ) ^ (-(R 0 + 1))) := by
  rw [qsketchDynChangeProb_eq_avg zero_lt_one]
  simp

/-- `qsketchDynChangeProb m w R > 0` whenever `m > 0` and `w > 0`. -/
theorem qsketchDynChangeProb_pos {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w) (R : Fin m → ℤ) :
    0 < qsketchDynChangeProb m w R := by
  rw [qsketchDynChangeProb_eq_avg hm]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  refine div_pos (Finset.sum_pos (fun j _ ↦ ?_) hne) hm_pos
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(R j + 1)) := zpow_pos (by norm_num) _
  have hexp : Real.exp (-w * (2 : ℝ) ^ (-(R j + 1))) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  linarith

/-- `qsketchDynChangeProb m w R < 1` whenever `m > 0`. -/
theorem qsketchDynChangeProb_lt_one {m : ℕ} (hm : 0 < m) (w : ℝ) (R : Fin m → ℤ) :
    qsketchDynChangeProb m w R < 1 := by
  unfold qsketchDynChangeProb
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  have hsum : 0 < ∑ j : Fin m, Real.exp (-w * (2 : ℝ) ^ (-(R j + 1))) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hne
  have hdiv : 0 < (∑ j : Fin m, Real.exp (-w * (2 : ℝ) ^ (-(R j + 1)))) / (m : ℝ) :=
    div_pos hsum hm_pos
  linarith

/-- Exact histogram identity for $q_R^{(t)}$ (§4.3): when all register values lie in
`[rMin, rMin + 2^b)`, summing over registers equals summing over the $2^b$-entry tabular $T$. -/
theorem qsketchDynChangeProb_eq_histogram {m b : ℕ} (rMin : ℤ) (w : ℝ) {R : Fin m → ℤ}
    (hR : ∀ j : Fin m, rMin ≤ R j ∧ R j < rMin + (2 ^ b : ℕ)) :
    qsketchDynChangeProb m w R =
      1 - (∑ k : Fin (2 ^ b), (registerHistogram rMin b R k : ℝ) *
        Real.exp (-w * (2 : ℝ) ^ (-(rMin + (k.1 : ℤ) + 1)))) / (m : ℝ) := by
  unfold qsketchDynChangeProb
  congr 2
  let idx : Fin m → Fin (2 ^ b) := fun j ↦ ⟨(R j - rMin).toNat, by
    have h1 := (hR j).1
    have h2 := (hR j).2
    omega⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin (2 ^ b)))) (g := idx)
    (fun j _ ↦ Finset.mem_univ (idx j))
    (fun j ↦ Real.exp (-w * (2 : ℝ) ^ (-(R j + 1))))
  rw [← hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfilt : Finset.univ.filter (fun j : Fin m ↦ idx j = k) =
      Finset.univ.filter (fun j : Fin m ↦ R j = rMin + (k.1 : ℤ)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx, Fin.ext_iff]
    have h1 := (hR j).1
    omega
  rw [hfilt]
  have hcongr : ∀ j ∈ Finset.univ.filter (fun j : Fin m ↦ R j = rMin + (k.1 : ℤ)),
      Real.exp (-w * (2 : ℝ) ^ (-(R j + 1))) =
        Real.exp (-w * (2 : ℝ) ^ (-(rMin + (k.1 : ℤ) + 1))) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [hj]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, registerHistogram]

/-- One-step register update of QSketch-Dyn (`eq:update`, §4.3): updates only register `j`. -/
def qsketchDynStepReg {m : ℕ} (R : Fin m → ℤ) (j : Fin m) (y : ℤ) : Fin m → ℤ :=
  Function.update R j (max (R j) y)

/-- Evaluating `qsketchDynStepReg` at the updated register `j`. -/
@[simp]
theorem qsketchDynStepReg_self {m : ℕ} (R : Fin m → ℤ) (j : Fin m) (y : ℤ) :
    qsketchDynStepReg R j y j = max (R j) y := by
  simp [qsketchDynStepReg]

/-- Evaluating `qsketchDynStepReg` at any register `i ≠ j`. -/
@[simp]
theorem qsketchDynStepReg_of_ne {m : ℕ} (R : Fin m → ℤ) {i j : Fin m} (hij : i ≠ j) (y : ℤ) :
    qsketchDynStepReg R j y i = R i := by
  simp [qsketchDynStepReg, Function.update_of_ne hij]

/-- `qsketchDynStepReg R j y ≠ R` if and only if `R j < y`. -/
theorem qsketchDynStepReg_ne_iff {m : ℕ} (R : Fin m → ℤ) (j : Fin m) (y : ℤ) :
    qsketchDynStepReg R j y ≠ R ↔ R j < y := by
  unfold qsketchDynStepReg
  constructor
  · intro hne
    by_contra hle
    push Not at hle
    apply hne
    ext i
    by_cases hi : i = j
    · subst hi; simp [max_eq_left hle]
    · simp [Function.update_of_ne hi]
  · intro hlt heq
    have h1 : (Function.update R j (max (R j) y)) j = R j := congrFun heq j
    rw [Function.update_self, max_eq_right hlt.le] at h1
    omega

/-- QSketch-Dyn register state $R^{(t)}$ after `t` arrivals (§4.3). -/
def qsketchDynReg {m : ℕ} (stream : ℕ → α) (rMin : ℤ) (g : α → Fin m) (r : α → ℝ) :
    ℕ → Fin m → ℤ
  | 0 => fun _ ↦ rMin
  | t + 1 =>
      let x := stream t
      qsketchDynStepReg (qsketchDynReg stream rMin g r t) (g x) (quantize (r x))

/-- Initial register state of QSketch-Dyn at time `0`. -/
@[simp]
theorem qsketchDynReg_zero {m : ℕ} (stream : ℕ → α) (rMin : ℤ) (g : α → Fin m) (r : α → ℝ) :
    qsketchDynReg stream rMin g r 0 = fun _ ↦ rMin := by
  rfl

/-- One-step recurrence for `qsketchDynReg`. -/
@[simp]
theorem qsketchDynReg_succ {m : ℕ} (stream : ℕ → α) (rMin : ℤ) (g : α → Fin m) (r : α → ℝ)
    (t : ℕ) :
    qsketchDynReg stream rMin g r (t + 1) =
      qsketchDynStepReg (qsketchDynReg stream rMin g r t) (g (stream t))
        (quantize (r (stream t))) := by
  rfl

/-- QSketch-Dyn online weighted cardinality estimator $\hat{C}^{(t)}_\Pi$
(§4.3, eq. `eq:est_card`). -/
def qsketchDynEst {m : ℕ} (stream : ℕ → α) (w : α → ℝ) (rMin : ℤ) (g : α → Fin m) (r : α → ℝ) :
    ℕ → ℝ
  | 0 => 0
  | t + 1 =>
      let x := stream t
      let R := qsketchDynReg stream rMin g r t
      let R' := qsketchDynStepReg R (g x) (quantize (r x))
      qsketchDynEst stream w rMin g r t +
        if R' ≠ R then w x / qsketchDynChangeProb m (w x) R else 0

/-- Initial estimator value of QSketch-Dyn at time `0`. -/
@[simp]
theorem qsketchDynEst_zero {m : ℕ} (stream : ℕ → α) (w : α → ℝ) (rMin : ℤ) (g : α → Fin m)
    (r : α → ℝ) :
    qsketchDynEst stream w rMin g r 0 = 0 := by
  rfl

/-- One-step recurrence for `qsketchDynEst`. -/
theorem qsketchDynEst_succ {m : ℕ} (stream : ℕ → α) (w : α → ℝ) (rMin : ℤ) (g : α → Fin m)
    (r : α → ℝ) (t : ℕ) :
    qsketchDynEst stream w rMin g r (t + 1) =
      qsketchDynEst stream w rMin g r t +
        if qsketchDynStepReg (qsketchDynReg stream rMin g r t) (g (stream t))
            (quantize (r (stream t))) ≠ qsketchDynReg stream rMin g r t then
          w (stream t) / qsketchDynChangeProb m (w (stream t)) (qsketchDynReg stream rMin g r t)
        else 0 := by
  rfl

/-- Register values in QSketch-Dyn are at least `rMin`. -/
theorem le_qsketchDynReg {m : ℕ} (stream : ℕ → α) (rMin : ℤ) (g : α → Fin m) (r : α → ℝ)
    (t : ℕ) (j : Fin m) :
    rMin ≤ qsketchDynReg stream rMin g r t j := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    simp only [qsketchDynReg, qsketchDynStepReg]
    by_cases hj : j = g (stream t)
    · subst hj
      rw [Function.update_self]
      exact ih.trans (le_max_left _ _)
    · rw [Function.update_of_ne hj]
      exact ih

/-- Register values in QSketch-Dyn are nondecreasing over time. -/
theorem qsketchDynReg_mono {m : ℕ} (stream : ℕ → α) (rMin : ℤ) (g : α → Fin m) (r : α → ℝ)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (j : Fin m) :
    qsketchDynReg stream rMin g r t₁ j ≤ qsketchDynReg stream rMin g r t₂ j := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    simp only [qsketchDynReg, qsketchDynStepReg]
    by_cases hj : j = g (stream k)
    · subst hj
      rw [Function.update_self]
      exact ih.trans (le_max_left _ _)
    · rw [Function.update_of_ne hj]
      exact ih

/-- Closed-form characterization of register `j` at time `t` in QSketch-Dyn:
if no distinct element in $N_\Pi^{(t)}$ hashes to `j`, it remains `rMin`; otherwise it equals
$\max(r_{\min}, \max_{x \in N_\Pi^{(t)}, g(x) = j} \mathrm{quantize}(r(x)))$. -/
theorem qsketchDynReg_eq_max_sup' [DecidableEq α] {m : ℕ} (stream : ℕ → α) (rMin : ℤ)
    (g : α → Fin m) (r : α → ℝ) (t : ℕ) (j : Fin m) :
    let S := (distinctElements stream t).filter (fun x ↦ g x = j)
    qsketchDynReg stream rMin g r t j =
      if hS : S.Nonempty then max rMin (S.sup' hS (fun x ↦ quantize (r x))) else rMin := by
  induction t with
  | zero =>
    simp [qsketchDynReg]
  | succ t ih =>
    dsimp only
    let S_prev := (distinctElements stream t).filter (fun x ↦ g x = j)
    let S_curr := (distinctElements stream (t + 1)).filter (fun x ↦ g x = j)
    change qsketchDynStepReg (qsketchDynReg stream rMin g r t) (g (stream t))
      (quantize (r (stream t))) j =
      if hS : S_curr.Nonempty then max rMin (S_curr.sup' hS (fun x ↦ quantize (r x))) else rMin
    by_cases hj : j = g (stream t)
    · have hS_curr : S_curr = insert (stream t) S_prev := by
        simp only [S_curr, S_prev, distinctElements_succ, Finset.filter_insert, hj.symm, ite_true]
      have hne_curr : S_curr.Nonempty := ⟨stream t, hS_curr ▸ Finset.mem_insert_self _ _⟩
      rw [dite_eq_left hne_curr]
      simp only [qsketchDynStepReg, hj, Function.update_self]
      rw [← hj, ih]
      by_cases hne_prev : S_prev.Nonempty
      · rw [dite_eq_left hne_prev]
        have hsup : S_curr.sup' hne_curr (fun x ↦ quantize (r x)) =
            max (quantize (r (stream t))) (S_prev.sup' hne_prev (fun x ↦ quantize (r x))) := by
          simp_rw [hS_curr]
          exact Finset.sup'_insert hne_prev (fun x ↦ quantize (r x))
        rw [hsup]
        dsimp only [S_prev]
        omega
      · rw [dite_eq_right hne_prev]
        have hempty : S_prev = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne_prev
        have hsing : S_curr = {stream t} := by rw [hS_curr, hempty]; rfl
        simp [hsing]
    · have hS_eq : S_curr = S_prev := by
        have hneq : g (stream t) ≠ j := fun h ↦ hj h.symm
        simp only [S_curr, S_prev, distinctElements_succ, Finset.filter_insert, hneq, ite_false]
      simp only [qsketchDynStepReg, Function.update_of_ne hj, ih]
      simp_rw [hS_eq]
      rfl

/-- Duplicate invariance of QSketch-Dyn registers: if `stream t` has already appeared before
time `t`, then `R^{(t+1)} = R^{(t)}`. -/
theorem qsketchDynReg_eq_of_mem [DecidableEq α] {m : ℕ} (stream : ℕ → α) (rMin : ℤ)
    (g : α → Fin m) (r : α → ℝ) {t : ℕ} (hmem : stream t ∈ distinctElements stream t) :
    qsketchDynReg stream rMin g r (t + 1) = qsketchDynReg stream rMin g r t := by
  have hle : quantize (r (stream t)) ≤ qsketchDynReg stream rMin g r t (g (stream t)) := by
    rw [qsketchDynReg_eq_max_sup']
    let S := (distinctElements stream t).filter (fun x ↦ g x = g (stream t))
    have hmemS : stream t ∈ S := Finset.mem_filter.mpr ⟨hmem, rfl⟩
    have hne : S.Nonempty := ⟨stream t, hmemS⟩
    rw [dite_eq_left hne]
    exact le_max_of_le_right (Finset.le_sup' (fun x ↦ quantize (r x)) hmemS)
  by_contra hne
  have hlt := (qsketchDynStepReg_ne_iff _ _ _).mp hne
  omega

/-- Duplicate invariance of the QSketch-Dyn estimator: repeated arrivals do not change
$\hat{C}^{(t)}_\Pi$ (§4.3). -/
theorem qsketchDynEst_eq_of_mem [DecidableEq α] {m : ℕ} (stream : ℕ → α) (w : α → ℝ) (rMin : ℤ)
    (g : α → Fin m) (r : α → ℝ) {t : ℕ} (hmem : stream t ∈ distinctElements stream t) :
    qsketchDynEst stream w rMin g r (t + 1) = qsketchDynEst stream w rMin g r t := by
  have hreg := qsketchDynReg_eq_of_mem stream rMin g r hmem
  simp only [qsketchDynEst]
  change qsketchDynEst stream w rMin g r t +
      (if qsketchDynReg stream rMin g r (t + 1) ≠ qsketchDynReg stream rMin g r t then _ else 0) = _
  rw [hreg, ite_eq_right (not_not.mpr rfl), add_zero]

/-- The QSketch-Dyn estimator is always nonnegative for positive weights and `m > 0`. -/
theorem qsketchDynEst_nonneg [DecidableEq α] {m : ℕ} (hm : 0 < m) (stream : ℕ → α) {w : α → ℝ}
    (rMin : ℤ) (g : α → Fin m) (r : α → ℝ) {t : ℕ}
    (hw : ∀ x ∈ distinctElements stream t, 0 < w x) :
    0 ≤ qsketchDynEst stream w rMin g r t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    have hw_prev : ∀ x ∈ distinctElements stream t, 0 < w x :=
      fun x hx ↦ hw x (distinctElements_mono stream (Nat.le_succ t) hx)
    have hwx : 0 < w (stream t) :=
      hw (stream t) (mem_distinctElements.mpr ⟨t, Nat.lt_succ_self t, rfl⟩)
    simp only [qsketchDynEst]
    refine add_nonneg (ih hw_prev) ?_
    split_ifs
    · exact div_nonneg hwx.le (qsketchDynChangeProb_pos hm hwx _).le
    · exact le_rfl

end Deterministic

/-! ### Factorization, Measurability, and One-Step Fubini Recurrences -/

section OneStep

variable {α : Type*}

private def qsketchDynStateOfRestrict [DecidableEq α] {m : ℕ} (stream : ℕ → α) (w : α → ℝ)
    (rMin : ℤ) (t : ℕ) : (k : ℕ) → k ≤ t →
    (distinctElements stream t → Fin m × ℝ) → (Fin m → ℤ) × ℝ
  | 0, _, _ => (fun _ ↦ rMin, 0)
  | k + 1, hk, u =>
      let prev := qsketchDynStateOfRestrict stream w rMin t k (Nat.le_of_succ_le hk) u
      let xmem : stream k ∈ distinctElements stream t := mem_distinctElements.mpr ⟨k, hk, rfl⟩
      let gx := (u ⟨stream k, xmem⟩).1
      let rx := (u ⟨stream k, xmem⟩).2
      let R' := qsketchDynStepReg prev.1 gx (quantize rx)
      (R', prev.2 + if R' ≠ prev.1 then w (stream k) / qsketchDynChangeProb m (w (stream k)) prev.1
        else 0)

private lemma qsketchDynStateOfRestrict_eq [DecidableEq α] {m : ℕ} (stream : ℕ → α) (w : α → ℝ)
    (rMin : ℤ) (g : α → Fin m) (r : α → ℝ) (t : ℕ) (k : ℕ) (hk : k ≤ t) :
    qsketchDynStateOfRestrict stream w rMin t k hk (fun x ↦ (g x.1, r x.1)) =
      (qsketchDynReg stream rMin g r k, qsketchDynEst stream w rMin g r k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [qsketchDynStateOfRestrict, ih (Nat.le_of_succ_le hk), qsketchDynReg, qsketchDynEst]

private lemma measurable_qsketchDynStep {m : ℕ} (w : ℝ) :
    Measurable (fun p : ((Fin m → ℤ) × ℝ) × (Fin m × ℝ) ↦
      let R' := qsketchDynStepReg p.1.1 p.2.1 (quantize p.2.2)
      (R', p.1.2 + if R' ≠ p.1.1 then w / qsketchDynChangeProb m w p.1.1 else 0)) := by
  have hmeas_q : Measurable (fun p : ((Fin m → ℤ) × ℝ) × (Fin m × ℝ) ↦ quantize p.2.2) :=
    measurable_quantize.comp (measurable_snd.comp measurable_snd)
  have hmeas_R' : Measurable (fun p : ((Fin m → ℤ) × ℝ) × (Fin m × ℝ) ↦
      qsketchDynStepReg p.1.1 p.2.1 (quantize p.2.2)) := by
    have htriple : Measurable (fun p : ((Fin m → ℤ) × ℝ) × (Fin m × ℝ) ↦
        ((p.1.1, p.2.1), quantize p.2.2)) :=
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        hmeas_q
    exact (measurable_of_countable (fun q : ((Fin m → ℤ) × Fin m) × ℤ ↦
      qsketchDynStepReg q.1.1 q.1.2 q.2)).comp htriple
  refine hmeas_R'.prodMk ?_
  have hmeas_cond : MeasurableSet {p : ((Fin m → ℤ) × ℝ) × (Fin m × ℝ) |
      qsketchDynStepReg p.1.1 p.2.1 (quantize p.2.2) ≠ p.1.1} := by
    have hpair : Measurable (fun p : ((Fin m → ℤ) × ℝ) × (Fin m × ℝ) ↦
        (qsketchDynStepReg p.1.1 p.2.1 (quantize p.2.2), p.1.1)) :=
      hmeas_R'.prodMk (measurable_fst.comp measurable_fst)
    exact (MeasurableSet.of_discrete
      (s := {q : (Fin m → ℤ) × (Fin m → ℤ) | q.1 ≠ q.2})).preimage hpair
  have hmeas_val : Measurable (fun p : ((Fin m → ℤ) × ℝ) × (Fin m × ℝ) ↦
      w / qsketchDynChangeProb m w p.1.1) :=
    (measurable_of_countable (fun R : Fin m → ℤ ↦ w / qsketchDynChangeProb m w R)).comp
      (measurable_fst.comp measurable_fst)
  exact (measurable_snd.comp measurable_fst).add
    (Measurable.ite hmeas_cond hmeas_val measurable_const)

private lemma measurable_qsketchDynStateOfRestrict [DecidableEq α] {m : ℕ} (stream : ℕ → α)
    (w : α → ℝ) (rMin : ℤ) (t : ℕ) (k : ℕ) (hk : k ≤ t) :
    Measurable (qsketchDynStateOfRestrict (m := m) stream w rMin t k hk) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    have hcur : Measurable (fun u : distinctElements stream t → Fin m × ℝ ↦
        u ⟨stream k, mem_distinctElements.mpr ⟨k, hk, rfl⟩⟩) := measurable_pi_apply _
    exact (measurable_qsketchDynStep (m := m) (w (stream k))).comp (hprev.prodMk hcur)

/-- Joint `AEMeasurable` property of `(R^{(k)}, \hat{C}^{(k)}_\Pi)` for any `k ≤ t`. -/
theorem aemeasurable_qsketchDynState [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (stream : ℕ → α) (w : α → ℝ) (rMin : ℤ)
    {g : α → Ω → Fin m} {r : α → Ω → ℝ} {t k : ℕ} (hk : k ≤ t)
    (hmeas : ∀ x ∈ distinctElements stream t, AEMeasurable (fun ω ↦ (g x ω, r x ω)) P) :
    AEMeasurable
      (fun ω ↦ (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k,
        qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k)) P := by
  have hpi : AEMeasurable (fun ω (x : distinctElements stream t) ↦ (g x.1 ω, r x.1 ω)) P :=
    AEMeasurable.of_eval fun x ↦ hmeas x.1 x.2
  have hcomp :=
    (measurable_qsketchDynStateOfRestrict (m := m) stream w rMin t k hk).comp_aemeasurable hpi
  have heq : (qsketchDynStateOfRestrict (m := m) stream w rMin t k hk ∘
      fun ω (x : distinctElements stream t) ↦ (g x.1 ω, r x.1 ω)) =
      fun ω ↦ (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k,
        qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k) := by
    funext ω
    exact qsketchDynStateOfRestrict_eq stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) t k hk
  rwa [heq] at hcomp

/-- One-step indicator probability against `μ_U = uniformOn univ × expMeasure w` (§4.3). -/
private lemma lintegral_indicator_one_step {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w)
    (R : Fin m → ℤ) :
    ∫⁻ u : Fin m × ℝ,
      ENNReal.ofReal (if qsketchDynStepReg R u.1 (quantize u.2) ≠ R then 1 else 0)
        ∂((uniformOn (Set.univ : Set (Fin m))).prod (expMeasure w)) =
      ENNReal.ofReal (qsketchDynChangeProb m w R) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hprob_e : IsProbabilityMeasure (expMeasure w) := isProbabilityMeasure_expMeasure hw
  have hprob_u : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin m))) := by
    rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    exact TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
  have hmeas_ind : Measurable (fun u : Fin m × ℝ ↦
      ENNReal.ofReal (if qsketchDynStepReg R u.1 (quantize u.2) ≠ R then 1 else 0)) := by
    have hcond : MeasurableSet {u : Fin m × ℝ | qsketchDynStepReg R u.1 (quantize u.2) ≠ R} := by
      have hpair : Measurable (fun u : Fin m × ℝ ↦ (u.1, quantize u.2)) :=
        measurable_fst.prodMk (measurable_quantize.comp measurable_snd)
      exact (MeasurableSet.of_discrete
        (s := {q : Fin m × ℤ | qsketchDynStepReg R q.1 q.2 ≠ R})).preimage hpair
    exact (Measurable.ite hcond measurable_const measurable_const).ennreal_ofReal
  rw [lintegral_prod _ hmeas_ind.aemeasurable]
  have hinner : ∀ j : Fin m,
      ∫⁻ x : ℝ, ENNReal.ofReal (if qsketchDynStepReg R j (quantize x) ≠ R then 1 else 0)
        ∂expMeasure w =
      ENNReal.ofReal (1 - Real.exp (-w * (2 : ℝ) ^ (-(R j + 1)))) := by
    intro j
    have hset_eq : (fun x : ℝ ↦
        ENNReal.ofReal (if qsketchDynStepReg R j (quantize x) ≠ R then 1 else 0)) =
        Set.indicator {x : ℝ | R j < quantize x} 1 := by
      ext x
      simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, qsketchDynStepReg_ne_iff]
      by_cases h : R j < quantize x <;> simp [h]
    rw [hset_eq]
    have hmeas_s : MeasurableSet {x : ℝ | R j < quantize x} :=
      (MeasurableSet.of_discrete (s := {z : ℤ | R j < z})).preimage measurable_quantize
    rw [lintegral_indicator_one hmeas_s]
    have hgt := qsketch_register_gt_prob (Ω := ℝ) (P := expMeasure w) (X := id) hw
      (HasLaw.id) (R j)
    have hfin : expMeasure w {x : ℝ | R j < quantize x} ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin]
    exact congrArg ENNReal.ofReal hgt
  simp_rw [hinner]
  rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Measure.uniformOfFinset, lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [← Finset.mul_sum, Finset.card_univ, Fintype.card_fin]
  have hnonneg : ∀ j : Fin m, 0 ≤ 1 - Real.exp (-w * (2 : ℝ) ^ (-(R j + 1))) := by
    intro j
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(R j + 1)) := zpow_pos (by norm_num) _
    have hexp : Real.exp (-w * (2 : ℝ) ^ (-(R j + 1))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hnonneg j),
    qsketchDynChangeProb_eq_avg hm, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg m)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hm), ENNReal.ofReal_natCast]

private lemma lintegral_delta_one_step {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w) (R : Fin m → ℤ) :
    ∫⁻ u : Fin m × ℝ,
      ENNReal.ofReal (if qsketchDynStepReg R u.1 (quantize u.2) ≠ R then
        w / qsketchDynChangeProb m w R else 0)
        ∂((uniformOn (Set.univ : Set (Fin m))).prod (expMeasure w)) =
      ENNReal.ofReal w := by
  have hq : 0 < qsketchDynChangeProb m w R := qsketchDynChangeProb_pos hm hw R
  have hmul : (fun u : Fin m × ℝ ↦
      ENNReal.ofReal (if qsketchDynStepReg R u.1 (quantize u.2) ≠ R then
        w / qsketchDynChangeProb m w R else 0)) =
      fun u : Fin m × ℝ ↦
        ENNReal.ofReal (w / qsketchDynChangeProb m w R) *
          ENNReal.ofReal (if qsketchDynStepReg R u.1 (quantize u.2) ≠ R then 1 else 0) := by
    ext u
    by_cases h : qsketchDynStepReg R u.1 (quantize u.2) ≠ R <;> simp [h]
  rw [hmul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator_one_step hm hw R, ← ENNReal.ofReal_mul (div_nonneg hw.le hq.le),
    div_mul_cancel₀ w hq.ne']

private lemma lintegral_delta_sq_one_step {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w)
    (R : Fin m → ℤ) :
    ∫⁻ u : Fin m × ℝ,
      ENNReal.ofReal ((if qsketchDynStepReg R u.1 (quantize u.2) ≠ R then
        w / qsketchDynChangeProb m w R else 0) ^ 2)
        ∂((uniformOn (Set.univ : Set (Fin m))).prod (expMeasure w)) =
      ENNReal.ofReal (w ^ 2 / qsketchDynChangeProb m w R) := by
  have hq : 0 < qsketchDynChangeProb m w R := qsketchDynChangeProb_pos hm hw R
  have hmul : (fun u : Fin m × ℝ ↦
      ENNReal.ofReal ((if qsketchDynStepReg R u.1 (quantize u.2) ≠ R then
        w / qsketchDynChangeProb m w R else 0) ^ 2)) =
      fun u : Fin m × ℝ ↦
        ENNReal.ofReal ((w / qsketchDynChangeProb m w R) ^ 2) *
          ENNReal.ofReal (if qsketchDynStepReg R u.1 (quantize u.2) ≠ R then 1 else 0) := by
    ext u
    by_cases h : qsketchDynStepReg R u.1 (quantize u.2) ≠ R <;> simp [h]
  rw [hmul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator_one_step hm hw R, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  field_simp [hq.ne']

private lemma evariance_add_sq_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) :
    evariance X P + ENNReal.ofReal ((∫ ω, X ω ∂P) ^ 2) =
      ∫⁻ ω, ENNReal.ofReal ((X ω) ^ 2) ∂P := by
  by_cases hmem : MemLp X 2 P
  · rw [← ofReal_variance hmem, ← ENNReal.ofReal_add (variance_nonneg X P) (sq_nonneg _),
      variance_eq_sub hmem, sub_add_cancel]
    have hsq : Integrable (fun ω ↦ (X ω) ^ 2) P := hmem.integrable_sq
    exact ofReal_integral_eq_lintegral_ofReal hsq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  · have htop : evariance X P = ⊤ := evariance_eq_top hX.aestronglyMeasurable hmem
    rw [htop, top_add]
    have hnot_sq : ¬ Integrable (fun ω ↦ (X ω) ^ 2) P := by
      intro hsq
      exact hmem ((memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr hsq)
    have hmeas_sq : AEStronglyMeasurable (fun ω ↦ (X ω) ^ 2) P :=
      hX.aestronglyMeasurable.pow 2
    have hnot_fin : ¬ HasFiniteIntegral (fun ω ↦ (X ω) ^ 2) P :=
      fun hfin ↦ hnot_sq ⟨hmeas_sq, hfin⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)] at hnot_fin
    exact (top_unique (le_of_not_gt hnot_fin)).symm

private lemma indepFun_state_fresh [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ}
    (stream : ℕ → α) (w : α → ℝ) (rMin : ℤ)
    {g : α → Ω → Fin m} {r : α → Ω → ℝ} {t k : ℕ} (hk : k < t)
    (hfresh : stream k ∉ distinctElements stream k)
    (hindep : iIndepFun (fun (x : distinctElements stream t) ω ↦ (g x.1 ω, r x.1 ω)) P)
    (hmeas : ∀ x ∈ distinctElements stream t, AEMeasurable (fun ω ↦ (g x ω, r x ω)) P) :
    IndepFun
      (fun ω ↦ (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k,
        qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k))
      (fun ω ↦ (g (stream k) ω, r (stream k) ω)) P := by
  let S : Finset (distinctElements stream t) :=
    Finset.univ.filter (fun x ↦ x.1 ∈ distinctElements stream k)
  let T : Finset (distinctElements stream t) :=
    Finset.univ.filter (fun x ↦ x.1 = stream k)
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hxS hxT
    exact hfresh (hxT ▸ hxS)
  have hmeas_sub : ∀ x : distinctElements stream t,
      AEMeasurable (fun ω ↦ (g x.1 ω, r x.1 ω)) P :=
    fun x ↦ hmeas x.1 x.2
  have hind := hindep.indepFun_finset₀ S T hST hmeas_sub
  have hsub_k : distinctElements stream k ⊆ distinctElements stream t :=
    distinctElements_mono stream hk.le
  have hmemS : ∀ x : distinctElements stream k,
      (⟨x.1, hsub_k x.2⟩ : distinctElements stream t) ∈ S :=
    fun x ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
  have hmemT : (⟨stream k, mem_distinctElements.mpr ⟨k, hk, rfl⟩⟩ :
      distinctElements stream t) ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  let fL : (S → Fin m × ℝ) → (Fin m → ℤ) × ℝ :=
    fun u ↦ qsketchDynStateOfRestrict stream w rMin k k le_rfl
      (fun x ↦ u ⟨⟨x.1, hsub_k x.2⟩, hmemS x⟩)
  let fR : (T → Fin m × ℝ) → Fin m × ℝ :=
    fun u ↦ u ⟨⟨stream k, mem_distinctElements.mpr ⟨k, hk, rfl⟩⟩, hmemT⟩
  have hfL : Measurable fL :=
    (measurable_qsketchDynStateOfRestrict stream w rMin k k le_rfl).comp
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have hfR : Measurable fR := measurable_pi_apply _
  have hcomp := hind.comp hfL hfR
  have heqL : (fL ∘ fun ω (i : S) ↦ (g i.1.1 ω, r i.1.1 ω)) =
      fun ω ↦ (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k,
        qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k) := by
    funext ω
    exact qsketchDynStateOfRestrict_eq stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k k le_rfl
  have heqR : (fR ∘ fun ω (i : T) ↦ (g i.1.1 ω, r i.1.1 ω)) =
      fun ω ↦ (g (stream k) ω, r (stream k) ω) := rfl
  rwa [heqL, heqR] at hcomp

end OneStep

/-! ### Theorem 4: Expectation and Exact `evariance` for All `m ≥ 1` (§4.3, Appendix A.3) -/

section Theorem4Core

variable {α : Type*}

/-- Core induction proving both unbiasedness and the exact `ENNReal` variance formula
for QSketch-Dyn for all `m ≥ 1` (`\label{theorem4}`, §4.3 & Appendix A.3). -/
private lemma theorem4_core [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    (stream : ℕ → α) {w : α → ℝ} (rMin : ℤ)
    {g : α → Ω → Fin m} {r : α → Ω → ℝ} {t : ℕ}
    (hw : ∀ x ∈ distinctElements stream t, 0 < w x)
    (hindep : iIndepFun (fun (x : distinctElements stream t) ω ↦ (g x.1 ω, r x.1 ω)) P)
    (hlaw : ∀ x ∈ distinctElements stream t,
      HasLaw (fun ω ↦ (g x ω, r x ω))
        ((uniformOn (Set.univ : Set (Fin m))).prod (expMeasure (w x))) P) :
    ∀ k ≤ t,
      let C_hat := fun ω ↦ qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k
      Integrable C_hat P ∧
      (∫ ω, C_hat ω ∂P = weightedCardinality stream w k) ∧
      evariance C_hat P =
        ∑ i ∈ firstTimestamps stream k,
          ENNReal.ofReal ((w (stream i)) ^ 2) *
            ∫⁻ ω, ENNReal.ofReal
              ((1 - qsketchDynChangeProb m (w (stream i))
                  (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i)) /
                qsketchDynChangeProb m (w (stream i))
                  (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i)) ∂P := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hmeas_all : ∀ x ∈ distinctElements stream t, AEMeasurable (fun ω ↦ (g x ω, r x ω)) P :=
    fun x hx ↦ (hlaw x hx).aemeasurable
  intro k
  induction k with
  | zero =>
    intro _
    dsimp only
    have hzero : (fun ω : Ω ↦ qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) 0) =
        (0 : Ω → ℝ) := rfl
    rw [hzero]
    refine ⟨integrable_zero _ _ _, by simp, by simp⟩
  | succ k ih =>
    intro hk
    have hk_le : k ≤ t := Nat.le_of_succ_le hk
    obtain ⟨hint_k, hmean_k, hevar_k⟩ := ih hk_le
    dsimp only at hint_k hmean_k hevar_k ⊢
    by_cases hmem : stream k ∈ distinctElements stream k
    · have heq : (fun ω ↦ qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) (k + 1)) =
          fun ω ↦ qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k := by
        ext ω
        exact qsketchDynEst_eq_of_mem stream w rMin _ _ hmem
      rw [heq, weightedCardinality_succ_of_mem w hmem, firstTimestamps_succ_of_mem hmem]
      exact ⟨hint_k, hmean_k, hevar_k⟩
    · have hx_mem : stream k ∈ distinctElements stream t :=
        mem_distinctElements.mpr ⟨k, hk, rfl⟩
      have hwx : 0 < w (stream k) := hw (stream k) hx_mem
      have hprob_e : IsProbabilityMeasure (expMeasure (w (stream k))) :=
        isProbabilityMeasure_expMeasure hwx
      have hprob_u : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin m))) := by
        rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
        exact TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
      let Z : Ω → (Fin m → ℤ) × ℝ := fun ω ↦
        (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k,
          qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k)
      let U : Ω → Fin m × ℝ := fun ω ↦ (g (stream k) ω, r (stream k) ω)
      have hZ_meas : AEMeasurable Z P :=
        aemeasurable_qsketchDynState stream w rMin hk_le hmeas_all
      have hU_law : HasLaw U ((uniformOn (Set.univ : Set (Fin m))).prod
          (expMeasure (w (stream k)))) P := hlaw (stream k) hx_mem
      have hZU_indep : IndepFun Z U P :=
        indepFun_state_fresh stream w rMin hk hmem hindep hmeas_all
      have hmap_prod : P.map (fun ω ↦ (Z ω, U ω)) = (P.map Z).prod (P.map U) :=
        (indepFun_iff_map_prod_eq_prod_map_map hZ_meas hU_law.aemeasurable).mp hZU_indep
      have hprob_Z : IsProbabilityMeasure (P.map Z) :=
        (Measure.isProbabilityMeasure_map_iff hZ_meas).mpr inferInstance
      let μ_U := (uniformOn (Set.univ : Set (Fin m))).prod (expMeasure (w (stream k)))
      have hPU : P.map U = μ_U := hU_law.map_eq
      let Δ : (Fin m → ℤ) → Fin m × ℝ → ℝ := fun R u ↦
        if qsketchDynStepReg R u.1 (quantize u.2) ≠ R then
          w (stream k) / qsketchDynChangeProb m (w (stream k)) R
        else 0
      have hΔ_nonneg : ∀ R u, 0 ≤ Δ R u := by
        intro R u; dsimp only [Δ]
        split_ifs
        · exact div_nonneg hwx.le (qsketchDynChangeProb_pos hm hwx R).le
        · exact le_rfl
      have hC_k_nonneg : ∀ ω, 0 ≤ (Z ω).2 := fun ω ↦
        qsketchDynEst_nonneg hm stream rMin _ _
          (fun x hx ↦ hw x (distinctElements_mono stream hk_le hx))
      have hC_succ :
          (fun ω ↦ qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) (k + 1)) =
          fun ω ↦ (Z ω).2 + Δ (Z ω).1 (U ω) := rfl
      have hmeas_Δ : Measurable (fun p : ((Fin m → ℤ) × ℝ) × (Fin m × ℝ) ↦ Δ p.1.1 p.2) := by
        have hstep := measurable_qsketchDynStep (m := m) (w (stream k))
        have hsub : (fun p : ((Fin m → ℤ) × ℝ) × (Fin m × ℝ) ↦ Δ p.1.1 p.2) =
            fun p ↦ (p.1.2 + Δ p.1.1 p.2) - p.1.2 := by
          ext p; ring
        rw [hsub]
        exact (measurable_snd.comp hstep).sub (measurable_snd.comp measurable_fst)
      have hmeas_C_succ : AEMeasurable
          (fun ω ↦ qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) (k + 1)) P :=
        measurable_snd.comp_aemeasurable (aemeasurable_qsketchDynState stream w rMin hk hmeas_all)
      -- Step 1: First moment via lintegral_prod
      have hlint_Δ :
          ∫⁻ ω, ENNReal.ofReal (Δ (Z ω).1 (U ω)) ∂P = ENNReal.ofReal (w (stream k)) := by
        have h1 : ∫⁻ ω, ENNReal.ofReal (Δ (Z ω).1 (U ω)) ∂P =
            ∫⁻ p, ENNReal.ofReal (Δ p.1.1 p.2) ∂(P.map (fun ω ↦ (Z ω, U ω))) := by
          rw [lintegral_map' (hmeas_Δ.ennreal_ofReal).aemeasurable
            (hZ_meas.prodMk hU_law.aemeasurable)]
        rw [h1, hmap_prod, hPU, lintegral_prod _ (hmeas_Δ.ennreal_ofReal).aemeasurable]
        have hstep_Δ : ∀ z : (Fin m → ℤ) × ℝ,
            ∫⁻ u, ENNReal.ofReal (Δ z.1 u) ∂μ_U = ENNReal.ofReal (w (stream k)) :=
          fun z ↦ lintegral_delta_one_step hm hwx z.1
        simp_rw [hstep_Δ]
        rw [lintegral_const, measure_univ, mul_one]
      have hlint_succ : ∫⁻ ω, ENNReal.ofReal ((Z ω).2 + Δ (Z ω).1 (U ω)) ∂P =
          ENNReal.ofReal (weightedCardinality stream w (k + 1)) := by
        have hadd : (fun ω ↦ ENNReal.ofReal ((Z ω).2 + Δ (Z ω).1 (U ω))) =
            fun ω ↦ ENNReal.ofReal (Z ω).2 + ENNReal.ofReal (Δ (Z ω).1 (U ω)) := by
          ext ω; exact ENNReal.ofReal_add (hC_k_nonneg ω) (hΔ_nonneg _ _)
        have hmeas_Z2 : AEMeasurable (fun ω ↦ ENNReal.ofReal (Z ω).2) P :=
          (measurable_snd.comp_aemeasurable hZ_meas).ennreal_ofReal
        rw [hadd, lintegral_add_left' hmeas_Z2, hlint_Δ]
        have hlint_k : ∫⁻ ω, ENNReal.ofReal (Z ω).2 ∂P =
            ENNReal.ofReal (weightedCardinality stream w k) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_k
            (Filter.Eventually.of_forall hC_k_nonneg), hmean_k]
        have hCk_nn : 0 ≤ weightedCardinality stream w k := by
          rw [weightedCardinality_eq_sum]
          exact Finset.sum_nonneg fun x hx ↦ (hw x (distinctElements_mono stream hk_le hx)).le
        rw [hlint_k, weightedCardinality_succ_of_notMem w hmem, ENNReal.ofReal_add hCk_nn hwx.le]
      have hint_succ : Integrable
          (fun ω ↦ qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) (k + 1)) P := by
        refine ⟨hmeas_C_succ.aestronglyMeasurable, ?_⟩
        rw [hC_succ, hasFiniteIntegral_iff_ofReal
          (Filter.Eventually.of_forall fun ω ↦ add_nonneg (hC_k_nonneg ω) (hΔ_nonneg _ _)),
          hlint_succ]
        exact ENNReal.ofReal_lt_top
      have hmean_succ :
          ∫ ω, qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) (k + 1) ∂P =
          weightedCardinality stream w (k + 1) := by
        have hC_nn : 0 ≤ weightedCardinality stream w (k + 1) := by
          rw [weightedCardinality_eq_sum]
          exact Finset.sum_nonneg fun x hx ↦ (hw x (distinctElements_mono stream hk hx)).le
        have hsucc_nn : ∀ ω,
            0 ≤ qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) (k + 1) :=
          fun ω ↦ by
            have hpt : qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) (k + 1) =
                (Z ω).2 + Δ (Z ω).1 (U ω) := congrFun hC_succ ω
            rw [hpt]
            exact add_nonneg (hC_k_nonneg ω) (hΔ_nonneg _ _)
        have h1 := ofReal_integral_eq_lintegral_ofReal hint_succ
          (Filter.Eventually.of_forall hsucc_nn)
        have h1_rhs : ∫⁻ ω, ENNReal.ofReal
            (qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) (k + 1)) ∂P =
            ENNReal.ofReal (weightedCardinality stream w (k + 1)) := hlint_succ
        rw [h1_rhs] at h1
        have h2 := congrArg ENNReal.toReal h1
        have hint_nn : 0 ≤ ∫ ω, qsketchDynEst stream w rMin (fun x ↦ g x ω)
            (fun x ↦ r x ω) (k + 1) ∂P := integral_nonneg hsucc_nn
        simpa [ENNReal.toReal_ofReal hint_nn, ENNReal.toReal_ofReal hC_nn] using h2
      -- Step 2: Second moment in ENNReal via lintegral_prod
      have hlint_sq : ∫⁻ ω, ENNReal.ofReal (((Z ω).2 + Δ (Z ω).1 (U ω)) ^ 2) ∂P =
          (∫⁻ ω, ENNReal.ofReal ((Z ω).2 ^ 2) ∂P) +
            ENNReal.ofReal (2 * w (stream k) * weightedCardinality stream w k) +
            ENNReal.ofReal ((w (stream k)) ^ 2) *
              ∫⁻ ω, ENNReal.ofReal (qsketchDynChangeProb m (w (stream k)) (Z ω).1)⁻¹ ∂P := by
        have hmeas_sq : Measurable (fun p : ((Fin m → ℤ) × ℝ) × (Fin m × ℝ) ↦
            ENNReal.ofReal ((p.1.2 + Δ p.1.1 p.2) ^ 2)) :=
          (((measurable_snd.comp measurable_fst).add hmeas_Δ).pow_const 2).ennreal_ofReal
        have h1 : ∫⁻ ω, ENNReal.ofReal (((Z ω).2 + Δ (Z ω).1 (U ω)) ^ 2) ∂P =
            ∫⁻ p, ENNReal.ofReal ((p.1.2 + Δ p.1.1 p.2) ^ 2) ∂(P.map (fun ω ↦ (Z ω, U ω))) := by
          rw [lintegral_map' hmeas_sq.aemeasurable (hZ_meas.prodMk hU_law.aemeasurable)]
        rw [h1, hmap_prod, hPU, lintegral_prod _ hmeas_sq.aemeasurable]
        have hae_Z : ∀ᵐ z ∂(P.map Z), 0 ≤ z.2 := by
          rw [ae_map_iff hZ_meas (measurableSet_le measurable_const measurable_snd)]
          exact Filter.Eventually.of_forall hC_k_nonneg
        have hinner : ∀ᵐ z ∂(P.map Z),
            ∫⁻ u, ENNReal.ofReal ((z.2 + Δ z.1 u) ^ 2) ∂μ_U =
              ENNReal.ofReal (z.2 ^ 2) +
                ENNReal.ofReal (2 * w (stream k)) * ENNReal.ofReal z.2 +
                ENNReal.ofReal ((w (stream k)) ^ 2) *
                  ENNReal.ofReal (qsketchDynChangeProb m (w (stream k)) z.1)⁻¹ := by
          filter_upwards [hae_Z] with z hz
          have hexp : (fun u ↦ ENNReal.ofReal ((z.2 + Δ z.1 u) ^ 2)) =
              fun u ↦ ENNReal.ofReal (z.2 ^ 2) +
                ENNReal.ofReal (2 * z.2) * ENNReal.ofReal (Δ z.1 u) +
                ENNReal.ofReal ((Δ z.1 u) ^ 2) := by
            ext u
            have h1' : (z.2 + Δ z.1 u) ^ 2 = z.2 ^ 2 + 2 * z.2 * Δ z.1 u + (Δ z.1 u) ^ 2 := by
              ring
            rw [h1', ENNReal.ofReal_add (add_nonneg (sq_nonneg _)
                (mul_nonneg (mul_nonneg zero_le_two hz) (hΔ_nonneg _ _))) (sq_nonneg _),
              ENNReal.ofReal_add (sq_nonneg _)
                (mul_nonneg (mul_nonneg zero_le_two hz) (hΔ_nonneg _ _)),
              ENNReal.ofReal_mul (mul_nonneg zero_le_two hz)]
          rw [hexp]
          have hmeas_u : Measurable (fun u ↦ Δ z.1 u) :=
            hmeas_Δ.comp (measurable_const.prodMk measurable_id)
          have hmeas_u12 : Measurable (fun u ↦
              ENNReal.ofReal (z.2 ^ 2) + ENNReal.ofReal (2 * z.2) * ENNReal.ofReal (Δ z.1 u)) :=
            measurable_const.add (measurable_const.mul hmeas_u.ennreal_ofReal)
          rw [lintegral_add_left hmeas_u12,
            lintegral_add_left measurable_const,
            lintegral_const_mul _ hmeas_u.ennreal_ofReal,
            lintegral_const, measure_univ, mul_one,
            lintegral_delta_one_step hm hwx z.1,
            lintegral_delta_sq_one_step hm hwx z.1]
          congr 1
          · congr 1
            rw [← ENNReal.ofReal_mul (mul_nonneg zero_le_two hz),
              ← ENNReal.ofReal_mul (mul_nonneg zero_le_two hwx.le)]
            congr 1; ring
          · rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _)]
        rw [lintegral_congr_ae hinner]
        have hmeas_qinv : Measurable (fun z : (Fin m → ℤ) × ℝ ↦
            ENNReal.ofReal (qsketchDynChangeProb m (w (stream k)) z.1)⁻¹) :=
          ((measurable_of_countable (fun R : Fin m → ℤ ↦
            (qsketchDynChangeProb m (w (stream k)) R)⁻¹)).comp measurable_fst).ennreal_ofReal
        have hmeas_z1 : Measurable (fun z : (Fin m → ℤ) × ℝ ↦ ENNReal.ofReal (z.2 ^ 2)) :=
          (measurable_snd.pow_const 2).ennreal_ofReal
        have hmeas_z12 : Measurable (fun z : (Fin m → ℤ) × ℝ ↦
            ENNReal.ofReal (z.2 ^ 2) + ENNReal.ofReal (2 * w (stream k)) * ENNReal.ofReal z.2) :=
          hmeas_z1.add (measurable_const.mul measurable_snd.ennreal_ofReal)
        rw [lintegral_add_left hmeas_z12,
          lintegral_add_left hmeas_z1,
          lintegral_const_mul _ measurable_snd.ennreal_ofReal,
          lintegral_const_mul _ hmeas_qinv]
        have h1' : ∫⁻ z, ENNReal.ofReal (z.2 ^ 2) ∂(P.map Z) =
            ∫⁻ ω, ENNReal.ofReal ((Z ω).2 ^ 2) ∂P :=
          lintegral_map' ((measurable_snd.pow_const 2).ennreal_ofReal).aemeasurable hZ_meas
        have h2' : ∫⁻ z, ENNReal.ofReal z.2 ∂(P.map Z) =
            ENNReal.ofReal (weightedCardinality stream w k) := by
          rw [lintegral_map' measurable_snd.ennreal_ofReal.aemeasurable hZ_meas,
            ← ofReal_integral_eq_lintegral_ofReal hint_k
              (Filter.Eventually.of_forall hC_k_nonneg), hmean_k]
        have h3' :
            ∫⁻ z, ENNReal.ofReal (qsketchDynChangeProb m (w (stream k)) z.1)⁻¹ ∂(P.map Z) =
            ∫⁻ ω, ENNReal.ofReal (qsketchDynChangeProb m (w (stream k)) (Z ω).1)⁻¹ ∂P :=
          lintegral_map' hmeas_qinv.aemeasurable hZ_meas
        rw [h1', h2', h3', ← ENNReal.ofReal_mul (mul_nonneg zero_le_two hwx.le)]
      -- Step 3: Cancel finite (C^{(k+1)})^2 to obtain exact evariance recurrence
      have hsplit_q :
          ∫⁻ ω, ENNReal.ofReal (qsketchDynChangeProb m (w (stream k)) (Z ω).1)⁻¹ ∂P =
          (∫⁻ ω, ENNReal.ofReal ((1 - qsketchDynChangeProb m (w (stream k)) (Z ω).1) /
            qsketchDynChangeProb m (w (stream k)) (Z ω).1) ∂P) + 1 := by
        have hpt : ∀ ω, ENNReal.ofReal (qsketchDynChangeProb m (w (stream k)) (Z ω).1)⁻¹ =
            ENNReal.ofReal ((1 - qsketchDynChangeProb m (w (stream k)) (Z ω).1) /
              qsketchDynChangeProb m (w (stream k)) (Z ω).1) + 1 := by
          intro ω
          have hq : 0 < qsketchDynChangeProb m (w (stream k)) (Z ω).1 :=
            qsketchDynChangeProb_pos hm hwx _
          have hq1 : qsketchDynChangeProb m (w (stream k)) (Z ω).1 < 1 :=
            qsketchDynChangeProb_lt_one hm _ _
          have hident : (qsketchDynChangeProb m (w (stream k)) (Z ω).1)⁻¹ =
              (1 - qsketchDynChangeProb m (w (stream k)) (Z ω).1) /
                qsketchDynChangeProb m (w (stream k)) (Z ω).1 + 1 := by
            field_simp [hq.ne']
            ring
          rw [hident, ENNReal.ofReal_add (div_nonneg (by linarith) hq.le) zero_le_one,
            ENNReal.ofReal_one]
        simp_rw [hpt]
        have hmeas_frac : AEMeasurable (fun ω ↦
            ENNReal.ofReal ((1 - qsketchDynChangeProb m (w (stream k)) (Z ω).1) /
              qsketchDynChangeProb m (w (stream k)) (Z ω).1)) P :=
          ((measurable_of_countable (fun R : Fin m → ℤ ↦
            (1 - qsketchDynChangeProb m (w (stream k)) R) /
              qsketchDynChangeProb m (w (stream k)) R)).comp measurable_fst).ennreal_ofReal
            |>.comp_aemeasurable hZ_meas
        rw [lintegral_add_left' hmeas_frac, lintegral_const, measure_univ, mul_one]
      have hevar_succ : evariance (fun ω ↦ qsketchDynEst stream w rMin
            (fun x ↦ g x ω) (fun x ↦ r x ω) (k + 1)) P =
          evariance (fun ω ↦ qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k) P +
            ENNReal.ofReal ((w (stream k)) ^ 2) *
              ∫⁻ ω, ENNReal.ofReal ((1 - qsketchDynChangeProb m (w (stream k)) (Z ω).1) /
                qsketchDynChangeProb m (w (stream k)) (Z ω).1) ∂P := by
        have hadd_succ := evariance_add_sq_mean hint_succ
        have hadd_k := evariance_add_sq_mean hint_k
        rw [hmean_succ] at hadd_succ
        rw [hmean_k] at hadd_k
        have hC_sq : ENNReal.ofReal ((weightedCardinality stream w (k + 1)) ^ 2) =
            ENNReal.ofReal ((weightedCardinality stream w k) ^ 2) +
              ENNReal.ofReal (2 * w (stream k) * weightedCardinality stream w k) +
              ENNReal.ofReal ((w (stream k)) ^ 2) := by
          have hCk_nn : 0 ≤ weightedCardinality stream w k := by
            rw [weightedCardinality_eq_sum]
            exact Finset.sum_nonneg fun x hx ↦
              (hw x (distinctElements_mono stream hk_le hx)).le
          rw [weightedCardinality_succ_of_notMem w hmem]
          have halg : (weightedCardinality stream w k + w (stream k)) ^ 2 =
              (weightedCardinality stream w k) ^ 2 +
                2 * w (stream k) * weightedCardinality stream w k +
                (w (stream k)) ^ 2 := by ring
          rw [halg, ENNReal.ofReal_add (add_nonneg (sq_nonneg _)
              (mul_nonneg (mul_nonneg zero_le_two hwx.le) hCk_nn)) (sq_nonneg _),
            ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hwx.le) hCk_nn)]
        have heq_both : evariance (fun ω ↦ qsketchDynEst stream w rMin
              (fun x ↦ g x ω) (fun x ↦ r x ω) (k + 1)) P +
              ENNReal.ofReal ((weightedCardinality stream w (k + 1)) ^ 2) =
            (evariance (fun ω ↦ qsketchDynEst stream w rMin
                (fun x ↦ g x ω) (fun x ↦ r x ω) k) P +
              ENNReal.ofReal ((w (stream k)) ^ 2) *
                ∫⁻ ω, ENNReal.ofReal ((1 - qsketchDynChangeProb m (w (stream k)) (Z ω).1) /
                  qsketchDynChangeProb m (w (stream k)) (Z ω).1) ∂P) +
              ENNReal.ofReal ((weightedCardinality stream w (k + 1)) ^ 2) := by
          have hsq_eq : ∫⁻ ω, ENNReal.ofReal
              (qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) (k + 1) ^ 2) ∂P =
              ∫⁻ ω, ENNReal.ofReal (((Z ω).2 + Δ (Z ω).1 (U ω)) ^ 2) ∂P := rfl
          rw [hadd_succ, hsq_eq, hlint_sq, ← hadd_k, hsplit_q, mul_add, mul_one, hC_sq]
          ac_rfl
        exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp heq_both
      refine ⟨hint_succ, hmean_succ, ?_⟩
      rw [hevar_succ, hevar_k, firstTimestamps_succ_of_notMem hmem,
        Finset.sum_insert (notMem_firstTimestamps_self stream k), add_comm]

/-- **Theorem 4, Part 1** (`\label{theorem4}`, §4.3 & Appendix A.3):
QSketch-Dyn's online estimator $\hat{C}^{(t)}_\Pi$ is integrable and unbiased
($\mathbb{E}[\hat{C}^{(t)}_\Pi] = C^{(t)}_\Pi$) for every register count $m \ge 1$. -/
theorem theorem4_expectation [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    (stream : ℕ → α) {w : α → ℝ} (rMin : ℤ)
    {g : α → Ω → Fin m} {r : α → Ω → ℝ} {t : ℕ}
    (hw : ∀ x ∈ distinctElements stream t, 0 < w x)
    (hindep : iIndepFun (fun (x : distinctElements stream t) ω ↦ (g x.1 ω, r x.1 ω)) P)
    (hlaw : ∀ x ∈ distinctElements stream t,
      HasLaw (fun ω ↦ (g x ω, r x ω))
        ((uniformOn (Set.univ : Set (Fin m))).prod (expMeasure (w x))) P) :
    ∫ ω, qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) t ∂P =
      weightedCardinality stream w t :=
  (theorem4_core hm stream rMin hw hindep hlaw t le_rfl).2.1

/-- Integrability of QSketch-Dyn's online estimator $\hat{C}^{(t)}_\Pi$ for all $m \ge 1$. -/
theorem integrable_qsketchDynEst [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    (stream : ℕ → α) {w : α → ℝ} (rMin : ℤ)
    {g : α → Ω → Fin m} {r : α → Ω → ℝ} {t : ℕ}
    (hw : ∀ x ∈ distinctElements stream t, 0 < w x)
    (hindep : iIndepFun (fun (x : distinctElements stream t) ω ↦ (g x.1 ω, r x.1 ω)) P)
    (hlaw : ∀ x ∈ distinctElements stream t,
      HasLaw (fun ω ↦ (g x ω, r x ω))
        ((uniformOn (Set.univ : Set (Fin m))).prod (expMeasure (w x))) P) :
    Integrable (fun ω ↦ qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) t) P :=
  (theorem4_core hm stream rMin hw hindep hlaw t le_rfl).1

/-- **Theorem 4, Part 2 (`ENNReal` `evariance` form, all $m \ge 1$)** (`\label{theorem4}`, §4.3):
$\mathrm{eVar}[\hat{C}^{(t)}_\Pi] = \sum_{i \in T_s^{(t)}} (w^{(i)})^2
\int^- \frac{1 - q_R^{(i)}}{q_R^{(i)}} dP$.
This holds unconditionally for all $m \ge 1$ (including $m = 1$, where both sides can equal
$\infty$). -/
theorem theorem4_evariance [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    (stream : ℕ → α) {w : α → ℝ} (rMin : ℤ)
    {g : α → Ω → Fin m} {r : α → Ω → ℝ} {t : ℕ}
    (hw : ∀ x ∈ distinctElements stream t, 0 < w x)
    (hindep : iIndepFun (fun (x : distinctElements stream t) ω ↦ (g x.1 ω, r x.1 ω)) P)
    (hlaw : ∀ x ∈ distinctElements stream t,
      HasLaw (fun ω ↦ (g x ω, r x ω))
        ((uniformOn (Set.univ : Set (Fin m))).prod (expMeasure (w x))) P) :
    evariance (fun ω ↦ qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) t) P =
      ∑ i ∈ firstTimestamps stream t,
        ENNReal.ofReal ((w (stream i)) ^ 2) *
          ∫⁻ ω, ENNReal.ofReal
            ((1 - qsketchDynChangeProb m (w (stream i))
                (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i)) /
              qsketchDynChangeProb m (w (stream i))
                (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i)) ∂P :=
  (theorem4_core hm stream rMin hw hindep hlaw t le_rfl).2.2

end Theorem4Core

end Papers.arxiv_2406_19143
