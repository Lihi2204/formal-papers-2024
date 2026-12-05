module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingjie Shao, Wei-Kun Chen, Cheng-Yang Yu,
   Ya-Feng Liu, Wing-Kin Ma, "One-Bit MIMO Detection: From Global Maximum-Likelihood Detector to
   Amplitude Retrieval Approach", arXiv:2407.11079 (v1), https://arxiv.org/abs/2407.11079.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_11079/README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2407_11079.ProbitLikelihood

/-!
# Amplitude Retrieval Formulations, MILP Equivalence, and Sign-Mismatch Validation

This module formalizes Section IV-A and the Section V sign-mismatch validation metric of Mingjie
Shao, Wei-Kun Chen, Cheng-Yang Yu, Ya-Feng Liu, and Wing-Kin Ma, *"One-Bit MIMO Detection: From
Global Maximum-Likelihood Detector to Amplitude Retrieval Approach"* (`arXiv:2407.11079v1`), under
standard Lean axioms:

* Elementwise Hadamard reconstruction $\bm y = \bm r \odot \bm z$ of the unquantized signal,
  latent-amplitude $\ell_1$ residual minimization, compact `PiLp 1` $\ell_1$ norm form
  $\|\bm z - \bm B \bm x\|_1$, closed-form optimal amplitude
  $z_i^\star(\bm x) = \max(\bm b_i^\top \bm x, 0)$, and reduced $\ell_1$ amplitude retrieval (AR)
  objective $\sum_{i=1}^M \max(-\bm b_i^\top \bm x, 0) = \|\max(-\bm B \bm x, \bm 0)\|_1$ together
  with its convexity on $\mathbb{R}^N$.
* Unscaled negative log-likelihood comparison $-\sum_{i=1}^M \log \Phi(\bm b_i^\top \bm x)$,
  squared-loss ($\ell_2$) AR variant $\|\max(-\bm B \bm x, \bm 0)\|_2^2$ on `EuclideanSpace`, and
  exact equivalence between the reduced AR problem and its standard MILP reformulation.
* Algebraic characterization of the two-antenna partition reduction instance ($v^\ast \ge 0$ and
  $v^\ast = 0$ iff an equal-sum partition exists) and the sign-mismatch ratio metric.

## Main declarations

* **Latent amplitude reconstruction and $\ell_1$ AR formulation**:
  `Papers.arxiv_2407_11079.hadamardSignal`,
  `Papers.arxiv_2407_11079.hadamardSignal_vecSign_abs`,
  `Papers.arxiv_2407_11079.IsNonnegVec`, `Papers.arxiv_2407_11079.arLatentL1Obj`,
  `Papers.arxiv_2407_11079.arCompactL1Obj`, `Papers.arxiv_2407_11079.arCompactL1Obj_eq_l1Norm`,
  `Papers.arxiv_2407_11079.arLatentL1Obj_eq_arCompactL1Obj`,
  `Papers.arxiv_2407_11079.optAmplitude`, `Papers.arxiv_2407_11079.arObjective`,
  `Papers.arxiv_2407_11079.arObjective_eq_l1Norm`,
  `Papers.arxiv_2407_11079.IsARLatentL1Optimal`,
  `Papers.arxiv_2407_11079.IsARCompactL1Optimal`, `Papers.arxiv_2407_11079.IsAROptimal`,
  `Papers.arxiv_2407_11079.isARLatentL1Optimal_iff_isAROptimal`,
  `Papers.arxiv_2407_11079.arMinVal`, `Papers.arxiv_2407_11079.exists_isAROptimal`,
  `Papers.arxiv_2407_11079.convexOn_arObjective`.
* **Unscaled ML comparison, squared-loss AR-L2, and MILP reformulation**:
  `Papers.arxiv_2407_11079.arMLComparisonObj`,
  `Papers.arxiv_2407_11079.arMLComparisonObj_eq_mlObjective_one`,
  `Papers.arxiv_2407_11079.arLatentL2Obj`, `Papers.arxiv_2407_11079.arL2Objective`,
  `Papers.arxiv_2407_11079.arL2Objective_eq_l2Norm_sq`,
  `Papers.arxiv_2407_11079.isARLatentL2Optimal_iff_isARL2Optimal`,
  `Papers.arxiv_2407_11079.IsARLinearFeasible`, `Papers.arxiv_2407_11079.IsARLinearOptimal`,
  `Papers.arxiv_2407_11079.isARLinearOptimal_iff_isAROptimal`,
  `Papers.arxiv_2407_11079.exists_isARLinearOptimal_iff_isAROptimal`.
* **Partition reduction and sign-mismatch ratio**:
  `Papers.arxiv_2407_11079.arObjective_mlPartition`,
  `Papers.arxiv_2407_11079.arObjective_mlPartition_eq_abs`,
  `Papers.arxiv_2407_11079.arMinVal_mlPartition_eq_zero_iff_hasEqualPartition`,
  `Papers.arxiv_2407_11079.arMinVal_mlPartition_le_zero_iff_hasEqualPartition`,
  `Papers.arxiv_2407_11079.signMismatchFinset`, `Papers.arxiv_2407_11079.signMismatchRatio`,
  `Papers.arxiv_2407_11079.arObjective_eq_zero_iff_signMismatchFinset_empty`,
  `Papers.arxiv_2407_11079.signMismatchRatio_eq_zero_iff`.

## Source correspondence

`arXiv:2407.11079v1` (`maindraftarxiv.tex`):

* Section IV-A: latent amplitude reconstruction, $\ell_1$ and $\ell_2$
  AR formulations, optimal amplitude elimination, convexity, and MILP reformulation.
* Section IV-A: two-antenna partition reduction for
  the AR objective.
* Section V: sign-mismatch ratio metric across detection formulations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_11079

/-! ### 1. Latent amplitude reconstruction and $\ell_1$ AR formulation -/

/-- Elementwise Hadamard product `r ⊙ z` reconstructing an unquantized signal from its sign vector
`r` and latent amplitude vector `z`. -/
def hadamardSignal {M : ℕ} (r z : Fin M → ℝ) : Fin M → ℝ := fun i ↦ r i * z i

theorem hadamardSignal_def {M : ℕ} (r z : Fin M → ℝ) :
    hadamardSignal r z = fun i ↦ r i * z i := by rfl

@[simp]
theorem hadamardSignal_apply {M : ℕ} (r z : Fin M → ℝ) (i : Fin M) :
    hadamardSignal r z i = r i * z i := by rfl

/-- Multiplying the one-bit sign quantizer of any real scalar by its absolute value recovers the
scalar. -/
@[simp]
theorem signQuantize_mul_abs (u : ℝ) : signQuantize u * |u| = u := by
  by_cases hu : 0 ≤ u
  · rw [signQuantize_of_nonneg hu, abs_of_nonneg hu, one_mul]
  · have hlt : u < 0 := lt_of_not_ge hu
    rw [signQuantize_of_neg hlt, abs_of_neg hlt]; ring

/-- Exact amplitude-sign decomposition: every signal `y ∈ ℝ^M` equals the Hadamard product of its
one-bit sign vector `vecSign y` and coordinatewise amplitude `fun i ↦ |y i|`. -/
@[simp]
theorem hadamardSignal_vecSign_abs {M : ℕ} (y : Fin M → ℝ) :
    hadamardSignal (vecSign y) (fun i ↦ |y i|) = y := by
  ext i; simp

/-- Nonnegativity predicate for a latent amplitude vector `z ∈ ℝ_+^M`. -/
def IsNonnegVec {M : ℕ} (z : Fin M → ℝ) : Prop := ∀ i : Fin M, 0 ≤ z i

theorem isNonnegVec_iff {M : ℕ} {z : Fin M → ℝ} :
    IsNonnegVec z ↔ ∀ i : Fin M, 0 ≤ z i := by rfl

/-- Latent-amplitude $\ell_1$ residual objective $\sum_{i=1}^M |r_i z_i - h_i^\top x|$. -/
def arLatentL1Obj {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (x : Fin N → ℝ) (z : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, |r i * z i - (H.mulVec x) i|

theorem arLatentL1Obj_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (x : Fin N → ℝ) (z : Fin M → ℝ) :
    arLatentL1Obj H r x z = ∑ i : Fin M, |r i * z i - (H.mulVec x) i| := by rfl

/-- Compact $\ell_1$ residual objective $\sum_{i=1}^M |z_i - (B x)_i|$ (`B = signedMatrix H r`). -/
def arCompactL1Obj {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (x : Fin N → ℝ) (z : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, |z i - ((signedMatrix H r).mulVec x) i|

theorem arCompactL1Obj_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (x : Fin N → ℝ) (z : Fin M → ℝ) :
    arCompactL1Obj H r x z = ∑ i : Fin M, |z i - ((signedMatrix H r).mulVec x) i| := by rfl

/-- Canonical `PiLp 1` $\ell_1$ norm representation `arCompactL1Obj H r x z = ‖z - B x‖₁`. -/
theorem arCompactL1Obj_eq_l1Norm {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (x : Fin N → ℝ) (z : Fin M → ℝ) :
    arCompactL1Obj H r x z = ‖WithLp.toLp 1 (z - (signedMatrix H r).mulVec x)‖ := by
  rw [PiLp.norm_eq_of_L1, arCompactL1Obj_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]

private lemma arCompactL1Obj_eq_sum_signedRow {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (x : Fin N → ℝ) (z : Fin M → ℝ) :
    arCompactL1Obj H r x z = ∑ i : Fin M, |z i - dotProduct (signedRow H r i) x| := by
  rw [arCompactL1Obj_def]; exact Finset.sum_congr rfl fun i _ ↦ by rw [signedMatrix_mulVec_apply]

/-- For a binary sign `r ∈ {-1, 1}`, `|r * z - u| = |z - r * u|`. -/
theorem abs_mul_sub_eq_abs_sub_mul {r z u : ℝ} (hr : r = -1 ∨ r = 1) :
    |r * z - u| = |z - r * u| := by
  rcases hr with rfl | rfl
  · rw [← abs_neg]; congr 1; ring
  · ring_nf

/-- Under binary observations `r`, the latent and compact $\ell_1$ objectives coincide. -/
theorem arLatentL1Obj_eq_arCompactL1Obj {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {r : Fin M → ℝ} (hr : IsBinaryVec r) (x : Fin N → ℝ) (z : Fin M → ℝ) :
    arLatentL1Obj H r x z = arCompactL1Obj H r x z := by
  rw [arLatentL1Obj_def, arCompactL1Obj_eq_sum_signedRow]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [abs_mul_sub_eq_abs_sub_mul (isBinaryVec_iff.mp hr i), dotProduct_signedRow]

/-- Closed-form optimal latent amplitude vector $z_i^\star(x) = \max(b_i^\top x, 0)$. -/
def optAmplitude {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) (x : Fin N → ℝ) :
    Fin M → ℝ := fun i ↦ max (dotProduct (signedRow H r i) x) 0

theorem optAmplitude_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) (x : Fin N → ℝ) :
    optAmplitude H r x = fun i ↦ max (dotProduct (signedRow H r i) x) 0 := by rfl

@[simp]
theorem optAmplitude_apply {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (x : Fin N → ℝ) (i : Fin M) :
    optAmplitude H r x i = max (dotProduct (signedRow H r i) x) 0 := by rfl

/-- The optimal amplitude vector `optAmplitude H r x` is always nonnegative. -/
theorem isNonnegVec_optAmplitude {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (x : Fin N → ℝ) : IsNonnegVec (optAmplitude H r x) :=
  isNonnegVec_iff.mpr fun i ↦ by simp

/-- Reduced $\ell_1$ amplitude retrieval objective $\sum_{i=1}^M \max(-b_i^\top x, 0)$. -/
def arObjective {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin M, max (-dotProduct (signedRow H r i) x) 0

theorem arObjective_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) (x : Fin N → ℝ) :
    arObjective H r x = ∑ i : Fin M, max (-dotProduct (signedRow H r i) x) 0 := by rfl

/-- The reduced AR objective is everywhere nonnegative. -/
theorem arObjective_nonneg {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (x : Fin N → ℝ) : 0 ≤ arObjective H r x := by
  rw [arObjective_def]; exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0

/-- Canonical `PiLp 1` $\ell_1$ norm representation `arObjective H r x = ‖max(-B x, 0)‖₁`. -/
theorem arObjective_eq_l1Norm {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (x : Fin N → ℝ) :
    arObjective H r x = ‖WithLp.toLp 1 (fun i ↦ max (-(signedMatrix H r).mulVec x i) 0)‖ := by
  rw [PiLp.norm_eq_of_L1, arObjective_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Real.norm_eq_abs, signedMatrix_mulVec_apply, abs_of_nonneg (le_max_right _ (0 : ℝ))]

/-- For any `z ≥ 0` and `b ∈ ℝ`, `max (-b) 0 ≤ |z - b|`. -/
theorem max_neg_zero_le_abs_sub_of_nonneg {b z : ℝ} (hz : 0 ≤ z) : max (-b) 0 ≤ |z - b| :=
  max_le (le_trans (by linarith) (le_abs_self (z - b))) (abs_nonneg _)

/-- Substituting `z = max b 0` into `|z - b|` attains the lower bound `max (-b) 0`. -/
theorem abs_max_zero_sub_self (b : ℝ) : |max b 0 - b| = max (-b) 0 := by
  rcases le_total 0 b with hb | hb
  · rw [max_eq_left hb, sub_self, abs_zero, max_eq_right (by linarith)]
  · rw [max_eq_right hb, zero_sub, abs_neg, abs_of_nonpos hb, max_eq_left (by linarith)]

/-- Among nonnegative `z ≥ 0`, `|z - b|` equals `max (-b) 0` iff `z = max b 0`. -/
theorem abs_sub_eq_max_neg_zero_iff {b z : ℝ} (hz : 0 ≤ z) :
    |z - b| = max (-b) 0 ↔ z = max b 0 := by
  constructor
  · intro h; rcases le_total 0 b with hb | hb
    · rw [max_eq_right (by linarith)] at h; rw [max_eq_left hb, sub_eq_zero.mp (abs_eq_zero.mp h)]
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)] at h
      rw [max_eq_right hb]; linarith
  · rintro rfl; exact abs_max_zero_sub_self b

/-- For any nonnegative amplitude vector `z`, `arObjective H r x ≤ arCompactL1Obj H r x z`. -/
theorem arObjective_le_arCompactL1Obj {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (x : Fin N → ℝ) {z : Fin M → ℝ} (hz : IsNonnegVec z) :
    arObjective H r x ≤ arCompactL1Obj H r x z := by
  rw [arObjective_def, arCompactL1Obj_eq_sum_signedRow]
  exact Finset.sum_le_sum fun i _ ↦ max_neg_zero_le_abs_sub_of_nonneg (isNonnegVec_iff.mp hz i)

/-- Substituting `optAmplitude H r x` into `arCompactL1Obj` yields `arObjective`. -/
@[simp]
theorem arCompactL1Obj_optAmplitude {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (x : Fin N → ℝ) :
    arCompactL1Obj H r x (optAmplitude H r x) = arObjective H r x := by
  rw [arCompactL1Obj_eq_sum_signedRow, arObjective_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [optAmplitude_apply, abs_max_zero_sub_self]

private lemma arCompactL1Obj_eq_arObjective_iff {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (x : Fin N → ℝ) {z : Fin M → ℝ} (hz : IsNonnegVec z) :
    arCompactL1Obj H r x z = arObjective H r x ↔ z = optAmplitude H r x := by
  constructor
  · intro heq
    have hdiff : (∑ i : Fin M, (|z i - dotProduct (signedRow H r i) x| -
        max (-dotProduct (signedRow H r i) x) 0)) = 0 := by
      rw [Finset.sum_sub_distrib, ← arCompactL1Obj_eq_sum_signedRow, ← arObjective_def,
        heq, sub_self]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin M)),
        0 ≤ |z i - dotProduct (signedRow H r i) x| - max (-dotProduct (signedRow H r i) x) 0 :=
      fun i _ ↦ sub_nonneg.mpr (max_neg_zero_le_abs_sub_of_nonneg (isNonnegVec_iff.mp hz i))
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff
    funext i; rw [optAmplitude_apply]
    exact (abs_sub_eq_max_neg_zero_iff (isNonnegVec_iff.mp hz i)).mp
      (sub_eq_zero.mp (hzero i (Finset.mem_univ i)))
  · rintro rfl; exact arCompactL1Obj_optAmplitude H r x

/-- Joint optimality predicate for the latent-amplitude $\ell_1$ problem with `arLatentL1Obj`. -/
def IsARLatentL1Optimal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (xStar : Fin N → ℝ) (zStar : Fin M → ℝ) : Prop :=
  IsBinaryVec xStar ∧ IsNonnegVec zStar ∧
    ∀ (x : Fin N → ℝ) (z : Fin M → ℝ), IsBinaryVec x → IsNonnegVec z →
      arLatentL1Obj H r xStar zStar ≤ arLatentL1Obj H r x z

theorem isARLatentL1Optimal_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {xStar : Fin N → ℝ} {zStar : Fin M → ℝ} :
    IsARLatentL1Optimal H r xStar zStar ↔ IsBinaryVec xStar ∧ IsNonnegVec zStar ∧
      ∀ (x : Fin N → ℝ) (z : Fin M → ℝ), IsBinaryVec x → IsNonnegVec z →
        arLatentL1Obj H r xStar zStar ≤ arLatentL1Obj H r x z := by rfl

/-- Joint optimality predicate for the compact latent-amplitude $\ell_1$ problem. -/
def IsARCompactL1Optimal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (xStar : Fin N → ℝ) (zStar : Fin M → ℝ) : Prop :=
  IsBinaryVec xStar ∧ IsNonnegVec zStar ∧
    ∀ (x : Fin N → ℝ) (z : Fin M → ℝ), IsBinaryVec x → IsNonnegVec z →
      arCompactL1Obj H r xStar zStar ≤ arCompactL1Obj H r x z

theorem isARCompactL1Optimal_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {xStar : Fin N → ℝ} {zStar : Fin M → ℝ} :
    IsARCompactL1Optimal H r xStar zStar ↔ IsBinaryVec xStar ∧ IsNonnegVec zStar ∧
      ∀ (x : Fin N → ℝ) (z : Fin M → ℝ), IsBinaryVec x → IsNonnegVec z →
        arCompactL1Obj H r xStar zStar ≤ arCompactL1Obj H r x z := by rfl

/-- Optimality predicate for the reduced $\ell_1$ amplitude retrieval problem over `{-1, 1}^N`. -/
def IsAROptimal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) (xStar : Fin N → ℝ) :
    Prop :=
  IsBinaryVec xStar ∧ ∀ x : Fin N → ℝ, IsBinaryVec x → arObjective H r xStar ≤ arObjective H r x

theorem isAROptimal_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {xStar : Fin N → ℝ} :
    IsAROptimal H r xStar ↔ IsBinaryVec xStar ∧
      ∀ x : Fin N → ℝ, IsBinaryVec x → arObjective H r xStar ≤ arObjective H r x := by rfl

/-- A pair `(xStar, zStar)` is optimal for the compact latent-amplitude $\ell_1$ problem iff
`xStar` is optimal for the reduced AR problem and `zStar = optAmplitude H r xStar`. -/
theorem isARCompactL1Optimal_iff_isAROptimal {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {xStar : Fin N → ℝ} {zStar : Fin M → ℝ} :
    IsARCompactL1Optimal H r xStar zStar ↔
      IsAROptimal H r xStar ∧ zStar = optAmplitude H r xStar := by
  rw [isARCompactL1Optimal_iff, isAROptimal_iff]
  constructor
  · rintro ⟨hx, hz, hmin⟩
    have hle : arCompactL1Obj H r xStar zStar ≤ arObjective H r xStar := by
      rw [← arCompactL1Obj_optAmplitude H r xStar]
      exact hmin xStar (optAmplitude H r xStar) hx (isNonnegVec_optAmplitude H r xStar)
    have heq : arCompactL1Obj H r xStar zStar = arObjective H r xStar :=
      le_antisymm hle (arObjective_le_arCompactL1Obj H r xStar hz)
    refine ⟨⟨hx, fun x hxBin ↦ ?_⟩, (arCompactL1Obj_eq_arObjective_iff H r xStar hz).mp heq⟩
    rw [← heq, ← arCompactL1Obj_optAmplitude H r x]
    exact hmin x (optAmplitude H r x) hxBin (isNonnegVec_optAmplitude H r x)
  · rintro ⟨⟨hx, hmin⟩, rfl⟩
    refine ⟨hx, isNonnegVec_optAmplitude H r xStar, fun x z hxBin hz ↦ ?_⟩
    rw [arCompactL1Obj_optAmplitude]
    exact le_trans (hmin x hxBin) (arObjective_le_arCompactL1Obj H r x hz)

/-- Under binary observations `r ∈ {-1, 1}^M`, `(xStar, zStar)` is optimal for the latent-amplitude
$\ell_1$ problem iff `xStar` is optimal for the reduced AR problem and
`zStar = optAmplitude H r xStar`. -/
theorem isARLatentL1Optimal_iff_isAROptimal {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} (hr : IsBinaryVec r) {xStar : Fin N → ℝ} {zStar : Fin M → ℝ} :
    IsARLatentL1Optimal H r xStar zStar ↔
      IsAROptimal H r xStar ∧ zStar = optAmplitude H r xStar := by
  rw [← isARCompactL1Optimal_iff_isAROptimal, isARLatentL1Optimal_iff, isARCompactL1Optimal_iff]
  simp_rw [arLatentL1Obj_eq_arCompactL1Obj H hr]

/-- Minimum value of the reduced AR objective over the binary hypercube `{-1, 1}^N`. -/
noncomputable def arMinVal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) : ℝ :=
  (binaryVecFinset N).inf' (binaryVecFinset_nonempty N) (arObjective H r)

theorem arMinVal_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) :
    arMinVal H r = (binaryVecFinset N).inf' (binaryVecFinset_nonempty N) (arObjective H r) := by
  rfl

/-- `arMinVal` lower-bounds `arObjective` on every binary vector. -/
theorem arMinVal_le_of_isBinaryVec {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {x : Fin N → ℝ} (hx : IsBinaryVec x) :
    arMinVal H r ≤ arObjective H r x := by
  rw [arMinVal_def]; exact Finset.inf'_le _ (mem_binaryVecFinset_iff.mpr hx)

/-- The reduced AR detection problem attains its minimum value `arMinVal` at a binary vector. -/
theorem exists_isAROptimal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) :
    ∃ xStar : Fin N → ℝ, IsAROptimal H r xStar ∧ arObjective H r xStar = arMinVal H r := by
  obtain ⟨xStar, hxMem, hxObj⟩ :=
    Finset.exists_mem_eq_inf' (binaryVecFinset_nonempty N) (arObjective H r)
  refine ⟨xStar, isAROptimal_iff.mpr ⟨mem_binaryVecFinset_iff.mp hxMem, fun x hx ↦ ?_⟩, hxObj.symm⟩
  rw [← hxObj]; exact arMinVal_le_of_isBinaryVec hx

/-- `arMinVal` is always nonnegative. -/
theorem arMinVal_nonneg {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) :
    0 ≤ arMinVal H r := by
  obtain ⟨xStar, -, hval⟩ := exists_isAROptimal H r
  rw [← hval]; exact arObjective_nonneg H r xStar

/-- A vector is AR-optimal iff it is binary and its objective equals `arMinVal`. -/
theorem isAROptimal_iff_arObjective_eq_arMinVal {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {xStar : Fin N → ℝ} :
    IsAROptimal H r xStar ↔ IsBinaryVec xStar ∧ arObjective H r xStar = arMinVal H r := by
  rw [isAROptimal_iff]
  constructor
  · rintro ⟨hxStar, hmin⟩
    refine ⟨hxStar, le_antisymm ?_ (arMinVal_le_of_isBinaryVec hxStar)⟩
    obtain ⟨y, hyOpt, hyVal⟩ := exists_isAROptimal H r
    rw [← hyVal]; exact hmin y (isAROptimal_iff.mp hyOpt).1
  · rintro ⟨hxStar, hval⟩
    refine ⟨hxStar, fun x hx ↦ ?_⟩
    rw [hval]; exact arMinVal_le_of_isBinaryVec hx

/-- The reduced piecewise-linear AR objective `arObjective H r` is convex on `ℝ^N`. -/
theorem convexOn_arObjective {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) :
    ConvexOn ℝ Set.univ (arObjective H r) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [arObjective_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlin : -dotProduct (signedRow H r i) (a • x + b • y) =
      a * (-dotProduct (signedRow H r i) x) + b * (-dotProduct (signedRow H r i) y) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [hlin]
  exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ 0) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ 0) hb)) (by positivity)

/-! ### 2. Unscaled ML comparison, squared-loss AR-L2, and MILP reformulation -/

/-- Unscaled negative log-likelihood comparison objective $-\sum_{i=1}^M \log \Phi(b_i^\top x)$. -/
noncomputable def arMLComparisonObj {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (x : Fin N → ℝ) : ℝ :=
  -∑ i : Fin M, Real.log (stdNormalCdf (dotProduct (signedRow H r i) x))

theorem arMLComparisonObj_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (x : Fin N → ℝ) :
    arMLComparisonObj H r x =
      -∑ i : Fin M, Real.log (stdNormalCdf (dotProduct (signedRow H r i) x)) := by rfl

/-- The unscaled ML comparison objective coincides with the one-bit ML objective at `σ = 1`. -/
theorem arMLComparisonObj_eq_mlObjective_one {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (x : Fin N → ℝ) :
    arMLComparisonObj H r x = mlObjective H r 1 x := by
  rw [arMLComparisonObj_def, mlObjective_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mlTermLoss_def, div_one]

/-- Squared-residual ($\ell_2$) latent objective $\sum_{i=1}^M |r_i z_i - h_i^\top x|^2$. -/
def arLatentL2Obj {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (x : Fin N → ℝ) (z : Fin M → ℝ) : ℝ := ∑ i : Fin M, |r i * z i - (H.mulVec x) i| ^ 2

theorem arLatentL2Obj_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (x : Fin N → ℝ) (z : Fin M → ℝ) :
    arLatentL2Obj H r x z = ∑ i : Fin M, |r i * z i - (H.mulVec x) i| ^ 2 := by rfl

/-- Reduced squared-loss ($\ell_2$) AR objective $\sum_{i=1}^M \max(-b_i^\top x, 0)^2$. -/
def arL2Objective {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin M, max (-dotProduct (signedRow H r i) x) 0 ^ 2

theorem arL2Objective_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (x : Fin N → ℝ) :
    arL2Objective H r x = ∑ i : Fin M, max (-dotProduct (signedRow H r i) x) 0 ^ 2 := by rfl

/-- Squared `EuclideanSpace` $\ell_2$ norm form `arL2Objective H r x = ‖max(-B x, 0)‖₂²`. -/
theorem arL2Objective_eq_l2Norm_sq {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (x : Fin N → ℝ) :
    arL2Objective H r x =
      ‖WithLp.toLp 2 (fun i ↦ max (-(signedMatrix H r).mulVec x i) 0)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, arL2Objective_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [Real.norm_eq_abs, sq_abs, signedMatrix_mulVec_apply]

/-- For binary observations `r` and nonnegative amplitudes `z`, `arL2Objective H r x`
lower-bounds `arLatentL2Obj H r x z`. -/
theorem arL2Objective_le_arLatentL2Obj {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {r : Fin M → ℝ} (hr : IsBinaryVec r) (x : Fin N → ℝ) {z : Fin M → ℝ} (hz : IsNonnegVec z) :
    arL2Objective H r x ≤ arLatentL2Obj H r x z := by
  rw [arL2Objective_def, arLatentL2Obj_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [abs_mul_sub_eq_abs_sub_mul (isBinaryVec_iff.mp hr i), ← dotProduct_signedRow]
  exact pow_le_pow_left₀ (le_max_right _ 0)
    (max_neg_zero_le_abs_sub_of_nonneg (isNonnegVec_iff.mp hz i)) 2

/-- Substituting `optAmplitude H r x` into `arLatentL2Obj` under binary observations `r` yields
`arL2Objective H r x`. -/
theorem arLatentL2Obj_optAmplitude {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {r : Fin M → ℝ} (hr : IsBinaryVec r) (x : Fin N → ℝ) :
    arLatentL2Obj H r x (optAmplitude H r x) = arL2Objective H r x := by
  rw [arLatentL2Obj_def, arL2Objective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [abs_mul_sub_eq_abs_sub_mul (isBinaryVec_iff.mp hr i), ← dotProduct_signedRow,
    optAmplitude_apply, abs_max_zero_sub_self]

private lemma arLatentL2Obj_eq_arL2Objective_iff {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {r : Fin M → ℝ} (hr : IsBinaryVec r) (x : Fin N → ℝ) {z : Fin M → ℝ} (hz : IsNonnegVec z) :
    arLatentL2Obj H r x z = arL2Objective H r x ↔ z = optAmplitude H r x := by
  constructor
  · intro heq
    have hdiff : (∑ i : Fin M, (|r i * z i - (H.mulVec x) i| ^ 2 -
        max (-dotProduct (signedRow H r i) x) 0 ^ 2)) = 0 := by
      rw [Finset.sum_sub_distrib, ← arLatentL2Obj_def, ← arL2Objective_def, heq, sub_self]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin M)),
        0 ≤ |r i * z i - (H.mulVec x) i| ^ 2 - max (-dotProduct (signedRow H r i) x) 0 ^ 2 := by
      intro i _
      rw [sub_nonneg, abs_mul_sub_eq_abs_sub_mul (isBinaryVec_iff.mp hr i), ← dotProduct_signedRow]
      exact pow_le_pow_left₀ (le_max_right _ 0)
        (max_neg_zero_le_abs_sub_of_nonneg (isNonnegVec_iff.mp hz i)) 2
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff
    funext i; rw [optAmplitude_apply]
    have hi := sub_eq_zero.mp (hzero i (Finset.mem_univ i))
    rw [abs_mul_sub_eq_abs_sub_mul (isBinaryVec_iff.mp hr i), ← dotProduct_signedRow] at hi
    exact (abs_sub_eq_max_neg_zero_iff (isNonnegVec_iff.mp hz i)).mp
      ((sq_eq_sq₀ (abs_nonneg _) (le_max_right _ 0)).mp hi)
  · rintro rfl; exact arLatentL2Obj_optAmplitude H hr x

/-- Joint optimality predicate for the squared-residual latent-amplitude problem. -/
def IsARLatentL2Optimal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (xStar : Fin N → ℝ) (zStar : Fin M → ℝ) : Prop :=
  IsBinaryVec xStar ∧ IsNonnegVec zStar ∧
    ∀ (x : Fin N → ℝ) (z : Fin M → ℝ), IsBinaryVec x → IsNonnegVec z →
      arLatentL2Obj H r xStar zStar ≤ arLatentL2Obj H r x z

theorem isARLatentL2Optimal_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {xStar : Fin N → ℝ} {zStar : Fin M → ℝ} :
    IsARLatentL2Optimal H r xStar zStar ↔ IsBinaryVec xStar ∧ IsNonnegVec zStar ∧
      ∀ (x : Fin N → ℝ) (z : Fin M → ℝ), IsBinaryVec x → IsNonnegVec z →
        arLatentL2Obj H r xStar zStar ≤ arLatentL2Obj H r x z := by rfl

/-- Optimality predicate for the reduced squared-loss AR-L2 problem over `{-1, 1}^N`. -/
def IsARL2Optimal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) (xStar : Fin N → ℝ) :
    Prop :=
  IsBinaryVec xStar ∧ ∀ x : Fin N → ℝ, IsBinaryVec x → arL2Objective H r xStar ≤ arL2Objective H r x

theorem isARL2Optimal_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {xStar : Fin N → ℝ} :
    IsARL2Optimal H r xStar ↔ IsBinaryVec xStar ∧
      ∀ x : Fin N → ℝ, IsBinaryVec x → arL2Objective H r xStar ≤ arL2Objective H r x := by rfl

/-- Under binary observations `r ∈ {-1, 1}^M`, `(xStar, zStar)` is optimal for the squared-loss
latent-amplitude problem iff `xStar` is optimal for the reduced AR-L2 problem and
`zStar = optAmplitude H r xStar`. -/
theorem isARLatentL2Optimal_iff_isARL2Optimal {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} (hr : IsBinaryVec r) {xStar : Fin N → ℝ} {zStar : Fin M → ℝ} :
    IsARLatentL2Optimal H r xStar zStar ↔
      IsARL2Optimal H r xStar ∧ zStar = optAmplitude H r xStar := by
  rw [isARLatentL2Optimal_iff, isARL2Optimal_iff]
  constructor
  · rintro ⟨hx, hz, hmin⟩
    have hle : arLatentL2Obj H r xStar zStar ≤ arL2Objective H r xStar := by
      rw [← arLatentL2Obj_optAmplitude H hr xStar]
      exact hmin xStar (optAmplitude H r xStar) hx (isNonnegVec_optAmplitude H r xStar)
    have heq : arLatentL2Obj H r xStar zStar = arL2Objective H r xStar :=
      le_antisymm hle (arL2Objective_le_arLatentL2Obj H hr xStar hz)
    refine ⟨⟨hx, fun x hxBin ↦ ?_⟩, (arLatentL2Obj_eq_arL2Objective_iff H hr xStar hz).mp heq⟩
    rw [← heq, ← arLatentL2Obj_optAmplitude H hr x]
    exact hmin x (optAmplitude H r x) hxBin (isNonnegVec_optAmplitude H r x)
  · rintro ⟨⟨hx, hmin⟩, rfl⟩
    refine ⟨hx, isNonnegVec_optAmplitude H r xStar, fun x z hxBin hz ↦ ?_⟩
    rw [arLatentL2Obj_optAmplitude H hr]
    exact le_trans (hmin x hxBin) (arL2Objective_le_arLatentL2Obj H hr x hz)

/-- Feasibility predicate for the standard MILP reformulation of the AR problem:
`x ∈ {-1, 1}^N`, `w ∈ ℝ_+^M`, and `w_i ≥ -b_i^\top x` for all `i`. -/
def IsARLinearFeasible {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (x : Fin N → ℝ) (w : Fin M → ℝ) : Prop :=
  IsBinaryVec x ∧ IsNonnegVec w ∧ ∀ i : Fin M, -dotProduct (signedRow H r i) x ≤ w i

theorem isARLinearFeasible_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {x : Fin N → ℝ} {w : Fin M → ℝ} :
    IsARLinearFeasible H r x w ↔
      IsBinaryVec x ∧ IsNonnegVec w ∧ ∀ i : Fin M, -dotProduct (signedRow H r i) x ≤ w i := by rfl

/-- Optimality predicate for the standard MILP reformulation of the AR problem. -/
def IsARLinearOptimal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (xStar : Fin N → ℝ) (wStar : Fin M → ℝ) : Prop :=
  IsARLinearFeasible H r xStar wStar ∧
    ∀ (x : Fin N → ℝ) (w : Fin M → ℝ), IsARLinearFeasible H r x w →
      (∑ i : Fin M, wStar i) ≤ (∑ i : Fin M, w i)

theorem isARLinearOptimal_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {xStar : Fin N → ℝ} {wStar : Fin M → ℝ} :
    IsARLinearOptimal H r xStar wStar ↔ IsARLinearFeasible H r xStar wStar ∧
      ∀ (x : Fin N → ℝ) (w : Fin M → ℝ), IsARLinearFeasible H r x w →
        (∑ i : Fin M, wStar i) ≤ (∑ i : Fin M, w i) := by rfl

/-- A pair `(xStar, wStar)` is optimal for the MILP reformulation iff `xStar` is optimal for the
reduced AR problem and `wStar i = max (-b_i^\top xStar) 0`. -/
theorem isARLinearOptimal_iff_isAROptimal {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {xStar : Fin N → ℝ} {wStar : Fin M → ℝ} :
    IsARLinearOptimal H r xStar wStar ↔
      IsAROptimal H r xStar ∧ wStar = fun i ↦ max (-dotProduct (signedRow H r i) xStar) 0 := by
  let wOpt : (Fin N → ℝ) → (Fin M → ℝ) := fun x i ↦ max (-dotProduct (signedRow H r i) x) 0
  have hwOptFeas : ∀ x, IsBinaryVec x → IsARLinearFeasible H r x (wOpt x) :=
    fun x hx ↦ isARLinearFeasible_iff.mpr
      ⟨hx, isNonnegVec_iff.mpr fun _ ↦ le_max_right _ 0, fun _ ↦ le_max_left _ 0⟩
  have hle_of_feas : ∀ x w, IsARLinearFeasible H r x w → arObjective H r x ≤ ∑ i : Fin M, w i := by
    intro x w hfeas; rcases isARLinearFeasible_iff.mp hfeas with ⟨-, hw0, hwb⟩
    rw [arObjective_def]
    exact Finset.sum_le_sum fun i _ ↦ max_le (hwb i) (isNonnegVec_iff.mp hw0 i)
  rw [isARLinearOptimal_iff, isAROptimal_iff]
  constructor
  · rintro ⟨hfeas, hmin⟩
    rcases isARLinearFeasible_iff.mp hfeas with ⟨hxStar, hw0, hwb⟩
    have heq : (∑ i : Fin M, wStar i) = arObjective H r xStar :=
      le_antisymm (hmin xStar (wOpt xStar) (hwOptFeas xStar hxStar))
        (hle_of_feas xStar wStar hfeas)
    have hwEq : wStar = wOpt xStar := by
      have hdiff : (∑ i : Fin M, (wStar i - wOpt xStar i)) = 0 := by
        rw [Finset.sum_sub_distrib, heq, arObjective_def, sub_self]
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin M)), 0 ≤ wStar i - wOpt xStar i :=
        fun i _ ↦ sub_nonneg.mpr (max_le (hwb i) (isNonnegVec_iff.mp hw0 i))
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff
      funext i; exact sub_eq_zero.mp (hzero i (Finset.mem_univ i))
    refine ⟨⟨hxStar, fun x hx ↦ ?_⟩, hwEq⟩
    rw [← heq]; exact hmin x (wOpt x) (hwOptFeas x hx)
  · rintro ⟨⟨hxStar, hmin⟩, rfl⟩
    exact ⟨hwOptFeas xStar hxStar, fun x w hfeas ↦
      le_trans (hmin x (isARLinearFeasible_iff.mp hfeas).1) (hle_of_feas x w hfeas)⟩

/-- Projection equivalence: `xStar` admits an optimal MILP slack vector `wStar` iff `xStar` is
optimal for the reduced AR problem. -/
theorem exists_isARLinearOptimal_iff_isAROptimal {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {xStar : Fin N → ℝ} :
    (∃ wStar : Fin M → ℝ, IsARLinearOptimal H r xStar wStar) ↔ IsAROptimal H r xStar := by
  simp_rw [isARLinearOptimal_iff_isAROptimal]; simp

/-! ### 3. Partition reduction algebraic characterization -/

/-- Explicit evaluation of `arObjective` on the two-row partition reduction instance. -/
theorem arObjective_mlPartition {n : ℕ} (w : Fin n → ℝ) (x : Fin n → ℝ) :
    arObjective (mlPartitionH w) mlPartitionR x =
      max (-dotProduct w x) 0 + max (dotProduct w x) 0 := by
  rw [arObjective_def, Fin.sum_univ_two, dotProduct_signedRow_mlPartition_zero,
    dotProduct_signedRow_mlPartition_one, neg_neg]

/-- For any real number `u`, `max (-u) 0 + max u 0 = |u|`. -/
theorem max_neg_zero_add_max_zero (u : ℝ) : max (-u) 0 + max u 0 = |u| := by
  rcases le_total 0 u with hu | hu
  · rw [max_eq_right (by linarith), max_eq_left hu, zero_add, abs_of_nonneg hu]
  · rw [max_eq_left (by linarith), max_eq_right hu, add_zero, abs_of_nonpos hu]

/-- On the two-row partition reduction instance, `arObjective` equals `|dotProduct w x|`. -/
theorem arObjective_mlPartition_eq_abs {n : ℕ} (w : Fin n → ℝ) (x : Fin n → ℝ) :
    arObjective (mlPartitionH w) mlPartitionR x = |dotProduct w x| := by
  rw [arObjective_mlPartition, max_neg_zero_add_max_zero]

/-- On the partition reduction instance, `arMinVal` is nonnegative. -/
theorem arMinVal_mlPartition_nonneg {n : ℕ} (w : Fin n → ℝ) :
    0 ≤ arMinVal (mlPartitionH w) mlPartitionR :=
  arMinVal_nonneg (mlPartitionH w) mlPartitionR

/-- The minimum AR value on the partition reduction instance equals `0` iff there is a binary
vector orthogonal to `w`. -/
theorem arMinVal_mlPartition_eq_zero_iff_exists_dotProduct_eq_zero {n : ℕ} (w : Fin n → ℝ) :
    arMinVal (mlPartitionH w) mlPartitionR = 0 ↔
      ∃ x : Fin n → ℝ, IsBinaryVec x ∧ dotProduct w x = 0 := by
  constructor
  · intro hmin
    obtain ⟨xStar, hxOpt, hxVal⟩ := exists_isAROptimal (mlPartitionH w) mlPartitionR
    rw [hmin, arObjective_mlPartition_eq_abs, abs_eq_zero] at hxVal
    exact ⟨xStar, (isAROptimal_iff.mp hxOpt).1, hxVal⟩
  · rintro ⟨x, hxBin, hdot⟩
    refine le_antisymm ?_ (arMinVal_mlPartition_nonneg w)
    have hle := arMinVal_le_of_isBinaryVec (H := mlPartitionH w) (r := mlPartitionR) hxBin
    rwa [arObjective_mlPartition_eq_abs, hdot, abs_zero] at hle

/-- The minimum AR value on the partition reduction instance equals `0` iff the weight vector `w`
admits an equal-sum partition. -/
theorem arMinVal_mlPartition_eq_zero_iff_hasEqualPartition {n : ℕ} (w : Fin n → ℝ) :
    arMinVal (mlPartitionH w) mlPartitionR = 0 ↔ HasEqualPartition w := by
  rw [arMinVal_mlPartition_eq_zero_iff_exists_dotProduct_eq_zero,
    hasEqualPartition_iff_exists_isBinaryVec_dotProduct_eq_zero]

/-- Decision-threshold form of the AR partition reduction: `arMinVal ≤ 0` iff `w` admits an
equal-sum partition. -/
theorem arMinVal_mlPartition_le_zero_iff_hasEqualPartition {n : ℕ} (w : Fin n → ℝ) :
    arMinVal (mlPartitionH w) mlPartitionR ≤ 0 ↔ HasEqualPartition w := by
  rw [← arMinVal_mlPartition_eq_zero_iff_hasEqualPartition]
  exact ⟨fun hle ↦ le_antisymm hle (arMinVal_mlPartition_nonneg w), fun heq ↦ heq.le⟩

/-! ### 4. Sign-mismatch ratio validation metric and non-degenerate MIMO witness -/

/-- Finite set of antenna indices `i ∈ Fin M` with `b_i^\top x < 0`, i.e., opposite sign between
the received one-bit observation `r_i` and the noiseless channel output `(H x)_i`. -/
noncomputable def signMismatchFinset {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (x : Fin N → ℝ) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun i : Fin M ↦ dotProduct (signedRow H r i) x < 0

@[simp]
theorem mem_signMismatchFinset_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {x : Fin N → ℝ} {i : Fin M} :
    i ∈ signMismatchFinset H r x ↔ dotProduct (signedRow H r i) x < 0 := by
  classical
  rw [signMismatchFinset, Finset.mem_filter]; simp

/-- Ratio between the total number of sign-mismatched antennas (`b_i^\top x < 0`) and `M`. -/
noncomputable def signMismatchRatio {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (x : Fin N → ℝ) : ℝ :=
  ((signMismatchFinset H r x).card : ℝ) / (M : ℝ)

theorem signMismatchRatio_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (x : Fin N → ℝ) :
    signMismatchRatio H r x = ((signMismatchFinset H r x).card : ℝ) / (M : ℝ) := by rfl

/-- The sign-mismatch ratio is always nonnegative. -/
theorem signMismatchRatio_nonneg {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (x : Fin N → ℝ) : 0 ≤ signMismatchRatio H r x := by
  rw [signMismatchRatio_def]; positivity

/-- The sign-mismatch ratio is at most `1`. -/
theorem signMismatchRatio_le_one {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (x : Fin N → ℝ) : signMismatchRatio H r x ≤ 1 := by
  rw [signMismatchRatio_def]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hcard : (signMismatchFinset H r x).card ≤ M := by
      simpa using Finset.card_le_univ (signMismatchFinset H r x)
    exact (div_le_one (Nat.cast_pos.mpr hM)).mpr (Nat.cast_le.mpr hcard)

/-- The reduced AR objective `arObjective H r x` equals `0` iff there are zero sign mismatches. -/
theorem arObjective_eq_zero_iff_signMismatchFinset_empty {M N : ℕ}
    (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) (x : Fin N → ℝ) :
    arObjective H r x = 0 ↔ signMismatchFinset H r x = ∅ := by
  rw [arObjective_def]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      0 ≤ max (-dotProduct (signedRow H r i) x) 0 := fun _ _ ↦ le_max_right _ 0
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h i
    rw [mem_signMismatchFinset_iff, not_lt]
    have hle : -dotProduct (signedRow H r i) x ≤ 0 := by
      rw [← h i (Finset.mem_univ i)]; exact le_max_left _ 0
    linarith
  · intro h i _
    have hnot := h i
    rw [mem_signMismatchFinset_iff, not_lt] at hnot
    exact max_eq_right (by linarith)

/-- For `0 < M`, the sign-mismatch ratio vanishes iff `arObjective H r x = 0`. -/
theorem signMismatchRatio_eq_zero_iff {M N : ℕ} (hM : 0 < M)
    (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) (x : Fin N → ℝ) :
    signMismatchRatio H r x = 0 ↔ arObjective H r x = 0 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [signMismatchRatio_def, div_eq_zero_iff, or_iff_left hM0, Nat.cast_eq_zero,
    Finset.card_eq_zero, arObjective_eq_zero_iff_signMismatchFinset_empty]

/-- Non-degenerate `2 × 2` MIMO channel witness simultaneously certifying the latent $\ell_1$,
compact $\ell_1$, reduced AR-L1, latent $\ell_2$, reduced AR-L2, and MILP optimality predicates
with distinct positive latent amplitudes. -/
theorem exists_nondegenerate_ar_witness :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (r xStar zStar wStar : Fin 2 → ℝ),
      IsBinaryVec r ∧ zStar 0 ≠ zStar 1 ∧
        IsARLatentL1Optimal H r xStar zStar ∧ IsARCompactL1Optimal H r xStar zStar ∧
        IsAROptimal H r xStar ∧ IsARLatentL2Optimal H r xStar zStar ∧
        IsARL2Optimal H r xStar ∧ IsARLinearOptimal H r xStar wStar ∧
        signMismatchRatio H r xStar = 0 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, -2]]
  let r : Fin 2 → ℝ := ![1, 1]
  let xStar : Fin 2 → ℝ := ![1, -1]
  have hr : IsBinaryVec r := isBinaryVec_iff.mpr fun i ↦ by fin_cases i <;> exact Or.inr rfl
  have hxStar : IsBinaryVec xStar := isBinaryVec_iff.mpr fun i ↦ by
    fin_cases i
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hdot0 : dotProduct (signedRow H r 0) xStar = 1 := by
    simp only [dotProduct, Fin.sum_univ_two, signedRow_apply]; norm_num [H, r, xStar]
  have hdot1 : dotProduct (signedRow H r 1) xStar = 3 := by
    simp only [dotProduct, Fin.sum_univ_two, signedRow_apply]; norm_num [H, r, xStar]
  have har0 : arObjective H r xStar = 0 := by
    rw [arObjective_def, Fin.sum_univ_two, hdot0, hdot1]; norm_num
  have harL20 : arL2Objective H r xStar = 0 := by
    rw [arL2Objective_def, Fin.sum_univ_two, hdot0, hdot1]; norm_num
  have harOpt : IsAROptimal H r xStar :=
    isAROptimal_iff.mpr ⟨hxStar, fun x _ ↦ by rw [har0]; exact arObjective_nonneg H r x⟩
  have harL2Opt : IsARL2Optimal H r xStar := isARL2Optimal_iff.mpr ⟨hxStar, fun x _ ↦ by
    rw [harL20, arL2Objective_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
  let zStar := optAmplitude H r xStar
  let wStar : Fin 2 → ℝ := fun i ↦ max (-dotProduct (signedRow H r i) xStar) 0
  have hzNe : zStar 0 ≠ zStar 1 := by simp [zStar, hdot0, hdot1]
  exact ⟨H, r, xStar, zStar, wStar, hr, hzNe,
    (isARLatentL1Optimal_iff_isAROptimal hr).mpr ⟨harOpt, rfl⟩,
    isARCompactL1Optimal_iff_isAROptimal.mpr ⟨harOpt, rfl⟩, harOpt,
    (isARLatentL2Optimal_iff_isARL2Optimal hr).mpr ⟨harL2Opt, rfl⟩, harL2Opt,
    isARLinearOptimal_iff_isAROptimal.mpr ⟨harOpt, rfl⟩,
    (signMismatchRatio_eq_zero_iff (by decide) H r xStar).mpr har0⟩

end Papers.arxiv_2407_11079
