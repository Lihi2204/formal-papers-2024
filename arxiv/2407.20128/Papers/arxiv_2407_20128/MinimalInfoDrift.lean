module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathima Zarin Faizal, Asuman Ozdaglar,
   Martin J. Wainwright, "Finite-Sample Guarantees for Learning Dynamics in Zero-Sum Polymatrix
   Games", arXiv:2407.20128, https://arxiv.org/abs/2407.20128. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20128.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Papers.arxiv_2407_20128.LyapunovSmoothness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Total Lyapunov Drift and Scalar Recurrence Unrolling

Formalizes the coupled drift inequality for `totLyap` and the discrete drift-unrolling building
blocks for the two-timescale minimal-information dynamics (`IsAlgPartialProcess`,
`algPartialStrategyStep`, `tdStep`) from Faizal, Ozdaglar, and Wainwright (`arXiv:2407.20128`):

1. Deterministic one-step expectation over sampled action profiles (`totLyap_step_expected_le`,
   core of `\label{LemCoupledDrift}` / `\label{EqnTotLyapDrift}`).
2. Integrability along $\delta$-good trajectories (`integrable_totLyap_of_isAlgPartialProcess`),
   conditional-expectation indicator pull-out (`condExp_indicator_mul_eq`), stochastic coupled
   drift (`integral_totLyap_succ_le`), and Nash gap integrability (`integrable_nashGap_of_process`).
3. Timescale-matched total Lyapunov drift (`integral_totLyap_succ_totalDrift_le`) and scalar
   unrolling helpers (`scalar_const_drift_unroll`,
   `scalar_invPoly_sum_rpow_le`, `scalar_invPoly_drift_unroll_gen`) used in `MinimalInfoBounds`.
-/

noncomputable section

open scoped BigOperators MeasureTheory Matrix Matrix.Norms.L2Operator ProbabilityTheory
open scoped RealInnerProductSpace
open Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2407_20128

public section

/-! ### 1. Deterministic One-Step Expectation Over Action Profiles -/

section DeterministicCore

variable {ι : Type*} {A : ι → Type*}

private lemma sum_prod_probDist_eq_one [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) :
    ∑ x : ∀ i, A i, (∏ i : ι, π i (x i)) = 1 := by
  rw [← Fintype.prod_sum π]; exact prod_eq_one fun i _ ↦ (hπ i).sum_eq_one

private lemma sum_prod_probDist_single [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) (i : ι) (f : A i → ℝ) :
    ∑ x : ∀ j, A j, (∏ j : ι, π j (x j)) * f (x i) = ∑ a : A i, π i a * f a := by
  let g (j : ι) (b : A j) : ℝ := if h : j = i then π j b * f (h ▸ b) else π j b
  have hpt (x : ∀ j, A j) : (∏ j : ι, π j (x j)) * f (x i) = ∏ j : ι, g j (x j) := by
    rw [← mul_prod_erase univ (fun j ↦ g j (x j)) (Finset.mem_univ i),
      ← mul_prod_erase univ (fun j ↦ π j (x j)) (Finset.mem_univ i),
      prod_congr rfl fun j hj ↦ show g j (x j) = π j (x j) by simp [g, ne_of_mem_erase hj]]
    simp only [g, ↓reduceDIte]; ring
  simp_rw [hpt, ← Fintype.prod_sum g, ← mul_prod_erase univ _ (Finset.mem_univ i)]
  rw [prod_eq_one fun j hj ↦ by simpa [g, ne_of_mem_erase hj] using (hπ j).sum_eq_one, mul_one]
  simp [g]

private lemma sum_prod_probDist_double [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) {i j : ι} (hji : j ≠ i)
    (f : A i → ℝ) (g : A j → ℝ) :
    ∑ x : ∀ k, A k, (∏ k : ι, π k (x k)) * f (x i) * g (x j) =
      (∑ a : A i, π i a * f a) * ∑ b : A j, π j b * g b := by
  let F (k : ι) (c : A k) : ℝ :=
    if h₁ : k = i then π k c * f (h₁ ▸ c) else if h₂ : k = j then π k c * g (h₂ ▸ c) else π k c
  have hmem : j ∈ univ.erase i := mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  have hpt (x : ∀ k, A k) : (∏ k : ι, π k (x k)) * f (x i) * g (x j) = ∏ k : ι, F k (x k) := by
    rw [← mul_prod_erase univ (fun k ↦ F k (x k)) (Finset.mem_univ i),
      ← mul_prod_erase (univ.erase i) (fun k ↦ F k (x k)) hmem,
      ← mul_prod_erase univ (fun k ↦ π k (x k)) (Finset.mem_univ i),
      ← mul_prod_erase (univ.erase i) (fun k ↦ π k (x k)) hmem,
      prod_congr rfl fun k hk ↦ show F k (x k) = π k (x k) by
        simp [F, ne_of_mem_erase hk, ne_of_mem_erase (mem_of_mem_erase hk)]]
    simp only [F, ↓reduceDIte, hji]; ring
  simp_rw [hpt, ← Fintype.prod_sum F, ← mul_prod_erase univ _ (Finset.mem_univ i),
    ← mul_prod_erase (univ.erase i) _ hmem]
  rw [prod_eq_one fun k hk ↦ by
    simpa [F, ne_of_mem_erase (mem_of_mem_erase hk), ne_of_mem_erase hk] using (hπ k).sum_eq_one,
    mul_one]
  simp [F, hji]

private def tdNoiseB [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (π q : ∀ i, A i → ℝ) (x : ∀ i, A i)
    (i : ι) (a : A i) : ℝ :=
  (q i a - expectedPayoff R π i a) -
    if a = x i then (π i a)⁻¹ * (q i a - expectedPayoff R π i a) else 0

private def tdNoiseC [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (π : ∀ i, A i → ℝ) (x : ∀ i, A i)
    (i : ι) (a : A i) : ℝ :=
  if a = x i then (π i a)⁻¹ * ((∑ j : ι, R ⟨i, a⟩ ⟨j, x j⟩) - expectedPayoff R π i a) else 0

private lemma tdStep_sub_expectedPayoff_decomp [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (α : ℝ)
    (π π' q : ∀ i, A i → ℝ) (x : ∀ i, A i) (i : ι) (a : A i) :
    tdStep R α π q x i a - expectedPayoff R π' i a =
      ((1 - α) * (q i a - expectedPayoff R π i a) +
        (expectedPayoff R π i a - expectedPayoff R π' i a)) +
        (α * tdNoiseB R π q x i a + α * tdNoiseC R π x i a) := by
  simp only [tdStep_apply, tdNoiseB, tdNoiseC]; split_ifs <;> ring

private lemma sum_prod_tdNoiseB_eq_zero [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ)
    {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) {δ : ℝ} (hδ : 0 < δ)
    (hgood : ∀ i (a : A i), δ ≤ π i a) (q : ∀ i, A i → ℝ) (i : ι) (a : A i) :
    ∑ x : ∀ j, A j, (∏ j : ι, π j (x j)) * tdNoiseB R π q x i a = 0 := by
  have hpi_ne : π i a ≠ 0 := (hδ.trans_le (hgood i a)).ne'
  let w := q i a - expectedPayoff R π i a
  rw [show ∑ x : ∀ j, A j, (∏ j : ι, π j (x j)) * tdNoiseB R π q x i a =
      (∑ x : ∀ j, A j, (∏ j : ι, π j (x j)) * w) -
      ∑ x : ∀ j, A j, (∏ j : ι, π j (x j)) * (if a = x i then (π i a)⁻¹ * w else 0) by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ ↦ by dsimp [tdNoiseB, w]; ring]
  rw [← sum_mul, sum_prod_probDist_eq_one hπ, one_mul,
    sum_prod_probDist_single hπ i (fun c ↦ if a = c then (π i a)⁻¹ * w else 0),
    sum_eq_single a (fun c _ hca ↦ by simp [Ne.symm hca]) (fun h ↦ absurd (Finset.mem_univ a) h)]
  simp only [↓reduceIte]; field_simp; ring

private lemma sum_prod_tdNoiseC_eq_zero [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hR : IsZeroSumPolymatrixGame R) {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i))
    (i : ι) (a : A i) : ∑ x : ∀ j, A j, (∏ j : ι, π j (x j)) * tdNoiseC R π x i a = 0 := by
  have hrew (x : ∀ j, A j) : (∏ j : ι, π j (x j)) * tdNoiseC R π x i a =
      ∑ j : ι, (π i a)⁻¹ * ((∏ k : ι, π k (x k)) * ((if a = x i then (1 : ℝ) else 0) *
        (R ⟨i, a⟩ ⟨j, x j⟩ - ∑ b : A j, R ⟨i, a⟩ ⟨j, b⟩ * π j b))) := by
    simp only [tdNoiseC, expectedPayoff_apply]; split_ifs
    · rw [← sum_sub_distrib, mul_sum, mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
    · simp
  simp_rw [hrew]; rw [sum_comm]; refine sum_eq_zero fun j _ ↦ ?_
  rw [← mul_sum]; refine mul_eq_zero_of_right _ ?_
  by_cases hji : j = i
  · subst hji; exact sum_eq_zero fun _ _ ↦ by simp [hR.isPolymatrixPayoff.diag_zero]
  · simp_rw [← mul_assoc]
    rw [sum_prod_probDist_double hπ hji (fun c ↦ if a = c then (1 : ℝ) else 0)
      (fun b ↦ R ⟨i, a⟩ ⟨j, b⟩ - ∑ b' : A j, R ⟨i, a⟩ ⟨j, b'⟩ * π j b')]
    have hz : ∑ b : A j, π j b * (R ⟨i, a⟩ ⟨j, b⟩ - ∑ b' : A j, R ⟨i, a⟩ ⟨j, b'⟩ * π j b') =
        0 := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, (hπ j).sum_eq_one, one_mul]
      rw [sum_congr rfl fun b _ ↦ mul_comm (π j b) _, sub_self]
    rw [hz, mul_zero]

private lemma sum_prod_tdNoiseB_mul_tdNoiseC_eq_zero [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hR : IsZeroSumPolymatrixGame R) {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i))
    (q : ∀ i, A i → ℝ) (i : ι) (a : A i) :
    ∑ x : ∀ j, A j, (∏ j : ι, π j (x j)) * (tdNoiseB R π q x i a * tdNoiseC R π x i a) = 0 := by
  have hpt (x : ∀ j, A j) : (∏ j : ι, π j (x j)) * (tdNoiseB R π q x i a * tdNoiseC R π x i a) =
      ((1 - (π i a)⁻¹) * (q i a - expectedPayoff R π i a)) *
        ((∏ j : ι, π j (x j)) * tdNoiseC R π x i a) := by
    simp only [tdNoiseB, tdNoiseC]; split_ifs <;> ring
  simp_rw [hpt, ← mul_sum, sum_prod_tdNoiseC_eq_zero hR hπ i a, mul_zero]

private lemma sum_prod_tdNoiseB_sq_le [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i))
    {δ : ℝ} (hδ : 0 < δ) (hgood : ∀ i (a : A i), δ ≤ π i a) (q : ∀ i, A i → ℝ) :
    ∑ x : ∀ j, A j, (∏ j : ι, π j (x j)) * ∑ i : ι, ∑ a : A i, (tdNoiseB R π q x i a) ^ 2 ≤
      ((maxActions A : ℝ) * (Fintype.card ι : ℝ) / δ) * qLyap R π q := by
  have h1_le : (1 : ℝ) ≤ (maxActions A : ℝ) * (Fintype.card ι : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (maxActions_pos (A := A)) Fintype.card_pos)
  have hinv : ∑ x : ∀ j, A j, (∏ j : ι, π j (x j)) *
      ∑ i : ι, ∑ a : A i, (tdNoiseB R π q x i a) ^ 2 ≤ (1 / δ) * qLyap R π q := by
    simp_rw [mul_sum]; rw [sum_comm]
    refine (sum_le_sum fun i _ ↦ ?_).trans_eq (by rw [qLyap_def, mul_sum])
    rw [sum_comm, mul_sum]; refine sum_le_sum fun a _ ↦ ?_
    let w := q i a - expectedPayoff R π i a
    have hsq : ∑ x : ∀ j, A j, (∏ j : ι, π j (x j)) * (tdNoiseB R π q x i a) ^ 2 =
        ((π i a)⁻¹ - 1) * w ^ 2 := by
      let f : A i → ℝ := fun c ↦ if a = c then (1 - (π i a)⁻¹) ^ 2 * w ^ 2 else w ^ 2
      simp_rw [show ∀ x : ∀ j, A j, (tdNoiseB R π q x i a) ^ 2 = f (x i) from fun x ↦ by
        simp only [tdNoiseB, w, f]; split_ifs <;> ring, sum_prod_probDist_single hπ i f]
      have hpi_ne : π i a ≠ 0 := (hδ.trans_le (hgood i a)).ne'
      have hsp : ∑ c : A i, π i c * f c =
          π i a * ((1 - (π i a)⁻¹) ^ 2 * w ^ 2) + ∑ c ∈ univ.erase a, π i c * w ^ 2 := by
        rw [← add_sum_erase univ _ (Finset.mem_univ a)]; simp only [f, ↓reduceIte]
        exact congrArg (_ + ·) (sum_congr rfl fun c hc ↦ by simp [(ne_of_mem_erase hc).symm])
      have her : ∑ c ∈ univ.erase a, π i c = 1 - π i a := by
        linarith [add_sum_erase univ (π i) (Finset.mem_univ a), (hπ i).sum_eq_one]
      rw [hsp, ← sum_mul, her]; field_simp; ring
    rw [hsq]; exact mul_le_mul_of_nonneg_right
      (by linarith [inv_anti₀ hδ (hgood i a), one_div δ]) (sq_nonneg w)
  exact hinv.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h1_le hδ.le) (qLyap_nonneg R π q))

private lemma sum_sq_expectedPayoff_mulVec_le [Fintype ι] [∀ i, Fintype (A i)] [DecidableEq ι]
    [∀ i, DecidableEq (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (u : ∀ i, A i → ℝ) :
    ∑ i : ι, ∑ a : A i, (expectedPayoff R u i a) ^ 2 ≤
      ‖R‖ ^ 2 * ∑ i : ι, ∑ a : A i, (u i a) ^ 2 := by
  have hmul := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec R (jointEuclidEquiv u)) 2
  rw [mul_pow, norm_sq_jointEuclidEquiv, jointL2NormSq_apply] at hmul
  rw [show ∑ i : ι, ∑ a : A i, (expectedPayoff R u i a) ^ 2 =
      ‖WithLp.toLp 2 (R *ᵥ jointVec u)‖ ^ 2 by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun a _ ↦ by
      rw [WithLp.ofLp_toLp, ← jointVec_expectedPayoff, jointVec_apply]]
  simpa [jointEuclidEquiv_toLp, WithLp.ofLp_toLp] using hmul

private lemma abs_sum_mul_expectedPayoff_le [Fintype ι] [∀ i, Fintype (A i)] [DecidableEq ι]
    [∀ i, DecidableEq (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (w v : ∀ i, A i → ℝ) :
    |∑ i : ι, ∑ a : A i, w i a * expectedPayoff R v i a| ≤
      Real.sqrt (∑ i : ι, ∑ a : A i, (w i a) ^ 2) * ‖R‖ *
        Real.sqrt (∑ i : ι, ∑ a : A i, (v i a) ^ 2) := by
  have hid : ∑ i : ι, ∑ a : A i, w i a * expectedPayoff R v i a =
      ⟪jointEuclidEquiv w, (EuclideanSpace.equiv (Σ i, A i) ℝ).symm (R *ᵥ jointVec v)⟫ := by
    rw [inner_euclideanSpace_sigma]; exact sum_congr rfl fun i _ ↦ sum_congr rfl fun a _ ↦ by
      rw [jointEuclidEquiv_apply]; change w i a * expectedPayoff R v i a = w i a * ((R *ᵥ _) _)
      rw [← jointVec_expectedPayoff, jointVec_apply]
  have hR_bd : ‖(EuclideanSpace.equiv (Σ i, A i) ℝ).symm (R *ᵥ jointVec v)‖ ≤
      ‖R‖ * ‖jointEuclidEquiv v‖ := by
    simpa [jointEuclidEquiv_toLp, WithLp.ofLp_toLp] using
      Matrix.l2_opNorm_mulVec R (jointEuclidEquiv v)
  rw [hid, ← Real.norm_eq_abs]
  exact ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hR_bd (norm_nonneg _))).trans_eq
    (by simp_rw [norm_jointEuclidEquiv, jointL2Norm_apply, jointL2NormSq_apply, mul_assoc])

private lemma sum_prod_tdNoiseC_sq_le [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i))
    {δ : ℝ} (hδ : 0 < δ) (hgood : ∀ i (a : A i), δ ≤ π i a) :
    ∑ x : ∀ j, A j, (∏ j : ι, π j (x j)) * ∑ i : ι, ∑ a : A i, (tdNoiseC R π x i a) ^ 2 ≤
      4 * (Fintype.card ι : ℝ) ^ 2 * (maxActions A : ℝ) * ‖R‖ ^ 2 / δ := by
  have hpoint (x : ∀ j, A j) : ∑ i : ι, ∑ a : A i, (tdNoiseC R π x i a) ^ 2 ≤
      (4 * (Fintype.card ι : ℝ) * ‖R‖ ^ 2) * ∑ k : ι, (π k (x k))⁻¹ ^ 2 := by
    let e_x : ∀ j, A j → ℝ := fun j b ↦ if b = x j then 1 else 0
    have hex_pi : ∑ j : ι, ∑ b : A j, (e_x j b - π j b) ^ 2 ≤ 4 * (Fintype.card ι : ℝ) := by
      refine (sum_le_sum fun j _ ↦ sum_le_sum fun b _ ↦ show (e_x j b - π j b) ^ 2 ≤
          e_x j b + π j b by
        have he0 : 0 ≤ e_x j b := by dsimp [e_x]; split_ifs <;> norm_num
        have he1 : e_x j b ≤ 1 := by dsimp [e_x]; split_ifs <;> norm_num
        nlinarith [(hπ j).nonneg b, (hπ j).le_one b, mul_nonneg he0 ((hπ j).nonneg b)]).trans ?_
      simp_rw [sum_add_distrib, (hπ _).sum_eq_one, e_x]; simp
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
    have hR_bd : ∑ i : ι, ∑ a : A i,
        ((∑ j : ι, R ⟨i, a⟩ ⟨j, x j⟩) - expectedPayoff R π i a) ^ 2 ≤
        4 * (Fintype.card ι : ℝ) * ‖R‖ ^ 2 := by
      simp_rw [show ∀ i (a : A i), (∑ j : ι, R ⟨i, a⟩ ⟨j, x j⟩) - expectedPayoff R π i a =
          expectedPayoff R (e_x - π) i a from fun i a ↦ by
        simp only [expectedPayoff_apply, Pi.sub_apply, mul_sub, sum_sub_distrib, e_x]; simp]
      exact (sum_sq_expectedPayoff_mulVec_le R (e_x - π)).trans
        ((mul_le_mul_of_nonneg_left hex_pi (sq_nonneg _)).trans_eq (by ring))
    rw [show ∑ i : ι, ∑ a : A i, (tdNoiseC R π x i a) ^ 2 = ∑ i : ι, (π i (x i))⁻¹ ^ 2 *
        ((∑ j : ι, R ⟨i, x i⟩ ⟨j, x j⟩) - expectedPayoff R π i (x i)) ^ 2 from
      sum_congr rfl fun i _ ↦ by
        rw [sum_eq_single (x i) (fun a _ hax ↦ by simp [tdNoiseC, hax])
          (fun hx ↦ absurd (Finset.mem_univ (x i)) hx)]
        simp only [tdNoiseC, ↓reduceIte, mul_pow]]
    refine (sum_le_sum fun i _ ↦ mul_le_mul (single_le_sum (f := fun k ↦ (π k (x k))⁻¹ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) (single_le_sum (f := fun a ↦
          ((∑ j : ι, R ⟨i, a⟩ ⟨j, x j⟩) - expectedPayoff R π i a) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (x i)))
      (sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)).trans ?_
    rw [← mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right hR_bd (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum_inv : ∑ x : ∀ j, A j, (∏ j : ι, π j (x j)) * ∑ k : ι, (π k (x k))⁻¹ ^ 2 ≤
      (Fintype.card ι : ℝ) * (maxActions A : ℝ) / δ := by
    simp_rw [mul_sum]; rw [sum_comm]
    have h1 (k : ι) : ∑ x : ∀ j, A j, (∏ j : ι, π j (x j)) * (π k (x k))⁻¹ ^ 2 ≤
        (Fintype.card (A k) : ℝ) * (1 / δ) := by
      rw [sum_prod_probDist_single hπ k (fun b ↦ (π k b)⁻¹ ^ 2)]
      refine (sum_le_sum fun b _ ↦ show π k b * (π k b)⁻¹ ^ 2 ≤ 1 / δ by
        have hpb := (hδ.trans_le (hgood k b)).ne'
        rw [show π k b * (π k b)⁻¹ ^ 2 = (π k b)⁻¹ by field_simp, one_div]
        exact inv_anti₀ hδ (hgood k b)).trans_eq (by simp)
    have h2 : ∑ k : ι, (Fintype.card (A k) : ℝ) ≤ (Fintype.card ι : ℝ) * (maxActions A : ℝ) :=
      (sum_le_sum fun k _ ↦ (Nat.cast_le (α := ℝ)).mpr (card_le_maxActions k)).trans_eq (by simp)
    exact ((sum_le_sum fun k _ ↦ h1 k).trans_eq (by rw [← sum_mul])).trans
      ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring))
  calc ∑ x : ∀ j, A j, (∏ j : ι, π j (x j)) * ∑ i : ι, ∑ a : A i, (tdNoiseC R π x i a) ^ 2
      ≤ ∑ x : ∀ j, A j, (4 * (Fintype.card ι : ℝ) * ‖R‖ ^ 2) *
          ((∏ j : ι, π j (x j)) * ∑ k : ι, (π k (x k))⁻¹ ^ 2) :=
        sum_le_sum fun x _ ↦ (mul_le_mul_of_nonneg_left (hpoint x)
          (prod_nonneg fun j _ ↦ (hπ j).nonneg _)).trans_eq (by ring)
    _ = (4 * (Fintype.card ι : ℝ) * ‖R‖ ^ 2) *
          ∑ x : ∀ j, A j, (∏ j : ι, π j (x j)) * ∑ k : ι, (π k (x k))⁻¹ ^ 2 := by rw [← mul_sum]
    _ ≤ (4 * (Fintype.card ι : ℝ) * ‖R‖ ^ 2) *
          ((Fintype.card ι : ℝ) * (maxActions A : ℝ) / δ) :=
        mul_le_mul_of_nonneg_left hsum_inv (by positivity)
    _ = 4 * (Fintype.card ι : ℝ) ^ 2 * (maxActions A : ℝ) * ‖R‖ ^ 2 / δ := by ring

private lemma sum_sq_regBestResp_sub_prob_le [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (τ : ℝ) {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i))
    (q : ∀ i, A i → ℝ) :
    ∑ i : ι, ∑ a : A i, (regBestResp τ (q i) a - π i a) ^ 2 ≤ 2 * (Fintype.card ι : ℝ) := by
  refine (sum_le_sum fun i _ ↦ sum_le_sum fun a _ ↦ show (regBestResp τ (q i) a - π i a) ^ 2 ≤
      regBestResp τ (q i) a + π i a by
    nlinarith [(isProbDist_regBestResp τ (q i)).nonneg a, (isProbDist_regBestResp τ (q i)).le_one a,
      (hπ i).nonneg a, (hπ i).le_one a,
      mul_nonneg ((isProbDist_regBestResp τ (q i)).nonneg a) ((hπ i).nonneg a)]).trans_eq ?_
  simp_rw [sum_add_distrib, (isProbDist_regBestResp τ _).sum_eq_one, (hπ _).sum_eq_one]; simp; ring

private lemma gradStratLyap_inner_regBestResp_perturbation_half_le [Fintype ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [DecidableEq ι] [∀ i, DecidableEq (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ : ℝ} (hτ : 0 < τ) (π u : ∀ i, A i → ℝ) :
    ∑ i : ι, ∑ a : A i, gradStratLyap R τ π i a *
          (regBestResp τ (u i) a - regBestResp τ (expectedPayoff R π i) a) ≤
      (1 / 2 : ℝ) * (‖R‖ * Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (qLyap R π u) / τ) := by
  set q := expectedPayoff R π
  set σq := fun i ↦ regBestResp τ (q i); set σu := fun i ↦ regBestResp τ (u i)
  have hσq : ∀ i, IsProbDist (σq i) := fun i ↦ isProbDist_regBestResp τ (q i)
  have hσu : ∀ i, IsProbDist (σu i) := fun i ↦ isProbDist_regBestResp τ (u i)
  have hlhs : ∑ i : ι, ∑ a : A i, gradStratLyap R τ π i a * (σu i a - σq i a) =
      ∑ j : ι, ∑ b : A j, (σq j b - σu j b) * expectedPayoff R σu j b := by
    rw [sum_gradStratLyap_mul R τ π (fun i a ↦ σu i a - σq i a)]
    simp_rw [show ∀ j b, expectedPayoff R (fun i a ↦ σu i a - σq i a) j b =
        expectedPayoff R σu j b - expectedPayoff R σq j b from fun _ _ ↦ by
      simp only [expectedPayoff_apply, mul_sub, sum_sub_distrib], mul_sub, sub_mul, sum_sub_distrib]
    rw [hR.sum_payoff_eq_zero hσq, hR.sum_payoff_eq_zero hσu]
  have hW_eq : ∑ i : ι, ∑ a : A i, (q i a - u i a) ^ 2 = qLyap R π u := by
    rw [qLyap_def]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have hσ_diff := hW_eq ▸ l2_norm_joint_regBestResp_sub_le_half hτ q u
  have hσu_norm : Real.sqrt (∑ i : ι, ∑ a : A i, (σu i a) ^ 2) ≤ Real.sqrt (Fintype.card ι : ℝ) :=
    Real.sqrt_le_sqrt <| (sum_le_sum fun i _ ↦ sum_le_sum fun a _ ↦ show (σu i a) ^ 2 ≤ σu i a by
      nlinarith [mul_nonneg ((hσu i).nonneg a) (sub_nonneg.mpr ((hσu i).le_one a))]).trans_eq
      (by simp [(hσu _).sum_eq_one])
  rw [hlhs]; have hcs := (le_abs_self _).trans (abs_sum_mul_expectedPayoff_le R (σq - σu) σu)
  simp only [Pi.sub_apply] at hcs
  exact (hcs.trans (mul_le_mul (mul_le_mul_of_nonneg_right hσ_diff (norm_nonneg R)) hσu_norm
    (Real.sqrt_nonneg _) (by positivity))).trans_eq (by ring)

private lemma young_coeff_lt_log_two : (1 / 2 + 2 * Real.sqrt 2) ^ 2 / 16 < Real.log 2 := by
  have hsqrt : Real.sqrt 2 < (1.4143 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hnum : (1 / 2 + 2 * Real.sqrt 2) ^ 2 / 16 < (0.6925 : ℝ) := by nlinarith [Real.sqrt_nonneg 2]
  linarith [Real.log_two_gt_d9]

private lemma totLyap_step_q_exp [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hR : IsZeroSumPolymatrixGame R) (α : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) (hgood : ∀ i (a : A i), δ ≤ π i a)
    (π' q : ∀ i, A i → ℝ) :
    ∑ x : ∀ i, A i, (∏ i : ι, π i (x i)) * qLyap R π' (tdStep R α π q x) =
      (1 - α) ^ 2 * qLyap R π q + 2 * (1 - α) * ∑ i : ι, ∑ a : A i,
          (q i a - expectedPayoff R π i a) * (expectedPayoff R π i a - expectedPayoff R π' i a) +
        (∑ i : ι, ∑ a : A i, (expectedPayoff R π i a - expectedPayoff R π' i a) ^ 2) +
        α ^ 2 * ∑ x : ∀ i, A i, (∏ i : ι, π i (x i)) *
          ∑ i : ι, ∑ a : A i, (tdNoiseB R π q x i a) ^ 2 +
        α ^ 2 * ∑ x : ∀ i, A i, (∏ i : ι, π i (x i)) *
          ∑ i : ι, ∑ a : A i, (tdNoiseC R π x i a) ^ 2 := by
  let w (i : ι) (a : A i) := q i a - expectedPayoff R π i a
  let D (i : ι) (a : A i) := expectedPayoff R π i a - expectedPayoff R π' i a
  have hm (x : ∀ i, A i) (i : ι) (a : A i) : (∏ j : ι, π j (x j)) *
      (tdStep R α π q x i a - expectedPayoff R π' i a) ^ 2 =
      (∏ j : ι, π j (x j)) * ((1 - α) * w i a + D i a) ^ 2 +
      (2 * ((1 - α) * w i a + D i a) * α) * ((∏ j : ι, π j (x j)) * tdNoiseB R π q x i a) +
      (2 * ((1 - α) * w i a + D i a) * α) * ((∏ j : ι, π j (x j)) * tdNoiseC R π x i a) +
      α ^ 2 * ((∏ j : ι, π j (x j)) * (tdNoiseB R π q x i a) ^ 2) +
      (2 * α ^ 2) * ((∏ j : ι, π j (x j)) * (tdNoiseB R π q x i a * tdNoiseC R π x i a)) +
      α ^ 2 * ((∏ j : ι, π j (x j)) * (tdNoiseC R π x i a) ^ 2) := by
    rw [tdStep_sub_expectedPayoff_decomp R α π π' q x i a]; dsimp [w, D]; ring
  have hvan (f : (∀ i, A i) → ∀ i, A i → ℝ) (hf : ∀ i a, ∑ x, (∏ j, π j (x j)) * f x i a = 0)
      (c : ∀ i, A i → ℝ) : ∑ x, ∑ i, ∑ a : A i, c i a * ((∏ j, π j (x j)) * f x i a) = 0 := by
    rw [sum_comm]; refine sum_eq_zero fun i _ ↦ ?_; rw [sum_comm]
    exact sum_eq_zero fun a _ ↦ by rw [← mul_sum, hf i a, mul_zero]
  have hfac (c : ℝ) (f : (∀ i, A i) → ∀ i, A i → ℝ) :
      ∑ x, ∑ i, ∑ a : A i, c * ((∏ j, π j (x j)) * f x i a) =
        c * ∑ x, (∏ j, π j (x j)) * ∑ i, ∑ a : A i, f x i a := by
    rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by simp only [mul_sum]
  have hdet : ∑ i : ι, ∑ a : A i, ((1 - α) * w i a + D i a) ^ 2 = (1 - α) ^ 2 * qLyap R π q +
      2 * (1 - α) * (∑ i : ι, ∑ a : A i, w i a * D i a) + ∑ i : ι, ∑ a : A i, (D i a) ^ 2 := by
    simp_rw [show ∀ i (a : A i), ((1 - α) * w i a + D i a) ^ 2 =
        (1 - α) ^ 2 * (w i a) ^ 2 + 2 * (1 - α) * (w i a * D i a) + (D i a) ^ 2 from
        fun _ _ ↦ by ring, sum_add_distrib, ← mul_sum]; rw [qLyap_def]
  have ht1 : ∑ x : ∀ j, A j, ∑ i : ι, ∑ a : A i,
        (∏ j : ι, π j (x j)) * ((1 - α) * w i a + D i a) ^ 2 =
      ∑ i : ι, ∑ a : A i, ((1 - α) * w i a + D i a) ^ 2 := by
    simp_rw [← mul_sum, ← sum_mul, sum_prod_probDist_eq_one hπ, one_mul]
  rw [show ∑ x : ∀ i, A i, (∏ i : ι, π i (x i)) * qLyap R π' (tdStep R α π q x) =
      ∑ x : ∀ i, A i, ∑ i : ι, ∑ a : A i,
        (∏ j : ι, π j (x j)) * (tdStep R α π q x i a - expectedPayoff R π' i a) ^ 2 from
    sum_congr rfl fun x _ ↦ by rw [qLyap_def, mul_sum]; simp_rw [mul_sum]]
  simp_rw [hm, sum_add_distrib]
  rw [ht1, hvan (tdNoiseB R π q) (sum_prod_tdNoiseB_eq_zero R hπ hδ hgood q) _,
    hvan (tdNoiseC R π) (sum_prod_tdNoiseC_eq_zero hR hπ) _,
    hvan (fun x i a ↦ tdNoiseB R π q x i a * tdNoiseC R π x i a)
      (sum_prod_tdNoiseB_mul_tdNoiseC_eq_zero hR hπ q) _,
    hfac (α ^ 2) (fun x i a ↦ (tdNoiseB R π q x i a) ^ 2),
    hfac (α ^ 2) (fun x i a ↦ (tdNoiseC R π x i a) ^ 2), add_zero, add_zero, add_zero, hdet]

private lemma totLyap_step_D_sq_le [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ)
    (τ β : ℝ) {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) (q : ∀ i, A i → ℝ) :
    ∑ i : ι, ∑ a : A i,
        (expectedPayoff R π i a - expectedPayoff R (algPartialStrategyStep τ β π q) i a) ^ 2 ≤
      4 * (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * β ^ 2 := by
  let σu : ∀ i, A i → ℝ := fun i ↦ regBestResp τ (q i)
  have h1 := (sum_congr rfl fun i _ ↦ sum_congr rfl fun a _ ↦ congrArg (· ^ 2) (show
      expectedPayoff R π i a - expectedPayoff R (algPartialStrategyStep τ β π q) i a =
        expectedPayoff R (fun j b ↦ -β * (σu j b - π j b)) i a by
      simp only [expectedPayoff_apply, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ ↦ sum_congr rfl fun b _ ↦ by
        rw [algPartialStrategyStep_apply]; ring)).le.trans (sum_sq_expectedPayoff_mulVec_le R _)
  have hsq : ∑ i : ι, ∑ a : A i, (-β * (σu i a - π i a)) ^ 2 ≤
      β ^ 2 * (4 * (Fintype.card ι : ℝ)) := by
    rw [show ∑ i : ι, ∑ a : A i, (-β * (σu i a - π i a)) ^ 2 =
        β ^ 2 * ∑ i : ι, ∑ a : A i, (σu i a - π i a) ^ 2 by
      simp_rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring]
    exact mul_le_mul_of_nonneg_left ((sum_sq_regBestResp_sub_prob_le τ hπ q).trans
      (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)])) (sq_nonneg _)
  exact (h1.trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))).trans_eq (by ring)

private lemma two_mul_sub_neg_mul_le {α β s : ℝ} (h1ab : 0 ≤ (1 - α) * β) :
    2 * (1 - α) * (-β * s) ≤ (1 - α) * β * (2 * |s|) :=
  (show 2 * (1 - α) * (-β * s) = 2 * ((1 - α) * β) * (-s) by ring).trans_le
    ((mul_le_mul_of_nonneg_left (neg_le_abs s) (mul_nonneg zero_le_two h1ab)).trans_eq (by ring))

private lemma totLyap_step_cross_M2 [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ r α β : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hr : r ∈ Set.Ioo 0 (1 / 2))
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1)
    {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) (q : ∀ i, A i → ℝ) :
    2 * (1 - α) * (-β * ∑ i : ι, ∑ a : A i, (q i a - expectedPayoff R π i a) *
        expectedPayoff R (fun j ↦ regBestResp τ (expectedPayoff R π j) - π j) i a) ≤
      β * (‖R‖ ^ 2 / (r * τ ^ 3)) * qLyap R π q + 2 * r * β * stratLyap R τ π := by
  let V := stratLyap R τ π; let W := qLyap R π q
  let w (i : ι) (a : A i) := q i a - expectedPayoff R π i a
  let σq := fun j ↦ regBestResp τ (expectedPayoff R π j)
  have hW_nn : 0 ≤ W := qLyap_nonneg R π q; have hV_nn : 0 ≤ V := stratLyap_nonneg hR hτ0.le hπ
  have h1ab : 0 ≤ (1 - α) * β ∧ (1 - α) * β ≤ β :=
    ⟨mul_nonneg (sub_nonneg.mpr hα.2) hβ.1, by nlinarith only [hα.1, hβ.1]⟩
  have hV_rt : Real.sqrt (∑ i : ι, ∑ a : A i, (σq i a - π i a) ^ 2) ≤ Real.sqrt (2 / τ * V) :=
    Real.sqrt_le_sqrt <| by
      rw [div_mul_eq_mul_div, le_div_iff₀' hτ0]
      nlinarith [stratLyap_ge_half_tau_mul_norm_sq hR hτ0 hπ]
  have hcs2 : 2 * |∑ i : ι, ∑ a : A i, w i a * expectedPayoff R (fun j ↦ σq j - π j) i a| ≤
      2 * (Real.sqrt W * ‖R‖ * Real.sqrt (2 / τ * V)) :=
    mul_le_mul_of_nonneg_left ((abs_sum_mul_expectedPayoff_le R w (fun j ↦ σq j - π j)).trans
      (by rw [show ∑ i, ∑ a, (w i a) ^ 2 = W from (qLyap_def R π q).symm]
          exact mul_le_mul_of_nonneg_left hV_rt (by positivity))) (by norm_num)
  have hyoung2 : 2 * (Real.sqrt W * ‖R‖ * Real.sqrt (2 / τ * V)) ≤
      ‖R‖ ^ 2 / (r * τ) * W + 2 * r * V := by
    have h2ab : 2 * (‖R‖ * Real.sqrt W / Real.sqrt (r * τ)) * Real.sqrt (2 * r * V) =
        2 * (Real.sqrt W * ‖R‖ * Real.sqrt (2 / τ * V)) := by
      rw [show 2 * r * V = r * (2 * V) by ring, Real.sqrt_mul hr.1.le (2 * V),
        Real.sqrt_mul hr.1.le τ, show 2 / τ * V = (2 * V) / τ by ring,
        Real.sqrt_div (mul_nonneg zero_le_two hV_nn)]
      have hr_ne := (Real.sqrt_pos.mpr hr.1).ne'; have ht_ne := (Real.sqrt_pos.mpr hτ0).ne'
      field_simp
    have ha : (‖R‖ * Real.sqrt W / Real.sqrt (r * τ)) ^ 2 = ‖R‖ ^ 2 / (r * τ) * W := by
      rw [div_pow, mul_pow, Real.sq_sqrt hW_nn, Real.sq_sqrt (mul_pos hr.1 hτ0).le]; ring
    have hb : (Real.sqrt (2 * r * V)) ^ 2 = 2 * r * V :=
      Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two hr.1.le) hV_nn)
    nlinarith only [sq_nonneg (‖R‖ * Real.sqrt W / Real.sqrt (r * τ) - Real.sqrt (2 * r * V)),
      h2ab, ha, hb]
  have htau3 : ‖R‖ ^ 2 / (r * τ) * W ≤ ‖R‖ ^ 2 / (r * τ ^ 3) * W :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _)
      (mul_pos hr.1 (pow_pos hτ0 3)) (mul_le_mul_of_nonneg_left (by
        nlinarith only [mul_nonneg hτ0.le (sub_nonneg.mpr hτ1), sq_nonneg τ, hτ0, hτ1]) hr.1.le))
      hW_nn
  exact ((two_mul_sub_neg_mul_le h1ab.1).trans (mul_le_mul h1ab.2
    ((hcs2.trans hyoung2).trans (add_le_add htau3 le_rfl)) (by positivity) hβ.1)).trans_eq (by ring)

private lemma young_AB_bound {N r τ W Rnorm Amax : ℝ} (hN : 0 ≤ N)
    (hr : r ∈ Set.Ioo 0 (1 / 2)) (hτ : 0 < τ) (hW : 0 ≤ W) (hlog : Real.log 2 ≤ Real.log Amax) :
    (1 / 2 + 2 * Real.sqrt 2) * (Rnorm * Real.sqrt N * Real.sqrt W / τ) ≤
      N * τ * Real.log Amax + 2 * Rnorm ^ 2 / (r * τ ^ 3) * W := by
  let X : ℝ := ((1 / 2 + 2 * Real.sqrt 2) / (2 * Real.sqrt 2)) * Real.sqrt (N * r * τ)
  let Y : ℝ := Real.sqrt 2 * Rnorm * Real.sqrt W / Real.sqrt (r * τ ^ 3)
  have h2XY : 2 * X * Y = (1 / 2 + 2 * Real.sqrt 2) * (Rnorm * Real.sqrt N * Real.sqrt W / τ) := by
    dsimp [X, Y]
    rw [show Real.sqrt (N * r * τ) = Real.sqrt N * Real.sqrt r * Real.sqrt τ by
        rw [Real.sqrt_mul (mul_nonneg hN hr.1.le), Real.sqrt_mul hN],
      show Real.sqrt (r * τ ^ 3) = Real.sqrt r * (τ * Real.sqrt τ) by
        rw [Real.sqrt_mul hr.1.le, show τ ^ 3 = τ ^ 2 * τ by ring,
          Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq hτ.le]]
    have hs2 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hsr := (Real.sqrt_pos.mpr hr.1).ne'; have hst := (Real.sqrt_pos.mpr hτ).ne'
    field_simp
  have hX2 : X ^ 2 ≤ N * τ * Real.log Amax := by
    have hX2_eq : X ^ 2 = ((1 / 2 + 2 * Real.sqrt 2) ^ 2 / 8) * (N * τ) * r := by
      dsimp [X]; rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (mul_nonneg (mul_nonneg hN hr.1.le) hτ.le)]; norm_num; ring
    have hr_bd : ((1 / 2 + 2 * Real.sqrt 2) ^ 2 / 8) * (N * τ) * r ≤
        ((1 / 2 + 2 * Real.sqrt 2) ^ 2 / 16) * (N * τ) :=
      (mul_le_mul_of_nonneg_left hr.2.le (by positivity)).trans_eq (by ring)
    exact (hX2_eq ▸ hr_bd.trans (mul_le_mul_of_nonneg_right
      (young_coeff_lt_log_two.le.trans hlog) (mul_nonneg hN hτ.le))).trans_eq (by ring)
  have hY2 : Y ^ 2 = 2 * Rnorm ^ 2 / (r * τ ^ 3) * W := by
    dsimp [Y]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hW,
      Real.sq_sqrt (mul_nonneg hr.1.le (pow_nonneg hτ.le 3))]; ring
  nlinarith only [sq_nonneg (X - Y), h2XY, hX2, hY2]

private lemma totLyap_step_V_bound [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ β : ℝ} (hτ0 : 0 < τ) (hβ : β ∈ Set.Icc 0 1)
    {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) (q : ∀ i, A i → ℝ) :
    stratLyap R τ (algPartialStrategyStep τ β π q) ≤
      (1 - β) * stratLyap R τ π + β * (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) +
        β * ∑ i : ι, ∑ a : A i, gradStratLyap R τ π i a *
          (regBestResp τ (q i) a - regBestResp τ (expectedPayoff R π i) a) +
        4 * (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * β ^ 2 / τ := by
  let π' := algPartialStrategyStep τ β π q
  let σq := fun i ↦ regBestResp τ (expectedPayoff R π i); let σu := fun i ↦ regBestResp τ (q i)
  have hV_taylor := stratLyap_le_add_grad_add_sq R hτ0 π π'
  have hgrad : ∑ i : ι, ∑ a : A i, gradStratLyap R τ π i a * (π' i a - π i a) =
      β * (∑ i : ι, ∑ a : A i, gradStratLyap R τ π i a * (σq i a - π i a)) +
        β * (∑ i : ι, ∑ a : A i, gradStratLyap R τ π i a * (σu i a - σq i a)) := by
    simp_rw [show ∀ i (a : A i), gradStratLyap R τ π i a * (π' i a - π i a) =
        β * (gradStratLyap R τ π i a * (σq i a - π i a)) +
          β * (gradStratLyap R τ π i a * (σu i a - σq i a)) from fun i a ↦ by
        simp only [π', algPartialStrategyStep_apply, σq, σu]; ring, sum_add_distrib, ← mul_sum]
  have hquad : (‖R‖ ^ 2 / (2 * τ)) * ∑ i : ι, ∑ a : A i, (π' i a - π i a) ^ 2 ≤
      4 * (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * β ^ 2 / τ := by
    have hsq : ∑ i : ι, ∑ a : A i, (π' i a - π i a) ^ 2 =
        β ^ 2 * ∑ i : ι, ∑ a : A i, (σu i a - π i a) ^ 2 := by
      simp_rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
        simp only [π', algPartialStrategyStep_apply, σu]; ring
    have h1 : (‖R‖ ^ 2 / (2 * τ)) * (β ^ 2 * ∑ i : ι, ∑ a : A i, (σu i a - π i a) ^ 2) ≤
        (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * β ^ 2 / τ :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sum_sq_regBestResp_sub_prob_le τ hπ q) (sq_nonneg β)) (by positivity)).trans_eq
        (by field_simp [hτ0.ne'])
    exact (hsq ▸ h1).trans (div_le_div_of_nonneg_right
      (by linarith only [show (0 : ℝ) ≤ (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * β ^ 2 by positivity])
      hτ0.le)
  have hneg := mul_le_mul_of_nonneg_left (gradStratLyap_inner_regBestResp_sub_le hR hτ0 hπ) hβ.1
  rw [hgrad] at hV_taylor; linarith only [hV_taylor, hquad, hneg]

private lemma totLyap_step_AB_bound [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ r α β : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hr : r ∈ Set.Ioo 0 (1 / 2))
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hA2 : 2 ≤ maxActions A)
    (π q : ∀ i, A i → ℝ) :
    β * (∑ i : ι, ∑ a : A i, gradStratLyap R τ π i a *
        (regBestResp τ (q i) a - regBestResp τ (expectedPayoff R π i) a)) +
      2 * (1 - α) * (-β * ∑ i : ι, ∑ a : A i, (q i a - expectedPayoff R π i a) *
        expectedPayoff R (fun i ↦ regBestResp τ (q i) -
          regBestResp τ (expectedPayoff R π i)) i a) ≤
      β * ((Fintype.card ι : ℝ) * τ * Real.log (maxActions A) +
        2 * ‖R‖ ^ 2 / (r * τ ^ 3) * qLyap R π q) := by
  let N : ℝ := (Fintype.card ι : ℝ); let W := qLyap R π q
  let σq := fun i ↦ regBestResp τ (expectedPayoff R π i); let σu := fun i ↦ regBestResp τ (q i)
  let w (i : ι) (a : A i) := q i a - expectedPayoff R π i a
  have h1ab : 0 ≤ (1 - α) * β ∧ (1 - α) * β ≤ β :=
    ⟨mul_nonneg (sub_nonneg.mpr hα.2) hβ.1, by nlinarith only [hα.1, hβ.1]⟩
  have hlog2 : Real.log 2 ≤ Real.log (maxActions A : ℝ) :=
    Real.log_le_log (by norm_num) ((Nat.cast_le (α := ℝ)).mpr hA2)
  have hTermA := gradStratLyap_inner_regBestResp_perturbation_half_le hR hτ0 π q
  have hTermB : 2 * (1 - α) * (-β * ∑ i : ι, ∑ a : A i,
        w i a * expectedPayoff R (fun j ↦ σu j - σq j) i a) ≤
      β * (2 * Real.sqrt 2 * (‖R‖ * Real.sqrt N * Real.sqrt W / τ)) := by
    have hdiff : Real.sqrt (∑ i : ι, ∑ a : A i, (σu i a - σq i a) ^ 2) ≤
        Real.sqrt 2 * Real.sqrt N :=
      (Real.sqrt_le_sqrt (sum_sq_regBestResp_sub_prob_le τ
        (fun i ↦ isProbDist_regBestResp τ _) q)).trans_eq (Real.sqrt_mul (by norm_num) N)
    have hcs := abs_sum_mul_expectedPayoff_le R w (fun j ↦ σu j - σq j)
    rw [show ∑ i, ∑ a, (w i a) ^ 2 = W from (qLyap_def R π q).symm] at hcs
    have hcs2 : 2 * |∑ i : ι, ∑ a : A i, w i a * expectedPayoff R (fun j ↦ σu j - σq j) i a| ≤
        2 * Real.sqrt 2 * (‖R‖ * Real.sqrt N * Real.sqrt W / τ) :=
      ((mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hdiff (by positivity)))
        (by norm_num)).trans_eq (by ring)).trans <| mul_le_mul_of_nonneg_left
          ((le_div_iff₀ hτ0).mpr (mul_le_of_le_one_right (by positivity) hτ1)) (by positivity)
    exact (two_mul_sub_neg_mul_le h1ab.1).trans (mul_le_mul h1ab.2 hcs2 (by positivity) hβ.1)
  have hyoung : (1 / 2 + 2 * Real.sqrt 2) * (‖R‖ * Real.sqrt N * Real.sqrt W / τ) ≤
      N * τ * Real.log (maxActions A) + 2 * ‖R‖ ^ 2 / (r * τ ^ 3) * W :=
    young_AB_bound (Nat.cast_nonneg (Fintype.card ι)) hr hτ0 (qLyap_nonneg R π q) hlog2
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hTermA hβ.1) hTermB
  dsimp only [N, W, σu, σq, w] at hsum hyoung
  exact (hsum.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hyoung hβ.1)

/-- Deterministic one-step expected total Lyapunov drift (`\label{SecLemCoupledDrift}`, core of
`\label{LemCoupledDrift}` / `\label{EqnTotLyapDrift}`). Requires `τ ≤ 1`. -/
theorem totLyap_step_expected_le [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ r δ α β : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hr : r ∈ Set.Ioo 0 (1 / 2))
    (hδ : 0 < δ) (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1)
    {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i))
    (hgood : ∀ i (a : A i), δ ≤ π i a) (q : ∀ i, A i → ℝ) :
    ∑ x : ∀ i, A i, (∏ i : ι, π i (x i)) *
        totLyap R τ (algPartialStrategyStep τ β π q) (tdStep R α π q x) ≤
      (1 - β * (1 - 2 * r)) * stratLyap R τ π +
        (1 - α + α ^ 2 * ((maxActions A : ℝ) * (Fintype.card ι : ℝ) / δ) +
          β * (3 * ‖R‖ ^ 2 / (r * τ ^ 3))) * qLyap R π q +
        2 * (Fintype.card ι : ℝ) * τ * β * Real.log (maxActions A) +
        8 * (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * β ^ 2 / τ +
        4 * (Fintype.card ι : ℝ) ^ 2 * (maxActions A : ℝ) * ‖R‖ ^ 2 / δ * α ^ 2 := by
  let π' := algPartialStrategyStep τ β π q
  let σq := fun i ↦ regBestResp τ (expectedPayoff R π i); let σu := fun i ↦ regBestResp τ (q i)
  let w (i : ι) (a : A i) := q i a - expectedPayoff R π i a
  have htot_split : ∑ x : ∀ i, A i, (∏ i : ι, π i (x i)) * totLyap R τ π' (tdStep R α π q x) =
      stratLyap R τ π' + ∑ x : ∀ i, A i, (∏ i : ι, π i (x i)) * qLyap R π' (tdStep R α π q x) := by
    simp_rw [totLyap_def, mul_add, sum_add_distrib, ← sum_mul, sum_prod_probDist_eq_one hπ, one_mul]
  have hV_step := totLyap_step_V_bound hR hτ0 hβ hπ q
  have hQ_exp := totLyap_step_q_exp hR α hδ hπ hgood π' q
  have hD_sq_le : ∑ i : ι, ∑ a : A i, (expectedPayoff R π i a - expectedPayoff R π' i a) ^ 2 ≤
      4 * (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * β ^ 2 / τ :=
    (le_div_iff₀ hτ0).mpr ((mul_le_mul_of_nonneg_right (totLyap_step_D_sq_le R τ β hπ q)
      hτ0.le).trans (mul_le_of_le_one_right (by positivity) hτ1))
  have hcross_split :
      ∑ i : ι, ∑ a : A i, w i a * (expectedPayoff R π i a - expectedPayoff R π' i a) =
      -β * (∑ i : ι, ∑ a : A i, w i a * expectedPayoff R (fun j ↦ σu j - σq j) i a) +
        -β * (∑ i : ι, ∑ a : A i, w i a * expectedPayoff R (fun j ↦ σq j - π j) i a) := by
    have hD (i : ι) (a : A i) : expectedPayoff R π i a - expectedPayoff R π' i a =
        -β * (expectedPayoff R (fun j ↦ σu j - σq j) i a +
          expectedPayoff R (fun j ↦ σq j - π j) i a) := by
      simp only [expectedPayoff_apply, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ ↦ sum_congr rfl fun b _ ↦ by
        simp only [π', algPartialStrategyStep_apply, σu, σq, Pi.sub_apply]; ring
    simp_rw [hD, show ∀ i (a : A i), w i a * (-β * (expectedPayoff R (fun j ↦ σu j - σq j) i a +
        expectedPayoff R (fun j ↦ σq j - π j) i a)) = -β * (w i a * expectedPayoff R
          (fun j ↦ σu j - σq j) i a) + -β * (w i a * expectedPayoff R (fun j ↦ σq j - π j) i a)
        from fun _ _ ↦ by ring, sum_add_distrib, ← mul_sum]
  have hcross_M2 := totLyap_step_cross_M2 hR hτ0 hτ1 hr hα hβ hπ q
  have hB_var := mul_le_mul_of_nonneg_left (sum_prod_tdNoiseB_sq_le R hπ hδ hgood q) (sq_nonneg α)
  have hC_var := mul_le_mul_of_nonneg_left (sum_prod_tdNoiseC_sq_le R hπ hδ hgood) (sq_nonneg α)
  have h1sub_alpha : (1 - α) ^ 2 * qLyap R π q ≤ (1 - α) * qLyap R π q :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hα.1, hα.2]) (qLyap_nonneg R π q)
  have hring_W : (1 - α + α ^ 2 * ((maxActions A : ℝ) * (Fintype.card ι : ℝ) / δ) +
        β * (3 * ‖R‖ ^ 2 / (r * τ ^ 3))) * qLyap R π q = (1 - α) * qLyap R π q +
      α ^ 2 * ((maxActions A : ℝ) * (Fintype.card ι : ℝ) / δ * qLyap R π q) +
      β * (3 * ‖R‖ ^ 2 / (r * τ ^ 3)) * qLyap R π q := by ring
  have hring_8 : 4 * (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * β ^ 2 / τ +
      4 * (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * β ^ 2 / τ =
      8 * (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * β ^ 2 / τ := by ring
  rw [htot_split, hQ_exp, hcross_split, mul_add]
  by_cases hA : maxActions A = 1
  · have hsub (i : ι) : Subsingleton (A i) :=
      Fintype.card_le_one_iff_subsingleton.mp (hA ▸ card_le_maxActions i)
    have hp1 (i : ι) {p : A i → ℝ} (hp : IsProbDist p) (a : A i) : p a = 1 := by
      simpa [sum_eq_single a (fun c _ hca ↦ absurd ((hsub i).elim c a) hca)
        (fun ha ↦ absurd (Finset.mem_univ a) ha)] using hp.sum_eq_one
    have hσ_eq : ∀ i, regBestResp τ (q i) = regBestResp τ (expectedPayoff R π i) := fun i ↦
      funext fun a ↦ (hp1 i (isProbDist_regBestResp τ _) a).trans
        (hp1 i (isProbDist_regBestResp τ _) a).symm
    have hV0 : stratLyap R τ π = 0 := by
      rw [stratLyap_eq_sum_regBestResp R hτ0 π, sum_add_distrib,
        (sum_congr rfl fun i _ ↦ sum_congr rfl fun a _ ↦ by
          rw [hp1 i (isProbDist_regBestResp τ _) a, hp1 i (hπ i) a]).trans
          (hR.sum_payoff_eq_zero hπ), sum_eq_zero fun i _ ↦ by
          have hc1 : Fintype.card (A i) = 1 :=
            Nat.le_antisymm (hA ▸ card_le_maxActions i) Fintype.card_pos
          have hle := finiteShannonEntropy_le_log_card
            (isProbDist_regBestResp τ (expectedPayoff R π i))
          rw [hc1, Nat.cast_one, Real.log_one] at hle
          rw [le_antisymm hle (finiteShannonEntropy_nonneg (isProbDist_regBestResp τ _)), mul_zero],
        add_zero]
    have h3w : β * (‖R‖ ^ 2 / (r * τ ^ 3)) * qLyap R π q ≤
        β * (3 * ‖R‖ ^ 2 / (r * τ ^ 3)) * qLyap R π q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (by nlinarith [sq_nonneg ‖R‖]) (mul_pos hr.1 (pow_pos hτ0 3)).le) hβ.1)
        (qLyap_nonneg R π q)
    rw [show ∑ i : ι, ∑ a : A i, w i a * expectedPayoff R (fun j ↦ σu j - σq j) i a = 0 from
      sum_eq_zero fun i _ ↦ sum_eq_zero fun a _ ↦ by simp [σu, σq, hσ_eq, expectedPayoff_apply]]
    dsimp only [π', σu, σq, w] at hV_step hcross_M2 ⊢
    simp only [hσ_eq, sub_self, mul_zero, sum_const_zero] at hV_step ⊢
    rw [hV0, show Real.log (maxActions A : ℝ) = 0 by simp [hA]] at hV_step ⊢
    rw [hV0] at hcross_M2; simp only [mul_zero, zero_add] at hV_step hcross_M2 ⊢
    linarith only [hV_step, hcross_M2, h1sub_alpha, hD_sq_le, hB_var, hC_var, hring_W, hring_8, h3w]
  · have hA2 : 2 ≤ maxActions A := by have := maxActions_pos (A := A); omega
    have hAB := totLyap_step_AB_bound hR hτ0 hτ1 hr hα hβ hA2 π q
    have hring_V : (1 - β) * stratLyap R τ π + 2 * r * β * stratLyap R τ π =
        (1 - β * (1 - 2 * r)) * stratLyap R τ π := by ring
    have hring_Q : β * ((Fintype.card ι : ℝ) * τ * Real.log (maxActions A) +
          2 * ‖R‖ ^ 2 / (r * τ ^ 3) * qLyap R π q) + β * (‖R‖ ^ 2 / (r * τ ^ 3)) * qLyap R π q +
          β * (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) =
        2 * (Fintype.card ι : ℝ) * τ * β * Real.log (maxActions A) +
          β * (3 * ‖R‖ ^ 2 / (r * τ ^ 3)) * qLyap R π q := by ring
    dsimp only [π', σu, σq, w] at hV_step hAB hcross_M2 ⊢
    linarith only [hV_step, hAB, hcross_M2, h1sub_alpha, hD_sq_le, hB_var, hC_var,
      hring_W, hring_8, hring_V, hring_Q]

end DeterministicCore

/-! ### 2. Measurability, Integrability, and Conditional-Expectation Drift Lift -/

section StochasticDrift

variable {ι : Type*} {A : ι → Type*}

private lemma integrable_mul_unit_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {g f : Ω → ℝ} (hg : StronglyMeasurable g) (hf_sm : StronglyMeasurable f)
    (hf : Integrable f μ) (hbd : ∀ ω, |g ω| ≤ 1) : Integrable (fun ω ↦ g ω * f ω) μ :=
  hf.mono (hg.mul hf_sm).aestronglyMeasurable <| Filter.Eventually.of_forall fun ω ↦ by
    simpa only [Real.norm_eq_abs, abs_mul, one_mul] using
      mul_le_mul_of_nonneg_right (hbd ω) (abs_nonneg (f ω))

private lemma measurable_eval_pi {Ω : Type*} {m : MeasurableSpace Ω}
    {p : Ω → (∀ i, A i → ℝ)} (hp : StronglyMeasurable[m] p) (i : ι) (a : A i) :
    Measurable[m] (fun ω ↦ p ω i a) :=
  (((continuous_apply (A := fun _ : A i ↦ ℝ) a).comp
    (continuous_apply (A := fun j ↦ A j → ℝ) i)).comp_stronglyMeasurable hp).measurable

private lemma measurable_expectedPayoff [Fintype ι] [∀ i, Fintype (A i)] {Ω : Type*}
    {m : MeasurableSpace Ω} (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {p : Ω → (∀ i, A i → ℝ)}
    (hp : StronglyMeasurable[m] p) (i : ι) (a : A i) :
    Measurable[m] (fun ω ↦ expectedPayoff R (p ω) i a) := by
  simp_rw [expectedPayoff_apply]
  exact Finset.measurable_sum univ fun j _ ↦ Finset.measurable_sum univ fun b _ ↦
    measurable_const.mul (measurable_eval_pi hp j b)

private lemma stronglyMeasurable_stratLyap [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {Ω : Type*} {m : MeasurableSpace Ω} (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ : ℝ} (hτ : 0 < τ)
    {p : Ω → (∀ i, A i → ℝ)} (hp : StronglyMeasurable[m] p) :
    StronglyMeasurable[m] (fun ω ↦ stratLyap R τ (p ω)) := by
  rw [show (fun ω ↦ stratLyap R τ (p ω)) = fun ω ↦
      ∑ i : ι, τ * Real.log (∑ a : A i, Real.exp (τ⁻¹ * expectedPayoff R (p ω) i a)) from
    funext fun ω ↦ by rw [stratLyap_eq_sum_logSumExp R hτ]; simp_rw [Finset.logSumExp_def]]
  exact (Finset.measurable_sum univ fun i _ ↦ measurable_const.mul (Real.measurable_log.comp
    (Finset.measurable_sum univ fun a _ ↦ Real.measurable_exp.comp
      (measurable_const.mul (measurable_expectedPayoff R hp i a))))).stronglyMeasurable

private lemma stronglyMeasurable_qLyap [Fintype ι] [∀ i, Fintype (A i)]
    {Ω : Type*} {m : MeasurableSpace Ω} (R : Matrix (Σ i, A i) (Σ i, A i) ℝ)
    {p u : Ω → (∀ i, A i → ℝ)} (hp : StronglyMeasurable[m] p)
    (hu : StronglyMeasurable[m] u) : StronglyMeasurable[m] (fun ω ↦ qLyap R (p ω) (u ω)) := by
  rw [show (fun ω ↦ qLyap R (p ω) (u ω)) =
      fun ω ↦ ∑ i : ι, ∑ a : A i, (u ω i a - expectedPayoff R (p ω) i a) ^ 2 from
    funext fun _ ↦ qLyap_def _ _ _]
  exact (Finset.measurable_sum univ fun i _ ↦ Finset.measurable_sum univ fun a _ ↦
    ((measurable_eval_pi hu i a).sub (measurable_expectedPayoff R hp i a)).pow_const
      2).stronglyMeasurable

private lemma stronglyMeasurable_nashGap [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {Ω : Type*} {m : MeasurableSpace Ω} (R : Matrix (Σ i, A i) (Σ i, A i) ℝ)
    {p : Ω → (∀ i, A i → ℝ)} (hp : StronglyMeasurable[m] p) :
    StronglyMeasurable[m] (fun ω ↦ nashGap R (p ω)) := by
  classical
  have hfun : (fun ω ↦ nashGap R (p ω)) = fun ω ↦
      ∑ i : ι, (univ.sup' univ_nonempty (expectedPayoff R (p ω) i) -
        ∑ a : A i, p ω i a * expectedPayoff R (p ω) i a) := by
    ext ω; rw [nashGap_def]; refine sum_congr rfl fun i _ ↦ ?_
    let q := expectedPayoff R (p ω) i; let S := univ.sup' univ_nonempty q
    obtain ⟨a₀, _, ha₀⟩ := exists_mem_eq_sup' univ_nonempty q
    let e₀ : A i → ℝ := fun a ↦ if a = a₀ then 1 else 0
    have he₀ : IsProbDist e₀ :=
      isProbDist_iff.mpr ⟨fun a ↦ by dsimp [e₀]; split_ifs <;> norm_num, by simp [e₀]⟩
    have hbd (p' : A i → ℝ) (hp' : IsProbDist p') :
        ∑ a : A i, (p' a - p ω i a) * q a ≤ S - ∑ a : A i, p ω i a * q a := by
      simp_rw [sub_mul, sum_sub_distrib]
      have h1 : ∑ a : A i, p' a * q a ≤ ∑ a : A i, p' a * S := sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (show q a ≤ S from le_sup' q (Finset.mem_univ a)) (hp'.nonneg a)
      rw [← sum_mul, hp'.sum_eq_one, one_mul] at h1; linarith only [h1]
    have h1 : ∑ a : A i, (e₀ a - p ω i a) * q a = S - ∑ a : A i, p ω i a * q a := by
      simp_rw [sub_mul, sum_sub_distrib]
      have heq : ∑ a : A i, e₀ a * q a = S := by simp [e₀, S, ha₀]
      rw [heq]
    exact le_antisymm
      (csSup_le ⟨_, ⟨e₀, he₀, rfl⟩⟩ (by rintro _ ⟨p', hp', rfl⟩; exact hbd p' hp'))
      (h1 ▸ le_csSup ⟨S - ∑ a : A i, p ω i a * q a, by rintro _ ⟨p', hp', rfl⟩; exact hbd p' hp'⟩
        ⟨e₀, he₀, rfl⟩)
  have hsup (i : ι) (s : Finset (A i)) (hs : s.Nonempty) :
      Measurable[m] (fun ω ↦ s.sup' hs (expectedPayoff R (p ω) i)) := by
    induction s using Finset.induction_on with
    | empty => exact absurd hs not_nonempty_empty
    | insert a s _ ih =>
      by_cases hs' : s.Nonempty
      · simp_rw [Finset.sup'_insert hs']; exact (measurable_expectedPayoff R hp i a).sup (ih hs')
      · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs'
        simpa using measurable_expectedPayoff R hp i a
  rw [hfun]; exact (Finset.measurable_sum univ fun i _ ↦ (hsup i univ univ_nonempty).sub
    (Finset.measurable_sum univ fun a _ ↦
      (measurable_eval_pi hp i a).mul (measurable_expectedPayoff R hp i a))).stronglyMeasurable

private lemma abs_expectedPayoff_le_card [Fintype ι] [∀ i, Fintype (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {p : ∀ i, A i → ℝ} (hp : ∀ i, IsProbDist (p i)) (i : ι) (a : A i) :
    |expectedPayoff R p i a| ≤ (Fintype.card ι : ℝ) := by
  rw [expectedPayoff_apply]
  have hj (j : ι) : |∑ b : A j, R ⟨i, a⟩ ⟨j, b⟩ * p j b| ≤ 1 :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun b _ ↦ by
      rw [abs_mul, abs_of_nonneg ((hp j).nonneg b)]
      exact (mul_le_mul_of_nonneg_right (hR.isPolymatrixPayoff.abs_le_one i a j b)
        ((hp j).nonneg b)).trans_eq (one_mul _)).trans_eq (hp j).sum_eq_one)
  exact ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ hj j)).trans_eq (by simp)

private lemma stratLyap_le_bound [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hR : IsZeroSumPolymatrixGame R) {τ : ℝ} (hτ : 0 < τ) {π : ∀ i, A i → ℝ}
    (hπ : ∀ i, IsProbDist (π i)) :
    stratLyap R τ π ≤ (Fintype.card ι : ℝ) ^ 2 +
      (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) := by
  rw [stratLyap_eq_sum_regBestResp R hτ π]
  have hterm (i : ι) :
      (∑ a : A i, regBestResp τ (expectedPayoff R π i) a * expectedPayoff R π i a) +
        τ * finiteShannonEntropy (regBestResp τ (expectedPayoff R π i)) ≤
      (Fintype.card ι : ℝ) + τ * Real.log (maxActions A) := by
    have hσ := isProbDist_regBestResp τ (expectedPayoff R π i)
    have h1 : ∑ a : A i, regBestResp τ (expectedPayoff R π i) a * expectedPayoff R π i a ≤
        (Fintype.card ι : ℝ) :=
      (sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (abs_expectedPayoff_le_card hR hπ i a)) (hσ.nonneg a)).trans_eq
        (by rw [← sum_mul, hσ.sum_eq_one, one_mul])
    have hent := mul_le_mul_of_nonneg_left ((finiteShannonEntropy_le_log_card hσ).trans
      (Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos)
        (Nat.cast_le.mpr (card_le_maxActions i)))) hτ.le
    linarith only [h1, hent]
  calc
    ∑ i : ι, ((∑ a : A i, regBestResp τ (expectedPayoff R π i) a * expectedPayoff R π i a) +
        τ * finiteShannonEntropy (regBestResp τ (expectedPayoff R π i)))
        ≤ ∑ _i : ι, ((Fintype.card ι : ℝ) + τ * Real.log (maxActions A)) :=
          sum_le_sum fun i _ ↦ hterm i
    _ = (Fintype.card ι : ℝ) ^ 2 + (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) := by
        rw [sum_const, card_univ, nsmul_eq_mul]; ring

private lemma integrable_stratLyap_of_process [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ : ℝ} (hτ : 0 < τ) {α β : ℕ → ℝ} {π q : ℕ → Ω → (∀ i, A i → ℝ)}
    {act : ℕ → Ω → (∀ i, A i)} (hproc : IsAlgPartialProcess μ ℱ R τ α β π q act) (k : ℕ) :
    Integrable (fun ω ↦ stratLyap R τ (π k ω)) μ := by
  obtain ⟨hπm, _, _, hprob, _, _, _⟩ := (isAlgPartialProcess_iff μ ℱ R τ α β π q act).mp hproc
  refine Integrable.of_bound
    ((stronglyMeasurable_stratLyap R hτ (hπm k)).mono (ℱ.le k) |>.aestronglyMeasurable)
    ((Fintype.card ι : ℝ) ^ 2 + (Fintype.card ι : ℝ) * τ * Real.log (maxActions A))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (stratLyap_nonneg hR hτ.le (hprob k ω))]
  exact stratLyap_le_bound hR hτ (hprob k ω)

private lemma qLyap_tdStep_le_affine [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    (α' : ℝ) {δ : ℝ} (hδ : 0 < δ) {π π' : ∀ i, A i → ℝ} (q : ∀ i, A i → ℝ)
    (hπ : ∀ i, IsProbDist (π i)) (hπ' : ∀ i, IsProbDist (π' i))
    (hgood : ∀ i (a : A i), δ ≤ π i a) (x : ∀ i, A i) :
    qLyap R π' (tdStep R α' π q x) ≤ 3 * (1 + |α'| * δ⁻¹) ^ 2 * qLyap R π q +
      3 * (∑ i : ι, (Fintype.card (A i) : ℝ)) *
        ((|α'| * δ⁻¹) ^ 2 * (2 * (Fintype.card ι : ℝ)) ^ 2 + (2 * (Fintype.card ι : ℝ)) ^ 2) := by
  let N : ℝ := (Fintype.card ι : ℝ); let cα : ℝ := |α'| * δ⁻¹; rw [qLyap_def]
  have hsq3 (u v z : ℝ) : (u + v + z) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + z ^ 2) := by
    nlinarith only [sq_nonneg (u - v), sq_nonneg (v - z), sq_nonneg (z - u)]
  have hpt (i : ι) (a : A i) : (tdStep R α' π q x i a - expectedPayoff R π' i a) ^ 2 ≤
      3 * (1 + cα) ^ 2 * (q i a - expectedPayoff R π i a) ^ 2 +
        3 * (cα ^ 2 * (2 * N) ^ 2 + (2 * N) ^ 2) := by
    have hdiff_exp : |expectedPayoff R π i a - expectedPayoff R π' i a| ≤ 2 * N := by
      linarith [abs_sub (expectedPayoff R π i a) (expectedPayoff R π' i a),
        abs_expectedPayoff_le_card hR hπ i a, abs_expectedPayoff_le_card hR hπ' i a]
    have hstep_bd : |tdStep R α' π q x i a - q i a| ≤
        cα * (2 * N + |q i a - expectedPayoff R π i a|) := by
      rw [tdStep_apply]; split_ifs
      · have hinv : |(π i a)⁻¹| ≤ δ⁻¹ := by
          rw [abs_of_pos (inv_pos.mpr (hδ.trans_le (hgood i a)))]; exact inv_anti₀ hδ (hgood i a)
        have hpay : |∑ j : ι, R ⟨i, a⟩ ⟨j, x j⟩| ≤ N := (abs_sum_le_sum_abs _ _).trans <|
          (sum_le_sum fun j _ ↦ hR.isPolymatrixPayoff.abs_le_one i a j (x j)).trans_eq
            (by simp [N])
        have hq_exp : |∑ j : ι, R ⟨i, a⟩ ⟨j, x j⟩ - expectedPayoff R π i a| ≤ 2 * N := by
          linarith [abs_sub (∑ j : ι, R ⟨i, a⟩ ⟨j, x j⟩) (expectedPayoff R π i a),
            abs_expectedPayoff_le_card hR hπ i a]
        have htri := abs_sub_le (∑ j : ι, R ⟨i, a⟩ ⟨j, x j⟩) (expectedPayoff R π i a) (q i a)
        rw [abs_sub_comm (expectedPayoff R π i a) (q i a)] at htri
        rw [add_sub_cancel_left, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hinv (abs_nonneg _)) (by linarith)
          (abs_nonneg _) (by positivity)
      · rw [sub_self, abs_zero]; positivity
    have htri : |tdStep R α' π q x i a - expectedPayoff R π' i a| ≤
        (1 + cα) * |q i a - expectedPayoff R π i a| + cα * (2 * N) + 2 * N := by
      linarith [abs_sub_le (tdStep R α' π q x i a) (q i a) (expectedPayoff R π' i a),
        abs_sub_le (q i a) (expectedPayoff R π i a) (expectedPayoff R π' i a)]
    rw [← sq_abs]
    exact ((pow_le_pow_left₀ (abs_nonneg _) htri 2).trans (hsq3 _ _ _)).trans_eq
      (by rw [mul_pow, mul_pow, sq_abs]; ring)
  refine (sum_le_sum fun i _ ↦ sum_le_sum fun a _ ↦ hpt i a).trans_eq ?_
  simp_rw [sum_add_distrib, ← mul_sum, qLyap_def]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← sum_mul]; ring

/-- Integrability of `totLyap`, `stratLyap`, and `qLyap` up to time `K` along any $\delta$-good
minimal-information trajectory. -/
theorem integrable_totLyap_of_isAlgPartialProcess [Fintype ι] [Nonempty ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hR : IsZeroSumPolymatrixGame R) {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ)
    {α β : ℕ → ℝ} {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hproc : IsAlgPartialProcess μ ℱ R τ α β π q act)
    {K : ℕ} (hgood : IsDeltaGood δ K π)
    (hint0 : Integrable (fun ω ↦ qLyap R (π 0 ω) (q 0 ω)) μ) :
    ∀ k ≤ K, Integrable (fun ω ↦ totLyap R τ (π k ω) (q k ω)) μ ∧
        Integrable (fun ω ↦ stratLyap R τ (π k ω)) μ ∧
        Integrable (fun ω ↦ qLyap R (π k ω) (q k ω)) μ := by
  have hQ_int : ∀ k ≤ K, Integrable (fun ω ↦ qLyap R (π k ω) (q k ω)) μ := fun k hk ↦ by
    induction k with
    | zero => exact hint0
    | succ k ih =>
      obtain ⟨hπm, hqm, _, hprob, _, hq_step, _⟩ :=
        (isAlgPartialProcess_iff μ ℱ R τ α β π q act).mp hproc
      let C₁ := 3 * (1 + |α (k + 1)| * δ⁻¹) ^ 2
      let C₂ := 3 * (∑ i : ι, (Fintype.card (A i) : ℝ)) *
        ((|α (k + 1)| * δ⁻¹) ^ 2 * (2 * (Fintype.card ι : ℝ)) ^ 2 + (2 * (Fintype.card ι : ℝ)) ^ 2)
      refine ((ih (Nat.le_of_lt hk)).const_mul C₁ |>.add (integrable_const C₂)).mono'
        ((stronglyMeasurable_qLyap R (hπm (k + 1)) (hqm (k + 1))).mono
          (ℱ.le (k + 1))).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (qLyap_nonneg R _ _), hq_step k ω]
      exact qLyap_tdStep_le_affine hR (α (k + 1)) hδ (q k ω) (hprob k ω) (hprob (k + 1) ω)
        ((isDeltaGood_iff δ K π).mp hgood k hk ω) (act k ω)
  intro k hk
  have hV := integrable_stratLyap_of_process hR hτ hproc k; have hQ := hQ_int k hk
  exact ⟨(show (fun ω ↦ totLyap R τ (π k ω) (q k ω)) = fun ω ↦
    stratLyap R τ (π k ω) + qLyap R (π k ω) (q k ω) from funext fun _ ↦ totLyap_def _ _ _ _) ▸
      hV.add hQ, hV, hQ⟩

/-- Conditional-expectation indicator identity for `IsAlgPartialProcess`: for any action profile
`x` and `ℱ k`-measurable integrable `f`, integrating `1_{act k = x} * f` equals integrating
`(∏ i, π k ω i (x i)) * f ω`. -/
theorem condExp_indicator_mul_eq [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} {τ : ℝ} {α β : ℕ → ℝ}
    {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hproc : IsAlgPartialProcess μ ℱ R τ α β π q act)
    {k : ℕ} (x : ∀ i, A i) {f : Ω → ℝ}
    (hf_meas : StronglyMeasurable[ℱ k] f) (hf_int : Integrable f μ) :
    ∫ ω, Set.indicator {ω' | act k ω' = x} (fun _ ↦ (1 : ℝ)) ω * f ω ∂μ =
      ∫ ω, (∏ i : ι, π k ω i (x i)) * f ω ∂μ := by
  obtain ⟨_, _, hact_m, _, _, _, hcond⟩ := (isAlgPartialProcess_iff μ ℱ R τ α β π q act).mp hproc
  let S : Ω → ℝ := Set.indicator {ω' | act k ω' = x} (fun _ ↦ (1 : ℝ))
  have hS_sm : StronglyMeasurable S :=
    (measurable_const.indicator (ℱ.le (k + 1) _ (hact_m k x))).stronglyMeasurable
  have hS1 : ∀ ω, |S ω| ≤ 1 := fun ω ↦ by dsimp [S, Set.indicator]; split_ifs <;> norm_num
  have hS_int : Integrable S μ := Integrable.of_bound hS_sm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hS1 ω)
  have hSf_int := integrable_mul_unit_bound hS_sm (hf_meas.mono (ℱ.le k)) hf_int hS1
  have hae : μ[S * f | ℱ k] =ᵐ[μ] fun ω ↦ (∏ i : ι, π k ω i (x i)) * f ω := by
    filter_upwards [MeasureTheory.condExp_mul_of_stronglyMeasurable_right hf_meas hSf_int hS_int,
      hcond k x] with ω h1 h2
    simp only [Pi.mul_apply] at h1 ⊢; rw [h1, h2]
  rw [← MeasureTheory.integral_condExp (ℱ.le k)]; exact integral_congr_ae hae

private lemma stronglyMeasurable_algPartialStep [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] {Ω : Type*} {m : MeasurableSpace Ω}
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ α' β' : ℝ) (x : ∀ i, A i)
    {p u : Ω → (∀ i, A i → ℝ)} (hp : StronglyMeasurable[m] p) (hu : StronglyMeasurable[m] u) :
    StronglyMeasurable[m] (fun ω ↦ algPartialStrategyStep τ β' (p ω) (u ω)) ∧
      StronglyMeasurable[m] (fun ω ↦ tdStep R α' (p ω) (u ω) x) := by
  have hp_c := measurable_eval_pi hp; have hu_c := measurable_eval_pi hu
  refine ⟨(measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun a ↦ ?_).stronglyMeasurable,
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun a ↦ ?_).stronglyMeasurable⟩
  · simp_rw [algPartialStrategyStep_apply, regBestResp_apply]
    exact (hp_c i a).add (measurable_const.mul ((Measurable.div
      (Real.measurable_exp.comp (measurable_const.mul (hu_c i a)))
      (Finset.measurable_sum univ fun a' _ ↦
        Real.measurable_exp.comp (measurable_const.mul (hu_c i a')))).sub (hp_c i a)))
  · simp_rw [tdStep_apply]; by_cases hax : a = x i
    · simp only [hax, ↓reduceIte]
      exact (hu_c i (x i)).add ((measurable_const.mul (hp_c i (x i)).inv).mul
        (measurable_const.sub (hu_c i (x i))))
    · simp only [hax, ↓reduceIte]; exact hu_c i a

/-- Stochastic one-step coupled Lyapunov drift inequality. Requires `τ ≤ 1`. -/
theorem integral_totLyap_succ_le [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hR : IsZeroSumPolymatrixGame R) {τ r δ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hr : r ∈ Set.Ioo 0 (1 / 2)) (hδ : 0 < δ) {α β : ℕ → ℝ}
    {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hproc : IsAlgPartialProcess μ ℱ R τ α β π q act)
    {K : ℕ} (hgood : IsDeltaGood δ K π)
    (hint0 : Integrable (fun ω ↦ qLyap R (π 0 ω) (q 0 ω)) μ)
    {k : ℕ} (hk : k < K) (hα : α (k + 1) ∈ Set.Icc 0 1) (hβ : β (k + 1) ∈ Set.Icc 0 1) :
    ∫ ω, totLyap R τ (π (k + 1) ω) (q (k + 1) ω) ∂μ ≤
      (1 - β (k + 1) * (1 - 2 * r)) * (∫ ω, stratLyap R τ (π k ω) ∂μ) +
        (1 - α (k + 1) + (α (k + 1)) ^ 2 * ((maxActions A : ℝ) * (Fintype.card ι : ℝ) / δ) +
          β (k + 1) * (3 * ‖R‖ ^ 2 / (r * τ ^ 3))) * (∫ ω, qLyap R (π k ω) (q k ω) ∂μ) +
        2 * (Fintype.card ι : ℝ) * τ * β (k + 1) * Real.log (maxActions A) +
        8 * (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * (β (k + 1)) ^ 2 / τ +
        4 * (Fintype.card ι : ℝ) ^ 2 * (maxActions A : ℝ) * ‖R‖ ^ 2 / δ * (α (k + 1)) ^ 2 := by
  obtain ⟨hπm, hqm, hact_m, hprob, hπ_step, hq_step, _⟩ :=
    (isAlgPartialProcess_iff μ ℱ R τ α β π q act).mp hproc
  obtain ⟨_, hV_int, hQ_int⟩ := integrable_totLyap_of_isAlgPartialProcess hR hτ0 hδ hproc hgood
    hint0 k hk.le
  let f : (∀ i, A i) → Ω → ℝ := fun x ω ↦
    totLyap R τ (algPartialStrategyStep τ (β (k + 1)) (π k ω) (q k ω))
      (tdStep R (α (k + 1)) (π k ω) (q k ω) x)
  have hf_meas (x : ∀ i, A i) : StronglyMeasurable[ℱ k] (f x) := by
    obtain ⟨hsm1, hsm2⟩ := stronglyMeasurable_algPartialStep R τ (α (k + 1)) (β (k + 1)) x
      (hπm k) (hqm k)
    rw [show f x = fun ω ↦ stratLyap R τ (algPartialStrategyStep τ (β (k + 1)) (π k ω) (q k ω)) +
        qLyap R (algPartialStrategyStep τ (β (k + 1)) (π k ω) (q k ω))
          (tdStep R (α (k + 1)) (π k ω) (q k ω) x) from funext fun _ ↦ totLyap_def _ _ _ _]
    exact (stronglyMeasurable_stratLyap R hτ0 hsm1).add (stronglyMeasurable_qLyap R hsm1 hsm2)
  have hf_int (x : ∀ i, A i) : Integrable (f x) μ := by
    let B₀ := (Fintype.card ι : ℝ) ^ 2 + (Fintype.card ι : ℝ) * τ * Real.log (maxActions A)
    let C₁ := 3 * (1 + |α (k + 1)| * δ⁻¹) ^ 2
    let C₂ := 3 * (∑ i : ι, (Fintype.card (A i) : ℝ)) *
      ((|α (k + 1)| * δ⁻¹) ^ 2 * (2 * (Fintype.card ι : ℝ)) ^ 2 + (2 * (Fintype.card ι : ℝ)) ^ 2)
    refine ((hQ_int.const_mul C₁).add (integrable_const (B₀ + C₂))).mono'
      ((hf_meas x).mono (ℱ.le k)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hπ'_prob : ∀ i, IsProbDist (algPartialStrategyStep τ (β (k + 1)) (π k ω) (q k ω) i) :=
      fun i ↦ isProbDist_algPartialStrategyStep hβ.1 hβ.2 (hprob k ω) (q k ω) i
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      dsimp [f]; rw [totLyap_def]
      exact add_nonneg (stratLyap_nonneg hR hτ0.le hπ'_prob) (qLyap_nonneg R _ _))]
    dsimp [f]; rw [totLyap_def]
    linarith [stratLyap_le_bound hR hτ0 hπ'_prob, qLyap_tdStep_le_affine hR (α (k + 1)) hδ
      (q k ω) (hprob k ω) hπ'_prob ((isDeltaGood_iff δ K π).mp hgood k hk ω) x]
  have hprod_int (x : ∀ i, A i) : Integrable (fun ω ↦ (∏ i : ι, π k ω i (x i)) * f x ω) μ :=
    integrable_mul_unit_bound ((Finset.measurable_prod univ fun i _ ↦
      measurable_eval_pi (hπm k) i (x i)).stronglyMeasurable.mono (ℱ.le k))
      ((hf_meas x).mono (ℱ.le k)) (hf_int x) fun ω ↦ by
        rw [abs_of_nonneg (prod_nonneg fun i _ ↦ (hprob k ω i).nonneg (x i))]
        exact prod_le_one₀ (fun i _ ↦ (hprob k ω i).nonneg (x i)) fun i _ ↦ (hprob k ω i).le_one _
  have hind_int (x : ∀ i, A i) :
      Integrable (fun ω ↦ Set.indicator {ω' | act k ω' = x} (fun _ ↦ (1 : ℝ)) ω * f x ω) μ :=
    integrable_mul_unit_bound
      (measurable_const.indicator (ℱ.le (k + 1) _ (hact_m k x))).stronglyMeasurable
      ((hf_meas x).mono (ℱ.le k)) (hf_int x) fun ω ↦ by
        dsimp [Set.indicator]; split_ifs <;> norm_num
  have hpoint_eq : (fun ω ↦ totLyap R τ (π (k + 1) ω) (q (k + 1) ω)) =
      fun ω ↦ ∑ x : ∀ i, A i, Set.indicator {ω' | act k ω' = x} (fun _ ↦ (1 : ℝ)) ω * f x ω := by
    ext ω; rw [sum_eq_single (act k ω) (fun x _ hx ↦ by simp [hx.symm])
      (fun hx ↦ absurd (Finset.mem_univ (act k ω)) hx)]; simp [f, hπ_step k ω, hq_step k ω]
  have heq_exp : ∫ ω, totLyap R τ (π (k + 1) ω) (q (k + 1) ω) ∂μ =
      ∫ ω, ∑ x : ∀ i, A i, (∏ i : ι, π k ω i (x i)) * f x ω ∂μ := by
    rw [hpoint_eq, MeasureTheory.integral_finsetSum univ fun x _ ↦ hind_int x,
      MeasureTheory.integral_finsetSum univ fun x _ ↦ hprod_int x]
    exact sum_congr rfl fun x _ ↦ condExp_indicator_mul_eq hproc x (hf_meas x) (hf_int x)
  let cV := 1 - β (k + 1) * (1 - 2 * r)
  let cQ := 1 - α (k + 1) + (α (k + 1)) ^ 2 * ((maxActions A : ℝ) * (Fintype.card ι : ℝ) / δ) +
    β (k + 1) * (3 * ‖R‖ ^ 2 / (r * τ ^ 3))
  let C₀ := 2 * (Fintype.card ι : ℝ) * τ * β (k + 1) * Real.log (maxActions A) +
    8 * (Fintype.card ι : ℝ) * ‖R‖ ^ 2 * (β (k + 1)) ^ 2 / τ +
    4 * (Fintype.card ι : ℝ) ^ 2 * (maxActions A : ℝ) * ‖R‖ ^ 2 / δ * (α (k + 1)) ^ 2
  let g : Ω → ℝ := fun ω ↦ cV * stratLyap R τ (π k ω) + cQ * qLyap R (π k ω) (q k ω)
  have hsum_int : Integrable g μ := (hV_int.const_mul cV).add (hQ_int.const_mul cQ)
  have hmono := integral_mono (MeasureTheory.integrable_finsetSum univ fun x _ ↦ hprod_int x)
    (hsum_int.add (integrable_const C₀)) fun ω ↦ by
      simpa only [f, g, cV, cQ, C₀, Pi.add_apply, add_assoc] using
        totLyap_step_expected_le hR hτ0 hτ1 hr hδ hα hβ (hprob k ω)
          ((isDeltaGood_iff δ K π).mp hgood k hk ω) (q k ω)
  have hrhs_eq : ∫ ω, (g + fun _ : Ω ↦ C₀) ω ∂μ =
      cV * (∫ ω, stratLyap R τ (π k ω) ∂μ) + cQ * (∫ ω, qLyap R (π k ω) (q k ω) ∂μ) + C₀ := by
    simp_rw [Pi.add_apply]; rw [integral_add hsum_int (integrable_const C₀)]
    simp only [g]; rw [integral_add (hV_int.const_mul cV) (hQ_int.const_mul cQ),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [heq_exp]; exact hmono.trans_eq (by rw [hrhs_eq]; dsimp [cV, cQ, C₀]; ring)

end StochasticDrift

/-! ### 3. Total Drift, Scalar Unrolling, and Finite-Sample Nash Gap Bounds -/

section TotalDriftAndComplexity

variable {ι : Type*} {A : ι → Type*}

/-- Nonnegativity of `totLyap` (`0 < τ`) for any valid joint strategy profile in a zero-sum
polymatrix game. -/
theorem totLyap_nonneg [Fintype ι] [∀ i, Fintype (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ : ℝ} (hτ : 0 < τ) {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i))
    (q : ∀ i, A i → ℝ) : 0 ≤ totLyap R τ π q :=
  totLyap_def R τ π q ▸ add_nonneg (stratLyap_nonneg hR hτ.le hπ) (qLyap_nonneg R π q)

private lemma nashGap_nonneg_local [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) :
    0 ≤ nashGap R π := by
  rw [nashGap_def]; refine sum_nonneg fun i _ ↦ le_csSup ?_ ⟨π i, hπ i, by simp⟩
  refine ⟨∑ a : A i, |expectedPayoff R π i a| - ∑ a : A i, π i a * expectedPayoff R π i a, ?_⟩
  rintro _ ⟨p, hp, rfl⟩; simp_rw [sub_mul, sum_sub_distrib]
  exact sub_le_sub_right (sum_le_sum fun a _ ↦
    (mul_le_mul_of_nonneg_left (le_abs_self _) (hp.nonneg a)).trans
      ((mul_le_mul_of_nonneg_right (hp.le_one a) (abs_nonneg _)).trans_eq (one_mul _))) _

private lemma nashGap_le_stratLyap_local [Fintype ι] [∀ i, Fintype (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ : ℝ} (hτ : 0 ≤ τ) {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) :
    nashGap R π ≤ stratLyap R τ π := by
  rw [nashGap_def, stratLyap_def]
  have hterm (i : ι) : sSup ((fun p : A i → ℝ ↦ ∑ a, (p a - π i a) * expectedPayoff R π i a) ''
        {p | IsProbDist p}) ≤ sSup ((fun p : A i → ℝ ↦
      (∑ a, p a * expectedPayoff R π i a) + τ * finiteShannonEntropy p) '' {p | IsProbDist p}) -
      ∑ a, π i a * expectedPayoff R π i a := by
    refine csSup_le ⟨_, π i, hπ i, rfl⟩ ?_; rintro _ ⟨p, hp, rfl⟩; dsimp only
    have hbdd : BddAbove ((fun p : A i → ℝ ↦ (∑ a, p a * expectedPayoff R π i a) +
        τ * finiteShannonEntropy p) '' {p | IsProbDist p}) := by
      refine ⟨(∑ a : A i, |expectedPayoff R π i a|) + τ * Real.log (Fintype.card (A i)), ?_⟩
      rintro _ ⟨p', hp', rfl⟩; dsimp only
      have h1 : ∑ a, p' a * expectedPayoff R π i a ≤ ∑ a, |expectedPayoff R π i a| :=
        sum_le_sum fun a _ ↦ (mul_le_mul_of_nonneg_left (le_abs_self _) (hp'.nonneg a)).trans
          ((mul_le_mul_of_nonneg_right (hp'.le_one a) (abs_nonneg _)).trans_eq (one_mul _))
      linarith only [h1, mul_le_mul_of_nonneg_left (finiteShannonEntropy_le_log_card hp') hτ]
    have hle := le_csSup hbdd ⟨p, hp, rfl⟩
    have hent : 0 ≤ τ * finiteShannonEntropy p := mul_nonneg hτ (finiteShannonEntropy_nonneg hp)
    simp_rw [sub_mul, sum_sub_distrib]; linarith only [hle, hent]
  exact (sum_le_sum fun i _ ↦ hterm i).trans_eq
    (by rw [sum_sub_distrib, hR.sum_payoff_eq_zero hπ, sub_zero])

/-- Integrability of `nashGap R (π K ω)` along any `IsAlgPartialProcess` trajectory. -/
theorem integrable_nashGap_of_process [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ : ℝ} (hτ : 0 < τ) {α β : ℕ → ℝ} {π q : ℕ → Ω → (∀ i, A i → ℝ)}
    {act : ℕ → Ω → (∀ i, A i)} (hproc : IsAlgPartialProcess μ ℱ R τ α β π q act) (K : ℕ) :
    Integrable (fun ω ↦ nashGap R (π K ω)) μ := by
  obtain ⟨hπm, _, _, hprob, _, _, _⟩ := (isAlgPartialProcess_iff μ ℱ R τ α β π q act).mp hproc
  refine (integrable_stratLyap_of_process hR hτ hproc K).mono'
    ((stronglyMeasurable_nashGap R (hπm K)).mono (ℱ.le K)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (nashGap_nonneg_local R (hprob K ω))]
  exact nashGap_le_stratLyap_local hR hτ.le (hprob K ω)

private lemma totalDrift_q_coeff_le {r τ Rnorm N Amax δ αk βk : ℝ}
    (hr : r ∈ Set.Ioo 0 (1 / 2)) (hτ0 : 0 < τ) (hδ : 0 < δ) (hN : 0 < N) (hA : 0 < Amax)
    (hRpos : 0 < Rnorm) (hα0 : 0 ≤ αk) (hβ0 : 0 ≤ βk)
    (hc_le : r * (1 - r) * τ ^ 3 / (4 * Rnorm ^ 2) ≤ r)
    (hα_eq : αk = βk / (r * (1 - r) * τ ^ 3 / (4 * Rnorm ^ 2)))
    (hα_bd : αk ≤ r * δ / (Amax * N)) :
    1 - αk + αk ^ 2 * (Amax * N / δ) + βk * (3 * Rnorm ^ 2 / (r * τ ^ 3)) ≤
      1 - βk * (1 - 2 * r) := by
  let c := r * (1 - r) * τ ^ 3 / (4 * Rnorm ^ 2)
  have hc_pos : 0 < c := div_pos (mul_pos (mul_pos hr.1 (by linarith only [hr.2]))
    (pow_pos hτ0 3)) (mul_pos (by norm_num) (sq_pos_of_pos hRpos))
  have h1 : αk * (Amax * N / δ) ≤ r := by
    rw [mul_div_assoc', div_le_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_right hα_bd (by positivity)).trans_eq
      (div_mul_cancel₀ _ (mul_pos hA hN).ne')
  have hα_sq : αk ^ 2 * (Amax * N / δ) ≤ αk * r := by
    rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hα0
  have h1r : 1 - r ≠ 0 := by linarith only [hr.2]
  have hc_eq : (1 - r) / (4 * c) = Rnorm ^ 2 / (r * τ ^ 3) := by dsimp [c]; field_simp [h1r]
  have hmatch : -αk + αk * r + βk * (3 * Rnorm ^ 2 / (r * τ ^ 3)) =
      -(βk * ((1 - r) / (4 * c))) := by rw [hc_eq, hα_eq]; field_simp [h1r]; ring
  have h12 : 1 - 2 * r ≤ (1 - r) / (4 * r) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hr.1)]; nlinarith only [sq_nonneg (r - 5 / 16)]
  have hrc : 1 - 2 * r ≤ (1 - r) / (4 * c) :=
    h12.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr (by linarith only [hr.2]))
      (mul_pos (by norm_num) hc_pos) (mul_le_mul_of_nonneg_left hc_le (by norm_num)))
  linarith only [hα_sq, hmatch, mul_le_mul_of_nonneg_left hrc hβ0]

/-- Timescale-matched total Lyapunov drift inequality: combines
`stratLyap` and `qLyap` into a single contraction for `totLyap`. Requires `timescaleSep R r τ ≤ r`
and `τ ≤ 1`. -/
theorem integral_totLyap_succ_totalDrift_le [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hR : IsZeroSumPolymatrixGame R) {τ r δ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hr : r ∈ Set.Ioo 0 (1 / 2)) (hδ : 0 < δ) {α β : ℕ → ℝ}
    {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hproc : IsAlgPartialProcess μ ℱ R τ α β π q act)
    {K : ℕ} (hgood : IsDeltaGood δ K π)
    (hint0 : Integrable (fun ω ↦ qLyap R (π 0 ω) (q 0 ω)) μ)
    {k : ℕ} (hk : k < K) (hRpos : 0 < ‖R‖) (hc_le : timescaleSep R r τ ≤ r)
    (hα_eq : α (k + 1) = β (k + 1) / timescaleSep R r τ)
    (hβ : β (k + 1) ∈ Set.Icc 0 1) (hα1 : α (k + 1) ≤ 1)
    (hα_bd : α (k + 1) ≤ r * δ / ((maxActions A : ℝ) * (Fintype.card ι : ℝ)))
    (hc_bd : 8 * δ * (timescaleSep R r τ) ^ 2 ≤ τ * (Fintype.card ι : ℝ) * (maxActions A : ℝ)) :
    ∫ ω, totLyap R τ (π (k + 1) ω) (q (k + 1) ω) ∂μ ≤
      (1 - β (k + 1) * (1 - 2 * r)) * (∫ ω, totLyap R τ (π k ω) (q k ω) ∂μ) +
        2 * (Fintype.card ι : ℝ) * τ * β (k + 1) * Real.log (maxActions A) +
        5 * (Fintype.card ι : ℝ) ^ 2 * (maxActions A : ℝ) * ‖R‖ ^ 2 / δ * (α (k + 1)) ^ 2 := by
  let c := timescaleSep R r τ; let N : ℝ := (Fintype.card ι : ℝ)
  let Amax : ℝ := (maxActions A : ℝ)
  have hc_pos : 0 < c := by
    dsimp [c]; rw [timescaleSep_def]
    exact div_pos (mul_pos (mul_pos hr.1 (by linarith only [hr.2])) (pow_pos hτ0 3))
      (mul_pos (by norm_num) (sq_pos_of_pos hRpos))
  have hα0 : 0 ≤ α (k + 1) := by rw [hα_eq]; exact div_nonneg hβ.1 hc_pos.le
  have hdrift := integral_totLyap_succ_le hR hτ0 hτ1 hr hδ hproc hgood hint0 hk ⟨hα0, hα1⟩ hβ
  obtain ⟨_, hV_int, hQ_int⟩ :=
    integrable_totLyap_of_isAlgPartialProcess hR hτ0 hδ hproc hgood hint0 k hk.le
  have hq_coeff := totalDrift_q_coeff_le hr hτ0 hδ (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr (maxActions_pos (A := A))) hRpos hα0 hβ.1
    (by simpa [c, timescaleSep_def] using hc_le)
    (by simpa [c, timescaleSep_def] using hα_eq) hα_bd
  have hbeta_sq : 8 * N * ‖R‖ ^ 2 * (β (k + 1)) ^ 2 / τ ≤
      N ^ 2 * Amax * ‖R‖ ^ 2 / δ * (α (k + 1)) ^ 2 := by
    have htc : timescaleSep R r τ ≠ 0 := hc_pos.ne'
    rw [show β (k + 1) = c * α (k + 1) by dsimp [c]; rw [hα_eq]; field_simp [htc]]
    have hdiv : 8 * c ^ 2 / τ ≤ N * Amax / δ := by
      rw [div_le_div_iff₀ hτ0 hδ]; linarith only [hc_bd]
    exact ((show 8 * N * ‖R‖ ^ 2 * (c * α (k + 1)) ^ 2 / τ =
        (8 * c ^ 2 / τ) * (N * ‖R‖ ^ 2 * (α (k + 1)) ^ 2) by ring).trans_le
      (mul_le_mul_of_nonneg_right hdiv (by positivity))).trans_eq (by ring)
  have htot_int_eq : ∫ ω, totLyap R τ (π k ω) (q k ω) ∂μ =
      (∫ ω, stratLyap R τ (π k ω) ∂μ) + (∫ ω, qLyap R (π k ω) (q k ω) ∂μ) := by
    simp_rw [totLyap_def]; exact integral_add hV_int hQ_int
  have hq_mul := mul_le_mul_of_nonneg_right hq_coeff
    (integral_nonneg (μ := μ) fun ω ↦ qLyap_nonneg R (π k ω) (q k ω))
  have hdist : (1 - β (k + 1) * (1 - 2 * r)) * (∫ ω, totLyap R τ (π k ω) (q k ω) ∂μ) =
      (1 - β (k + 1) * (1 - 2 * r)) * (∫ ω, stratLyap R τ (π k ω) ∂μ) +
        (1 - β (k + 1) * (1 - 2 * r)) * (∫ ω, qLyap R (π k ω) (q k ω) ∂μ) := by
    rw [htot_int_eq]; ring
  have hsum5 : 4 * N ^ 2 * Amax * ‖R‖ ^ 2 / δ * (α (k + 1)) ^ 2 +
      N ^ 2 * Amax * ‖R‖ ^ 2 / δ * (α (k + 1)) ^ 2 =
      5 * N ^ 2 * Amax * ‖R‖ ^ 2 / δ * (α (k + 1)) ^ 2 := by ring
  dsimp only [N, Amax] at hbeta_sq hsum5
  linarith only [hdrift, hq_mul, hbeta_sq, hdist, hsum5]

/-- Clean scalar unrolling helper for constant-stepsize geometric drift. -/
theorem scalar_const_drift_unroll {T : ℕ → ℝ} {γ β C₁ C₂ : ℝ} {K : ℕ}
    (hγ0 : 0 < γ) (hβ0 : 0 < β) (hβγ : β * γ ≤ 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hstep : ∀ k < K, T (k + 1) ≤ (1 - β * γ) * T k + β * C₁ + β ^ 2 * C₂) :
    T K ≤ (1 - β * γ) ^ K * T 0 + C₁ / γ + β * C₂ / γ := by
  induction K with
  | zero =>
    simp only [pow_zero, one_mul]
    linarith only [div_nonneg hC₁ hγ0.le, div_nonneg (mul_nonneg hβ0.le hC₂) hγ0.le]
  | succ K ih =>
    have hmul := mul_le_mul_of_nonneg_left (ih fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
      (sub_nonneg.mpr hβγ)
    have hs := hstep K (Nat.lt_succ_self K)
    have hid : (1 - β * γ) * ((1 - β * γ) ^ K * T 0 + C₁ / γ + β * C₂ / γ) + β * C₁ + β ^ 2 * C₂ =
        (1 - β * γ) ^ (K + 1) * T 0 + C₁ / γ + β * C₂ / γ := by field_simp [hγ0.ne']; ring
    linarith only [hmul, hs, hid]

/-- MVT lower bound on the partial sums of `(m + 1 + k₀) ^ (-η)` (`η ∈ (0, 1)`). -/
theorem scalar_invPoly_sum_rpow_le {η : ℝ} (hη : η ∈ Set.Ioo 0 1) (k₀ K : ℕ) :
    ((K + k₀ + 1 : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η)) / (1 - η) ≤
      ∑ m ∈ Finset.range K, ((m + 1 + k₀ : ℝ) ^ η)⁻¹ := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη.2
  have hterm (m : ℕ) : ((m + 1 + k₀ + 1 : ℝ) ^ (1 - η) - (m + 1 + k₀ : ℝ) ^ (1 - η)) / (1 - η) ≤
      ((m + 1 + k₀ : ℝ) ^ η)⁻¹ := by
    let a : ℝ := (m + 1 + k₀ : ℝ); let b : ℝ := a + 1; have ha : 0 < a := by positivity
    have hdiff : ∀ x ∈ Set.Icc a b, HasDerivAt (fun t : ℝ ↦ t ^ (1 - η) / (1 - η)) (x ^ (-η)) x :=
      fun x hx ↦ ((Real.hasDerivAt_rpow_const (p := 1 - η)
        (Or.inl (lt_of_lt_of_le ha hx.1).ne')).div_const (1 - η)).congr_deriv
          (by rw [show 1 - η - 1 = -η by ring, mul_div_cancel_left₀ _ h1η.ne'])
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - η) / (1 - η))
      (fun x ↦ x ^ (-η)) (by dsimp [b]; linarith)
      (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hdiff x (Ioo_subset_Icc_self hx))
    rw [show b - a = 1 by dsimp [b]; ring, div_one] at hslope
    have hmono : ξ ^ (-η) ≤ a ^ (-η) := by
      rw [Real.rpow_neg (ha.trans hξ.1).le, Real.rpow_neg ha.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos ha η) (Real.rpow_le_rpow ha.le hξ.1.le hη.1.le)
    rw [Real.rpow_neg ha.le] at hmono
    have heq : b ^ (1 - η) / (1 - η) - a ^ (1 - η) / (1 - η) =
        ((m + 1 + k₀ + 1 : ℝ) ^ (1 - η) - (m + 1 + k₀ : ℝ) ^ (1 - η)) / (1 - η) := by
      dsimp [b, a]; ring
    linarith only [hslope, hmono, heq]
  calc ((K + k₀ + 1 : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η)) / (1 - η)
      = ((K + 1 + k₀ : ℝ) ^ (1 - η) / (1 - η)) - ((0 + 1 + k₀ : ℝ) ^ (1 - η) / (1 - η)) := by
        ring_nf
    _ = ∑ m ∈ Finset.range K, (((m + 1 + 1 + k₀ : ℝ) ^ (1 - η) / (1 - η)) -
          ((m + 1 + k₀ : ℝ) ^ (1 - η) / (1 - η))) := by
        simpa using
          (Finset.sum_range_sub (fun m : ℕ ↦ ((m + 1 + k₀ : ℝ) ^ (1 - η) / (1 - η))) K).symm
    _ ≤ ∑ m ∈ Finset.range K, ((m + 1 + k₀ : ℝ) ^ η)⁻¹ :=
        sum_le_sum fun m _ ↦ (hterm m).trans_eq' (by ring_nf)

private lemma invPoly_one_add_rpow_sub_one_le {η t : ℝ} (hη : η ∈ Set.Ioo 0 1) (ht0 : 0 < t) :
    (1 + t) ^ η - 1 ≤ η * t := by
  have hdiff : ∀ x ∈ Set.Icc (1 : ℝ) (1 + t),
      HasDerivAt (fun s : ℝ ↦ s ^ η) (η * x ^ (η - 1)) x :=
    fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith only [hx.1]))
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ η)
    (fun x ↦ η * x ^ (η - 1)) (by linarith only [ht0])
    (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hdiff x (Ioo_subset_Icc_self hx))
  rw [Real.one_rpow, show 1 + t - 1 = t by ring, eq_div_iff ht0.ne'] at hslope
  have hξ_bd : ξ ^ (η - 1) ≤ 1 := by
    rw [show η - 1 = -(1 - η) by ring, Real.rpow_neg (by linarith only [hξ.1])]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hξ.1.le (sub_pos.mpr hη.2).le)
  exact hslope.symm.trans_le (mul_le_mul_of_nonneg_right
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hξ_bd hη.1.le) ht0.le)

private lemma invPoly_ratio_step_le {η β θ : ℝ} {k₀ k : ℕ}
    (hη : η ∈ Set.Ioo 0 1) (hβ0 : 0 < β) (hθ0 : 0 < θ)
    (hk₀ : (η / (θ * β)) ^ (1 / (1 - η)) ≤ (1 + k₀ : ℝ)) :
    η / (k + 1 + k₀ : ℝ) ≤ θ * (β / ((k + 1 + k₀ : ℝ) ^ η)) := by
  have hpos1 : (0 : ℝ) < k + 1 + k₀ := by positivity
  have h1η : 0 < 1 - η := sub_pos.mpr hη.2
  have hpos_rhs : 0 ≤ η / (θ * β) := div_nonneg hη.1.le (mul_pos hθ0 hβ0).le
  have hp1 := Real.rpow_le_rpow (Real.rpow_nonneg hpos_rhs _)
    (hk₀.trans (by linarith only [Nat.cast_nonneg (α := ℝ) k] : (1 + k₀ : ℝ) ≤ k + 1 + k₀)) h1η.le
  rw [← Real.rpow_mul hpos_rhs, one_div_mul_cancel h1η.ne', Real.rpow_one, Real.rpow_sub hpos1,
    Real.rpow_one, div_le_div_iff₀ (mul_pos hθ0 hβ0) (Real.rpow_pos_of_pos hpos1 η)] at hp1
  rw [mul_div_assoc', div_le_div_iff₀ hpos1 (Real.rpow_pos_of_pos hpos1 η)]; linarith only [hp1]

private lemma invPoly_v_step_aux {b1 b2 γ θ C₃ : ℝ} (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hC₃ : 0 < C₃) (h1nn : 0 ≤ 1 - γ * b2) (hb_mono : b2 ≤ b1)
    (hratio : b1 / b2 - 1 ≤ θ * b1) (hgap : 1 / C₃ + θ ≤ γ) {vk : ℝ} (hvk : vk ≤ C₃ * b1) :
    (1 - γ * b2) * vk + b2 ^ 2 ≤ C₃ * b2 := by
  have h1 : (1 - γ * b2) * (b1 / b2) = b1 / b2 - γ * b1 := by field_simp [hb2.ne']
  have h2 : b2 / C₃ ≤ b1 / C₃ := div_le_div_of_nonneg_right hb_mono hC₃.le
  have h3 : θ * b1 ≤ (γ - 1 / C₃) * b1 :=
    mul_le_mul_of_nonneg_right (by linarith only [hgap]) hb1.le
  have hrec : (1 - γ * b2) * (b1 / b2) + b2 / C₃ ≤ 1 := by
    linarith only [h1, h2, h3, hratio, show (γ - 1 / C₃) * b1 = γ * b1 - b1 / C₃ by ring]
  have hmul := mul_le_mul_of_nonneg_left hrec (mul_pos hC₃ hb2).le
  have hid : C₃ * b2 * ((1 - γ * b2) * (b1 / b2) + b2 / C₃) =
      (1 - γ * b2) * (C₃ * b1) + b2 ^ 2 := by field_simp [hb2.ne', hC₃.ne']
  linarith only [mul_le_mul_of_nonneg_left hvk h1nn, hmul, hid]

/-- General scalar unrolling helper for inverse-polynomial stepsizes `β / (j + k₀) ^ η`. -/
theorem scalar_invPoly_drift_unroll_gen {T : ℕ → ℝ} {η β γ θ C₁ C₂ C₃ : ℝ} {k₀ K : ℕ}
    (hη : η ∈ Set.Ioo 0 1) (hβ0 : 0 < β) (hγ0 : 0 < γ) (hθ0 : 0 < θ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 < C₃) (hT0 : 0 ≤ T 0)
    (hb1 : β / ((1 + k₀ : ℝ) ^ η) ≤ C₃) (hgap : 1 / C₃ + θ ≤ γ)
    (hk₀_bd : (η / (θ * β)) ^ (1 / (1 - η)) ≤ (1 + k₀ : ℝ))
    (hstep_bd : ∀ m < K, γ * (β / ((m + 1 + k₀ : ℝ) ^ η)) ≤ 1)
    (hstep : ∀ m < K, T (m + 1) ≤ (1 - γ * (β / ((m + 1 + k₀ : ℝ) ^ η))) * T m +
      (β / ((m + 1 + k₀ : ℝ) ^ η)) * C₁ + (β / ((m + 1 + k₀ : ℝ) ^ η)) ^ 2 * C₂) :
    T K ≤ Real.exp (-(γ * β / (1 - η)) *
        ((K + k₀ + 1 : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η))) * T 0 +
      C₁ / γ + (C₃ * C₂) * (β / ((K + k₀ : ℝ) ^ η)) := by
  let b : ℕ → ℝ := fun j ↦ β / ((j + k₀ : ℝ) ^ η)
  let p : ℕ → ℝ := fun k ↦ (∏ m ∈ Finset.range k, (1 - γ * b (m + 1))) * T 0
  let u : ℕ → ℝ := Nat.rec 0 fun m prev ↦ (1 - γ * b (m + 1)) * prev + γ * b (m + 1)
  let v : ℕ → ℝ := Nat.rec 0 fun m prev ↦ (1 - γ * b (m + 1)) * prev + (b (m + 1)) ^ 2
  have hb_succ (m : ℕ) : b (m + 1) = β / ((m + 1 + k₀ : ℝ) ^ η) := by dsimp [b]; push_cast; ring
  have hT_decomp : ∀ k ≤ K, T k ≤ p k + (C₁ / γ) * u k + C₂ * v k := fun k hk ↦ by
    induction k with
    | zero => simp [p, u, v]
    | succ k ih =>
      have h1_nn : 0 ≤ 1 - γ * b (k + 1) := by rw [hb_succ]; exact sub_nonneg.mpr (hstep_bd k hk)
      have hmul := mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hk)) h1_nn
      have hsk := hstep k hk; rw [← hb_succ] at hsk
      have hp_eq : p (k + 1) = (1 - γ * b (k + 1)) * p k := by
        dsimp [p]; rw [prod_range_succ]; ring
      have hc1 : (1 - γ * b (k + 1)) * ((C₁ / γ) * u k) + b (k + 1) * C₁ =
          (C₁ / γ) * u (k + 1) := by
        change _ = (C₁ / γ) * ((1 - γ * b (k + 1)) * u k + γ * b (k + 1)); field_simp [hγ0.ne']
      have hv_eq : v (k + 1) = (1 - γ * b (k + 1)) * v k + (b (k + 1)) ^ 2 := rfl
      linarith only [hmul, hsk, hp_eq, hc1, hv_eq]
  have hu_le : ∀ k ≤ K, u k ≤ 1 := fun k hk ↦ by
    induction k with
    | zero => norm_num [u]
    | succ k ih =>
      have h1_nn : 0 ≤ 1 - γ * b (k + 1) := by rw [hb_succ]; exact sub_nonneg.mpr (hstep_bd k hk)
      change (1 - γ * b (k + 1)) * u k + γ * b (k + 1) ≤ 1
      linarith only [mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hk)) h1_nn]
  have hv_le : ∀ k ≤ K, v k ≤ C₃ * b k := fun k hk ↦ by
    induction k with
    | zero =>
      change 0 ≤ C₃ * b 0
      exact mul_nonneg hC₃.le (div_nonneg hβ0.le (Real.rpow_nonneg (by positivity) _))
    | succ k ih =>
      rcases k with _ | k
      · change (1 - γ * b 1) * 0 + (b 1) ^ 2 ≤ C₃ * b 1; rw [mul_zero, zero_add, sq]
        exact mul_le_mul_of_nonneg_right (by simpa [b] using hb1) (by dsimp [b]; positivity)
      · have ihk := ih (Nat.le_of_lt hk)
        have hb_succ2 : b (k + 2) = β / ((k + 2 + k₀ : ℝ) ^ η) := by dsimp [b]; push_cast; ring
        have h1_nn : 0 ≤ 1 - γ * b (k + 2) := by
          rw [hb_succ]; exact sub_nonneg.mpr (hstep_bd (k + 1) hk)
        have hpos1 : (0 : ℝ) < k + 1 + k₀ := by positivity
        have hpos2 : (0 : ℝ) < k + 2 + k₀ := by positivity
        have hb_mono : b (k + 2) ≤ b (k + 1) := by
          rw [hb_succ2, hb_succ]; exact div_le_div_of_nonneg_left hβ0.le
            (Real.rpow_pos_of_pos hpos1 _) (Real.rpow_le_rpow hpos1.le (by linarith) hη.1.le)
        have hratio_bd : b (k + 1) / b (k + 2) - 1 ≤ θ * b (k + 1) := by
          have hratio_eq : b (k + 1) / b (k + 2) = (1 + (k + 1 + k₀ : ℝ)⁻¹) ^ η := by
            rw [hb_succ, hb_succ2]
            have h1 : (β / ((k + 1 + k₀ : ℝ) ^ η)) / (β / ((k + 2 + k₀ : ℝ) ^ η)) =
                ((k + 2 + k₀ : ℝ) / (k + 1 + k₀ : ℝ)) ^ η := by
              rw [Real.div_rpow hpos2.le hpos1.le]; field_simp [hβ0.ne']
            rw [h1, show (k + 2 + k₀ : ℝ) / (k + 1 + k₀ : ℝ) = 1 + (k + 1 + k₀ : ℝ)⁻¹ by
              field_simp; ring]
          rw [hratio_eq]
          have hstep_r := invPoly_ratio_step_le (k := k) hη hβ0 hθ0 hk₀_bd
          rw [← hb_succ] at hstep_r
          exact ((invPoly_one_add_rpow_sub_one_le hη (inv_pos.mpr hpos1)).trans_eq
            (by ring)).trans hstep_r
        change (1 - γ * b (k + 2)) * v (k + 1) + (b (k + 2)) ^ 2 ≤ C₃ * b (k + 2)
        exact invPoly_v_step_aux (by rw [hb_succ]; positivity) (by rw [hb_succ2]; positivity)
          hC₃ h1_nn hb_mono hratio_bd hgap ihk
  have hp_le : p K ≤ Real.exp (-(γ * β / (1 - η)) *
      ((K + k₀ + 1 : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η))) * T 0 := by
    have hprod : ∏ m ∈ Finset.range K, (1 - γ * b (m + 1)) ≤
        ∏ m ∈ Finset.range K, Real.exp (-(γ * b (m + 1))) :=
      prod_le_prod₀ (fun m hm ↦ by
          rw [hb_succ]; exact sub_nonneg.mpr (hstep_bd m (Finset.mem_range.mp hm)))
        fun m _ ↦ by linarith [Real.add_one_le_exp (-(γ * b (m + 1)))]
    rw [← Real.exp_sum] at hprod
    have hsum : γ * β * (((K + k₀ + 1 : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η)) / (1 - η)) ≤
        ∑ m ∈ Finset.range K, γ * b (m + 1) :=
      (mul_le_mul_of_nonneg_left (scalar_invPoly_sum_rpow_le hη k₀ K) (by positivity)).trans_eq
        (by rw [mul_sum]; exact sum_congr rfl fun m _ ↦ by rw [hb_succ]; ring)
    have hexp : Real.exp (∑ m ∈ Finset.range K, -(γ * b (m + 1))) ≤ Real.exp (-(γ * β / (1 - η)) *
        ((K + k₀ + 1 : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η))) := by
      refine Real.exp_le_exp.mpr ?_; rw [sum_neg_distrib]
      have hfac : γ * β * (((K + k₀ + 1 : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η)) / (1 - η)) =
          (γ * β / (1 - η)) * ((K + k₀ + 1 : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η)) := by ring
      linarith only [hsum, hfac]
    exact mul_le_mul_of_nonneg_right (hprod.trans hexp) hT0
  have h1 := hT_decomp K le_rfl
  have h2 := mul_le_mul_of_nonneg_left (hu_le K le_rfl) (div_nonneg hC₁ hγ0.le)
  have h3 := mul_le_mul_of_nonneg_left (hv_le K le_rfl) hC₂
  dsimp only [b] at h3; linarith only [h1, hp_le, h2, h3]

end TotalDriftAndComplexity

end

end Papers.arxiv_2407_20128

end
