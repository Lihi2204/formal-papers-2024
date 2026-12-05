module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenli Wang, Duo Liu, Gangrong Qu, "Greedy
   randomized block Kaczmarz method for matrix equation AXB=C and its applications in color
   image restoration", arXiv:2408.05444v2, https://arxiv.org/abs/2408.05444. Original paper
   copyright (c) 2024-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05444.StepPreliminaries

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Cyclic Matrix-Equation Block Kaczmarz (ME-BK) Convergence

This module formalizes Section 3 and Example 5.1 of `arXiv:2408.05444v2`:
- **Remark 3.1**: Cyclic index periodicity `mebkIndex (k + Fintype.card m) = mebkIndex k` and
  within-cycle indexing `mebkIndex (l * Fintype.card m + t)`.
- **Lemma 3.2** (eq. (3.1)): For any arbitrary initial guess `X⁰`, every iterate `X^k` of the
  ME-BK method satisfies `X^k - A⁺ A X^k B B⁺ = X⁰ - A⁺ A X⁰ B B⁺`.
- **Theorem 3.3** (eqs. (3.8)–(3.16)): When `A * X * B = C` is consistent, `A` has nonzero rows,
  `B ≠ 0`, and `0 < α < 2 / ‖B‖₂²`, the ME-BK sequence `{X^k}` converges to the `X⁰`-projected
  solution `X_*⁰ = A⁺ C B⁺ + X⁰ - A⁺ A X⁰ B B⁺` from an arbitrary initial matrix `X⁰`.
- **Example 5.1**: Convergence to zero of the relative residual norm
  `RRN(k) = ‖X^k - X_*⁰‖_F² / ‖X_*⁰‖_F²`.

## Main declarations

* `Papers.«arxiv-2408.05444».mebkIndex_add_card`, `Papers.«arxiv-2408.05444».mebkIndex_cycle`:
  cyclic sweep indexing (Remark 3.1).
* `Papers.«arxiv-2408.05444».lemma_3_2_mebk_invariant`: orthogonal-complement invariant
  `X^k - A⁺ A X^k B B⁺ = X⁰ - A⁺ A X⁰ B B⁺` (Lemma 3.2, eq. (3.1)).
* `Papers.«arxiv-2408.05444».theorem_3_3_mebk_convergence`: global convergence of ME-BK to
  `initProjectedSol A B C X₀` (Theorem 3.3).
* `Papers.«arxiv-2408.05444».example_5_1_rrn_tendsto_zero`: RRN convergence in Example 5.1.

## Source correspondence

Corresponds to `Greedy_randomized_block_Kaczmarz.tex`,
Section 3 (Algorithm 3.1, Remark 3.1, Lemma 3.2, eqs. (3.1)–(3.16), Theorem 3.3) and
Section 5 (Example 5.1).
-/

public section

namespace Papers.arxiv_2408_05444

open scoped Matrix Matrix.Norms.Frobenius

noncomputable section

section CyclicMEBK

variable {m p q n : Type*}

/-- **Remark 3.1** (periodicity): the cyclic row index satisfies `i_{k + |m|} = i_k`. -/
theorem mebkIndex_add_card [Fintype m] [Nonempty m] (k : ℕ) :
    mebkIndex (m := m) (k + Fintype.card m) = mebkIndex (m := m) k := by
  rw [mebkIndex_def, mebkIndex_def]
  congr 1
  ext
  simp [Nat.add_mod_right]

/-- **Remark 3.1** (within-cycle sweep): in cycle `l`, step `t < Fintype.card m` visits the
`t`-th row under `Fintype.equivFin m`. -/
theorem mebkIndex_cycle [Fintype m] [Nonempty m] (l t : ℕ) (ht : t < Fintype.card m) :
    mebkIndex (m := m) (l * Fintype.card m + t) = (Fintype.equivFin m).symm ⟨t, ht⟩ := by
  rw [mebkIndex_def]
  congr 1
  ext
  simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht]

/-- **Lemma 3.2** (eq. (3.1)): the iteration matrix `X^k` obtained by the ME-BK method from an
arbitrary initial guess `X⁰` satisfies `X^k - A⁺ A X^k B B⁺ = X⁰ - A⁺ A X⁰ B B⁺` for all `k`. -/
theorem lemma_3_2_mebk_invariant [Fintype m] [Fintype p] [Fintype q] [Fintype n] [Nonempty m]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ) (α : ℝ) (X₀ : Matrix p q ℝ)
    (k : ℕ) :
    mebkIter A B C α X₀ k - A.pinv * A * mebkIter A B C α X₀ k * B * B.pinv =
      X₀ - A.pinv * A * X₀ * B * B.pinv := by
  induction k with
  | zero => rw [mebkIter_zero]
  | succ k ih =>
    rw [mebkIter_succ, rowBlockStep_sub_pinv_invariant, ih]

private lemma frobenius_norm_sq_eq_sum_sq_local {r s : Type*} [Fintype r] [Fintype s]
    (M : Matrix r s ℝ) :
    ‖M‖ ^ 2 = ∑ i : r, ∑ j : s, (M i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_rowBlockStep_sub_self_sq_le [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq n] (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ) (α : ℝ)
    {i : m} (hAi : A i ≠ 0) (X : Matrix p q ℝ) :
    ‖rowBlockStep A B C α i X - X‖ ^ 2 ≤
      (α ^ 2 * B.spectralNorm ^ 2 / rowNormSq A i) * rowNormSq (C - A * X * B) i := by
  have hAi_pos : 0 < rowNormSq A i := (rowNormSq_pos_iff A i).mpr hAi
  have hAi_ne : rowNormSq A i ≠ 0 := ne_of_gt hAi_pos
  rw [rowBlockStep_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have houter : ‖Matrix.vecMulVec (A i) ((C - A * X * B) i) * Bᵀ‖ ^ 2 ≤
      rowNormSq A i * (B.spectralNorm ^ 2 * rowNormSq (C - A * X * B) i) := by
    rw [frobenius_norm_sq_eq_sum_sq_local, rowNormSq_def]
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply]
    have hfactor : ∀ (a : p) (d : q),
        (∑ x : n, A i a * (C - A * X * B) i x * B d x) ^ 2 =
          (A i a) ^ 2 * (∑ x : n, B d x * (C - A * X * B) i x) ^ 2 := by
      intro a d
      have h1 : (∑ x : n, A i a * (C - A * X * B) i x * B d x) =
          A i a * ∑ x : n, B d x * (C - A * X * B) i x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [h1, mul_pow]
    simp_rw [hfactor]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun (a : p) _ ↦ ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (A i a))
    let v : EuclideanSpace ℝ n := WithLp.toLp 2 ((C - A * X * B) i)
    have hv_sq : ∑ d : q, (∑ x : n, B d x * (C - A * X * B) i x) ^ 2 =
        ‖B.toEuclideanLin v‖ ^ 2 := by
      simp only [v, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rfl
    have hv_norm : ‖v‖ ^ 2 = rowNormSq (C - A * X * B) i := by
      simp [v, EuclideanSpace.norm_sq_eq, rowNormSq_def]
    rw [hv_sq, ← hv_norm]
    have hspec := Matrix.norm_toEuclideanLin_le_spectralNorm B v
    nlinarith [norm_nonneg (B.toEuclideanLin v), Matrix.spectralNorm_nonneg B, norm_nonneg v]
  calc
    (α / rowNormSq A i) ^ 2 * ‖Matrix.vecMulVec (A i) ((C - A * X * B) i) * Bᵀ‖ ^ 2
        ≤ (α / rowNormSq A i) ^ 2 *
            (rowNormSq A i * (B.spectralNorm ^ 2 * rowNormSq (C - A * X * B) i)) :=
          mul_le_mul_of_nonneg_left houter (sq_nonneg _)
    _ = (α ^ 2 * B.spectralNorm ^ 2 / rowNormSq A i) * rowNormSq (C - A * X * B) i := by
          field_simp [hAi_ne]

/-- **Theorem 3.3** (eqs. (3.8)–(3.16)): when `A * X * B = C` is consistent, `A` has nonzero
rows, `B ≠ 0`, and `0 < α < 2 / ‖B‖₂²`, the ME-BK sequence `{X^k}_{k=0}^∞` from an arbitrary
initial matrix `X⁰` converges to `X_*⁰ = initProjectedSol A B C X₀`. -/
theorem theorem_3_3_mebk_convergence [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [Nonempty m] [DecidableEq n]
    {A : Matrix m p ℝ} {B : Matrix q n ℝ} {C : Matrix m n ℝ}
    (hcons : IsConsistent A B C) (hA_rows : ∀ i : m, A i ≠ 0) (hB : B ≠ 0)
    {α : ℝ} (hα0 : 0 < α) (hαB : α < 2 / B.spectralNorm ^ 2)
    (X₀ : Matrix p q ℝ) :
    Filter.Tendsto (mebkIter A B C α X₀) Filter.atTop (nhds (initProjectedSol A B C X₀)) := by
  set X_star0 := initProjectedSol A B C X₀
  have hsol : A * X_star0 * B = C := initProjectedSol_mul_eq_of_isConsistent hcons X₀
  have hB_spec_pos : 0 < B.spectralNorm :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg B)
      (Ne.symm ((Matrix.spectralNorm_eq_zero_iff B).not.mpr hB))
  have hB_spec_sq_pos : 0 < B.spectralNorm ^ 2 := sq_pos_of_pos hB_spec_pos
  have hstep_pos : 0 < 2 * α - α ^ 2 * B.spectralNorm ^ 2 := by
    have hlt : α * B.spectralNorm ^ 2 < 2 := (lt_div_iff₀ hB_spec_sq_pos).mp hαB
    nlinarith
  let d : ℕ → ℝ := fun k ↦ ‖mebkIter A B C α X₀ k - X_star0‖ ^ 2
  have hd_step : ∀ k : ℕ,
      d (k + 1) ≤ d k -
        ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / rowNormSq A (mebkIndex m k)) *
          rowNormSq (C - A * mebkIter A B C α X₀ k * B) (mebkIndex m k) := by
    intro k
    dsimp only [d]
    rw [mebkIter_succ]
    exact norm_rowBlockStep_sub_sq_le hsol α (hA_rows (mebkIndex m k)) (mebkIter A B C α X₀ k)
  have hd_succ_le : ∀ k : ℕ, d (k + 1) ≤ d k := by
    intro k
    have hAi_pos : 0 < rowNormSq A (mebkIndex m k) :=
      (rowNormSq_pos_iff A (mebkIndex m k)).mpr (hA_rows _)
    have hnonneg :
        0 ≤ ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / rowNormSq A (mebkIndex m k)) *
          rowNormSq (C - A * mebkIter A B C α X₀ k * B) (mebkIndex m k) :=
      mul_nonneg (div_nonneg (le_of_lt hstep_pos) (le_of_lt hAi_pos)) (rowNormSq_nonneg _ _)
    linarith [hd_step k]
  have hd_anti : Antitone d := antitone_nat_of_succ_le hd_succ_le
  have hd_bdd : BddBelow (Set.range d) := ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩
  have hd_lim : Filter.Tendsto d Filter.atTop (nhds (⨅ k, d k)) :=
    tendsto_atTop_ciInf hd_anti hd_bdd
  let M : ℕ := Fintype.card m
  have hM_pos : 0 < M := Fintype.card_pos
  let e := Fintype.equivFin m
  let term : ℕ → ℕ → ℝ := fun l s ↦
    if hs : s < M then
      ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / rowNormSq A (e.symm ⟨s, hs⟩)) *
        rowNormSq (C - A * mebkIter A B C α X₀ (l * M + s) * B) (e.symm ⟨s, hs⟩)
    else 0
  have hterm_nonneg : ∀ l s : ℕ, 0 ≤ term l s := by
    intro l s
    dsimp only [term]
    split_ifs with hs
    · have hAi_pos : 0 < rowNormSq A (e.symm ⟨s, hs⟩) :=
        (rowNormSq_pos_iff A _).mpr (hA_rows _)
      exact mul_nonneg (div_nonneg (le_of_lt hstep_pos) (le_of_lt hAi_pos)) (rowNormSq_nonneg _ _)
    · exact le_rfl
  have hcycle_telescope : ∀ (l t : ℕ), t ≤ M →
      d (l * M + t) + ∑ s ∈ Finset.range t, term l s ≤ d (l * M) := by
    intro l t
    induction t with
    | zero =>
      intro _
      simp
    | succ t ih =>
      intro ht
      have ht' : t < M := Nat.lt_of_succ_le ht
      have hidx : mebkIndex (m := m) (l * M + t) = e.symm ⟨t, ht'⟩ := mebkIndex_cycle l t ht'
      have hstep_t : d (l * M + t + 1) + term l t ≤ d (l * M + t) := by
        have h1 := hd_step (l * M + t)
        rw [hidx] at h1
        dsimp only [term]
        split_ifs
        linarith
      have hih := ih (Nat.le_of_succ_le ht)
      rw [← add_assoc, Finset.sum_range_succ]
      linarith
  have hcycle_bound : ∀ l : ℕ,
      0 ≤ ∑ s ∈ Finset.range M, term l s ∧
        ∑ s ∈ Finset.range M, term l s ≤ d (l * M) - d ((l + 1) * M) := by
    intro l
    refine ⟨Finset.sum_nonneg fun s _ ↦ hterm_nonneg l s, ?_⟩
    have htel := hcycle_telescope l M le_rfl
    have heq : l * M + M = (l + 1) * M := by ring
    rw [heq] at htel
    linarith
  have hsub_mul_tendsto : Filter.Tendsto (fun l : ℕ ↦ l * M) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone
      (fun a b hab ↦ Nat.mul_le_mul_right M hab)
      (fun b ↦ ⟨b, Nat.le_mul_of_pos_right b hM_pos⟩)
  have hsub_succ_tendsto : Filter.Tendsto (fun l : ℕ ↦ (l + 1) * M) Filter.atTop Filter.atTop :=
    hsub_mul_tendsto.comp (Filter.tendsto_add_atTop_nat 1)
  have hdiff_tendsto :
      Filter.Tendsto (fun l : ℕ ↦ d (l * M) - d ((l + 1) * M)) Filter.atTop (nhds 0) := by
    simpa using (hd_lim.comp hsub_mul_tendsto).sub (hd_lim.comp hsub_succ_tendsto)
  have hsum_tendsto :
      Filter.Tendsto (fun l : ℕ ↦ ∑ s ∈ Finset.range M, term l s) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_tendsto
      (fun l ↦ (hcycle_bound l).1) (fun l ↦ (hcycle_bound l).2)
  have hterm_tendsto : ∀ s : ℕ, s < M →
      Filter.Tendsto (fun l : ℕ ↦ term l s) Filter.atTop (nhds 0) := by
    intro s hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tendsto
      (fun l ↦ hterm_nonneg l s) (fun l ↦ ?_)
    exact Finset.single_le_sum (fun u _ ↦ hterm_nonneg l u) (Finset.mem_range.mpr hs)
  have hres_tendsto : ∀ (s : ℕ) (hs : s < M),
      Filter.Tendsto
        (fun l : ℕ ↦ rowNormSq (C - A * mebkIter A B C α X₀ (l * M + s) * B) (e.symm ⟨s, hs⟩))
        Filter.atTop (nhds 0) := by
    intro s hs
    set i := e.symm ⟨s, hs⟩
    set c := (2 * α - α ^ 2 * B.spectralNorm ^ 2) / rowNormSq A i
    have hc_pos : 0 < c :=
      div_pos hstep_pos ((rowNormSq_pos_iff A i).mpr (hA_rows i))
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    have h1 : Filter.Tendsto (fun l : ℕ ↦ c⁻¹ * term l s) Filter.atTop (nhds 0) := by
      simpa using (hterm_tendsto s hs).const_mul c⁻¹
    refine h1.congr fun l ↦ ?_
    dsimp only [term]
    split_ifs
    change c⁻¹ * (c * _) = _
    rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
  have hstep_diff_tendsto : ∀ (s : ℕ) (hs : s < M),
      Filter.Tendsto
        (fun l : ℕ ↦ mebkIter A B C α X₀ (l * M + s + 1) - mebkIter A B C α X₀ (l * M + s))
        Filter.atTop (nhds 0) := by
    intro s hs
    set i := e.symm ⟨s, hs⟩
    set c := α ^ 2 * B.spectralNorm ^ 2 / rowNormSq A i
    have hnorm_sq_tendsto :
        Filter.Tendsto
          (fun l : ℕ ↦ ‖mebkIter A B C α X₀ (l * M + s + 1) - mebkIter A B C α X₀ (l * M + s)‖ ^ 2)
          Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (hres_tendsto s hs).const_mul c)
        (fun l ↦ sq_nonneg _) (fun l ↦ ?_)
      rw [mebkIter_succ, mebkIndex_cycle l s hs]
      exact norm_rowBlockStep_sub_self_sq_le A B C α (hA_rows i) _
    change Filter.Tendsto
      (fun l : ℕ ↦ fun a : p ↦ fun b : q ↦
        (mebkIter A B C α X₀ (l * M + s + 1) - mebkIter A B C α X₀ (l * M + s)) a b)
      Filter.atTop (nhds fun _ : p ↦ fun _ : q ↦ (0 : ℝ))
    rw [tendsto_pi_nhds]
    intro a
    rw [tendsto_pi_nhds]
    intro b
    rw [Metric.tendsto_nhds] at hnorm_sq_tendsto ⊢
    intro ε hε
    filter_upwards [hnorm_sq_tendsto (ε ^ 2) (sq_pos_of_pos hε)] with l hl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hl
    rw [Real.dist_eq, sub_zero]
    have hent_sq :
        ((mebkIter A B C α X₀ (l * M + s + 1) - mebkIter A B C α X₀ (l * M + s)) a b) ^ 2 ≤
          ‖mebkIter A B C α X₀ (l * M + s + 1) - mebkIter A B C α X₀ (l * M + s)‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq_local]
      refine le_trans ?_ (Finset.single_le_sum (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ sq_nonneg _)
        (Finset.mem_univ a))
      exact Finset.single_le_sum (fun y _ ↦ sq_nonneg _) (Finset.mem_univ b)
    have habs_sq :
        |(mebkIter A B C α X₀ (l * M + s + 1) - mebkIter A B C α X₀ (l * M + s)) a b| ^ 2 <
          ε ^ 2 := by
      rw [sq_abs]
      exact lt_of_le_of_lt hent_sq hl
    nlinarith [abs_nonneg
      ((mebkIter A B C α X₀ (l * M + s + 1) - mebkIter A B C α X₀ (l * M + s)) a b)]
  have hmem_ball : ∀ l : ℕ,
      mebkIter A B C α X₀ (l * M) ∈ Metric.closedBall X_star0 ‖X₀ - X_star0‖ := by
    intro l
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hle : d (l * M) ≤ d 0 := hd_anti (Nat.zero_le _)
    dsimp only [d] at hle
    rw [mebkIter_zero] at hle
    nlinarith [norm_nonneg (mebkIter A B C α X₀ (l * M) - X_star0), norm_nonneg (X₀ - X_star0)]
  obtain ⟨X_hat, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall X_star0 ‖X₀ - X_star0‖).tendsto_subseq hmem_ball
  have hsub_shift_lim : ∀ t : ℕ, t ≤ M →
      Filter.Tendsto (fun r : ℕ ↦ mebkIter A B C α X₀ (φ r * M + t)) Filter.atTop (nhds X_hat) := by
    intro t
    induction t with
    | zero =>
      intro _
      have h0 : (fun r : ℕ ↦ mebkIter A B C α X₀ (φ r * M + 0)) =
          (fun n_1 : ℕ ↦ mebkIter A B C α X₀ (n_1 * M)) ∘ φ := by
        ext r
        simp
      rw [h0]
      exact hφ_lim
    | succ t ih =>
      intro ht
      have ht' : t < M := Nat.lt_of_succ_le ht
      have h1 := ih (Nat.le_of_succ_le ht)
      have h2 := (hstep_diff_tendsto t ht').comp hφ_mono.tendsto_atTop
      have hsum := h1.add h2
      rw [add_zero] at hsum
      refine hsum.congr fun r ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← add_assoc]
      abel
  have hX_hat_sol : A * X_hat * B = C := by
    ext i j
    let s := (e i).1
    have hs : s < M := (e i).2
    have hsymm : e.symm ⟨s, hs⟩ = i := e.symm_apply_apply i
    have hrow_sq_lim := (hres_tendsto s hs).comp hφ_mono.tendsto_atTop
    rw [hsymm] at hrow_sq_lim
    have hcont : Continuous (fun X : Matrix p q ℝ ↦ rowNormSq (C - A * X * B) i) := by
      simp only [rowNormSq_def]
      fun_prop
    have hrow_sq_lim2 :
        Filter.Tendsto
          (fun r : ℕ ↦ rowNormSq (C - A * mebkIter A B C α X₀ (φ r * M + s) * B) i)
          Filter.atTop (nhds (rowNormSq (C - A * X_hat * B) i)) :=
      (hcont.tendsto X_hat).comp (hsub_shift_lim s (Nat.le_of_lt hs))
    have hzero_sq : rowNormSq (C - A * X_hat * B) i = 0 :=
      tendsto_nhds_unique hrow_sq_lim2 hrow_sq_lim
    have hrow_zero : (C - A * X_hat * B) i = 0 := (rowNormSq_eq_zero_iff _ i).mp hzero_sq
    have hent := congrFun hrow_zero j
    simp only [Matrix.sub_apply, Pi.zero_apply, sub_eq_zero] at hent
    exact hent.symm
  have hX_hat_proj :
      X_hat - A.pinv * A * X_hat * B * B.pinv = X₀ - A.pinv * A * X₀ * B * B.pinv := by
    have hcont : Continuous (fun X : Matrix p q ℝ ↦ X - A.pinv * A * X * B * B.pinv) := by
      fun_prop
    have hlim1 :
        Filter.Tendsto
          (fun r : ℕ ↦
            mebkIter A B C α X₀ (φ r * M) -
              A.pinv * A * mebkIter A B C α X₀ (φ r * M) * B * B.pinv)
          Filter.atTop (nhds (X_hat - A.pinv * A * X_hat * B * B.pinv)) :=
      (hcont.tendsto X_hat).comp hφ_lim
    have hconst :
        (fun r : ℕ ↦ mebkIter A B C α X₀ (φ r * M) -
          A.pinv * A * mebkIter A B C α X₀ (φ r * M) * B * B.pinv) =
        fun _ ↦ X₀ - A.pinv * A * X₀ * B * B.pinv := by
      funext r
      exact lemma_3_2_mebk_invariant A B C α X₀ (φ r * M)
    rw [hconst] at hlim1
    exact tendsto_nhds_unique hlim1 tendsto_const_nhds
  have hX_hat_eq : X_hat = X_star0 := by
    have hgen := eq_generalSol_of_mul_eq hX_hat_sol
    rw [generalSol_def, add_sub_assoc] at hgen
    rw [hgen, hX_hat_proj, ← add_sub_assoc]
    simp [X_star0, initProjectedSol_def]
  rw [← hX_hat_eq]
  have hd_sub_lim : Filter.Tendsto (fun r : ℕ ↦ d (φ r * M)) Filter.atTop (nhds 0) := by
    have hcont : Continuous (fun X : Matrix p q ℝ ↦ ‖X - X_hat‖ ^ 2) := by fun_prop
    have h1 :
        Filter.Tendsto ((fun X : Matrix p q ℝ ↦ ‖X - X_hat‖ ^ 2) ∘
          (fun n_1 : ℕ ↦ mebkIter A B C α X₀ (n_1 * M)) ∘ φ)
          Filter.atTop (nhds 0) := by
      simpa using (hcont.tendsto X_hat).comp hφ_lim
    refine h1.congr fun r ↦ ?_
    dsimp only [Function.comp_apply, d]
    rw [hX_hat_eq]
  have hd_zero : Filter.Tendsto d Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_nhds] at hd_sub_lim ⊢
    intro ε hε
    obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp (hd_sub_lim ε hε)
    have hbound : d (φ r₀ * M) < ε := by
      have h1 := hr₀ r₀ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
      exact h1
    refine Filter.eventually_atTop.mpr ⟨φ r₀ * M, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    exact lt_of_le_of_lt (hd_anti hk) hbound
  change Filter.Tendsto
    (fun k : ℕ ↦ fun a : p ↦ fun b : q ↦ mebkIter A B C α X₀ k a b)
    Filter.atTop (nhds fun a : p ↦ fun b : q ↦ X_hat a b)
  rw [tendsto_pi_nhds]
  intro a
  rw [tendsto_pi_nhds]
  intro b
  rw [Metric.tendsto_nhds] at hd_zero ⊢
  intro ε hε
  filter_upwards [hd_zero (ε ^ 2) (sq_pos_of_pos hε)] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hk
  rw [Real.dist_eq]
  have hent_sq : (mebkIter A B C α X₀ k a b - X_hat a b) ^ 2 ≤ d k := by
    dsimp only [d]
    rw [frobenius_norm_sq_eq_sum_sq_local, hX_hat_eq]
    simp only [Matrix.sub_apply]
    refine le_trans ?_
      (Finset.single_le_sum
        (f := fun x : p ↦ ∑ y : q, (mebkIter A B C α X₀ k x y - X_star0 x y) ^ 2)
        (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ sq_nonneg _) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun y : q ↦ (mebkIter A B C α X₀ k a y - X_star0 a y) ^ 2)
      (fun y _ ↦ sq_nonneg _) (Finset.mem_univ b)
  have habs_sq : |mebkIter A B C α X₀ k a b - X_hat a b| ^ 2 < ε ^ 2 := by
    rw [sq_abs]
    exact lt_of_le_of_lt hent_sq hk
  nlinarith [abs_nonneg (mebkIter A B C α X₀ k a b - X_hat a b)]

/-- **Example 5.1**: relative residual norm `RRN(k) = ‖X^k - X_*⁰‖_F² / ‖X_*⁰‖_F²` converges
to `0` under the hypotheses of Theorem 3.3 when `X_*⁰ ≠ 0`. -/
theorem example_5_1_rrn_tendsto_zero [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [Nonempty m] [DecidableEq n]
    {A : Matrix m p ℝ} {B : Matrix q n ℝ} {C : Matrix m n ℝ}
    (hcons : IsConsistent A B C) (hA_rows : ∀ i : m, A i ≠ 0) (hB : B ≠ 0)
    {α : ℝ} (hα0 : 0 < α) (hαB : α < 2 / B.spectralNorm ^ 2)
    (X₀ : Matrix p q ℝ) :
    let X_star0 := initProjectedSol A B C X₀
    Filter.Tendsto
      (fun k : ℕ ↦ ‖mebkIter A B C α X₀ k - X_star0‖ ^ 2 / ‖X_star0‖ ^ 2)
      Filter.atTop (nhds 0) := by
  intro X_star0
  have hconv := theorem_3_3_mebk_convergence hcons hA_rows hB hα0 hαB X₀
  have hcont : Continuous (fun X : Matrix p q ℝ ↦ ‖X - X_star0‖ ^ 2 / ‖X_star0‖ ^ 2) := by
    fun_prop
  have h1 :
      Filter.Tendsto
        (fun k : ℕ ↦ ‖mebkIter A B C α X₀ k - X_star0‖ ^ 2 / ‖X_star0‖ ^ 2)
        Filter.atTop (nhds (‖X_star0 - X_star0‖ ^ 2 / ‖X_star0‖ ^ 2)) :=
    (hcont.tendsto X_star0).comp hconv
  simpa using h1

end CyclicMEBK

end

end Papers.arxiv_2408_05444
