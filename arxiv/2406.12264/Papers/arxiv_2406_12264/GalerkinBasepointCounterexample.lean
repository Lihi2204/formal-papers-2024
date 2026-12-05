module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emanuele Zappala, "Projection Methods for Operator Learning and Universal Approximation",
arXiv:2406.12264 (arXiv:2406.12264v5), https://arxiv.org/abs/2406.12264.
Original paper copyright (c) 2026 Emanuele Zappala, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2406_12264.GalerkinConvergence

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Basepoint Discrepancy Counterexample for Hypothesis 5.1 (`Theorem 5.3`, Part 2)

Constructs an explicit rank-1 nonlinear operator `T` on
`H = Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))` equipped with `legendreGalerkinScheme`
demonstrating that `PaperGalerkinHypothesis` (which checks non-resonance `1 ∉ spec(DT(0))` at `0`)
does not imply non-resonance at the actual fixed point `xStar` or the `(1 + ε n)` / quasi-optimal
Galerkin convergence rate of `Theorem 5.3` Part 2 (`\label{thm:Galerkin}`, lines 493–509 of
`arXiv:2406.12264v5`).

## Main declarations

- `Papers.arxiv_2406_12264.exists_paperGalerkinHypothesis_resonance_at_fixedPoint_rate_fails`
-/

public section

open scoped BigOperators RealInnerProductSpace
open Filter MeasureTheory Topology

namespace Papers.arxiv_2406_12264

section BasepointCounterexample

private abbrev LegendL2 : Type := Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))

private noncomputable def tailVec : LegendL2 :=
  ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) • legendreUnitL2 (k + 1)

private lemma summable_tailVec :
    Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) • legendreUnitL2 (k + 1) := by
  refine Summable.of_norm ?_
  have hnorm : (fun k : ℕ ↦ ‖(2 : ℝ)⁻¹ ^ (k + 1) • legendreUnitL2 (k + 1)‖) =
      fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k
    rw [norm_smul, norm_legendreUnitL2, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    rw [pow_succ']
    norm_num
  rw [hnorm]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private lemma hasSum_tailVec :
    HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) • legendreUnitL2 (k + 1)) tailVec :=
  summable_tailVec.hasSum

private lemma inner_e0_tailVec : ⟪legendreUnitL2 0, tailVec⟫ = 0 := by
  have hs := (innerSL ℝ (legendreUnitL2 0)).hasSum hasSum_tailVec
  have hterm : (fun k : ℕ ↦ (innerSL ℝ (legendreUnitL2 0))
      ((2 : ℝ)⁻¹ ^ (k + 1) • legendreUnitL2 (k + 1))) = fun _ ↦ (0 : ℝ) := by
    ext k
    simp only [innerSL_apply_apply, real_inner_smul_right, legendreUnitL2_inner_eq,
      Nat.zero_ne_add_one, ↓reduceIte, mul_zero]
  rw [hterm] at hs
  exact hs.unique hasSum_zero

private lemma inner_tailVec_e0 : ⟪tailVec, legendreUnitL2 0⟫ = 0 := by
  rw [real_inner_comm, inner_e0_tailVec]

private lemma inner_succ_tailVec (j : ℕ) :
    ⟪legendreUnitL2 (j + 1), tailVec⟫ = (2 : ℝ)⁻¹ ^ (j + 1) := by
  have hs := (innerSL ℝ (legendreUnitL2 (j + 1))).hasSum hasSum_tailVec
  have hterm : (fun k : ℕ ↦ (innerSL ℝ (legendreUnitL2 (j + 1)))
      ((2 : ℝ)⁻¹ ^ (k + 1) • legendreUnitL2 (k + 1))) =
      fun k : ℕ ↦ if k = j then (2 : ℝ)⁻¹ ^ (j + 1) else 0 := by
    ext k
    simp only [innerSL_apply_apply, real_inner_smul_right, legendreUnitL2_inner_eq,
      Nat.succ_inj]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]
  rw [hterm] at hs
  exact ((hasSum_ite_eq j ((2 : ℝ)⁻¹ ^ (j + 1))).unique hs).symm

private lemma norm_sq_tailVec : ‖tailVec‖ ^ 2 = 1 / 3 := by
  rw [← real_inner_self_eq_norm_sq]
  have hs := (innerSL ℝ tailVec).hasSum hasSum_tailVec
  have hterm : (fun k : ℕ ↦ (innerSL ℝ tailVec)
      ((2 : ℝ)⁻¹ ^ (k + 1) • legendreUnitL2 (k + 1))) =
      fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
    ext k
    simp only [innerSL_apply_apply, real_inner_smul_right]
    have hcomm : ⟪tailVec, legendreUnitL2 (k + 1)⟫ = ⟪legendreUnitL2 (k + 1), tailVec⟫ :=
      real_inner_comm _ _
    rw [hcomm, inner_succ_tailVec k, ← mul_pow, pow_succ']
    norm_num
  rw [hterm] at hs
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) (1 / 3 : ℝ) := by
    have h1 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)
    have h2 := h1.mul_left (1 / 4 : ℝ)
    convert h2 using 1
    norm_num
  exact hs.unique hgeom

private lemma norm_tailVec_le_one : ‖tailVec‖ ≤ 1 := by
  have hsq : ‖tailVec‖ ^ 2 = 1 / 3 := norm_sq_tailVec
  nlinarith [norm_nonneg tailVec]

private lemma proj_e0 (n : ℕ) :
    legendreGalerkinScheme.proj n (legendreUnitL2 0) = legendreUnitL2 0 := by
  refine legendreGalerkinScheme.proj_idem n (legendreUnitL2 0) ?_
  rw [legendreGalerkinScheme_subspace]
  exact Submodule.subset_span ⟨⟨0, Nat.succ_pos n⟩, rfl⟩

private lemma inner_e0_proj (n : ℕ) (u : LegendL2) :
    ⟪legendreUnitL2 0, legendreGalerkinScheme.proj n u⟫ = ⟪legendreUnitL2 0, u⟫ := by
  have hsa := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_legendreGalerkinScheme_proj n)) (legendreUnitL2 0) u
  simpa only [ContinuousLinearMap.coe_coe, proj_e0 n] using hsa.symm

private lemma inner_proj_tailVec_sub (n : ℕ) :
    ⟪legendreGalerkinScheme.proj n tailVec,
      tailVec - legendreGalerkinScheme.proj n tailVec⟫ = 0 := by
  rw [legendreGalerkinScheme_proj, sum_inner]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [real_inner_smul_left, inner_sub_right, inner_sum]
  simp only [real_inner_smul_right, legendreUnitL2_inner_eq, Fin.val_eq_val,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    sub_self, mul_zero]

private lemma norm_sq_proj_tailVec (n : ℕ) :
    ‖legendreGalerkinScheme.proj n tailVec‖ ^ 2 = (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ n) := by
  rw [← real_inner_self_eq_norm_sq, legendreGalerkinScheme_proj, sum_inner]
  have hsum_eq :
      ∑ k : Fin (n + 1), ⟪⟪legendreUnitL2 k, tailVec⟫ • legendreUnitL2 k,
        ∑ j : Fin (n + 1), ⟪legendreUnitL2 j, tailVec⟫ • legendreUnitL2 j⟫ =
      ∑ k : Fin (n + 1), ⟪legendreUnitL2 k, tailVec⟫ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left, inner_sum]
    simp only [real_inner_smul_right, legendreUnitL2_inner_eq, Fin.val_eq_val,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
  rw [hsum_eq]
  clear hsum_eq
  induction n with
  | zero => simp [inner_e0_tailVec]
  | succ n ih =>
      rw [Fin.sum_univ_castSucc, Fin.val_last]
      simp only [Fin.val_castSucc]
      rw [ih, inner_succ_tailVec n, ← pow_mul, mul_comm (n + 1) 2, pow_mul]
      norm_num
      ring

private lemma norm_sq_tailVec_sub_proj (n : ℕ) :
    ‖tailVec - legendreGalerkinScheme.proj n tailVec‖ ^ 2 = (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ n := by
  set w_n := legendreGalerkinScheme.proj n tailVec
  have hpyth : ‖tailVec‖ ^ 2 = ‖w_n‖ ^ 2 + ‖tailVec - w_n‖ ^ 2 := by
    have h1 := norm_add_sq_real w_n (tailVec - w_n)
    rw [add_sub_cancel, inner_proj_tailVec_sub n] at h1
    linarith
  rw [norm_sq_tailVec, norm_sq_proj_tailVec n] at hpyth
  linarith

private lemma inner_tailVec_proj_sub (n : ℕ) :
    ⟪tailVec, legendreGalerkinScheme.proj n tailVec - tailVec⟫ =
      -((1 / 3 : ℝ) * (1 / 4 : ℝ) ^ n) := by
  set w_n := legendreGalerkinScheme.proj n tailVec
  have h1 : tailVec = w_n + (tailVec - w_n) := by abel
  have h2 : w_n - tailVec = -(tailVec - w_n) := by abel
  rw [h2, inner_neg_right]
  conv_lhs => rhs; lhs; rw [h1]
  rw [inner_add_left, inner_proj_tailVec_sub n, zero_add, real_inner_self_eq_norm_sq,
    norm_sq_tailVec_sub_proj n]

private lemma norm_tailVec_sub_proj_pos (n : ℕ) :
    0 < ‖tailVec - legendreGalerkinScheme.proj n tailVec‖ := by
  have hsq : 0 < ‖tailVec - legendreGalerkinScheme.proj n tailVec‖ ^ 2 := by
    rw [norm_sq_tailVec_sub_proj n]
    positivity
  exact lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp hsq).symm

private noncomputable def basepointOp (u : LegendL2) : LegendL2 :=
  (⟪legendreUnitL2 0, u⟫ - (⟪legendreUnitL2 0, u⟫ - 1) ^ 3 +
    ⟪tailVec, u - tailVec⟫) • legendreUnitL2 0

private lemma contDiff_basepointOp : ContDiff ℝ ⊤ basepointOp := by
  let φ0 : LegendL2 →L[ℝ] ℝ := innerSL ℝ (legendreUnitL2 0)
  let φw : LegendL2 →L[ℝ] ℝ := innerSL ℝ tailVec
  let ι : ℝ →L[ℝ] LegendL2 := (ContinuousLinearMap.id ℝ ℝ).smulRight (legendreUnitL2 0)
  have hscalar : ContDiff ℝ ⊤ fun u : LegendL2 ↦
      φ0 u - (φ0 u - 1) ^ 3 + (φw u - ⟪tailVec, tailVec⟫) :=
    (φ0.contDiff.sub ((φ0.contDiff.sub contDiff_const).pow 3)).add
      (φw.contDiff.sub contDiff_const)
  have heq : (fun u : LegendL2 ↦ ι (φ0 u - (φ0 u - 1) ^ 3 + (φw u - ⟪tailVec, tailVec⟫))) =
      basepointOp := by
    funext u
    simp only [ι, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      basepointOp, φ0, φw, innerSL_apply_apply, inner_sub_right]
  rw [← heq]
  exact ι.contDiff.comp hscalar

private lemma hasFDerivAt_basepointOp (u : LegendL2) :
    HasFDerivAt basepointOp
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (legendreUnitL2 0)).comp
        ((1 - 3 * (⟪legendreUnitL2 0, u⟫ - 1) ^ 2) • innerSL ℝ (legendreUnitL2 0) +
          innerSL ℝ tailVec)) u := by
  let φ0 : LegendL2 →L[ℝ] ℝ := innerSL ℝ (legendreUnitL2 0)
  let φw : LegendL2 →L[ℝ] ℝ := innerSL ℝ tailVec
  let ι : ℝ →L[ℝ] LegendL2 := (ContinuousLinearMap.id ℝ ℝ).smulRight (legendreUnitL2 0)
  have h0 : HasFDerivAt (fun x : LegendL2 ↦ φ0 x) φ0 u := φ0.hasFDerivAt
  have h1 : HasFDerivAt (fun x : LegendL2 ↦ (φ0 x - 1) ^ 3)
      ((3 * (φ0 u - 1) ^ 2) • φ0) u := by
    have hpow : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 3) (3 * (φ0 u - 1) ^ 2) (φ0 u) := by
      have hsub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 (φ0 u) :=
        (hasDerivAt_id (φ0 u)).sub_const 1
      convert hsub.pow 3 using 1
      norm_num
    exact hpow.comp_hasFDerivAt u h0
  have hw : HasFDerivAt (fun x : LegendL2 ↦ φw x - ⟪tailVec, tailVec⟫) φw u :=
    φw.hasFDerivAt.sub_const _
  have hscalar : HasFDerivAt
      (fun x : LegendL2 ↦ φ0 x - (φ0 x - 1) ^ 3 + (φw x - ⟪tailVec, tailVec⟫))
      ((1 - 3 * (φ0 u - 1) ^ 2) • φ0 + φw) u := by
    convert (h0.sub h1).add hw using 1
    ext v
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  have hcomp := ι.hasFDerivAt.comp u hscalar
  have heq : (⇑ι ∘ fun x : LegendL2 ↦
      φ0 x - (φ0 x - 1) ^ 3 + (φw x - ⟪tailVec, tailVec⟫)) = basepointOp := by
    funext x
    simp only [Function.comp_apply, ι, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, basepointOp, φ0, φw, innerSL_apply_apply, inner_sub_right]
  rwa [heq] at hcomp

private lemma isCompletelyContinuousOp_basepointOp :
    IsCompletelyContinuousOp basepointOp := by
  let V : Submodule ℝ LegendL2 := Submodule.span ℝ ({legendreUnitL2 0} : Set LegendL2)
  have _ : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (by simp)
  refine IsCompletelyContinuousOp.of_finiteDimensional_range contDiff_basepointOp.continuous
    (V := V) (fun u ↦ V.smul_mem _ (Submodule.subset_span (by simp))) (fun A hA ↦ ?_)
  rw [Metric.isBounded_iff] at hA ⊢
  obtain ⟨C, hC⟩ := hA
  have hpt : ∃ R : ℝ, ∀ u ∈ A, ‖basepointOp u‖ ≤ R := by
    by_cases hne : A.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hne
      let R₀ : ℝ := ‖u₀‖ + max C 0
      have hu_norm : ∀ u ∈ A, ‖u‖ ≤ R₀ := fun u hu ↦ by
        have hd0 : ‖u - u₀‖ ≤ C := by simpa [dist_eq_norm] using hC hu hu₀
        have hd : ‖u - u₀‖ ≤ max C 0 := hd0.trans (le_max_left C 0)
        have htri : ‖u‖ ≤ ‖u - u₀‖ + ‖u₀‖ := by
          simpa only [sub_add_cancel] using norm_add_le (u - u₀) u₀
        linarith
      have hR0_nn : 0 ≤ R₀ := le_trans (norm_nonneg u₀) (le_add_of_nonneg_right (le_max_right C 0))
      refine ⟨R₀ + (R₀ + 1) ^ 3 + (R₀ + 1), fun u hu ↦ ?_⟩
      have huR : ‖u‖ ≤ R₀ := hu_norm u hu
      have h0_le : |⟪legendreUnitL2 0, u⟫| ≤ R₀ := by
        simpa [norm_legendreUnitL2] using (abs_real_inner_le_norm (legendreUnitL2 0) u).trans
          (by simpa [norm_legendreUnitL2] using huR)
      have hw_le : |⟪tailVec, u - tailVec⟫| ≤ R₀ + 1 := by
        have hcs := abs_real_inner_le_norm tailVec (u - tailVec)
        have hsub : ‖u - tailVec‖ ≤ R₀ + 1 := by
          calc
            ‖u - tailVec‖ ≤ ‖u‖ + ‖tailVec‖ := norm_sub_le u tailVec
            _ ≤ R₀ + 1 := add_le_add huR norm_tailVec_le_one
        nlinarith [norm_tailVec_le_one, norm_nonneg tailVec, norm_nonneg (u - tailVec)]
      have hpow : |⟪legendreUnitL2 0, u⟫ - 1| ^ 3 ≤ (R₀ + 1) ^ 3 := by
        have h1 : |⟪legendreUnitL2 0, u⟫ - 1| ≤ R₀ + 1 := by
          have := abs_sub (⟪legendreUnitL2 0, u⟫) 1
          rw [abs_one] at this
          linarith
        exact pow_le_pow_left₀ (abs_nonneg _) h1 3
      dsimp [basepointOp]
      rw [norm_smul, norm_legendreUnitL2, mul_one, Real.norm_eq_abs]
      have htri1 := abs_add_le (⟪legendreUnitL2 0, u⟫ - (⟪legendreUnitL2 0, u⟫ - 1) ^ 3)
        ⟪tailVec, u - tailVec⟫
      have htri2 := abs_sub (⟪legendreUnitL2 0, u⟫) ((⟪legendreUnitL2 0, u⟫ - 1) ^ 3)
      rw [abs_pow] at htri2
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun u hu ↦ by subst hne; simp at hu⟩
  obtain ⟨R, hR⟩ := hpt
  refine ⟨2 * max R 0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  rw [dist_eq_norm]
  have hRu : ‖basepointOp u‖ ≤ max R 0 := (hR u hu).trans (le_max_left _ _)
  have hRv : ‖basepointOp v‖ ≤ max R 0 := (hR v hv).trans (le_max_left _ _)
  linarith [norm_sub_le (basepointOp u) (basepointOp v)]

private lemma basepointHom_fix_eq (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (u : LegendL2)
    (hsu : ((1 - s) * (⟪legendreUnitL2 0, u⟫ - (⟪legendreUnitL2 0, u⟫ - 1) ^ 3 +
      ⟪tailVec, u - tailVec⟫) + s * 1) • legendreUnitL2 0 + tailVec = u) :
    u = legendreUnitL2 0 + tailVec := by
  set α : ℝ := (1 - s) * (⟪legendreUnitL2 0, u⟫ - (⟪legendreUnitL2 0, u⟫ - 1) ^ 3 +
    ⟪tailVec, u - tailVec⟫) + s * 1
  have hu_sub : u - tailVec = α • legendreUnitL2 0 := by
    rw [← hsu]
    abel
  have hc_eq : ⟪legendreUnitL2 0, u⟫ = α := by
    conv_lhs => rw [← hsu]
    rw [inner_add_right, real_inner_smul_right, legendreUnitL2_inner_eq, inner_e0_tailVec]
    simp only [↓reduceIte, mul_one, add_zero]
  have hw_orth : ⟪tailVec, u - tailVec⟫ = 0 := by
    rw [hu_sub, real_inner_smul_right, inner_tailVec_e0, mul_zero]
  have hpoly : α = (1 - s) * (α - (α - 1) ^ 3) + s := by
    calc
      α = (1 - s) * (⟪legendreUnitL2 0, u⟫ - (⟪legendreUnitL2 0, u⟫ - 1) ^ 3 +
          ⟪tailVec, u - tailVec⟫) + s * 1 := rfl
      _ = (1 - s) * (α - (α - 1) ^ 3) + s := by rw [hc_eq, hw_orth]; ring
  have hfac : (α - 1) * ((1 - s) * (α - 1) ^ 2 + s) = 0 := by
    linarith [show (α - 1) * ((1 - s) * (α - 1) ^ 2 + s) =
      α - ((1 - s) * (α - (α - 1) ^ 3) + s) by ring]
  have hα : α = 1 := by
    rcases mul_eq_zero.mp hfac with h0 | h1
    · linarith
    · by_cases hs0 : s = 0
      · rw [hs0, sub_zero, one_mul, add_zero] at h1
        have ha1 : α - 1 = 0 := sq_eq_zero_iff.mp h1
        linarith
      · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        have h1ms : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
        have hpos : 0 < (1 - s) * (α - 1) ^ 2 + s := by positivity
        linarith
  rw [← hsu, hα, one_smul]

private lemma leraySchauderIndex_basepointOp_ball :
    Dynamics.leraySchauderIndex (fun u ↦ basepointOp u + tailVec)
      (Metric.ball (0 : LegendL2) 4) ≠ 0 := by
  let xStar : LegendL2 := legendreUnitL2 0 + tailVec
  have hxStar_ball : xStar ∈ Metric.ball (0 : LegendL2) 4 := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖xStar‖ ^ 2 = 4 / 3 := by
      dsimp [xStar]
      rw [norm_add_sq_real, norm_legendreUnitL2, inner_e0_tailVec, norm_sq_tailVec]
      norm_num
    nlinarith [norm_nonneg xStar]
  let H_hom : ℝ → LegendL2 → LegendL2 := fun s u ↦
    ((1 - s) * (⟪legendreUnitL2 0, u⟫ - (⟪legendreUnitL2 0, u⟫ - 1) ^ 3 +
      ⟪tailVec, u - tailVec⟫) + s * 1) • legendreUnitL2 0 + tailVec
  have hadm : Dynamics.IsCompactAdmissibleHomotopyOn H_hom (Metric.ball (0 : LegendL2) 4) := by
    have hcont : Continuous fun p : ℝ × LegendL2 ↦ H_hom p.1 p.2 := by
      have hp0 : Continuous fun p : ℝ × LegendL2 ↦ ⟪legendreUnitL2 0, p.2⟫ :=
        (innerSL ℝ (legendreUnitL2 0)).continuous.comp continuous_snd
      have hpw : Continuous fun p : ℝ × LegendL2 ↦ ⟪tailVec, p.2 - tailVec⟫ :=
        (innerSL ℝ tailVec).continuous.comp (continuous_snd.sub continuous_const)
      have h1ms : Continuous fun p : ℝ × LegendL2 ↦ 1 - p.1 :=
        continuous_const.sub continuous_fst
      have hc : Continuous fun p : ℝ × LegendL2 ↦
          (1 - p.1) * (⟪legendreUnitL2 0, p.2⟫ - (⟪legendreUnitL2 0, p.2⟫ - 1) ^ 3 +
            ⟪tailVec, p.2 - tailVec⟫) + p.1 * 1 :=
        (h1ms.mul ((hp0.sub ((hp0.sub continuous_const).pow 3)).add hpw)).add
          (continuous_fst.mul continuous_const)
      exact (hc.smul continuous_const).add continuous_const
    let K : Set LegendL2 := (fun c : ℝ ↦ c • legendreUnitL2 0 + tailVec) '' Set.Icc (-135 : ℝ) 135
    have hK : IsCompact K :=
      isCompact_Icc.image ((continuous_id.smul continuous_const).add continuous_const)
    refine ⟨Metric.isOpen_ball, hcont.continuousOn,
      hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed), ?_⟩
    · rintro _ ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
      have hu4 : ‖u‖ < 4 := by simpa only [Metric.mem_ball, dist_zero_right] using hu
      have h0_le : |⟪legendreUnitL2 0, u⟫| ≤ 4 := by
        simpa [norm_legendreUnitL2] using (abs_real_inner_le_norm (legendreUnitL2 0) u).trans
          (by simpa [norm_legendreUnitL2] using hu4.le)
      have hw_le : |⟪tailVec, u - tailVec⟫| ≤ 5 := by
        have hcs := abs_real_inner_le_norm tailVec (u - tailVec)
        have hsub : ‖u - tailVec‖ ≤ 5 := by
          calc
            ‖u - tailVec‖ ≤ ‖u‖ + ‖tailVec‖ := norm_sub_le u tailVec
            _ ≤ 4 + 1 := add_le_add hu4.le norm_tailVec_le_one
            _ = 5 := by norm_num
        nlinarith [norm_tailVec_le_one, norm_nonneg tailVec, norm_nonneg (u - tailVec)]
      have hpow : |⟪legendreUnitL2 0, u⟫ - 1| ^ 3 ≤ 125 := by
        have h1 : |⟪legendreUnitL2 0, u⟫ - 1| ≤ 5 := by
          have := abs_sub (⟪legendreUnitL2 0, u⟫) 1
          rw [abs_one] at this
          linarith
        nlinarith [abs_nonneg (⟪legendreUnitL2 0, u⟫ - 1),
          pow_le_pow_left₀ (abs_nonneg (⟪legendreUnitL2 0, u⟫ - 1)) h1 3]
      have h1ms : |1 - s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
      have hc : |(1 - s) * (⟪legendreUnitL2 0, u⟫ - (⟪legendreUnitL2 0, u⟫ - 1) ^ 3 +
          ⟪tailVec, u - tailVec⟫) + s * 1| ≤ 135 := by
        have h_in : |⟪legendreUnitL2 0, u⟫ - (⟪legendreUnitL2 0, u⟫ - 1) ^ 3 +
            ⟪tailVec, u - tailVec⟫| ≤ 134 := by
          have htri1 := abs_add_le (⟪legendreUnitL2 0, u⟫ - (⟪legendreUnitL2 0, u⟫ - 1) ^ 3)
            ⟪tailVec, u - tailVec⟫
          have htri2 := abs_sub (⟪legendreUnitL2 0, u⟫) ((⟪legendreUnitL2 0, u⟫ - 1) ^ 3)
          rw [abs_pow] at htri2
          linarith
        have hmul1 : |(1 - s) * (⟪legendreUnitL2 0, u⟫ - (⟪legendreUnitL2 0, u⟫ - 1) ^ 3 +
            ⟪tailVec, u - tailVec⟫)| ≤ 134 := by
          rw [abs_mul]
          nlinarith [abs_nonneg (1 - s),
            abs_nonneg (⟪legendreUnitL2 0, u⟫ - (⟪legendreUnitL2 0, u⟫ - 1) ^ 3 +
              ⟪tailVec, u - tailVec⟫)]
        have htri := abs_add_le ((1 - s) * (⟪legendreUnitL2 0, u⟫ -
          (⟪legendreUnitL2 0, u⟫ - 1) ^ 3 + ⟪tailVec, u - tailVec⟫)) (s * 1)
        rw [mul_one] at htri ⊢
        linarith
      refine ⟨(1 - s) * (⟪legendreUnitL2 0, u⟫ - (⟪legendreUnitL2 0, u⟫ - 1) ^ 3 +
        ⟪tailVec, u - tailVec⟫) + s * 1, abs_le.mp hc, rfl⟩
    · have hfix_set : {u ∈ Metric.ball (0 : LegendL2) 4 | ∃ s ∈ Set.Icc (0 : ℝ) 1,
          H_hom s u = u} = ({xStar} : Set LegendL2) := by
        ext u
        simp only [Set.mem_singleton_iff]
        refine ⟨fun ⟨_, s, hs, hsu⟩ ↦ basepointHom_fix_eq s hs u hsu, fun hu ↦ ?_⟩
        subst hu
        refine ⟨hxStar_ball, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        simp [H_hom, xStar]
      rw [hfix_set]
      exact isCompact_singleton
  have hhom := Dynamics.leraySchauderIndex_homotopy hadm
  have h0 : H_hom 0 = fun u ↦ basepointOp u + tailVec := by
    funext u
    simp [H_hom, basepointOp]
  have h1 : H_hom 1 = fun _ ↦ xStar := by
    funext u
    simp [H_hom, xStar]
  rw [h0, h1, Dynamics.leraySchauderIndex_const_of_mem Metric.isOpen_ball hxStar_ball] at hhom
  rw [hhom]
  exact one_ne_zero

/-- **Basepoint Discrepancy Counterexample for Hypothesis 5.1 (`Theorem 5.3`, Part 2)**:
on `H = Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))` equipped with `legendreGalerkinScheme`
(whose projections are self-adjoint), the smooth rank-1 nonlinear operator `T` satisfies
`PaperGalerkinHypothesis T f U` (with non-resonance `1 ∉ spec(DT(0))` at `0` and unique fixed
point `xStar ∈ U`), yet `1` is an eigenvalue of `DT(xStar)`, the unique projected fixed points `x n`
converge to `xStar`, and their error `‖x n - xStar‖` decays strictly slower than
`‖xStar - S.proj n xStar‖`, beating every `C : ℝ` and falsifying any `(1 + ε n)` rate. -/
theorem exists_paperGalerkinHypothesis_resonance_at_fixedPoint_rate_fails :
    let H := Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))
    let S := legendreGalerkinScheme
    ∃ (T : H → H) (f xStar : H) (U : Set H) (x : ℕ → H),
      (∀ n : ℕ, IsSelfAdjoint (S.proj n)) ∧
      ContDiff ℝ ⊤ T ∧
      PaperGalerkinHypothesis T f U ∧
      xStar ∈ U ∧ IsOperatorFixedPoint T f xStar ∧
      (∃ v : H, v ≠ 0 ∧ fderiv ℝ T xStar v = v) ∧
      (∀ n : ℕ, IsProjectedFixedPoint (S.proj n) T f (x n) ∧
        (∀ y : H, IsProjectedFixedPoint (S.proj n) T f y → y = x n)) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (∀ C : ℝ, ∀ᶠ n in atTop, C * ‖xStar - S.proj n xStar‖ < ‖x n - xStar‖) ∧
      ¬ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ‖x n - xStar‖ ≤ (1 + ε n) * ‖xStar - S.proj n xStar‖ := by
  intro H S
  let T : H → H := basepointOp
  let f : H := tailVec
  let xStar : H := legendreUnitL2 0 + tailVec
  let U : Set H := Metric.ball (0 : H) 4
  let r : ℕ → ℝ := fun n ↦ (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ n
  let d : ℕ → ℝ := fun n ↦ (r n) ^ ((1 : ℝ) / 3)
  let x : ℕ → H := fun n ↦ (1 - d n) • legendreUnitL2 0 + S.proj n tailVec
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by positivity
  have hd_pos : ∀ n : ℕ, 0 < d n := fun n ↦ Real.rpow_pos_of_pos (hr_pos n) _
  have hd_cube : ∀ n : ℕ, d n ^ 3 = r n := fun n ↦ by
    dsimp [d]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hr_pos n).le]
    norm_num
  have hxStar_mem : xStar ∈ U := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖xStar‖ ^ 2 = 4 / 3 := by
      dsimp [xStar]
      rw [norm_add_sq_real, norm_legendreUnitL2, inner_e0_tailVec, norm_sq_tailVec]
      norm_num
    nlinarith [norm_nonneg xStar]
  have hxStar_fix : IsOperatorFixedPoint T f xStar := by
    rw [isOperatorFixedPoint_iff]
    have h0 : ⟪legendreUnitL2 0, xStar⟫ = 1 := by
      dsimp [xStar]
      rw [inner_add_right, legendreUnitL2_inner_eq, inner_e0_tailVec]
      simp
    have hw : ⟪tailVec, xStar - tailVec⟫ = 0 := by
      dsimp [xStar]
      rw [add_sub_cancel_right, inner_tailVec_e0]
    dsimp [T, basepointOp, f]
    rw [h0, hw]
    simp [xStar]
  have huniq_exact : ∃! y : H, y ∈ U ∧ IsOperatorFixedPoint T f y := by
    refine ⟨xStar, ⟨hxStar_mem, hxStar_fix⟩, fun y ⟨_, hy⟩ ↦ ?_⟩
    rw [isOperatorFixedPoint_iff] at hy
    dsimp [T, basepointOp, f] at hy
    exact basepointHom_fix_eq 0 ⟨le_rfl, zero_le_one⟩ y (by
      simpa only [sub_zero, one_mul, zero_mul, add_zero] using hy)
  have heig_zero : ∀ v : H, fderiv ℝ T 0 v = v → v = 0 := by
    intro v hv
    have hf := (hasFDerivAt_basepointOp 0).fderiv
    have h0 : ⟪legendreUnitL2 0, (0 : H)⟫ = 0 := inner_zero_right _
    have hv_eq : (-2 * ⟪legendreUnitL2 0, v⟫ + ⟪tailVec, v⟫) • legendreUnitL2 0 = v := by
      have happly := congrArg (fun L : H →L[ℝ] H ↦ L v) hf
      rw [hv] at happly
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
        smul_eq_mul, h0] at happly
      norm_num at happly
      have hneg : -(2 * ⟪legendreUnitL2 0, v⟫) = -2 * ⟪legendreUnitL2 0, v⟫ := by ring
      rw [hneg] at happly
      exact happly.symm
    set c : ℝ := -2 * ⟪legendreUnitL2 0, v⟫ + ⟪tailVec, v⟫
    have hc0 : ⟪legendreUnitL2 0, v⟫ = c := by
      conv_lhs => rw [← hv_eq]
      rw [real_inner_smul_right, legendreUnitL2_inner_eq]
      simp only [↓reduceIte, mul_one]
    have hcw : ⟪tailVec, v⟫ = 0 := by
      conv_lhs => rw [← hv_eq]
      rw [real_inner_smul_right, inner_tailVec_e0, mul_zero]
    have hc : c = 0 := by
      dsimp [c] at *
      linarith
    rw [← hv_eq, hc, zero_smul]
  have hpaper : PaperGalerkinHypothesis T f U :=
    (paperGalerkinHypothesis_iff T f U).mpr
      ⟨isCompletelyContinuousOp_basepointOp, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num),
        huniq_exact, leraySchauderIndex_basepointOp_ball,
        contDiff_basepointOp.differentiable (by decide), heig_zero⟩
  have hres_xStar : ∃ v : H, v ≠ 0 ∧ fderiv ℝ T xStar v = v := by
    refine ⟨legendreUnitL2 0, fun h0 ↦ ?_, ?_⟩
    · have := norm_legendreUnitL2 0
      rw [h0, norm_zero] at this
      norm_num at this
    · have hf := (hasFDerivAt_basepointOp xStar).fderiv
      have happly := congrArg (fun L : H →L[ℝ] H ↦ L (legendreUnitL2 0)) hf
      have h0 : ⟪legendreUnitL2 0, xStar⟫ = 1 := by
        dsimp [xStar]
        rw [inner_add_right, legendreUnitL2_inner_eq, inner_e0_tailVec]
        simp only [↓reduceIte, add_zero]
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
        smul_eq_mul, h0] at happly
      norm_num at happly
      rw [norm_legendreUnitL2, inner_tailVec_e0] at happly
      simpa only [one_pow, add_zero, one_smul] using happly
  have hproj_fp : ∀ n : ℕ, IsProjectedFixedPoint (S.proj n) T f (x n) ∧
      (∀ y : H, IsProjectedFixedPoint (S.proj n) T f y → y = x n) := by
    intro n
    have hw_orth_e0 : ⟪legendreUnitL2 0, S.proj n tailVec⟫ = 0 := by
      rw [inner_e0_proj n tailVec, inner_e0_tailVec]
    have hx_e0 : ⟪legendreUnitL2 0, x n⟫ = 1 - d n := by
      dsimp [x]
      rw [inner_add_right, real_inner_smul_right, legendreUnitL2_inner_eq, hw_orth_e0]
      simp only [↓reduceIte, mul_one, add_zero]
    have hx_tail : ⟪tailVec, x n - tailVec⟫ = -r n := by
      have hsub : x n - tailVec = (1 - d n) • legendreUnitL2 0 + (S.proj n tailVec - tailVec) := by
        dsimp [x]; abel
      rw [hsub, inner_add_right, real_inner_smul_right, inner_tailVec_e0, mul_zero, zero_add,
        inner_tailVec_proj_sub n]
    have hx_coeff : ⟪legendreUnitL2 0, x n⟫ - (⟪legendreUnitL2 0, x n⟫ - 1) ^ 3 +
        ⟪tailVec, x n - tailVec⟫ = 1 - d n := by
      rw [hx_e0, hx_tail]
      have hcube : ((1 - d n) - 1) ^ 3 = -(d n ^ 3) := by ring
      rw [hcube, hd_cube n]
      ring
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rw [isProjectedFixedPoint_iff]
      dsimp [T, basepointOp, f]
      rw [hx_coeff, map_smul, proj_e0 n]
    · rw [isProjectedFixedPoint_iff] at hy
      dsimp [T, basepointOp, f] at hy
      rw [map_smul, proj_e0 n] at hy
      set α : ℝ := ⟪legendreUnitL2 0, y⟫ - (⟪legendreUnitL2 0, y⟫ - 1) ^ 3 +
        ⟪tailVec, y - tailVec⟫
      have hy_eq : α • legendreUnitL2 0 + S.proj n tailVec = y := hy
      have hc_eq : ⟪legendreUnitL2 0, y⟫ = α := by
        conv_lhs => rw [← hy_eq]
        rw [inner_add_right, real_inner_smul_right, legendreUnitL2_inner_eq, hw_orth_e0]
        simp only [↓reduceIte, mul_one, add_zero]
      have hy_sub : y - tailVec = α • legendreUnitL2 0 + (S.proj n tailVec - tailVec) := by
        rw [← hy_eq]; abel
      have hy_tail : ⟪tailVec, y - tailVec⟫ = -r n := by
        rw [hy_sub, inner_add_right, real_inner_smul_right, inner_tailVec_e0, mul_zero, zero_add,
          inner_tailVec_proj_sub n]
      have hcube_y : (α - 1) ^ 3 = (-(d n)) ^ 3 := by
        have h1 : α = α - (α - 1) ^ 3 - r n := by
          calc
            α = ⟪legendreUnitL2 0, y⟫ - (⟪legendreUnitL2 0, y⟫ - 1) ^ 3 +
                ⟪tailVec, y - tailVec⟫ := rfl
            _ = α - (α - 1) ^ 3 - r n := by rw [hc_eq, hy_tail]; ring
        have h2 : (-(d n)) ^ 3 = -(d n ^ 3) := by ring
        rw [h2, hd_cube n]
        linarith
      have hmono : StrictMono fun t : ℝ ↦ t ^ 3 := Odd.strictMono_pow (by decide)
      have hα_eq : α - 1 = -d n := hmono.injective hcube_y
      have hα : α = 1 - d n := by linarith
      rw [← hy_eq, hα]
  have hd_tend : Tendsto d atTop (𝓝 0) := by
    have hr_tend : Tendsto r atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [r, mul_zero] using hpow.const_mul (1 / 3 : ℝ)
    rw [Metric.tendsto_atTop] at hr_tend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hr_tend (ε ^ 3) (pow_pos hε 3)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos n)] at h1
    rw [Real.dist_eq, sub_zero, abs_of_pos (hd_pos n)]
    rw [← hd_cube n] at h1
    have hmono : StrictMono fun t : ℝ ↦ t ^ 3 := Odd.strictMono_pow (by decide)
    exact hmono.lt_iff_lt.mp h1
  have hx_tend : Tendsto x atTop (𝓝 xStar) := by
    have hc_tend : Tendsto (fun n : ℕ ↦ 1 - d n) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hd_tend
    have hsmul : Tendsto (fun n : ℕ ↦ (1 - d n) • legendreUnitL2 0) atTop
        (𝓝 ((1 : ℝ) • legendreUnitL2 0)) :=
      hc_tend.smul tendsto_const_nhds
    rw [one_smul] at hsmul
    exact hsmul.add (S.tendsto_proj tailVec)
  have hproj_xStar : ∀ n : ℕ, xStar - S.proj n xStar = tailVec - S.proj n tailVec := fun n ↦ by
    dsimp [xStar]
    rw [map_add, proj_e0 n]
    abel
  have hrate_beat : ∀ C : ℝ, ∀ᶠ n in atTop, C * ‖xStar - S.proj n xStar‖ < ‖x n - xStar‖ := by
    intro C
    let M : ℝ := max C 0
    have hgrow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    have hsqrt_grow : Tendsto (fun n : ℕ ↦ Real.sqrt 3 * (2 : ℝ) ^ n) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) hgrow
    have hev : ∀ᶠ n : ℕ in atTop, M ^ 3 < Real.sqrt 3 * (2 : ℝ) ^ n :=
      (tendsto_atTop.mp hsqrt_grow (M ^ 3 + 1)).mono fun n hn ↦ by linarith
    filter_upwards [hev] with n hn
    set δ : ℝ := ‖tailVec - S.proj n tailVec‖
    have hδ_pos : 0 < δ := norm_tailVec_sub_proj_pos n
    have hδ_sq : δ ^ 2 = r n := norm_sq_tailVec_sub_proj n
    have hd_le_err : d n ≤ ‖x n - xStar‖ := by
      have hinner : ⟪legendreUnitL2 0, x n - xStar⟫ = -d n := by
        have hsub : x n - xStar = (-d n) • legendreUnitL2 0 + (S.proj n tailVec - tailVec) := by
          dsimp [x, xStar]
          rw [sub_smul, one_smul, neg_smul]
          abel
        rw [hsub, inner_add_right, real_inner_smul_right, legendreUnitL2_inner_eq, inner_sub_right,
          inner_e0_proj n tailVec, inner_e0_tailVec]
        simp only [↓reduceIte, mul_one, sub_self, add_zero]
      have hcs := abs_real_inner_le_norm (legendreUnitL2 0) (x n - xStar)
      rw [hinner, norm_legendreUnitL2, one_mul, abs_neg, abs_of_pos (hd_pos n)] at hcs
      exact hcs
    have hratio_cube : (d n / δ) ^ 3 = Real.sqrt 3 * (2 : ℝ) ^ n := by
      have hδ_val : δ = (1 / Real.sqrt 3) * (1 / 2 : ℝ) ^ n := by
        have hsq' : δ ^ 2 = ((1 / Real.sqrt 3) * (1 / 2 : ℝ) ^ n) ^ 2 := by
          rw [hδ_sq, mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num), ← pow_mul,
            mul_comm n 2, pow_mul]
          norm_num [r]
        have hpos' : 0 < (1 / Real.sqrt 3) * (1 / 2 : ℝ) ^ n := by positivity
        nlinarith [hδ_pos, hpos']
      have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      have h3ne : Real.sqrt 3 ≠ 0 := by positivity
      calc
        (d n / δ) ^ 3 = d n ^ 3 / δ ^ 3 := div_pow _ _ _
        _ = δ ^ 2 / δ ^ 3 := by rw [hd_cube n, hδ_sq]
        _ = 1 / δ := by field_simp [hδ_pos.ne']
        _ = Real.sqrt 3 * (2 : ℝ) ^ n := by
            rw [hδ_val]
            field_simp [h3ne, pow_ne_zero n h2ne]
            rw [← mul_pow]
            norm_num
    have hlt_cube : M ^ 3 < (d n / δ) ^ 3 := by rw [hratio_cube]; exact hn
    have hmono : StrictMono fun t : ℝ ↦ t ^ 3 := Odd.strictMono_pow (by decide)
    have hlt_ratio : M < d n / δ := hmono.lt_iff_lt.mp hlt_cube
    have hC_lt : C * δ < d n := by
      have h1 : M * δ < (d n / δ) * δ := mul_lt_mul_of_pos_right hlt_ratio hδ_pos
      rw [div_mul_cancel₀ _ hδ_pos.ne'] at h1
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left C 0) hδ_pos.le) h1
    rw [hproj_xStar n]
    exact lt_of_lt_of_le hC_lt hd_le_err
  have hno_eps : ¬ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ‖x n - xStar‖ ≤ (1 + ε n) * ‖xStar - S.proj n xStar‖ := by
    rintro ⟨ε, hε_tend, hε_le⟩
    have hε_small : ∀ᶠ n in atTop, ε n < 1 :=
      (hε_tend.eventually (gt_mem_nhds zero_lt_one)).mono fun n hn ↦ hn
    have hbeat2 := hrate_beat 2
    obtain ⟨n, hn_le, hn_small, hn_beat⟩ := (hε_le.and (hε_small.and hbeat2)).exists
    have hnonneg : 0 ≤ ‖xStar - S.proj n xStar‖ := norm_nonneg _
    have h1 : (1 + ε n) * ‖xStar - S.proj n xStar‖ ≤ 2 * ‖xStar - S.proj n xStar‖ :=
      mul_le_mul_of_nonneg_right (by linarith) hnonneg
    linarith
  exact ⟨T, f, xStar, U, x, isSelfAdjoint_legendreGalerkinScheme_proj, contDiff_basepointOp,
    hpaper, hxStar_mem, hxStar_fix, hres_xStar, hproj_fp, hx_tend, hrate_beat, hno_eps⟩

end BasepointCounterexample

end Papers.arxiv_2406_12264
