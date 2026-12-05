module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Aldroubi, Carlos Cabrelli, Ursula
   Molter, "Periodic Source Detection in Discrete Dynamical Systems via space-time sampling",
   arXiv:2408.06934, https://arxiv.org/abs/2408.06934, DOI:
   https://doi.org/10.1016/j.exmath.2025.125730. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06934.HilbertDFT
public import Papers.arxiv_2408_06934.FramesAndResolvent
public import Papers.arxiv_2408_06934.SampleSpaces
public import Papers.arxiv_2408_06934.PeriodicDynamics

import Mathlib.Data.List.TFAE

/-!
# Necessary and Sufficient Frame Conditions for Periodic Source Recovery

This module formalizes the main results of Aldroubi, Cabrelli, and Molter (*Periodic Source
Detection in Discrete Dynamical Systems via space-time sampling*, `arXiv:2408.06934`, Sections 2
and 3.3--3.5):

* `IsSourceRecoveryOperator` and `IsFourierSourceRecoveryOperator`: exact recovery of an unknown
  `N`-periodic source `w` (or its DFT `\widehat{w}`) from space-time samples
  `{⟪g_j, x n⟫}_{n ≥ 0, j ∈ J}` via a bounded linear operator on `\mathcal{M}_N`
  (`Problem \ref{prob: general}`).
* `neces_frame_of_fourier_recovery`: necessity of the frame condition on
  `{P_W (T_s^* g_j)}_{j ∈ J}` for `s = 0, ..., N - 1` (`Proposition \ref{neces}`).
* `reconstructionOp` and `reconstructionOp_isSourceRecoveryOperator`: explicit construction of a
  bounded linear reconstruction operator `R : \mathcal{M}_N →_L W^N` via residue-class discrete
  Fourier analysis and dual-frame synthesis (`Theorem \ref{ida}` and `(2) ⇒ (1)` of
  `Theorem \ref{MT}`).
* `main_periodic_source_recovery_tfae`: equivalence of (1) existence of a bounded linear source
  recovery operator `R : \mathcal{M}_N →_L W^N`, (2) `{P_W (T_s^* g_j)}_{j ∈ J}` being a frame
  for `W` for all `s < N`, and (3) `{P_{W_s} g_j}_{j ∈ J}` being a frame for `W_s = T_s(W)` for
  all `s < N` (`Theorem \ref{MT}`).
* `joint_domain_nonvacuity_example`: concrete non-degenerate instantiation verifying joint
  satisfiability of all main-theorem hypotheses.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2408_06934

open Filter Topology
open scoped InnerProductSpace ENNReal

/-! ### Recovery Operator Predicates (`Problem \ref{prob: general}`) -/

/-- Coercion of an `N`-periodic sequence in a submodule `W ≤ H` to an `N`-periodic sequence
in `H`. -/
theorem IsPeriodicSeq.coe_submodule {H : Type*} [AddCommMonoid H] [Module ℂ H]
    {W : Submodule ℂ H} (N : ℕ) {w : ℕ → W} (hw : IsPeriodicSeq N w) :
    IsPeriodicSeq N (fun n : ℕ ↦ (w n : H)) :=
  fun n ↦ congrArg Subtype.val (hw n)

/-- A bounded linear operator `R : \mathcal{M}_N →_L W^N` recovers every `N`-periodic source
`w : ℕ → W` from the space-time sample matrix `{⟪g_j, x n⟫}_{n ≥ 0, j ∈ J}` independently of
the initial state `x 0` (`Problem \ref{prob: general}`, `Theorem \ref{MT}(1)`). -/
def IsSourceRecoveryOperator {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1) (N : ℕ) [NeZero N]
    (W : Submodule ℂ H) {g : J → H} (hg : IsBesselSequence g)
    (R : periodicLimitSubspace N J →L[ℂ] HilbertPow W N) : Prop :=
  ∀ (w : ℕ → W) (x : ℕ → H) (hw : IsPeriodicSeq N w)
    (hx : IsDynSolution A (fun n ↦ (w n : H)) x),
    R (sampleMatrixSubspace A hA N hg (hw.coe_submodule N) hx) = periodicFold N w

/-- A bounded linear operator `\widetilde{R} : \mathcal{M}_N →_L W^N` recovers the discrete
Fourier transform `\widehat{w}` of every `N`-periodic source `w : ℕ → W` from space-time samples
(`Proposition \ref{neces}`). -/
def IsFourierSourceRecoveryOperator {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1) (N : ℕ) [NeZero N]
    (W : Submodule ℂ H) {g : J → H} (hg : IsBesselSequence g)
    (Rtilde : periodicLimitSubspace N J →L[ℂ] HilbertPow W N) : Prop :=
  ∀ (w : ℕ → W) (x : ℕ → H) (hw : IsPeriodicSeq N w)
    (hx : IsDynSolution A (fun n ↦ (w n : H)) x),
    Rtilde (sampleMatrixSubspace A hA N hg (hw.coe_submodule N) hx) =
      hilbertDFT W N (periodicFold N w)

/-- Composing a source recovery operator `R` with `\mathcal{F}_N` yields a Fourier-coefficient
recovery operator (`Theorem \ref{MT}`, `(1) ⇒ (2)`). -/
theorem IsSourceRecoveryOperator.fourier {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} {hA : ‖A‖ < 1}
    {N : ℕ} [NeZero N] {W : Submodule ℂ H} {g : J → H}
    {hg : IsBesselSequence g} {R : periodicLimitSubspace N J →L[ℂ] HilbertPow W N}
    (hR : IsSourceRecoveryOperator A hA N W hg R) :
    IsFourierSourceRecoveryOperator A hA N W hg
      (((hilbertDFT W N).toContinuousLinearEquiv :
        HilbertPow W N →L[ℂ] HilbertPow W N).comp R) := by
  intro w x hw hx
  simp only [ContinuousLinearMap.comp_apply]
  rw [hR w x hw hx]
  rfl

/-! ### Necessity of the Frame Condition (`Proposition \ref{neces}`) -/

private lemma inner_proj_adjoint_resolvent_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (W : Submodule ℂ H) [IsClosed (W : Set H)]
    (A : H →L[ℂ] H) (hA : ‖A‖ < 1) (N : ℕ) (s : Fin N) (g_j : H) (v : W) :
    ⟪W.orthogonalProjectionOnto
        (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) g_j), v⟫_ℂ =
      ⟪g_j, resolventOp A hA N s (v : H)⟫_ℂ := by
  have h1 :
      ⟪ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) g_j -
          W.starProjection (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) g_j),
        (v : H)⟫_ℂ = 0 :=
    W.starProjection_inner_eq_zero _ (v : H) v.2
  rw [inner_sub_left, sub_eq_zero] at h1
  change ⟪W.starProjection (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) g_j),
      (v : H)⟫_ℂ = _
  rw [← h1, ContinuousLinearMap.adjoint_inner_left]
  rfl

private lemma singleMode_periodicSolution_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] (W : Submodule ℂ H) (s : Fin N) (v : W) :
    let wHat : HilbertPow W N := WithLp.toLp 2 fun l : Fin N ↦ if l = s then v else 0
    let w : ℕ → W := periodicExtend N (fun r : Fin N ↦ (hilbertDFT W N).symm wHat r)
    ∀ r : Fin N,
      periodicSolution A hA N (fun n ↦ (w n : H)) r.1 =
        (((Real.sqrt N : ℂ)⁻¹) *
          Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) * (r.1 : ℂ) / (N : ℂ))) •
          resolventOp A hA N s (v : H) := by
  intro wHat w r
  have hw_fold : periodicFold N w = (hilbertDFT W N).symm wHat := by
    ext l
    exact congrArg Subtype.val
      (periodicExtend_fin N (fun r : Fin N ↦ (hilbertDFT W N).symm wHat r) l)
  have hw_dft : hilbertDFT W N (periodicFold N w) = wHat := by
    rw [hw_fold, LinearIsometryEquiv.apply_symm_apply]
  have hwH_dft : ∀ l : Fin N,
      hilbertDFT H N (periodicFold N (fun n ↦ (w n : H))) l =
        if l = s then (v : H) else 0 := by
    intro l
    have hcomm :
        hilbertDFT H N (periodicFold N (fun n ↦ (w n : H))) l =
          (hilbertDFT W N (periodicFold N w) l : H) := by
      rw [hilbertDFT_apply, hilbertDFT_apply, Submodule.coe_smul, Submodule.coe_sum]
      congr 1
    rw [hcomm, hw_dft]
    by_cases hls : l = s
    · subst hls; simp [wHat]
    · simp [wHat, hls]
  have hxp_dft : ∀ l : Fin N,
      hilbertDFT H N (periodicFold N (periodicSolution A hA N (fun n ↦ (w n : H)))) l =
        if l = s then resolventOp A hA N s (v : H) else 0 := by
    intro l
    rw [hilbertDFT_periodicSolution, hwH_dft l]
    by_cases hls : l = s
    · subst hls; simp
    · simp [hls]
  have hxp_r :
      periodicSolution A hA N (fun n ↦ (w n : H)) r.1 =
        (hilbertDFT H N).symm
          (hilbertDFT H N (periodicFold N (periodicSolution A hA N (fun n ↦ (w n : H))))) r := by
    rw [LinearIsometryEquiv.symm_apply_apply, periodicFold_apply]
  rw [hxp_r, hilbertDFT_symm_apply]
  simp_rw [hxp_dft]
  rw [Finset.sum_eq_single s]
  · simp [mul_smul]
  · intro l _ hls
    simp [hls]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- Necessity of the frame condition: if there exists a bounded linear operator
`\widetilde{R} : \mathcal{M}_N →_L W^N` recovering `\widehat{w}` from space-time samples for
every `N`-periodic source `w` and every trajectory `x`, then `{P_W (T_s^* g_j)}_{j ∈ J}` is a
frame for `W` for every `s : Fin N` (`Proposition \ref{neces}`). -/
theorem neces_frame_of_fourier_recovery {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] (W : Submodule ℂ H) [hW : IsClosed (W : Set H)]
    {g : J → H} (hg : IsBesselSequence g)
    {Rtilde : periodicLimitSubspace N J →L[ℂ] HilbertPow W N}
    (hRtilde : IsFourierSourceRecoveryOperator A hA N W hg Rtilde) (s : Fin N) :
    IsFrame (fun j : J ↦ W.orthogonalProjectionOnto
      (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j))) := by
  obtain ⟨B, hB, hgB⟩ := hg
  have hgBessel : IsBesselSequence g := ⟨B, hB, hgB⟩
  set C : ℝ := max 1 ‖(resolventOp A hA N s : H →L[ℂ] H)‖
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set B' : ℝ := B * C ^ 2
  have hB' : 0 < B' := mul_pos hB (sq_pos_of_pos hC)
  have hupper : ∀ v : W,
      Summable (fun j : J ↦
        ‖⟪W.orthogonalProjectionOnto
          (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)), v⟫_ℂ‖ ^ 2) ∧
      ∑' j : J,
        ‖⟪W.orthogonalProjectionOnto
          (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)), v⟫_ℂ‖ ^ 2 ≤
        B' * ‖v‖ ^ 2 := by
    intro v
    have hinner (j : J) :
        ⟪W.orthogonalProjectionOnto
          (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)), v⟫_ℂ =
        ⟪g j, resolventOp A hA N s (v : H)⟫_ℂ :=
      inner_proj_adjoint_resolvent_eq W A hA N s (g j) v
    simp_rw [hinner]
    refine ⟨(hgB (resolventOp A hA N s (v : H))).1, ?_⟩
    have hTv : ‖resolventOp A hA N s (v : H)‖ ≤ C * ‖v‖ := by
      calc
        ‖resolventOp A hA N s (v : H)‖ ≤
            ‖(resolventOp A hA N s : H →L[ℂ] H)‖ * ‖(v : H)‖ :=
          (resolventOp A hA N s : H →L[ℂ] H).le_opNorm (v : H)
        _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    calc
      ∑' j : J, ‖⟪g j, resolventOp A hA N s (v : H)⟫_ℂ‖ ^ 2
        ≤ B * ‖resolventOp A hA N s (v : H)‖ ^ 2 := (hgB (resolventOp A hA N s (v : H))).2
      _ ≤ B * (C * ‖v‖) ^ 2 :=
          mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hTv) (le_of_lt hB)
      _ = B' * ‖v‖ ^ 2 := by simp only [B']; ring
  by_cases hW_sub : Subsingleton W
  · refine ⟨min 1 B', B', lt_min zero_lt_one hB', min_le_right _ _, fun v ↦ ?_⟩
    have hv0 : v = 0 := Subsingleton.elim v 0
    subst hv0
    simp
  · rw [not_subsingleton_iff_nontrivial] at hW_sub
    have hrow_norm_sq : ∀ (v : W) (n : ℕ),
        let wHat : HilbertPow W N := WithLp.toLp 2 fun l : Fin N ↦ if l = s then v else 0
        let w : ℕ → W := periodicExtend N (fun r : Fin N ↦ (hilbertDFT W N).symm wHat r)
        let hw : IsPeriodicSeq N w :=
          isPeriodicSeq_periodicExtend N (fun r : Fin N ↦ (hilbertDFT W N).symm wHat r)
        let Y := sampleMatrixSubspace A hA N hgBessel (hw.coe_submodule N)
          (isDynSolution_periodicSolution A hA N (hw.coe_submodule N))
        ‖Y.1 n‖ ^ 2 = (N : ℝ)⁻¹ * ∑' j : J,
          ‖⟪W.orthogonalProjectionOnto
            (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)), v⟫_ℂ‖ ^ 2 := by
      intro v n wHat w hw Y
      let r : Fin N := ⟨n % N, Nat.mod_lt n (NeZero.pos N)⟩
      have hxp_n :
          periodicSolution A hA N (fun m ↦ (w m : H)) n =
            periodicSolution A hA N (fun m ↦ (w m : H)) r.1 :=
        (periodicExtend_periodicFold
          (isPeriodicSeq_periodicSolution A hA N (fun m ↦ (w m : H))) n).symm
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have hlp_sq : ‖Y.1 n‖ ^ 2 = ∑' j : J, ‖Y.1 n j‖ ^ 2 := by
        have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (Y.1 n)
        simpa only [h2, Real.rpow_two] using h
      rw [hlp_sq]
      have hphase_norm :
          ‖((Real.sqrt N : ℂ)⁻¹) *
              Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) * (r.1 : ℂ) / (N : ℂ))‖ ^ 2 =
            (N : ℝ)⁻¹ := by
        have harg : 2 * Real.pi * Complex.I * (s.1 : ℂ) * (r.1 : ℂ) / (N : ℂ) =
            ((2 * Real.pi * (s.1 : ℝ) * (r.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg N)]
      have hterm_eq : ∀ j : J,
          ‖Y.1 n j‖ ^ 2 = (N : ℝ)⁻¹ *
            ‖⟪W.orthogonalProjectionOnto
              (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)),
              v⟫_ℂ‖ ^ 2 := by
        intro j
        have hentry : Y.1 n j =
            ⟪g j, periodicSolution A hA N (fun m ↦ (w m : H)) r.1⟫_ℂ := by
          change sampleMatrix A hA N hgBessel (hw.coe_submodule N)
            (isDynSolution_periodicSolution A hA N (hw.coe_submodule N)) n j = _
          rw [sampleMatrix_apply, hxp_n]
        rw [hentry, singleMode_periodicSolution_apply A hA N W s v r, inner_smul_right,
          inner_proj_adjoint_resolvent_eq W A hA N s (g j) v, norm_mul, mul_pow, hphase_norm]
      simp_rw [hterm_eq, tsum_mul_left]
    have hlower_raw : ∀ v : W,
        ‖v‖ ^ 2 ≤ ‖Rtilde‖ ^ 2 * ((N : ℝ)⁻¹ * ∑' j : J,
          ‖⟪W.orthogonalProjectionOnto
            (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)), v⟫_ℂ‖ ^ 2) := by
      intro v
      let wHat : HilbertPow W N := WithLp.toLp 2 fun l : Fin N ↦ if l = s then v else 0
      let w : ℕ → W := periodicExtend N (fun r : Fin N ↦ (hilbertDFT W N).symm wHat r)
      let hw : IsPeriodicSeq N w :=
        isPeriodicSeq_periodicExtend N (fun r : Fin N ↦ (hilbertDFT W N).symm wHat r)
      let Y := sampleMatrixSubspace A hA N hgBessel (hw.coe_submodule N)
        (isDynSolution_periodicSolution A hA N (hw.coe_submodule N))
      have hw_fold : periodicFold N w = (hilbertDFT W N).symm wHat := by
        ext l
        exact congrArg Subtype.val
          (periodicExtend_fin N (fun r : Fin N ↦ (hilbertDFT W N).symm wHat r) l)
      have hRY : Rtilde Y = wHat := by
        rw [hRtilde w _ hw (isDynSolution_periodicSolution A hA N (hw.coe_submodule N)),
          hw_fold, LinearIsometryEquiv.apply_symm_apply]
      have hwHat_norm : ‖wHat‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single s]
        · simp [wHat]
        · intro l _ hls
          simp [wHat, hls]
        · intro hs
          exact absurd (Finset.mem_univ s) hs
      have hS_nonneg : 0 ≤ (N : ℝ)⁻¹ * ∑' j : J,
          ‖⟪W.orthogonalProjectionOnto
            (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)), v⟫_ℂ‖ ^ 2 :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (tsum_nonneg fun _ ↦ sq_nonneg _)
      have hY_norm_sq : ‖Y‖ ^ 2 ≤ (N : ℝ)⁻¹ * ∑' j : J,
          ‖⟪W.orthogonalProjectionOnto
            (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)), v⟫_ℂ‖ ^ 2 := by
        have hY_le : ‖Y‖ ≤ Real.sqrt ((N : ℝ)⁻¹ * ∑' j : J,
            ‖⟪W.orthogonalProjectionOnto
              (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)),
              v⟫_ℂ‖ ^ 2) := by
          refine boundedRowMatrix_norm_le (Real.sqrt_nonneg _) fun n ↦ ?_
          have hsq_n : ‖Y.1 n‖ ^ 2 = (N : ℝ)⁻¹ * ∑' j : J,
              ‖⟪W.orthogonalProjectionOnto
                (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)),
                v⟫_ℂ‖ ^ 2 :=
            hrow_norm_sq v n
          have h1 : ‖Y.1 n‖ ^ 2 ≤ (Real.sqrt ((N : ℝ)⁻¹ * ∑' j : J,
              ‖⟪W.orthogonalProjectionOnto
                (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)),
                v⟫_ℂ‖ ^ 2)) ^ 2 := by
            rw [Real.sq_sqrt hS_nonneg]
            exact hsq_n.le
          change ‖Y.1 n‖ ≤ _
          nlinarith [norm_nonneg (Y.1 n), Real.sqrt_nonneg ((N : ℝ)⁻¹ * ∑' j : J,
            ‖⟪W.orthogonalProjectionOnto
              (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)),
              v⟫_ℂ‖ ^ 2)]
        calc
          ‖Y‖ ^ 2 ≤ (Real.sqrt ((N : ℝ)⁻¹ * ∑' j : J,
              ‖⟪W.orthogonalProjectionOnto
                (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)),
                v⟫_ℂ‖ ^ 2)) ^ 2 := by
            gcongr
          _ = (N : ℝ)⁻¹ * ∑' j : J,
              ‖⟪W.orthogonalProjectionOnto
                (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)),
                v⟫_ℂ‖ ^ 2 :=
            Real.sq_sqrt hS_nonneg
      calc
        ‖v‖ ^ 2 = ‖wHat‖ ^ 2 := hwHat_norm.symm
        _ = ‖Rtilde Y‖ ^ 2 := by rw [hRY]
        _ ≤ (‖Rtilde‖ * ‖Y‖) ^ 2 := by
            gcongr
            exact Rtilde.le_opNorm Y
        _ = ‖Rtilde‖ ^ 2 * ‖Y‖ ^ 2 := mul_pow ‖Rtilde‖ ‖Y‖ 2
        _ ≤ ‖Rtilde‖ ^ 2 * ((N : ℝ)⁻¹ * ∑' j : J,
              ‖⟪W.orthogonalProjectionOnto
                (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)),
                v⟫_ℂ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hY_norm_sq (sq_nonneg _)
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : W)
    have hRtilde_pos : 0 < ‖Rtilde‖ ^ 2 := by
      have hv₀_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
      by_contra hle
      push Not at hle
      have h0 : ‖Rtilde‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      have hcontra := hlower_raw v₀
      rw [h0, zero_mul] at hcontra
      linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    set m : ℝ := (N : ℝ) / ‖Rtilde‖ ^ 2
    have hm : 0 < m := div_pos hN_pos hRtilde_pos
    refine ⟨min m B', B', lt_min hm hB', min_le_right _ _, fun v ↦ ?_⟩
    refine ⟨(hupper v).1, ?_, (hupper v).2⟩
    have hmul := mul_le_mul_of_nonneg_left (hlower_raw v) (le_of_lt hm)
    have hsimp :
        m * (‖Rtilde‖ ^ 2 * ((N : ℝ)⁻¹ * ∑' j : J,
          ‖⟪W.orthogonalProjectionOnto
            (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)), v⟫_ℂ‖ ^ 2)) =
        ∑' j : J,
          ‖⟪W.orthogonalProjectionOnto
            (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)), v⟫_ℂ‖ ^ 2 := by
      simp only [m]
      field_simp
      exact mul_div_cancel_left₀ _ (sq_pos_iff.mp hRtilde_pos)
    calc
      min m B' * ‖v‖ ^ 2 ≤ m * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ ≤ ∑' j : J,
            ‖⟪W.orthogonalProjectionOnto
              (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)), v⟫_ℂ‖ ^ 2 :=
          hmul.trans_eq hsimp

/-! ### Explicit Bounded Reconstruction Operator (`Theorem \ref{ida}` and `Theorem \ref{MT}`) -/

/-- Bounded linear operator `residueDFTOp N J : \mathcal{M}_N →_L \ell^2(J)^N` computing the
discrete Fourier transform across residues `r : Fin N` of the asymptotic row limits
`residueLimit D r ∈ \ell^2(J)`. -/
noncomputable def residueDFTOp (N : ℕ) [NeZero N] (J : Type*) :
    periodicLimitSubspace N J →L[ℂ] HilbertPow (SeqL2 J) N :=
  LinearMap.mkContinuous
    { toFun := fun D : periodicLimitSubspace N J ↦ WithLp.toLp 2 fun s : Fin N ↦
        ((Real.sqrt N : ℂ)⁻¹) • ∑ r : Fin N,
          Complex.exp (-2 * Real.pi * Complex.I * (r.1 : ℂ) * (s.1 : ℂ) / (N : ℂ)) •
            residueLimit D r
      map_add' := fun D₁ D₂ ↦ by
        ext s
        simp only [PiLp.add_apply, residueLimit_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c (D : periodicLimitSubspace N J) ↦ by
        ext s j
        simp only [PiLp.smul_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply,
          residueLimit_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ring }
    (N : ℝ) fun (D : periodicLimitSubspace N J) ↦ by
      have hN_nonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
      have hcoord : ∀ s : Fin N,
          ‖((Real.sqrt N : ℂ)⁻¹) • ∑ r : Fin N,
              Complex.exp (-2 * Real.pi * Complex.I * (r.1 : ℂ) * (s.1 : ℂ) / (N : ℂ)) •
                residueLimit D r‖ ≤ Real.sqrt N * ‖D‖ := by
        intro s
        have harg (r : Fin N) :
            -2 * Real.pi * Complex.I * (r.1 : ℂ) * (s.1 : ℂ) / (N : ℂ) =
              ((-2 * Real.pi * (r.1 : ℝ) * (s.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        have hexp_norm (r : Fin N) :
            ‖Complex.exp (-2 * Real.pi * Complex.I * (r.1 : ℂ) * (s.1 : ℂ) / (N : ℂ))‖ = 1 := by
          rw [harg r, Complex.norm_exp_ofReal_mul_I]
        have hsum_le :
            ‖∑ r : Fin N,
                Complex.exp (-2 * Real.pi * Complex.I * (r.1 : ℂ) * (s.1 : ℂ) / (N : ℂ)) •
                  residueLimit D r‖ ≤ (N : ℝ) * ‖D‖ := by
          calc
            ‖∑ r : Fin N,
                Complex.exp (-2 * Real.pi * Complex.I * (r.1 : ℂ) * (s.1 : ℂ) / (N : ℂ)) •
                  residueLimit D r‖
              ≤ ∑ r : Fin N,
                  ‖Complex.exp (-2 * Real.pi * Complex.I * (r.1 : ℂ) * (s.1 : ℂ) / (N : ℂ)) •
                    residueLimit D r‖ := norm_sum_le _ _
            _ = ∑ r : Fin N, ‖residueLimit D r‖ := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [norm_smul, hexp_norm r, one_mul]
            _ ≤ ∑ _r : Fin N, ‖D‖ :=
                Finset.sum_le_sum fun r _ ↦ norm_residueLimit_le D r
            _ = (N : ℝ) * ‖D‖ := by simp
        have hinv_norm : ‖((Real.sqrt N : ℂ)⁻¹)‖ = (Real.sqrt N)⁻¹ := by
          rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
        have hsq : (N : ℝ) * ‖D‖ = Real.sqrt N * (Real.sqrt N * ‖D‖) := by
          rw [← mul_assoc, Real.mul_self_sqrt hN_nonneg]
        calc
          ‖((Real.sqrt N : ℂ)⁻¹) • ∑ r : Fin N,
              Complex.exp (-2 * Real.pi * Complex.I * (r.1 : ℂ) * (s.1 : ℂ) / (N : ℂ)) •
                residueLimit D r‖
            = (Real.sqrt N)⁻¹ * ‖∑ r : Fin N,
                Complex.exp (-2 * Real.pi * Complex.I * (r.1 : ℂ) * (s.1 : ℂ) / (N : ℂ)) •
                  residueLimit D r‖ := by
              rw [norm_smul, hinv_norm]
          _ ≤ (Real.sqrt N)⁻¹ * ((N : ℝ) * ‖D‖) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
          _ = (Real.sqrt N)⁻¹ * (Real.sqrt N * (Real.sqrt N * ‖D‖)) := by
              rw [hsq]
          _ = Real.sqrt N * ‖D‖ :=
              inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hN_pos).ne' _
      let y : HilbertPow (SeqL2 J) N := WithLp.toLp 2 fun s : Fin N ↦
        ((Real.sqrt N : ℂ)⁻¹) • ∑ r : Fin N,
          Complex.exp (-2 * Real.pi * Complex.I * (r.1 : ℂ) * (s.1 : ℂ) / (N : ℂ)) •
            residueLimit D r
      have hsq : ‖y‖ ^ 2 ≤ ((N : ℝ) * ‖D‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc
          ∑ s : Fin N, ‖y s‖ ^ 2 ≤ ∑ _s : Fin N, (Real.sqrt N * ‖D‖) ^ 2 :=
            Finset.sum_le_sum fun s _ ↦
              (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hcoord s)
          _ = (N : ℝ) * (Real.sqrt N ^ 2 * ‖D‖ ^ 2) := by
            simp [mul_pow]
          _ = ((N : ℝ) * ‖D‖) ^ 2 := by
            rw [Real.sq_sqrt hN_nonneg]
            ring
      change ‖y‖ ≤ (N : ℝ) * ‖D‖
      nlinarith [norm_nonneg y, mul_nonneg hN_nonneg (norm_nonneg D)]

/-- Explicit bounded linear reconstruction operator `R : \mathcal{M}_N →_L W^N` constructed from
canonical dual frames of `{P_W (T_s^* g_j)}_{j ∈ J}` and the inverse discrete Fourier transform
(`\eqref{algR}`--`\eqref{FM}`). -/
noncomputable def reconstructionOp {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] (W : Submodule ℂ H) [hW : IsClosed (W : Set H)]
    {g : J → H}
    (hframe : ∀ s : Fin N, IsFrame (fun j : J ↦ W.orthogonalProjectionOnto
      (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)))) :
    periodicLimitSubspace N J →L[ℂ] HilbertPow W N :=
  have : CompleteSpace W := hW.completeSpace_coe
  let f : Fin N → J → W := fun s ↦ (hframe s).exists_dualFrame.choose
  let hf_bessel : ∀ s : Fin N, IsBesselSequence (f s) :=
    fun s ↦ (hframe s).exists_dualFrame.choose_spec.2.1.isBesselSequence
  let synthOp : HilbertPow (SeqL2 J) N →L[ℂ] HilbertPow W N :=
    LinearMap.mkContinuous
      { toFun := fun c : HilbertPow (SeqL2 J) N ↦
          WithLp.toLp 2 fun s : Fin N ↦ synthesisCLM (hf_bessel s) (c s)
        map_add' := fun c₁ c₂ ↦ by
          ext s
          simp only [PiLp.add_apply, map_add]
        map_smul' := fun a c ↦ by
          ext s
          simp only [PiLp.smul_apply, map_smul, RingHom.id_apply] }
      (Real.sqrt (∑ s : Fin N, ‖synthesisCLM (hf_bessel s)‖ ^ 2))
      fun c : HilbertPow (SeqL2 J) N ↦ by
        have hsum0 : 0 ≤ ∑ s : Fin N, ‖synthesisCLM (hf_bessel s)‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        let y : HilbertPow W N := WithLp.toLp 2 fun s : Fin N ↦ synthesisCLM (hf_bessel s) (c s)
        have hsq : ‖y‖ ^ 2 ≤
            (Real.sqrt (∑ s : Fin N, ‖synthesisCLM (hf_bessel s)‖ ^ 2) * ‖c‖) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt hsum0, Finset.sum_mul]
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have h1 : ‖synthesisCLM (hf_bessel s) (c s)‖ ≤
              ‖synthesisCLM (hf_bessel s)‖ * ‖c‖ := by
            calc
              ‖synthesisCLM (hf_bessel s) (c s)‖
                ≤ ‖synthesisCLM (hf_bessel s)‖ * ‖c s‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ ‖synthesisCLM (hf_bessel s)‖ * ‖c‖ := by
                  gcongr
                  exact PiLp.norm_apply_le c s
          calc
            ‖synthesisCLM (hf_bessel s) (c s)‖ ^ 2
              ≤ (‖synthesisCLM (hf_bessel s)‖ * ‖c‖) ^ 2 := by gcongr
            _ = ‖synthesisCLM (hf_bessel s)‖ ^ 2 * ‖c‖ ^ 2 :=
                mul_pow ‖synthesisCLM (hf_bessel s)‖ ‖c‖ 2
        change ‖y‖ ≤ Real.sqrt (∑ s : Fin N, ‖synthesisCLM (hf_bessel s)‖ ^ 2) * ‖c‖
        nlinarith [norm_nonneg y,
          mul_nonneg (Real.sqrt_nonneg (∑ s : Fin N, ‖synthesisCLM (hf_bessel s)‖ ^ 2))
            (norm_nonneg c)]
  ((hilbertDFT W N).symm.toContinuousLinearEquiv : HilbertPow W N →L[ℂ] HilbertPow W N).comp
    (synthOp.comp (residueDFTOp N J))

/-- `reconstructionOp` recovers every `N`-periodic source `w : ℕ → W` from the space-time samples
of any trajectory `x` of `x (n + 1) = A (x n) + w n` (`Theorem \ref{MT}`, `(2) ⇒ (1)`). -/
theorem reconstructionOp_isSourceRecoveryOperator {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] (W : Submodule ℂ H) [hW : IsClosed (W : Set H)]
    {g : J → H} (hg : IsBesselSequence g)
    (hframe : ∀ s : Fin N, IsFrame (fun j : J ↦ W.orthogonalProjectionOnto
      (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)))) :
    IsSourceRecoveryOperator A hA N W hg (reconstructionOp A hA N W hframe) := by
  have : CompleteSpace W := hW.completeSpace_coe
  intro w x hw hx
  let Y := sampleMatrixSubspace A hA N hg (hw.coe_submodule N) hx
  have hdft_res : ∀ (s : Fin N) (j : J),
      residueDFTOp N J Y s j =
        ⟪W.orthogonalProjectionOnto
            (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j)),
          hilbertDFT W N (periodicFold N w) s⟫_ℂ := by
    intro s j
    have hcoord :
        residueDFTOp N J Y s j =
          ((Real.sqrt N : ℂ)⁻¹) * ∑ r : Fin N,
            Complex.exp (-2 * Real.pi * Complex.I * (r.1 : ℂ) * (s.1 : ℂ) / (N : ℂ)) *
              (residueLimit Y r j) := by
      change (((Real.sqrt N : ℂ)⁻¹) • ∑ r : Fin N,
        Complex.exp (-2 * Real.pi * Complex.I * (r.1 : ℂ) * (s.1 : ℂ) / (N : ℂ)) •
          residueLimit Y r) j = _
      simp only [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply, smul_eq_mul]
    rw [hcoord]
    have hlim_r (r : Fin N) :
        residueLimit Y r j =
          ⟪g j, periodicSolution A hA N (fun n ↦ (w n : H)) r.1⟫_ℂ := by
      rw [residueLimit_sampleMatrixSubspace, analysisCLM_apply]
    simp_rw [hlim_r]
    have hsum_inner :
        ((Real.sqrt N : ℂ)⁻¹) * ∑ r : Fin N,
            Complex.exp (-2 * Real.pi * Complex.I * (r.1 : ℂ) * (s.1 : ℂ) / (N : ℂ)) *
              ⟪g j, periodicSolution A hA N (fun n ↦ (w n : H)) r.1⟫_ℂ =
          ⟪g j,
            hilbertDFT H N
              (periodicFold N (periodicSolution A hA N (fun n ↦ (w n : H)))) s⟫_ℂ := by
      simp only [hilbertDFT_apply, inner_smul_right, inner_sum]
      rfl
    rw [hsum_inner, hilbertDFT_periodicSolution]
    have hw_comm :
        hilbertDFT H N (periodicFold N (fun n ↦ (w n : H))) s =
          (hilbertDFT W N (periodicFold N w) s : H) := by
      rw [hilbertDFT_apply, hilbertDFT_apply, Submodule.coe_smul, Submodule.coe_sum]
      congr 1
    rw [hw_comm, ← inner_proj_adjoint_resolvent_eq W A hA N s (g j)]
  have hsynth_eq :
      (WithLp.toLp 2 fun s : Fin N ↦
        synthesisCLM ((hframe s).exists_dualFrame.choose_spec.2.1.isBesselSequence)
          (residueDFTOp N J Y s)) =
      hilbertDFT W N (periodicFold N w) := by
    ext s
    rw [PiLp.toLp_apply, synthesisCLM_apply]
    simp_rw [hdft_res s]
    exact congrArg Subtype.val ((hframe s).exists_dualFrame.choose_spec.2.2
      (hilbertDFT W N (periodicFold N w) s)).tsum_eq
  change (hilbertDFT W N).symm
    (WithLp.toLp 2 fun s : Fin N ↦
      synthesisCLM ((hframe s).exists_dualFrame.choose_spec.2.1.isBesselSequence)
        (residueDFTOp N J Y s)) = periodicFold N w
  rw [hsynth_eq, LinearIsometryEquiv.symm_apply_apply]

/-! ### Main Equivalence Theorem (`Theorem \ref{MT}`) and Corollary (`Theorem \ref{ida}`) -/

/-- **Main Theorem (`Theorem \ref{MT}`)**: For a contraction `A : H →L[ℂ] H` (`‖A‖ < 1`), period
`N ≥ 1`, closed subspace `W ≤ H`, and Bessel sampling family `g : J → H`, the following are
equivalent:
1. There exists a bounded linear operator `R : \mathcal{M}_N →_L W^N` recovering every `N`-periodic
   source `w` from space-time samples `{⟪g_j, x n⟫}_{n ≥ 0, j ∈ J}`.
2. `{P_W (T_s^* g_j)}_{j ∈ J}` is a frame of `W` for every `s : Fin N`.
3. `{P_{W_s} g_j}_{j ∈ J}` is a frame of `W_s = T_s(W)` for every `s : Fin N`. -/
theorem main_periodic_source_recovery_tfae {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] (W : Submodule ℂ H) [hW : IsClosed (W : Set H)]
    {g : J → H} (hg : IsBesselSequence g) :
    List.TFAE
      [∃ R : periodicLimitSubspace N J →L[ℂ] HilbertPow W N,
          IsSourceRecoveryOperator A hA N W hg R,
       ∀ s : Fin N, IsFrame (fun j : J ↦ W.orthogonalProjectionOnto
          (ContinuousLinearMap.adjoint (resolventOp A hA N s : H →L[ℂ] H) (g j))),
       ∀ s : Fin N,
          have : IsClosed
              ((W.map (resolventOp A hA N s : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) :=
            isClosed_map_continuousLinearEquiv hW (resolventOp A hA N s)
          IsFrame (fun j : J ↦
            (W.map (resolventOp A hA N s : H →ₗ[ℂ] H)).orthogonalProjectionOnto (g j))] := by
  have : CompleteSpace W := hW.completeSpace_coe
  tfae_have 1 → 2 := by
    rintro ⟨R, hR⟩ s
    exact neces_frame_of_fourier_recovery A hA N W hg hR.fourier s
  tfae_have 2 → 1 := by
    intro hframe
    exact ⟨reconstructionOp A hA N W hframe,
      reconstructionOp_isSourceRecoveryOperator A hA N W hg hframe⟩
  tfae_have 2 ↔ 3 := by
    refine forall_congr' fun s ↦ ?_
    exact isFrame_proj_adjoint_iff_isFrame_proj_image W hg (resolventOp A hA N s)
  tfae_finish

/-- **Sufficient Condition for Source Recovery (`Theorem \ref{ida}`)**: If `{P_{W_s} g_j}_{j ∈ J}`
is a frame of `W_s = T_s(W)` for every `s : Fin N`, then there exists a bounded linear operator
`R : \mathcal{M}_N →_L W^N` recovering every `N`-periodic source `w` from space-time samples. -/
theorem sufficient_source_recovery_of_image_frame {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] (W : Submodule ℂ H) [hW : IsClosed (W : Set H)]
    {g : J → H} (hg : IsBesselSequence g)
    (hframe : ∀ s : Fin N,
      have : IsClosed
          ((W.map (resolventOp A hA N s : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) :=
        isClosed_map_continuousLinearEquiv hW (resolventOp A hA N s)
      IsFrame (fun j : J ↦
        (W.map (resolventOp A hA N s : H →ₗ[ℂ] H)).orthogonalProjectionOnto (g j))) :
    ∃ R : periodicLimitSubspace N J →L[ℂ] HilbertPow W N,
      IsSourceRecoveryOperator A hA N W hg R :=
  ((main_periodic_source_recovery_tfae A hA N W hg).out 1 3).mpr hframe

/-! ### Non-Vacuity Verification on a Concrete Dynamical System -/

/-- Concrete intended-domain non-vacuity check: on the infinite-dimensional Hilbert space
`H = \ell^2(\mathbb{N}, \mathbb{C})`, the proper closed infinite-dimensional hyperplane
`W = \ker(x \mapsto x_1)` (`W ≠ ⊥`, `W ≠ ⊤`), period `N = 2`, contraction
`A = (1 / 2 : ℂ) • id`, and standard orthonormal basis sensors `g_j = e_j` (`j ∈ \mathbb{N}`),
all hypotheses and equivalent conditions of `main_periodic_source_recovery_tfae` hold
simultaneously. -/
theorem joint_domain_nonvacuity_example :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let W : Submodule ℂ H := LinearMap.ker (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 1 : H →ₗ[ℂ] ℂ)
    let A : H →L[ℂ] H := (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ H
    have hA : ‖A‖ < 1 := by
      have hid : ‖ContinuousLinearMap.id ℂ H‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      calc
        ‖A‖ = ‖(1 / 2 : ℂ)‖ * ‖ContinuousLinearMap.id ℂ H‖ := norm_smul _ _
        _ ≤ (1 / 2) * 1 := by gcongr; exact hhalf.le
        _ < 1 := by norm_num
    let g : ℕ → H := fun j ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)
    have hg : IsBesselSequence g := by
      refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
      have hinner (j : ℕ) : ⟪g j, x⟫_ℂ = x j := by
        rw [lp.inner_eq_tsum, tsum_eq_single j]
        · simp [g, lp.single_apply, RCLike.inner_apply]
        · intro k hkj
          simp [g, lp.single_apply, hkj]
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have hnorm : ∑' j : ℕ, ‖x j‖ ^ 2 = ‖x‖ ^ 2 := by
        simpa [h2, Real.rpow_two] using
          (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x).symm
      have hsumm : Summable (fun j : ℕ ↦ ‖x j‖ ^ 2) := by
        simpa [h2, Real.rpow_two] using
          (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      simp_rw [hinner]
      exact ⟨hsumm, by rw [hnorm, one_mul]⟩
    W ≠ ⊥ ∧ W ≠ ⊤ ∧
      ∃ R : periodicLimitSubspace 2 ℕ →L[ℂ] HilbertPow W 2,
        IsSourceRecoveryOperator A hA 2 W hg R := by
  intro H W A hA g hg
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    have hmem : lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) ∈ W := by
      change lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) 1 = 0
      simp [lp.single_apply]
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrArg (fun z : H ↦ z 0) hmem
    simp [lp.single_apply] at h0
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    have hmem : lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ) ∈ W := by
      rw [htop]
      exact Submodule.mem_top
    change lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ) 1 = 0 at hmem
    simp [lp.single_apply] at hmem
  refine ⟨hW_ne_bot, hW_ne_top, ?_⟩
  have hW_closed : IsClosed (W : Set H) :=
    (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 1).isClosed_ker
  refine ((main_periodic_source_recovery_tfae A hA 2 W hg).out 1 2).mpr ?_
  intro s
  refine ⟨1 / 4, 4, by norm_num, by norm_num, fun v ↦ ?_⟩
  have hinner (j : ℕ) :
      ⟪W.orthogonalProjectionOnto
          (ContinuousLinearMap.adjoint (resolventOp A hA 2 s : H →L[ℂ] H) (g j)), v⟫_ℂ =
        (resolventOp A hA 2 s (v : H)) j := by
    rw [inner_proj_adjoint_resolvent_eq W A hA 2 s (g j) v, lp.inner_eq_tsum, tsum_eq_single j]
    · simp [g, lp.single_apply, RCLike.inner_apply]
    · intro k hkj
      simp [g, lp.single_apply, hkj]
  have hsymm (z : H) :
      (resolventOp A hA 2 s).symm z =
        (Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) / (2 : ℂ)) - 1 / 2) • z := by
    rw [resolventOp_symm_apply]
    simp [A, sub_smul]
  have hunit_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) / (2 : ℂ))‖ = 1 := by
    have harg : 2 * Real.pi * Complex.I * (s.1 : ℂ) / (2 : ℂ) =
        ((2 * Real.pi * (s.1 : ℝ) / (2 : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hfactor_norm :
      ‖Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) / (2 : ℂ)) - 1 / 2‖ ≤ 2 := by
    calc
      ‖Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) / (2 : ℂ)) - 1 / 2‖
        ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) / (2 : ℂ))‖ + ‖(1 / 2 : ℂ)‖ :=
          norm_sub_le _ _
      _ ≤ 1 + 1 := by
          rw [hunit_norm]
          norm_num
      _ = 2 := by norm_num
  have hfactor_lower :
      (1 / 2 : ℝ) ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) / (2 : ℂ)) - 1 / 2‖ := by
    have htri := norm_sub_norm_le
      (Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) / (2 : ℂ))) (1 / 2 : ℂ)
    rw [hunit_norm] at htri
    norm_num at htri
    linarith
  have hv_eq :
      (v : H) =
        (Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) / (2 : ℂ)) - 1 / 2) •
          (resolventOp A hA 2 s (v : H)) := by
    have h1 := (resolventOp A hA 2 s).symm_apply_apply (v : H)
    rw [hsymm] at h1
    exact h1.symm
  have hnorm_Tv_bounds :
      (1 / 2 : ℝ) * ‖(v : H)‖ ≤ ‖resolventOp A hA 2 s (v : H)‖ ∧
        ‖resolventOp A hA 2 s (v : H)‖ ≤ 2 * ‖(v : H)‖ := by
    have hv_norm : ‖(v : H)‖ =
        ‖Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) / (2 : ℂ)) - 1 / 2‖ *
          ‖resolventOp A hA 2 s (v : H)‖ := by
      calc
        ‖(v : H)‖ = ‖(Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) / (2 : ℂ)) - 1 / 2) •
            resolventOp A hA 2 s (v : H)‖ := congrArg norm hv_eq
        _ = ‖Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) / (2 : ℂ)) - 1 / 2‖ *
            ‖resolventOp A hA 2 s (v : H)‖ := norm_smul _ _
    constructor
    · nlinarith [norm_nonneg (resolventOp A hA 2 s (v : H))]
    · nlinarith [norm_nonneg (resolventOp A hA 2 s (v : H))]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsum_eq :
      (∑' j : ℕ, ‖(resolventOp A hA 2 s (v : H)) j‖ ^ 2) =
        ‖resolventOp A hA 2 s (v : H)‖ ^ 2 := by
    simpa [h2, Real.rpow_two] using
      (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        (resolventOp A hA 2 s (v : H))).symm
  have hsumm : Summable (fun j : ℕ ↦ ‖(resolventOp A hA 2 s (v : H)) j‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using
      (lp.memℓp (resolventOp A hA 2 s (v : H))).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simp_rw [hinner]
  refine ⟨hsumm, ?_, ?_⟩
  · rw [hsum_eq]
    have hsq : ((1 / 2 : ℝ) * ‖(v : H)‖) ^ 2 ≤ ‖resolventOp A hA 2 s (v : H)‖ ^ 2 :=
      (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hnorm_Tv_bounds.1
    change (1 / 4 : ℝ) * ‖(v : H)‖ ^ 2 ≤ ‖resolventOp A hA 2 s (v : H)‖ ^ 2
    linarith
  · rw [hsum_eq]
    have hsq : ‖resolventOp A hA 2 s (v : H)‖ ^ 2 ≤ (2 * ‖(v : H)‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm_Tv_bounds.2
    change ‖resolventOp A hA 2 s (v : H)‖ ^ 2 ≤ 4 * ‖(v : H)‖ ^ 2
    linarith

end Papers.arxiv_2408_06934
