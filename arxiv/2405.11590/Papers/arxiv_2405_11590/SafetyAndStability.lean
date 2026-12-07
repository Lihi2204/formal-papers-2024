module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Shixiang Chen, Alfredo Garcia,
   Shahin Shahrampour, "Retraction-Free Decentralized Non-convex Optimization with Orthogonal
   Constraints", arXiv:2405.11590 (v2), https://arxiv.org/abs/2405.11590. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11590.MeritRegularity
public import Papers.arxiv_2405_11590.NetworkMixing

/-!
# Safety, Consensus Tracking, LTI Stability, and Merit Descent (`arXiv:2405.11590v2`)

This module proves the coupled trajectory safety invariant (`prop:safe_dist`), the landing-field
network Lipschitz deviation (`eq:lipcont`), the tracking-consensus bound (`lem:bound_y`), the 2D
LTI consensus stability system (`thm:stable`), and the single-step merit descent lemma
(`lem:decent`) for DRFGT from `arXiv:2405.11590v2` (`root.tex`, Section 4.1; `appendix.tex`,
Section A.2), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_11590.norm_netAvg_sub_landingField_netAvg_le`: network Lipschitz bound
  $\|\bar{y}_k - \Lambda(\bar{x}_k)\|_{\mathrm{F}} \le
  \frac{L'}{\sqrt{n}}\|\mathbf{x}_k - \bar{\mathbf{x}}_k\|_{\mathrm{F}}$ (`\eqref{eq:lipcont}`).
* `Papers.arxiv_2405_11590.safetyRegion_mem_of_netAvg_and_consensus`,
  `norm_landingField_le_of_mem_safetyRegion`, `norm_stackMat_landingField_le_of_mem_safetyRegion`,
  `norm_landingField_sq_le_of_mem_safetyRegion_half`: neighborhood and landing-field bounds.
* `Papers.arxiv_2405_11590.SafeStepInvariant`, `SafeStepInvariant.consensus_le`,
  `SafeStepInvariant.step`, `safeStepInvariant_drfgtIter`, `drfgtIter_safe_all`,
  `drfgtWarmIter_safe_all`: coupled invariant and all-iteration safety (`prop:safe_dist`).
* `Papers.arxiv_2405_11590.consensus_y_sq_step_raw_le`, `consensus_y_sq_step_le`,
  `drfgtIter_consensus_y_sq_le`: tracking consensus contractions (`lem:bound_y`).
* `Papers.arxiv_2405_11590.stabilityState_step_le`, `drfgtIter_stability_system`:
  2D LTI stability recurrence and spectral radius condition (`thm:stable`).
* `Papers.arxiv_2405_11590.meritFunc_descent_step_le`, `drfgtIter_meritFunc_descent_le`:
  one-step and trajectory descent on the smooth merit function $\mathcal{L}$ (`lem:decent`).

## Source correspondence

* Average tracking error (`appendix.tex:425-430`):
  `norm_netAvg_sub_landingField_netAvg_le`.
* Safe step size in networks (`root.tex:442-469`;
  `appendix.tex:273-452`): `safetyRegion_mem_of_netAvg_and_consensus`, `SafeStepInvariant`,
  `SafeStepInvariant.step`, `drfgtIter_safe_all`, `drfgtWarmIter_safe_all`.
* Tracking consensus bound (`root.tex:487-498`;
  `appendix.tex:512-561`):
  `consensus_y_sq_step_raw_le`, `consensus_y_sq_step_le`, `drfgtIter_consensus_y_sq_le`.
* Stability conditions (`root.tex:504-530`;
  `appendix.tex:567-582`): `stabilityState_step_le`, `drfgtIter_stability_system`.
* Merit descent (`root.tex:539-548`; `appendix.tex:585-617`):
  `meritFunc_descent_step_le`, `drfgtIter_meritFunc_descent_le`.

## Formalization notes

See `Papers/arxiv_2405_11590/README.md#formalization-notes` for the coupled
tracking-consensus invariant in `SafeStepInvariant` (`prop:safe_dist`) and Algorithm 1's
`k + 1` warm-start index shift.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11590

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Local Matrix Helpers, Network Lipschitz Error (`\eqref{eq:lipcont}`), and Bounds -/

private lemma frob_norm_mul_le {l m p : Type*} [Fintype l] [Fintype m] [Fintype p]
    (A : Matrix l m ℝ) (B : Matrix m p ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  classical
  exact (Matrix.frobenius_norm_mul_le_spectralNorm_mul A B).trans
    (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_le_frobenius_norm A) (norm_nonneg B))

private lemma frob_norm_transpose_mul_self_le {l m : Type*} [Fintype l] [Fintype m]
    (A : Matrix l m ℝ) : ‖Aᵀ * A‖ ≤ ‖A‖ ^ 2 := by
  calc ‖Aᵀ * A‖ ≤ ‖Aᵀ‖ * ‖A‖ := frob_norm_mul_le Aᵀ A
    _ = ‖A‖ ^ 2 := by rw [Matrix.frobenius_norm_transpose, sq]

private lemma norm_sub_sq_le_two_mul_sq_add {E : Type*} [SeminormedAddCommGroup E]
    (a b : E) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma norm_add_sq_le_two_mul_sq_add {E : Type*} [SeminormedAddCommGroup E]
    (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma frob_inner_smul_right {m p : Type*} [Fintype m] [Fintype p]
    (c : ℝ) (A B : Matrix m p ℝ) : ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, show ⟪c • B, A⟫_ℝ = c * ⟪B, A⟫_ℝ by
    simpa using Matrix.frobenius_inner_smul_left c B A, real_inner_comm]

private lemma stackMat_sub_stackAvg_drfgtStep_x {n d r : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (st : DRFGTState n d r) :
    stackMat (drfgtStep W α lam f st).x - stackAvg (drfgtStep W α lam f st).x =
      stackedMix d W * (stackMat st.x - stackAvg st.x) -
        α • (stackMat st.y - stackAvg st.y) := by
  rw [stackMat_drfgtStep_x, stackAvg_drfgtStep_x hW, Matrix.mul_sub,
    stackedMix_mul_stackAvg hW st.x]
  ext ⟨i, a⟩ b; simp; ring

private lemma stackMat_sub_stackAvg_drfgtStep_y {n d r : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (st : DRFGTState n d r) :
    let dLam : Fin n → Matrix (Fin d) (Fin r) ℝ := fun i ↦
      landingField lam (f i) ((drfgtStep W α lam f st).x i) - landingField lam (f i) (st.x i)
    stackMat (drfgtStep W α lam f st).y - stackAvg (drfgtStep W α lam f st).y =
      stackedMix d W * (stackMat st.y - stackAvg st.y) + (stackMat dLam - stackAvg dLam) := by
  intro dLam
  have hstep_y : (drfgtStep W α lam f st).y = (fun i ↦ ∑ j : Fin n, W i j • st.y j) + dLam := by
    ext i a b
    simp only [drfgtStep_y, Pi.add_apply, Matrix.add_apply, Matrix.sub_apply, dLam]; ring
  have havg_y : stackAvg (drfgtStep W α lam f st).y = stackAvg st.y + stackAvg dLam := by
    rw [stackAvg_def, hstep_y, netAvg_add, netAvg_sum_smul_of_doublyStochastic hW,
      stackAvg_def, stackAvg_def, ← stackMat_add]; rfl
  have hmat_y : stackMat (drfgtStep W α lam f st).y =
      stackedMix d W * stackMat st.y + stackMat dLam := by
    rw [hstep_y, stackMat_add, stackedMix_mul_stackMat]
  rw [hmat_y, havg_y, Matrix.mul_sub, stackedMix_mul_stackAvg hW st.y]
  ext ⟨i, a⟩ b; simp; ring

/-- Network Lipschitz deviation `\eqref{eq:lipcont}`: when every local iterate `st.x i` and the
average `netAvg st.x` lie in `safetyRegion d r ε` and `netAvg st.y` tracks the average local
landing field, `‖netAvg st.y - landingField lam (globalObj f) (netAvg st.x)‖ ≤
combinedLip L γ lam ε f / Real.sqrt n * ‖stackMat st.x - stackAvg st.x‖`. -/
theorem norm_netAvg_sub_landingField_netAvg_le {n d r : ℕ} (γ : ℝ) {L G ε lam : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hn : 0 < n) {st : DRFGTState n d r}
    (hx : ∀ i : Fin n, st.x i ∈ safetyRegion d r ε)
    (hx_avg : netAvg st.x ∈ safetyRegion d r ε)
    (hy : netAvg st.y = netAvg (fun i ↦ landingField lam (f i) (st.x i))) :
    ‖netAvg st.y - landingField lam (globalObj f) (netAvg st.x)‖ ≤
      combinedLip L γ lam ε f / Real.sqrt n * ‖stackMat st.x - stackAvg st.x‖ := by
  have hlip := (isJointLipOnWith_def _ _ _ _).mp
    (landingField_isJointLipOnWith_combinedLip γ lam hsm hε0 hε1)
  have hLp0 : 0 ≤ combinedLip L γ lam ε f := hlip.1
  have hglob : landingField lam (globalObj f) (netAvg st.x) =
      netAvg (fun i ↦ landingField lam (f i) (netAvg st.x)) := by
    rw [landingField_globalObj hn lam hsm (netAvg st.x), ← netAvg_def]
  have hdiff : netAvg st.y - landingField lam (globalObj f) (netAvg st.x) =
      (1 / (n : ℝ)) • ∑ i : Fin n,
        (landingField lam (f i) (st.x i) - landingField lam (f i) (netAvg st.x)) := by
    rw [hy, hglob, netAvg_def, netAvg_def, ← smul_sub, ← Finset.sum_sub_distrib]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / (n : ℝ)) *
        ‖∑ i : Fin n, (landingField lam (f i) (st.x i) - landingField lam (f i) (netAvg st.x))‖
      ≤ (1 / (n : ℝ)) * ∑ i : Fin n,
          ‖landingField lam (f i) (st.x i) - landingField lam (f i) (netAvg st.x)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, combinedLip L γ lam ε f * ‖st.x i - netAvg st.x‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ hlip.2.2 i (st.x i) (hx i) (netAvg st.x) hx_avg)
          (by positivity)
    _ = (1 / (n : ℝ)) * (combinedLip L γ lam ε f * ∑ i : Fin n, ‖st.x i - netAvg st.x‖) := by
        rw [← Finset.mul_sum]
    _ ≤ (1 / (n : ℝ)) *
          (combinedLip L γ lam ε f * (Real.sqrt n * ‖stackMat st.x - stackAvg st.x‖)) := by
        gcongr; exact sum_norm_sub_netAvg_le st.x
    _ = combinedLip L γ lam ε f / Real.sqrt n * ‖stackMat st.x - stackAvg st.x‖ := by
        have hn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        field_simp [hn_pos.ne', hsqrt_pos.ne']; rw [hn_sq]; ring

/-- Combining average safety `netAvg x ∈ safetyRegion d r (ε / 2)` and consensus closeness
`‖stackMat x - stackAvg x‖ ≤ ε / 10` guarantees `x i ∈ safetyRegion d r ε` for every agent `i`
whenever `0 ≤ ε < 3 / 4` (`appendix.tex:280-288`). -/
theorem safetyRegion_mem_of_netAvg_and_consensus {n d r : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε34 : ε < 3 / 4) {x : Fin n → Matrix (Fin d) (Fin r) ℝ}
    (havg : netAvg x ∈ safetyRegion d r (ε / 2))
    (hcons : ‖stackMat x - stackAvg x‖ ≤ ε / 10) :
    ∀ i : Fin n, x i ∈ safetyRegion d r ε := by
  intro i
  rw [mem_safetyRegion_iff] at havg ⊢
  set xbar := netAvg x; set d_i := x i - xbar
  have hid : (x i)ᵀ * x i - 1 = (xbarᵀ * xbar - 1) + xbarᵀ * d_i + d_iᵀ * xbar + d_iᵀ * d_i := by
    conv_lhs => rw [show x i = d_i + xbar by simp [d_i]]
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
  have hxbar_sp : Matrix.spectralNorm xbar ≤ 1 + ε := by
    linarith [spectralNorm_le_one_add_of_mem_safetyRegion (by linarith)
      (mem_safetyRegion_iff.mpr havg)]
  have hd_le : ‖d_i‖ ≤ ε / 10 := (norm_agent_sub_netAvg_le x i).trans hcons
  have h1 : ‖xbarᵀ * d_i‖ ≤ (1 + ε) * (ε / 10) := by
    calc ‖xbarᵀ * d_i‖ ≤ Matrix.spectralNorm xbarᵀ * ‖d_i‖ :=
          Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _
      _ = Matrix.spectralNorm xbar * ‖d_i‖ := by rw [Matrix.spectralNorm_transpose]
      _ ≤ (1 + ε) * (ε / 10) := mul_le_mul hxbar_sp hd_le (norm_nonneg _) (by linarith)
  have h2 : ‖d_iᵀ * xbar‖ ≤ (1 + ε) * (ε / 10) := by
    rw [← Matrix.frobenius_norm_transpose (d_iᵀ * xbar), Matrix.transpose_mul,
      Matrix.transpose_transpose]; exact h1
  have h3 : ‖d_iᵀ * d_i‖ ≤ (ε / 10) ^ 2 :=
    (frob_norm_transpose_mul_self_le d_i).trans (pow_le_pow_left₀ (norm_nonneg _) hd_le 2)
  have htri : ‖(xbarᵀ * xbar - 1) + xbarᵀ * d_i + d_iᵀ * xbar + d_iᵀ * d_i‖ ≤
      ‖xbarᵀ * xbar - 1‖ + ‖xbarᵀ * d_i‖ + ‖d_iᵀ * xbar‖ + ‖d_iᵀ * d_i‖ := by
    linarith [norm_add_le ((xbarᵀ * xbar - 1) + xbarᵀ * d_i + d_iᵀ * xbar) (d_iᵀ * d_i),
      norm_add_le ((xbarᵀ * xbar - 1) + xbarᵀ * d_i) (d_iᵀ * xbar),
      norm_add_le (xbarᵀ * xbar - 1) (xbarᵀ * d_i)]
  rw [hid]; nlinarith

/-- Uniform norm bound on the landing field `‖landingField lam g x‖ ≤ G + lam * ε * (1 + ε)` for
`x ∈ safetyRegion d r ε` (`ε < 1`, `0 ≤ lam`, `‖relGrad g x‖ ≤ G`). -/
theorem norm_landingField_le_of_mem_safetyRegion {d r : ℕ} {G ε lam : ℝ}
    (hε1 : ε < 1) (hlam : 0 ≤ lam)
    {g : Matrix (Fin d) (Fin r) ℝ → ℝ} {x : Matrix (Fin d) (Fin r) ℝ}
    (hx : x ∈ safetyRegion d r ε) (hg : ‖relGrad g x‖ ≤ G) :
    ‖landingField lam g x‖ ≤ G + lam * ε * (1 + ε) := by
  have hε0 : 0 ≤ ε := nonneg_of_mem_safetyRegion hx
  have hp : ‖quarticPenaltyGrad x‖ ≤ (1 + ε) * ε := by
    rw [quarticPenaltyGrad_def]
    exact (mul_frobenius_norm_le_one_add_of_mem_safetyRegion hε1 hx (xᵀ * x - 1)).trans
      (mul_le_mul_of_nonneg_left (mem_safetyRegion_iff.mp hx) (by linarith))
  rw [landingField_def]
  calc ‖relGrad g x + lam • quarticPenaltyGrad x‖
      ≤ ‖relGrad g x‖ + ‖lam • quarticPenaltyGrad x‖ := norm_add_le _ _
    _ = ‖relGrad g x‖ + lam * ‖quarticPenaltyGrad x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hlam]
    _ ≤ G + lam * ((1 + ε) * ε) := add_le_add hg (mul_le_mul_of_nonneg_left hp hlam)
    _ = G + lam * ε * (1 + ε) := by ring

/-- Stacked Frobenius norm bound on local landing fields over `safetyRegion d r ε`. -/
theorem norm_stackMat_landingField_le_of_mem_safetyRegion {n d r : ℕ} {G ε lam : ℝ}
    (hG : 0 ≤ G) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hlam : 0 ≤ lam)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) {x : Fin n → Matrix (Fin d) (Fin r) ℝ}
    (hx : ∀ i : Fin n, x i ∈ safetyRegion d r ε)
    (hf : ∀ i : Fin n, ‖relGrad (f i) (x i)‖ ≤ G) :
    ‖stackMat (fun i ↦ landingField lam (f i) (x i))‖ ≤
      Real.sqrt n * (G + lam * ε * (1 + ε)) := by
  have hB0 : 0 ≤ G + lam * ε * (1 + ε) := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [frobenius_norm_sq_stackMat, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ i : Fin n, ‖landingField lam (f i) (x i)‖ ^ 2
      ≤ ∑ _ : Fin n, (G + lam * ε * (1 + ε)) ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _)
          (norm_landingField_le_of_mem_safetyRegion hε1 hlam (hx i) (hf i)) 2
    _ = (n : ℝ) * (G + lam * ε * (1 + ε)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Squared norm bound `‖landingField lam (globalObj f) x‖ ^ 2 ≤ G ^ 2 + lam ^ 2 * (1 + ε) *`
`ε ^ 2` for `x ∈ safetyRegion d r (ε / 2)` (`appendix.tex:417`). -/
theorem norm_landingField_sq_le_of_mem_safetyRegion_half {n d r : ℕ} {L G ε : ℝ} (lam : ℝ)
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (hε1 : ε < 1) {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r (ε / 2)) :
    ‖landingField lam (globalObj f) x‖ ^ 2 ≤ G ^ 2 + lam ^ 2 * (1 + ε) * ε ^ 2 := by
  have hε0 : 0 ≤ ε := by linarith [nonneg_of_mem_safetyRegion hx]
  have hrel : ‖relGrad (globalObj f) x‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_relGrad_globalObj_le hsm (safetyRegion_mono (by linarith) hx)) 2
  have hp_norm : ‖quarticPenaltyGrad x‖ ≤ Real.sqrt (1 + ε / 2) * ‖xᵀ * x - 1‖ := by
    rw [quarticPenaltyGrad_def]
    exact mul_frobenius_norm_le_sqrt_of_mem_safetyRegion (by linarith) hx (xᵀ * x - 1)
  have hp_sq : ‖quarticPenaltyGrad x‖ ^ 2 ≤ (1 + ε) * ε ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hp_norm 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (mem_safetyRegion_iff.mp hx) 2
    nlinarith [sq_nonneg ε]
  rw [norm_landingField_sq]; nlinarith [sq_nonneg lam]

/-! ### 2. Safe Step Size and Coupled Inductive Invariant -/

/-- Positivity of `safeStepSize n σW G lam ε Lp` under standard network and regularity bounds. -/
theorem safeStepSize_pos {n : ℕ} (hn : 0 < n) {σW G lam ε Lp : ℝ}
    (hσ1 : σW < 1) (hG : 0 ≤ G) (hlam : 0 < lam)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hLp : 0 < Lp) :
    0 < safeStepSize n σW G lam ε Lp := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h1σ : 0 < 1 - σW := sub_pos.mpr hσ1
  have hB : 0 < G + lam * ε * (1 + ε) := by positivity
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hden4 : 0 < G ^ 2 + lam ^ 2 * (1 + ε) * ε ^ 2 + ε ^ 4 * lam ^ 2 / 16 := by positivity
  rw [safeStepSize_def]
  exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))

/-- Coupled single-step safety invariant for DRFGT (`prop:safe_dist`), simultaneously tracking the
average distance to Stiefel, primal consensus error, tracking consensus error, and average
gradient-tracking conservation. -/
structure SafeStepInvariant {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (G lam ε α : ℝ)
    (st : DRFGTState n d r) : Prop where
  /-- Average iterate stays inside `safetyRegion d r (ε / 2)`. -/
  avg_x_mem : netAvg st.x ∈ safetyRegion d r (ε / 2)
  /-- Primal consensus residual satisfies the coupled step-size-scaled bound. -/
  consensus_x_le :
    ‖stackMat st.x - stackAvg st.x‖ ≤
      2 * Real.sqrt n * α * (G + lam * ε * (1 + ε)) /
        (1 - mixingSecondSingularValue W) ^ 2
  /-- Tracking consensus residual satisfies the network-gap bound. -/
  consensus_y_le :
    ‖stackMat st.y - stackAvg st.y‖ ≤
      2 * Real.sqrt n * (G + lam * ε * (1 + ε)) / (1 - mixingSecondSingularValue W)
  /-- Average tracking variable equals the average local landing field. -/
  avg_y_eq : netAvg st.y = netAvg (fun i ↦ landingField lam (f i) (st.x i))

/-- Unfolding equivalence for `SafeStepInvariant`. -/
theorem safeStepInvariant_iff {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (G lam ε α : ℝ) (st : DRFGTState n d r) :
    SafeStepInvariant W f G lam ε α st ↔
      netAvg st.x ∈ safetyRegion d r (ε / 2) ∧
      ‖stackMat st.x - stackAvg st.x‖ ≤
        2 * Real.sqrt n * α * (G + lam * ε * (1 + ε)) /
          (1 - mixingSecondSingularValue W) ^ 2 ∧
      ‖stackMat st.y - stackAvg st.y‖ ≤
        2 * Real.sqrt n * (G + lam * ε * (1 + ε)) / (1 - mixingSecondSingularValue W) ∧
      netAvg st.y = netAvg (fun i ↦ landingField lam (f i) (st.x i)) :=
  ⟨fun h ↦ ⟨h.avg_x_mem, h.consensus_x_le, h.consensus_y_le, h.avg_y_eq⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

private lemma consensus_le_of_step_bound {n d r : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {G lam ε α Lp : ℝ} {x : Fin n → Matrix (Fin d) (Fin r) ℝ}
    (hx_cons : ‖stackMat x - stackAvg x‖ ≤
      2 * Real.sqrt n * α * (G + lam * ε * (1 + ε)) /
        (1 - mixingSecondSingularValue W) ^ 2)
    (hσ1 : mixingSecondSingularValue W < 1) (hG : 0 ≤ G) (hlam : 0 < lam) (hε : 0 < ε)
    (hα : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε Lp) :
    ‖stackMat x - stackAvg x‖ ≤ ε / 10 := by
  set σW := mixingSecondSingularValue W
  have h1σ : 0 < 1 - σW := sub_pos.mpr hσ1
  have hB : 0 < G + lam * ε * (1 + ε) := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : stackMat x - stackAvg x = 0 := by ext ⟨i, _⟩ _; exact Fin.elim0 i
    rw [hzero, norm_zero]; linarith
  · have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hα1 : α ≤ (1 - σW) ^ 2 * ε / (20 * Real.sqrt n * (G + lam * ε * (1 + ε))) := by
      rw [safeStepSize_def] at hα; exact hα.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hmul : 20 * Real.sqrt n * (G + lam * ε * (1 + ε)) * α ≤ (1 - σW) ^ 2 * ε := by
      have hden : 0 < 20 * Real.sqrt n * (G + lam * ε * (1 + ε)) := by positivity
      linarith [(le_div_iff₀ hden).mp hα1]
    have hbound : 2 * Real.sqrt n * α * (G + lam * ε * (1 + ε)) / (1 - σW) ^ 2 ≤ ε / 10 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos h1σ) (by positivity)]; linarith
    exact hx_cons.trans hbound

/-- From `SafeStepInvariant` and `α ≤ safeStepSize ...`, the primal consensus error satisfies
`‖stackMat st.x - stackAvg st.x‖ ≤ ε / 10`. -/
theorem SafeStepInvariant.consensus_le {n d r : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} {G lam ε α Lp : ℝ} {st : DRFGTState n d r}
    (hinv : SafeStepInvariant W f G lam ε α st)
    (hσ1 : mixingSecondSingularValue W < 1) (hG : 0 ≤ G) (hlam : 0 < lam) (hε : 0 < ε)
    (hα : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε Lp) :
    ‖stackMat st.x - stackAvg st.x‖ ≤ ε / 10 :=
  consensus_le_of_step_bound hinv.consensus_x_le hσ1 hG hlam hε hα

/-- Every local iterate `st.x i` lies in `safetyRegion d r ε` under `SafeStepInvariant` and a
safe step size. -/
theorem SafeStepInvariant.agent_mem_safetyRegion {n d r : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} {G lam ε α Lp : ℝ} {st : DRFGTState n d r}
    (hinv : SafeStepInvariant W f G lam ε α st)
    (hσ1 : mixingSecondSingularValue W < 1) (hG : 0 ≤ G) (hlam : 0 < lam)
    (hε0 : 0 < ε) (hε34 : ε < 3 / 4)
    (hα : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε Lp) :
    ∀ i : Fin n, st.x i ∈ safetyRegion d r ε :=
  safetyRegion_mem_of_netAvg_and_consensus hε0.le hε34 hinv.avg_x_mem
    (hinv.consensus_le hσ1 hG hlam hε0 hα)

/-- Single-step preservation of `SafeStepInvariant` under `0 < α ≤ safeStepSize ...`
(`prop:safe_dist`, `appendix.tex:273-452`). -/
theorem SafeStepInvariant.step {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hε0 : 0 < ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam) (hα0 : 0 < α)
    (hα : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    {st : DRFGTState n d r} (hinv : SafeStepInvariant W f G lam ε α st) :
    SafeStepInvariant W f G lam ε α (drfgtStep W α lam f st) := by
  set σW := mixingSecondSingularValue W; set Lp := combinedLip L γ lam ε f
  set st' := drfgtStep W α lam f st
  have hn : 0 < n := hn_pos_of_isConnectedMixingNetwork hnet
  obtain ⟨_, _, hW, _, hσ1⟩ := (isConnectedMixingNetwork_def G_net W).mp hnet
  have h1σ : 0 < 1 - σW := sub_pos.mpr hσ1
  have hG0 : 0 ≤ G := ((hasSmoothLocalObjectives_def L G ε f).mp hsm).2.1
  have hrel_bd := ((hasSmoothLocalObjectives_def L G ε f).mp hsm).2.2.2.2
  have hLp_pos : 0 < Lp := combinedLip_pos γ lam hsm
  have hB_pos : 0 < G + lam * ε * (1 + ε) := by positivity
  have hx_all : ∀ i : Fin n, st.x i ∈ safetyRegion d r ε :=
    hinv.agent_mem_safetyRegion hσ1 hG0 hlam hε0 hε34 hα
  have hx_avg_eps : netAvg st.x ∈ safetyRegion d r ε :=
    safetyRegion_mono (by linarith) hinv.avg_x_mem
  have havg_y' : netAvg st'.y = netAvg (fun i ↦ landingField lam (f i) (st'.x i)) :=
    netAvg_drfgtStep_y hW α lam f hinv.avg_y_eq
  have hx'_cons :
      ‖stackMat st'.x - stackAvg st'.x‖ ≤
        2 * Real.sqrt n * α * (G + lam * ε * (1 + ε)) / (1 - σW) ^ 2 := by
    have h1 : ‖stackedMix d W * (stackMat st.x - stackAvg st.x)‖ ≤
        σW * (2 * Real.sqrt n * α * (G + lam * ε * (1 + ε)) / (1 - σW) ^ 2) :=
      (norm_stackedMix_mul_sub_stackAvg_le hnet st.x).trans
        (mul_le_mul_of_nonneg_left hinv.consensus_x_le (mixingSecondSingularValue_nonneg W))
    have h2 : ‖α • (stackMat st.y - stackAvg st.y)‖ ≤
        α * (2 * Real.sqrt n * (G + lam * ε * (1 + ε)) / (1 - σW)) := by
      rw [norm_smul, Real.norm_of_nonneg hα0.le]
      exact mul_le_mul_of_nonneg_left hinv.consensus_y_le hα0.le
    have htri : ‖stackMat st'.x - stackAvg st'.x‖ ≤
        ‖stackedMix d W * (stackMat st.x - stackAvg st.x)‖ +
          ‖α • (stackMat st.y - stackAvg st.y)‖ := by
      rw [stackMat_sub_stackAvg_drfgtStep_x hW α lam f st]; exact norm_sub_le _ _
    have hid : σW * (2 * Real.sqrt n * α * (G + lam * ε * (1 + ε)) / (1 - σW) ^ 2) +
        α * (2 * Real.sqrt n * (G + lam * ε * (1 + ε)) / (1 - σW)) =
        2 * Real.sqrt n * α * (G + lam * ε * (1 + ε)) / (1 - σW) ^ 2 := by
      field_simp [h1σ.ne']; ring
    linarith
  have hx'_avg : netAvg st'.x ∈ safetyRegion d r (ε / 2) := by
    rw [mem_safetyRegion_iff]
    set xbar := netAvg st.x; set ybar := netAvg st.y
    set Lam := landingField lam (globalObj f) xbar; set D := ybar - Lam
    set Δ := xbarᵀ * xbar - 1
    have hD_le : ‖D‖ ≤ lam * ε ^ 2 / 8 := by
      have hlip := norm_netAvg_sub_landingField_netAvg_le γ hsm hε0.le (by linarith) hn
        hx_all hx_avg_eps hinv.avg_y_eq
      have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
      have hstep1 := hlip.trans (mul_le_mul_of_nonneg_left hinv.consensus_x_le (by positivity))
      have hα2 : α ≤ lam * ε ^ 2 * (1 - σW) ^ 2 / (16 * Lp * (G + lam * ε * (1 + ε))) := by
        rw [safeStepSize_def] at hα; exact hα.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hmul2 : 16 * Lp * (G + lam * ε * (1 + ε)) * α ≤ lam * ε ^ 2 * (1 - σW) ^ 2 := by
        linarith [(le_div_iff₀ (show 0 < 16 * Lp * (G + lam * ε * (1 + ε)) by positivity)).mp hα2]
      have hstep2 : Lp / Real.sqrt n *
          (2 * Real.sqrt n * α * (G + lam * ε * (1 + ε)) / (1 - σW) ^ 2) =
          2 * Lp * (G + lam * ε * (1 + ε)) * α / (1 - σW) ^ 2 := by
        field_simp [hsqrt_ne, h1σ.ne']
      rw [hstep2] at hstep1
      exact hstep1.trans (by rw [div_le_div_iff₀ (sq_pos_of_pos h1σ) (by positivity)]; linarith)
    have hD_sq : ‖D‖ ^ 2 ≤ ε ^ 4 * lam ^ 2 / 16 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg D) hD_le 2
      have : 0 ≤ lam ^ 2 * ε ^ 4 := by positivity
      linarith
    have hLam_sq : ‖Lam‖ ^ 2 ≤ G ^ 2 + lam ^ 2 * (1 + ε) * ε ^ 2 :=
      norm_landingField_sq_le_of_mem_safetyRegion_half lam hsm (by linarith) hinv.avg_x_mem
    have hΔ_id : (netAvg st'.x)ᵀ * netAvg st'.x - 1 =
        (1 - 2 * α * lam) • Δ - (2 * α * lam) • (Δ * Δ) -
          α • (xbarᵀ * D + Dᵀ * xbar) + (α ^ 2) • ((Lam + D)ᵀ * (Lam + D)) := by
      have hx'_eq : netAvg st'.x = xbar - α • (Lam + D) := by
        rw [netAvg_drfgtStep_x hW α lam f st]; simp only [xbar, D, add_sub_cancel]; rfl
      have hrel_orth : xbarᵀ * relGrad (globalObj f) xbar +
          (relGrad (globalObj f) xbar)ᵀ * xbar = 0 := by
        rw [relGrad_def]; set K := (gradient (globalObj f) xbar * xbarᵀ).skewPart
        have hK : Kᵀ = -K := Matrix.transpose_skewPart _
        rw [Matrix.transpose_mul, hK, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
          add_neg_cancel]
      have hΔ_sym : Δᵀ = Δ := by simp [Δ, Matrix.transpose_sub, Matrix.transpose_mul]
      have hxt_x : xbarᵀ * xbar = 1 + Δ := by simp [Δ]
      have hpen1 : xbarᵀ * (xbar * Δ) = Δ + Δ * Δ := by
        rw [← Matrix.mul_assoc, hxt_x, Matrix.add_mul, Matrix.one_mul]
      have hpen2 : (xbar * Δ)ᵀ * xbar = Δ + Δ * Δ := by
        rw [Matrix.transpose_mul, hΔ_sym, Matrix.mul_assoc, hxt_x, Matrix.mul_add, Matrix.mul_one]
      have hLam_cross : xbarᵀ * Lam + Lamᵀ * xbar = (2 * lam) • (Δ + Δ * Δ) := by
        have hL : Lam = relGrad (globalObj f) xbar + lam • (xbar * Δ) := by
          simp only [Lam, landingField_def, quarticPenaltyGrad_def, Δ]
        rw [hL, Matrix.mul_add, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.transpose_smul, Matrix.smul_mul, hpen1, hpen2]
        ext a b; have h0 := congr_fun (congr_fun hrel_orth a) b
        simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul] at h0 ⊢
        linarith
      rw [hx'_eq, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul]
      have hcross : xbarᵀ * (Lam + D) + (Lam + D)ᵀ * xbar =
          (2 * lam) • (Δ + Δ * Δ) + (xbarᵀ * D + Dᵀ * xbar) := by
        rw [Matrix.mul_add, Matrix.transpose_add, Matrix.add_mul]
        ext a b; have hL := congr_fun (congr_fun hLam_cross a) b
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hL ⊢; linarith
      ext a b
      have hc := congr_fun (congr_fun hcross a) b
      have hΔab : Δ a b = (xbarᵀ * xbar) a b - if a = b then 1 else 0 := by
        simp [Δ, Matrix.one_apply]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at hc ⊢
      rw [show α * α = α ^ 2 from (sq α).symm]
      have hαc : α * ((xbarᵀ * (Lam + D)) a b + ((Lam + D)ᵀ * xbar) a b) =
          2 * α * lam * Δ a b + 2 * α * lam * (Δ * Δ) a b +
            α * ((xbarᵀ * D) a b + (Dᵀ * xbar) a b) := by linear_combination α * hc
      linarith [hΔab, hαc]
    have hα3 : α ≤ 1 / (2 * lam) := by
      rw [safeStepSize_def] at hα; exact hα.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h12αlam : 0 ≤ 1 - 2 * α * lam := by
      linarith [(le_div_iff₀ (show 0 < 2 * lam by positivity)).mp hα3]
    have hΔ_le : ‖Δ‖ ≤ ε / 2 := mem_safetyRegion_iff.mp hinv.avg_x_mem
    have hxbar_sp : Matrix.spectralNorm xbar ≤ 2 := by
      linarith [spectralNorm_le_one_add_of_mem_safetyRegion (by linarith) hinv.avg_x_mem]
    have hcross_D : ‖xbarᵀ * D + Dᵀ * xbar‖ ≤ 4 * ‖D‖ := by
      have ha : ‖xbarᵀ * D‖ ≤ 2 * ‖D‖ := by
        calc ‖xbarᵀ * D‖ ≤ Matrix.spectralNorm xbarᵀ * ‖D‖ :=
              Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _
          _ = Matrix.spectralNorm xbar * ‖D‖ := by rw [Matrix.spectralNorm_transpose]
          _ ≤ 2 * ‖D‖ := mul_le_mul_of_nonneg_right hxbar_sp (norm_nonneg D)
      have hb : ‖Dᵀ * xbar‖ ≤ 2 * ‖D‖ := by
        rw [← Matrix.frobenius_norm_transpose (Dᵀ * xbar), Matrix.transpose_mul,
          Matrix.transpose_transpose]; exact ha
      linarith [norm_add_le (xbarᵀ * D) (Dᵀ * xbar)]
    have hsq_LD : ‖(Lam + D)ᵀ * (Lam + D)‖ ≤ 2 * (‖Lam‖ ^ 2 + ‖D‖ ^ 2) :=
      (frob_norm_transpose_mul_self_le (Lam + D)).trans
        ((norm_add_sq_le_two_mul_sq_add Lam D).trans_eq (by ring))
    have htri1 : ‖(1 - 2 * α * lam) • Δ‖ ≤ (1 - 2 * α * lam) * (ε / 2) := by
      rw [norm_smul, Real.norm_of_nonneg h12αlam]; exact mul_le_mul_of_nonneg_left hΔ_le h12αlam
    have htri2 : ‖(2 * α * lam) • (Δ * Δ)‖ ≤ 2 * α * lam * (ε ^ 2 / 4) := by
      have hΔ2 : ‖Δ * Δ‖ ≤ (ε / 2) ^ 2 :=
        (frob_norm_mul_le Δ Δ).trans
          (by rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hΔ_le 2)
      calc ‖(2 * α * lam) • (Δ * Δ)‖ = (2 * α * lam) * ‖Δ * Δ‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ (2 * α * lam) * (ε / 2) ^ 2 := mul_le_mul_of_nonneg_left hΔ2 (by positivity)
        _ = 2 * α * lam * (ε ^ 2 / 4) := by ring
    have htri3 : ‖α • (xbarᵀ * D + Dᵀ * xbar)‖ ≤ 4 * α * (lam * ε ^ 2 / 8) := by
      rw [norm_smul, Real.norm_of_nonneg hα0.le]
      linarith [mul_le_mul_of_nonneg_left (hcross_D.trans (mul_le_mul_of_nonneg_left hD_le
        (by norm_num))) hα0.le]
    have htri4 : ‖(α ^ 2) • ((Lam + D)ᵀ * (Lam + D))‖ ≤
        2 * α ^ 2 * (G ^ 2 + lam ^ 2 * (1 + ε) * ε ^ 2 + ε ^ 4 * lam ^ 2 / 16) := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg α)]
      have h1 : ‖(Lam + D)ᵀ * (Lam + D)‖ ≤
          2 * (G ^ 2 + lam ^ 2 * (1 + ε) * ε ^ 2 + ε ^ 4 * lam ^ 2 / 16) := by linarith
      exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg α)).trans_eq (by ring)
    have hnorm_sum : ‖(netAvg st'.x)ᵀ * netAvg st'.x - 1‖ ≤
        (1 - 2 * α * lam) * (ε / 2) + 2 * α * lam * (ε ^ 2 / 4) + 4 * α * (lam * ε ^ 2 / 8) +
          2 * α ^ 2 * (G ^ 2 + lam ^ 2 * (1 + ε) * ε ^ 2 + ε ^ 4 * lam ^ 2 / 16) := by
      rw [hΔ_id]
      linarith [norm_add_le
          ((1 - 2 * α * lam) • Δ - (2 * α * lam) • (Δ * Δ) - α • (xbarᵀ * D + Dᵀ * xbar))
          ((α ^ 2) • ((Lam + D)ᵀ * (Lam + D))),
        norm_sub_le ((1 - 2 * α * lam) • Δ - (2 * α * lam) • (Δ * Δ))
          (α • (xbarᵀ * D + Dᵀ * xbar)),
        norm_sub_le ((1 - 2 * α * lam) • Δ) ((2 * α * lam) • (Δ * Δ))]
    have hα4 : α ≤ lam * ε * (1 - ε) /
        (2 * (G ^ 2 + lam ^ 2 * (1 + ε) * ε ^ 2 + ε ^ 4 * lam ^ 2 / 16)) := by
      rw [safeStepSize_def] at hα; exact hα.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmul4 : 2 * α * (G ^ 2 + lam ^ 2 * (1 + ε) * ε ^ 2 + ε ^ 4 * lam ^ 2 / 16) ≤
        lam * ε * (1 - ε) := by
      linarith [(le_div_iff₀ (show 0 < 2 * (G ^ 2 + lam ^ 2 * (1 + ε) * ε ^ 2 +
        ε ^ 4 * lam ^ 2 / 16) by positivity)).mp hα4]
    have hquad : 2 * α ^ 2 * (G ^ 2 + lam ^ 2 * (1 + ε) * ε ^ 2 + ε ^ 4 * lam ^ 2 / 16) ≤
        α * (lam * ε * (1 - ε)) := by nlinarith [mul_le_mul_of_nonneg_left hmul4 hα0.le]
    linarith
  have hx'_all : ∀ i : Fin n, st'.x i ∈ safetyRegion d r ε :=
    safetyRegion_mem_of_netAvg_and_consensus hε0.le hε34 hx'_avg
      (consensus_le_of_step_bound hx'_cons hσ1 hG0 hlam hε0 hα)
  have hy'_cons :
      ‖stackMat st'.y - stackAvg st'.y‖ ≤
        2 * Real.sqrt n * (G + lam * ε * (1 + ε)) / (1 - σW) := by
    set dLam : Fin n → Matrix (Fin d) (Fin r) ℝ := fun i ↦
      landingField lam (f i) (st'.x i) - landingField lam (f i) (st.x i)
    have hsplit := stackMat_sub_stackAvg_drfgtStep_y hW α lam f st; dsimp only at hsplit
    have hL1 := norm_stackMat_landingField_le_of_mem_safetyRegion hG0 hε0.le (by linarith) hlam.le
      f hx'_all (fun i ↦ hrel_bd i (st'.x i) (hx'_all i))
    have hL0 := norm_stackMat_landingField_le_of_mem_safetyRegion hG0 hε0.le (by linarith) hlam.le
      f hx_all (fun i ↦ hrel_bd i (st.x i) (hx_all i))
    have hdLam_le :
        ‖stackMat dLam - stackAvg dLam‖ ≤ 2 * Real.sqrt n * (G + lam * ε * (1 + ε)) := by
      have hd_eq : stackMat dLam = stackMat (fun i ↦ landingField lam (f i) (st'.x i)) -
          stackMat (fun i ↦ landingField lam (f i) (st.x i)) := by rw [← stackMat_sub]; rfl
      have htri_d : ‖stackMat dLam‖ ≤ ‖stackMat (fun i ↦ landingField lam (f i) (st'.x i))‖ +
          ‖stackMat (fun i ↦ landingField lam (f i) (st.x i))‖ := by
        rw [hd_eq]; exact norm_sub_le _ _
      linarith [norm_stackMat_sub_stackAvg_le dLam]
    have hmix_y : ‖stackedMix d W * (stackMat st.y - stackAvg st.y)‖ ≤
        σW * (2 * Real.sqrt n * (G + lam * ε * (1 + ε)) / (1 - σW)) :=
      (norm_stackedMix_mul_sub_stackAvg_le hnet st.y).trans
        (mul_le_mul_of_nonneg_left hinv.consensus_y_le (mixingSecondSingularValue_nonneg W))
    have htri : ‖stackMat st'.y - stackAvg st'.y‖ ≤
        ‖stackedMix d W * (stackMat st.y - stackAvg st.y)‖ + ‖stackMat dLam - stackAvg dLam‖ := by
      rw [hsplit]; exact norm_add_le _ _
    have hid : σW * (2 * Real.sqrt n * (G + lam * ε * (1 + ε)) / (1 - σW)) +
        2 * Real.sqrt n * (G + lam * ε * (1 + ε)) =
        2 * Real.sqrt n * (G + lam * ε * (1 + ε)) / (1 - σW) := by field_simp [h1σ.ne']; ring
    linarith
  exact ⟨hx'_avg, hx'_cons, hy'_cons, havg_y'⟩

/-- All-iteration preservation of `SafeStepInvariant` along `drfgtIter` starting from
`x₀ ∈ safetyRegion d r (ε / 2)` (`prop:safe_dist`). -/
theorem safeStepInvariant_drfgtIter {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hε0 : 0 < ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam) (hα0 : 0 < α)
    (hα : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    {x₀ : Matrix (Fin d) (Fin r) ℝ} (hx₀ : x₀ ∈ safetyRegion d r (ε / 2)) (k : ℕ) :
    SafeStepInvariant W f G lam ε α (drfgtIter W α lam f x₀ k) := by
  induction k with
  | zero =>
    have hn : 0 < n := hn_pos_of_isConnectedMixingNetwork hnet
    obtain ⟨_, _, hW, _, hσ1⟩ := (isConnectedMixingNetwork_def G_net W).mp hnet
    have h1σ : 0 < 1 - mixingSecondSingularValue W := sub_pos.mpr hσ1
    have hσ0 : 0 ≤ mixingSecondSingularValue W := mixingSecondSingularValue_nonneg W
    have hG0 : 0 ≤ G := ((hasSmoothLocalObjectives_def L G ε f).mp hsm).2.1
    have hrel_bd := ((hasSmoothLocalObjectives_def L G ε f).mp hsm).2.2.2.2
    have hB0 : 0 ≤ G + lam * ε * (1 + ε) := by positivity
    have hx₀_eps : x₀ ∈ safetyRegion d r ε := safetyRegion_mono (by linarith) hx₀
    have hx0_fun : (drfgtIter W α lam f x₀ 0).x = fun _ ↦ x₀ := by ext i a b; simp
    have hy0_fun : (drfgtIter W α lam f x₀ 0).y = fun i ↦ landingField lam (f i) x₀ := by
      ext i a b; simp
    have havg_x : netAvg (drfgtIter W α lam f x₀ 0).x ∈ safetyRegion d r (ε / 2) := by
      rwa [hx0_fun, netAvg_const hn x₀]
    have hcons_x : ‖stackMat (drfgtIter W α lam f x₀ 0).x -
          stackAvg (drfgtIter W α lam f x₀ 0).x‖ ≤
        2 * Real.sqrt n * α * (G + lam * ε * (1 + ε)) /
          (1 - mixingSecondSingularValue W) ^ 2 := by
      rw [show stackMat (drfgtIter W α lam f x₀ 0).x - stackAvg (drfgtIter W α lam f x₀ 0).x = 0
        by rw [hx0_fun, stackAvg_def, netAvg_const hn x₀, sub_self], norm_zero]; positivity
    have hcons_y : ‖stackMat (drfgtIter W α lam f x₀ 0).y -
          stackAvg (drfgtIter W α lam f x₀ 0).y‖ ≤
        2 * Real.sqrt n * (G + lam * ε * (1 + ε)) / (1 - mixingSecondSingularValue W) := by
      have hy_le : ‖stackMat (drfgtIter W α lam f x₀ 0).y‖ ≤
          Real.sqrt n * (G + lam * ε * (1 + ε)) := by
        rw [hy0_fun]
        exact norm_stackMat_landingField_le_of_mem_safetyRegion hG0 hε0.le (by linarith) hlam.le
          f (fun _ ↦ hx₀_eps) (fun i ↦ hrel_bd i x₀ hx₀_eps)
      have h1 := (norm_stackMat_sub_stackAvg_le (drfgtIter W α lam f x₀ 0).y).trans hy_le
      have h2 : Real.sqrt n * (G + lam * ε * (1 + ε)) ≤
          2 * Real.sqrt n * (G + lam * ε * (1 + ε)) / (1 - mixingSecondSingularValue W) := by
        rw [le_div_iff₀ h1σ]
        nlinarith [mul_le_mul_of_nonneg_left
          (show 1 - mixingSecondSingularValue W ≤ 2 by linarith)
          (show 0 ≤ Real.sqrt n * (G + lam * ε * (1 + ε)) by positivity)]
      exact h1.trans h2
    exact ⟨havg_x, hcons_x, hcons_y, netAvg_drfgtIter_y hW α lam f x₀ 0⟩
  | succ k ih => rw [drfgtIter_succ]; exact ih.step hnet hsm hε0 hε34 hlam hα0 hα

/-- All-iteration trajectory safety for `drfgtIter` (`prop:safe_dist`): for every `k : ℕ`, the
network average remains in `safetyRegion d r (ε / 2)`, consensus error is at most `ε / 10`, and
every agent iterate remains in `safetyRegion d r ε`. -/
theorem drfgtIter_safe_all {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hε0 : 0 < ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam) (hα0 : 0 < α)
    (hα : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    {x₀ : Matrix (Fin d) (Fin r) ℝ} (hx₀ : x₀ ∈ safetyRegion d r (ε / 2)) (k : ℕ) :
    netAvg (drfgtIter W α lam f x₀ k).x ∈ safetyRegion d r (ε / 2) ∧
      ‖stackMat (drfgtIter W α lam f x₀ k).x - stackAvg (drfgtIter W α lam f x₀ k).x‖ ≤
        ε / 10 ∧
      ∀ i : Fin n, (drfgtIter W α lam f x₀ k).x i ∈ safetyRegion d r ε := by
  have hinv := safeStepInvariant_drfgtIter hnet hsm hε0 hε34 hlam hα0 hα hx₀ k
  have hσ1 : mixingSecondSingularValue W < 1 :=
    ((isConnectedMixingNetwork_def G_net W).mp hnet).2.2.2.2
  have hG0 : 0 ≤ G := ((hasSmoothLocalObjectives_def L G ε f).mp hsm).2.1
  exact ⟨hinv.avg_x_mem, hinv.consensus_le hσ1 hG0 hlam hε0 hα,
    hinv.agent_mem_safetyRegion hσ1 hG0 hlam hε0 hε34 hα⟩

/-- Shifted all-iteration trajectory safety for literal Algorithm 1 (`drfgtWarmIter`) at every
step `k + 1` (`prop:safe_dist`). -/
theorem drfgtWarmIter_safe_all {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hε0 : 0 < ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam) (hα0 : 0 < α)
    (hα : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    {x₀ : Matrix (Fin d) (Fin r) ℝ} (hx₀ : x₀ ∈ safetyRegion d r (ε / 2)) (k : ℕ) :
    netAvg (drfgtWarmIter W α lam f x₀ (k + 1)).x ∈ safetyRegion d r (ε / 2) ∧
      ‖stackMat (drfgtWarmIter W α lam f x₀ (k + 1)).x -
          stackAvg (drfgtWarmIter W α lam f x₀ (k + 1)).x‖ ≤ ε / 10 ∧
      ∀ i : Fin n, (drfgtWarmIter W α lam f x₀ (k + 1)).x i ∈ safetyRegion d r ε := by
  have hW : W ∈ doublyStochastic ℝ (Fin n) :=
    ((isConnectedMixingNetwork_def G_net W).mp hnet).2.2.1
  have heq : (drfgtWarmIter W α lam f x₀ (k + 1)).x = (drfgtIter W α lam f x₀ k).x := by
    rw [← DRFGTWarmState.toState_x, drfgtWarmIter_succ_toState_eq_drfgtIter hW]
  simpa only [heq] using drfgtIter_safe_all hnet hsm hε0 hε34 hlam hα0 hα hx₀ k

/-! ### 3. Tracking Consensus Bounds -/

/-- Pre-decomposition tracking consensus bound `\eqref{eq:y_consensus_bound_w_yk1}` (`lem:bound_y`
and `lem:bound_y_PL`), keeping `‖stackMat st.y‖ ^ 2` unsplit. -/
theorem consensus_y_sq_step_raw_le {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hnet : IsConnectedMixingNetwork G_net W)
    (γ : ℝ) {L G lam ε α : ℝ} {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hsm : HasSmoothLocalObjectives L G ε f) (hε1 : ε < 1) {st : DRFGTState n d r}
    (hx : ∀ i : Fin n, st.x i ∈ safetyRegion d r ε)
    (hx' : ∀ i : Fin n, (drfgtStep W α lam f st).x i ∈ safetyRegion d r ε) :
    ‖stackMat (drfgtStep W α lam f st).y - stackAvg (drfgtStep W α lam f st).y‖ ^ 2 ≤
      (1 + mixingSecondSingularValue W ^ 2) / 2 * ‖stackMat st.y - stackAvg st.y‖ ^ 2 +
        8 * combinedLip L γ lam ε f ^ 2 * mixingRatio (mixingSecondSingularValue W) *
          ‖stackMat st.x - stackAvg st.x‖ ^ 2 +
        2 * combinedLip L γ lam ε f ^ 2 * α ^ 2 * mixingRatio (mixingSecondSingularValue W) *
          ‖stackMat st.y‖ ^ 2 := by
  have hn : 0 < n := hn_pos_of_isConnectedMixingNetwork hnet
  have hε0 : 0 ≤ ε := nonneg_of_mem_safetyRegion (hx ⟨0, hn⟩)
  obtain ⟨_, _, hW, _, hσ1⟩ := (isConnectedMixingNetwork_def G_net W).mp hnet
  have hΘ0 : 0 ≤ mixingRatio (mixingSecondSingularValue W) :=
    (mixingRatio_pos (mixingSecondSingularValue_nonneg W) hσ1).le
  set st' := drfgtStep W α lam f st; set Lp := combinedLip L γ lam ε f
  set σW := mixingSecondSingularValue W
  set dLam : Fin n → Matrix (Fin d) (Fin r) ℝ := fun i ↦
    landingField lam (f i) (st'.x i) - landingField lam (f i) (st.x i)
  have hsplit := stackMat_sub_stackAvg_drfgtStep_y hW α lam f st; dsimp only at hsplit
  have hmix := norm_stackedMix_mul_sub_stackAvg_add_sq_le hnet st.y
    (stackMat dLam - stackAvg dLam)
  rw [← hsplit] at hmix
  have hlip := (isJointLipOnWith_def _ _ _ _).mp
    (landingField_isJointLipOnWith_combinedLip γ lam hsm hε0 hε1)
  have hdLam_sq : ‖stackMat dLam - stackAvg dLam‖ ^ 2 ≤
      Lp ^ 2 * ‖stackMat st'.x - stackMat st.x‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_stackMat_sub_stackAvg_le dLam) 2
    have h2 : ‖stackMat dLam‖ ^ 2 ≤ Lp ^ 2 * ‖stackMat st'.x - stackMat st.x‖ ^ 2 := by
      rw [frobenius_norm_sq_stackMat, ← stackMat_sub, frobenius_norm_sq_stackMat, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [dLam, mul_pow, Pi.sub_apply] using
        pow_le_pow_left₀ (norm_nonneg _) (hlip.2.2 i (st'.x i) (hx' i) (st.x i) (hx i)) 2
    exact h1.trans h2
  have hxdiff : stackMat st'.x - stackMat st.x =
      (stackedMix d W - 1) * (stackMat st.x - stackAvg st.x) - α • stackMat st.y := by
    rw [stackMat_drfgtStep_x, sub_right_comm,
      show stackedMix d W * stackMat st.x - stackMat st.x =
          (stackedMix d W - 1) * stackMat st.x by
        rw [Matrix.sub_mul, Matrix.one_mul],
      stackedMix_sub_one_mul_stackMat hW st.x]
  have hxnorm : ‖stackMat st'.x - stackMat st.x‖ ^ 2 ≤
      8 * ‖stackMat st.x - stackAvg st.x‖ ^ 2 + 2 * α ^ 2 * ‖stackMat st.y‖ ^ 2 := by
    rw [hxdiff]
    have h1 := norm_sub_sq_le_two_mul_sq_add
      ((stackedMix d W - 1) * (stackMat st.x - stackAvg st.x)) (α • stackMat st.y)
    have h2 : 2 * ‖(stackedMix d W - 1) * (stackMat st.x - stackAvg st.x)‖ ^ 2 ≤
        8 * ‖stackMat st.x - stackAvg st.x‖ ^ 2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_stackedMix_sub_one_mul_sub_stackAvg_le hnet
        st.x) 2]
    have h3 : 2 * ‖α • stackMat st.y‖ ^ 2 = 2 * α ^ 2 * ‖stackMat st.y‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    linarith
  have hB_le : mixingRatio σW * ‖stackMat dLam - stackAvg dLam‖ ^ 2 ≤
      8 * Lp ^ 2 * mixingRatio σW * ‖stackMat st.x - stackAvg st.x‖ ^ 2 +
        2 * Lp ^ 2 * α ^ 2 * mixingRatio σW * ‖stackMat st.y‖ ^ 2 := by
    calc mixingRatio σW * ‖stackMat dLam - stackAvg dLam‖ ^ 2
        ≤ mixingRatio σW * (Lp ^ 2 * (8 * ‖stackMat st.x - stackAvg st.x‖ ^ 2 +
            2 * α ^ 2 * ‖stackMat st.y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hdLam_sq.trans (mul_le_mul_of_nonneg_left hxnorm
            (sq_nonneg Lp))) hΘ0
      _ = 8 * Lp ^ 2 * mixingRatio σW * ‖stackMat st.x - stackAvg st.x‖ ^ 2 +
            2 * Lp ^ 2 * α ^ 2 * mixingRatio σW * ‖stackMat st.y‖ ^ 2 := by ring
  linarith

/-- Single-step tracking consensus bound (`lem:bound_y`, `root.tex:487-498`). -/
theorem consensus_y_sq_step_le {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hnet : IsConnectedMixingNetwork G_net W)
    (γ : ℝ) {L G lam ε α : ℝ} {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hsm : HasSmoothLocalObjectives L G ε f) (hε1 : ε < 1) {st : DRFGTState n d r}
    (hx : ∀ i : Fin n, st.x i ∈ safetyRegion d r ε)
    (hx' : ∀ i : Fin n, (drfgtStep W α lam f st).x i ∈ safetyRegion d r ε) :
    ‖stackMat (drfgtStep W α lam f st).y - stackAvg (drfgtStep W α lam f st).y‖ ^ 2 ≤
      ((1 + mixingSecondSingularValue W ^ 2) / 2 +
          4 * combinedLip L γ lam ε f ^ 2 * α ^ 2 * mixingRatio (mixingSecondSingularValue W)) *
        ‖stackMat st.y - stackAvg st.y‖ ^ 2 +
      8 * combinedLip L γ lam ε f ^ 2 * mixingRatio (mixingSecondSingularValue W) *
        ‖stackMat st.x - stackAvg st.x‖ ^ 2 +
      4 * combinedLip L γ lam ε f ^ 2 * α ^ 2 * mixingRatio (mixingSecondSingularValue W) *
        ‖stackAvg st.y‖ ^ 2 := by
  have hraw := consensus_y_sq_step_raw_le hnet γ hsm hε1 hx hx'
  have hΘ0 : 0 ≤ mixingRatio (mixingSecondSingularValue W) :=
    (mixingRatio_pos (mixingSecondSingularValue_nonneg W)
      ((isConnectedMixingNetwork_def G_net W).mp hnet).2.2.2.2).le
  have hy_split : ‖stackMat st.y‖ ^ 2 ≤
      2 * ‖stackMat st.y - stackAvg st.y‖ ^ 2 + 2 * ‖stackAvg st.y‖ ^ 2 := by
    conv_lhs => rw [show stackMat st.y = (stackMat st.y - stackAvg st.y) + stackAvg st.y by abel]
    exact norm_add_sq_le_two_mul_sq_add (stackMat st.y - stackAvg st.y) (stackAvg st.y)
  linarith [mul_le_mul_of_nonneg_left hy_split (show 0 ≤ 2 * combinedLip L γ lam ε f ^ 2 * α ^ 2 *
    mixingRatio (mixingSecondSingularValue W) by positivity)]

/-- Trajectory tracking consensus bound along `drfgtIter` (`lem:bound_y`). -/
theorem drfgtIter_consensus_y_sq_le {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hε0 : 0 < ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam) (hα0 : 0 < α)
    (hα : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    {x₀ : Matrix (Fin d) (Fin r) ℝ} (hx₀ : x₀ ∈ safetyRegion d r (ε / 2)) (k : ℕ) :
    ‖stackMat (drfgtIter W α lam f x₀ (k + 1)).y -
        stackAvg (drfgtIter W α lam f x₀ (k + 1)).y‖ ^ 2 ≤
      ((1 + mixingSecondSingularValue W ^ 2) / 2 +
          4 * combinedLip L γ lam ε f ^ 2 * α ^ 2 * mixingRatio (mixingSecondSingularValue W)) *
        ‖stackMat (drfgtIter W α lam f x₀ k).y - stackAvg (drfgtIter W α lam f x₀ k).y‖ ^ 2 +
      8 * combinedLip L γ lam ε f ^ 2 * mixingRatio (mixingSecondSingularValue W) *
        ‖stackMat (drfgtIter W α lam f x₀ k).x - stackAvg (drfgtIter W α lam f x₀ k).x‖ ^ 2 +
      4 * combinedLip L γ lam ε f ^ 2 * α ^ 2 * mixingRatio (mixingSecondSingularValue W) *
        ‖stackAvg (drfgtIter W α lam f x₀ k).y‖ ^ 2 := by
  have hx := (drfgtIter_safe_all hnet hsm hε0 hε34 hlam hα0 hα hx₀ k).2.2
  have hx' := (drfgtIter_safe_all hnet hsm hε0 hε34 hlam hα0 hα hx₀ (k + 1)).2.2
  rw [drfgtIter_succ] at hx' ⊢; exact consensus_y_sq_step_le hnet γ hsm (by linarith) hx hx'

/-! ### 4. 2D Consensus LTI Stability System (`\label{thm:stable}`, `\eqref{eq:system}`) -/

/-- Entrywise nonnegativity of the 2D consensus LTI state vector `stabilityState Lp st`. -/
theorem stabilityState_nonneg {n d r : ℕ} {Lp : ℝ} (hLp : 0 ≤ Lp)
    (st : DRFGTState n d r) (i : Fin 2) : 0 ≤ stabilityState Lp st i := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, stabilityState_zero]; positivity
  · simp only [Fin.mk_one, Fin.isValue, stabilityState_one]; positivity

/-- Elementwise single-step 2D LTI consensus inequality `\eqref{eq:system}` (`thm:stable`). -/
theorem stabilityState_step_le {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hnet : IsConnectedMixingNetwork G_net W)
    (γ : ℝ) {L G lam ε α : ℝ} {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hsm : HasSmoothLocalObjectives L G ε f) (hε1 : ε < 1) {st : DRFGTState n d r}
    (hx : ∀ i : Fin n, st.x i ∈ safetyRegion d r ε)
    (hx' : ∀ i : Fin n, (drfgtStep W α lam f st).x i ∈ safetyRegion d r ε) (i : Fin 2) :
    stabilityState (combinedLip L γ lam ε f) (drfgtStep W α lam f st) i ≤
      (stabilityMatrix (mixingSecondSingularValue W) α (combinedLip L γ lam ε f) *ᵥ
          stabilityState (combinedLip L γ lam ε f) st) i +
        stabilityInput (mixingSecondSingularValue W) α (combinedLip L γ lam ε f) st i := by
  set Lp := combinedLip L γ lam ε f
  have hLp_pos : 0 < Lp := combinedLip_pos γ lam hsm
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, stabilityState_zero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, stabilityMatrix_00, stabilityMatrix_01, stabilityState_one,
      stabilityInput_zero]
    refine (div_le_div_of_nonneg_right (consensus_y_sq_step_le hnet γ hsm hε1 hx hx')
      hLp_pos.le).trans_eq ?_
    field_simp [hLp_pos.ne']; ring
  · simp only [Fin.mk_one, Fin.isValue, stabilityState_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, stabilityMatrix_10, stabilityMatrix_11, stabilityState_zero,
      stabilityInput_one, add_zero]
    refine (mul_le_mul_of_nonneg_left (consensus_x_sq_step_le hnet α lam f st)
      hLp_pos.le).trans_eq ?_
    field_simp [hLp_pos.ne']; ring

/-- Full trajectory LTI stability system along `drfgtIter` (`thm:stable`): nonnegativity of
`stabilityState`, vanishing second input coordinate `stabilityInput ... 1 = 0`, the elementwise
step recurrence `\eqref{eq:system}`, and `Matrix.perronRoot (stabilityMatrix σW α Lp) < 1`
whenever `α < (1 - σW ^ 2) ^ 2 / (1 + σW ^ 2) * (1 / (16 * Lp))`. -/
theorem drfgtIter_stability_system {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hε0 : 0 < ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam) (hα0 : 0 < α)
    (hα : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    {x₀ : Matrix (Fin d) (Fin r) ℝ} (hx₀ : x₀ ∈ safetyRegion d r (ε / 2)) :
    let σW := mixingSecondSingularValue W
    let Lp := combinedLip L γ lam ε f
    (∀ k : ℕ, ∀ i : Fin 2, 0 ≤ stabilityState Lp (drfgtIter W α lam f x₀ k) i) ∧
    (∀ k : ℕ, stabilityInput σW α Lp (drfgtIter W α lam f x₀ k) 1 = 0) ∧
    (∀ k : ℕ, ∀ i : Fin 2,
      stabilityState Lp (drfgtIter W α lam f x₀ (k + 1)) i ≤
        (stabilityMatrix σW α Lp *ᵥ stabilityState Lp (drfgtIter W α lam f x₀ k)) i +
          stabilityInput σW α Lp (drfgtIter W α lam f x₀ k) i) ∧
    (α < (1 - σW ^ 2) ^ 2 / (1 + σW ^ 2) * (1 / (16 * Lp)) →
      Matrix.perronRoot (stabilityMatrix σW α Lp) < 1) := by
  have hσ0 := mixingSecondSingularValue_nonneg W
  have hσ1 := ((isConnectedMixingNetwork_def G_net W).mp hnet).2.2.2.2
  have hLp_pos := combinedLip_pos γ lam hsm
  refine ⟨fun k i ↦ stabilityState_nonneg hLp_pos.le _ i,
    fun k ↦ stabilityInput_one _ _ _ _, fun k i ↦ ?_, fun hα_stab ↦ ?_⟩
  · have hx := (drfgtIter_safe_all hnet hsm hε0 hε34 hlam hα0 hα hx₀ k).2.2
    have hx' := (drfgtIter_safe_all hnet hsm hε0 hε34 hlam hα0 hα hx₀ (k + 1)).2.2
    rw [drfgtIter_succ] at hx' ⊢; exact stabilityState_step_le hnet γ hsm (by linarith) hx hx' i
  · exact perronRoot_stabilityMatrix_lt_one hσ0 hσ1 hLp_pos hα0.le hα_stab

/-! ### 5. Single-Step and Trajectory Merit Descent -/

/-- Single-step descent bound on `meritFunc γ (globalObj f)` at `netAvg st.x` (`lem:decent`,
`root.tex:539-548`, `appendix.tex:585-617`). -/
theorem meritFunc_descent_step_le {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hnet : IsConnectedMixingNetwork G_net W)
    {L G ε lam γ α : ℝ} {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hsm : HasSmoothLocalObjectives L G ε f) (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hε : ε < 3 / 4) (hlam : 0 < lam)
    (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ) (hα0 : 0 ≤ α)
    {st : DRFGTState n d r}
    (hx_all : ∀ i : Fin n, st.x i ∈ safetyRegion d r ε)
    (hx_avg : netAvg st.x ∈ safetyRegion d r ε)
    (hx'_avg : netAvg (drfgtStep W α lam f st).x ∈ safetyRegion d r ε)
    (hy_avg : netAvg st.y = netAvg (fun i ↦ landingField lam (f i) (st.x i))) :
    meritFunc γ (globalObj f) (netAvg (drfgtStep W α lam f st).x) -
        meritFunc γ (globalObj f) (netAvg st.x) ≤
      -(α * meritRho γ lam ε / 2) * ‖landingField lam (globalObj f) (netAvg st.x)‖ ^ 2 +
        α * meritGradRatio (combinedLip L γ lam ε f) lam ε ^ 2 *
            combinedLip L γ lam ε f ^ 2 / (2 * meritRho γ lam ε * n) *
          ‖stackMat st.x - stackAvg st.x‖ ^ 2 +
        α ^ 2 * combinedLip L γ lam ε f / 2 * ‖netAvg st.y‖ ^ 2 := by
  have hn : 0 < n := hn_pos_of_isConnectedMixingNetwork hnet
  have hW : W ∈ doublyStochastic ℝ (Fin n) :=
    ((isConnectedMixingNetwork_def G_net W).mp hnet).2.2.1
  have hε0 : 0 ≤ ε := nonneg_of_mem_safetyRegion hx_avg
  have hε1 : ε < 1 := by linarith
  have hγ_pos : 0 < γ := gamma_pos hsm hε hlam hγ
  set g := globalObj f; set Lp := combinedLip L γ lam ε f; set ρ := meritRho γ lam ε
  set C := meritGradRatio Lp lam ε; set xbar := netAvg st.x
  set xbar' := netAvg (drfgtStep W α lam f st).x; set ybar := netAvg st.y
  set Lam := landingField lam g xbar
  have hLp_pos : 0 < Lp := combinedLip_pos γ lam hsm
  have hρ_pos : 0 < ρ := meritRho_pos hγ_pos hlam hε0
  have hC_pos : 0 < C := by linarith [two_lt_meritGradRatio hLp_pos hlam hε1]
  have hsm_merit := ((isSmoothOnWith_def _ _ _).mp
    (meritFunc_isSmoothOnWith_combinedLip lam hsm hhess hε0 hε1 hγ_pos.le)).2.2.2 xbar hx_avg
    xbar' hx'_avg
  have htaylor : meritFunc γ g xbar' - meritFunc γ g xbar ≤
      ⟪gradient (meritFunc γ g) xbar, xbar' - xbar⟫_ℝ + Lp / 2 * ‖xbar' - xbar‖ ^ 2 := by
    linarith [(abs_le.mp hsm_merit).2]
  have hstep_x : xbar' - xbar = -(α • ybar) := by
    dsimp only [xbar', xbar, ybar]; rw [netAvg_drfgtStep_x hW α lam f st]; abel
  have hnorm_x : Lp / 2 * ‖xbar' - xbar‖ ^ 2 = α ^ 2 * Lp / 2 * ‖ybar‖ ^ 2 := by
    rw [hstep_x, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hinner_x : ⟪gradient (meritFunc γ g) xbar, xbar' - xbar⟫_ℝ =
      -α * ⟪gradient (meritFunc γ g) xbar, Lam⟫_ℝ -
        α * ⟪gradient (meritFunc γ g) xbar, ybar - Lam⟫_ℝ := by
    rw [hstep_x, inner_neg_right, frob_inner_smul_right]
    conv_lhs => rw [show ybar = Lam + (ybar - Lam) by abel, inner_add_right]
    ring
  have halign : ρ * ‖Lam‖ ^ 2 ≤ ⟪gradient (meritFunc γ g) xbar, Lam⟫_ℝ := by
    rw [real_inner_comm]; exact meritRho_mul_norm_landingField_sq_le_inner hsm hε hlam hγ hx_avg
  have halign_mul : -α * ⟪gradient (meritFunc γ g) xbar, Lam⟫_ℝ ≤ -(α * ρ) * ‖Lam‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left halign hα0]
  have hyoung : -⟪gradient (meritFunc γ g) xbar, ybar - Lam⟫_ℝ ≤
      ρ / (2 * C ^ 2) * ‖gradient (meritFunc γ g) xbar‖ ^ 2 +
        C ^ 2 / (2 * ρ) * ‖ybar - Lam‖ ^ 2 := by
    have hcs : -⟪gradient (meritFunc γ g) xbar, ybar - Lam⟫_ℝ ≤
        ‖gradient (meritFunc γ g) xbar‖ * ‖ybar - Lam‖ := by
      linarith [(abs_le.mp (abs_real_inner_le_norm (gradient (meritFunc γ g) xbar)
        (ybar - Lam))).1]
    have hden_pos : 0 < 2 * ρ * C ^ 2 := by positivity
    have hid : ρ / (2 * C ^ 2) * ‖gradient (meritFunc γ g) xbar‖ ^ 2 +
        C ^ 2 / (2 * ρ) * ‖ybar - Lam‖ ^ 2 -
        ‖gradient (meritFunc γ g) xbar‖ * ‖ybar - Lam‖ =
        (ρ * ‖gradient (meritFunc γ g) xbar‖ - C ^ 2 * ‖ybar - Lam‖) ^ 2 / (2 * ρ * C ^ 2) := by
      field_simp [hρ_pos.ne', hC_pos.ne']; ring
    linarith [div_nonneg (sq_nonneg (ρ * ‖gradient (meritFunc γ g) xbar‖ - C ^ 2 * ‖ybar - Lam‖))
      hden_pos.le]
  have hgrad_ratio : ‖gradient (meritFunc γ g) xbar‖ ^ 2 ≤ C ^ 2 * ‖Lam‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_gradient_meritFunc_le_meritGradRatio hsm hhess hε1 hlam hγ_pos.le hx_avg) 2
    rwa [mul_pow] at hsq
  have hlip_y : ‖ybar - Lam‖ ^ 2 ≤ Lp ^ 2 / (n : ℝ) * ‖stackMat st.x - stackAvg st.x‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_netAvg_sub_landingField_netAvg_le γ hsm hε0 hε1 hn hx_all hx_avg hy_avg) 2
    rwa [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
  have hcross_mul : -α * ⟪gradient (meritFunc γ g) xbar, ybar - Lam⟫_ℝ ≤
      (α * ρ / 2) * ‖Lam‖ ^ 2 +
        α * C ^ 2 * Lp ^ 2 / (2 * ρ * n) * ‖stackMat st.x - stackAvg st.x‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hyoung hα0
    have h2 : α * (ρ / (2 * C ^ 2) * ‖gradient (meritFunc γ g) xbar‖ ^ 2) ≤
        (α * ρ / 2) * ‖Lam‖ ^ 2 := by
      calc α * (ρ / (2 * C ^ 2) * ‖gradient (meritFunc γ g) xbar‖ ^ 2)
          = (α * ρ / (2 * C ^ 2)) * ‖gradient (meritFunc γ g) xbar‖ ^ 2 := by ring
        _ ≤ (α * ρ / (2 * C ^ 2)) * (C ^ 2 * ‖Lam‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hgrad_ratio (by positivity)
        _ = (α * ρ / 2) * ‖Lam‖ ^ 2 := by field_simp [hC_pos.ne']
    have h3 : α * (C ^ 2 / (2 * ρ) * ‖ybar - Lam‖ ^ 2) ≤
        α * C ^ 2 * Lp ^ 2 / (2 * ρ * n) * ‖stackMat st.x - stackAvg st.x‖ ^ 2 := by
      calc α * (C ^ 2 / (2 * ρ) * ‖ybar - Lam‖ ^ 2)
          = (α * C ^ 2 / (2 * ρ)) * ‖ybar - Lam‖ ^ 2 := by ring
        _ ≤ (α * C ^ 2 / (2 * ρ)) * (Lp ^ 2 / (n : ℝ) * ‖stackMat st.x - stackAvg st.x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hlip_y (by positivity)
        _ = α * C ^ 2 * Lp ^ 2 / (2 * ρ * n) * ‖stackMat st.x - stackAvg st.x‖ ^ 2 := by ring
    linarith [h1, h2, h3]
  linarith

/-- Trajectory merit descent bound along `drfgtIter` (`lem:decent`). -/
theorem drfgtIter_meritFunc_descent_le {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hε0 : 0 < ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam)
    (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ) (hα0 : 0 < α)
    (hα : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    {x₀ : Matrix (Fin d) (Fin r) ℝ} (hx₀ : x₀ ∈ safetyRegion d r (ε / 2)) (k : ℕ) :
    meritFunc γ (globalObj f) (netAvg (drfgtIter W α lam f x₀ (k + 1)).x) -
        meritFunc γ (globalObj f) (netAvg (drfgtIter W α lam f x₀ k).x) ≤
      -(α * meritRho γ lam ε / 2) *
          ‖landingField lam (globalObj f) (netAvg (drfgtIter W α lam f x₀ k).x)‖ ^ 2 +
        α * meritGradRatio (combinedLip L γ lam ε f) lam ε ^ 2 *
            combinedLip L γ lam ε f ^ 2 / (2 * meritRho γ lam ε * n) *
          ‖stackMat (drfgtIter W α lam f x₀ k).x - stackAvg (drfgtIter W α lam f x₀ k).x‖ ^ 2 +
        α ^ 2 * combinedLip L γ lam ε f / 2 *
          ‖netAvg (drfgtIter W α lam f x₀ k).y‖ ^ 2 := by
  have hinv := safeStepInvariant_drfgtIter hnet hsm hε0 hε34 hlam hα0 hα hx₀ k
  have hsafe_k := drfgtIter_safe_all hnet hsm hε0 hε34 hlam hα0 hα hx₀ k
  have hsafe_k1 := drfgtIter_safe_all hnet hsm hε0 hε34 hlam hα0 hα hx₀ (k + 1)
  have hx_avg : netAvg (drfgtIter W α lam f x₀ k).x ∈ safetyRegion d r ε :=
    safetyRegion_mono (by linarith) hsafe_k.1
  have hx'_avg : netAvg (drfgtIter W α lam f x₀ (k + 1)).x ∈ safetyRegion d r ε :=
    safetyRegion_mono (by linarith) hsafe_k1.1
  rw [drfgtIter_succ] at hx'_avg ⊢
  exact meritFunc_descent_step_le hnet hsm hhess hε34 hlam hγ hα0.le hsafe_k.2.2 hx_avg hx'_avg
    hinv.avg_y_eq

end Papers.arxiv_2405_11590

end

end
