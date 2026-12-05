module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bochao Chen, Yixian Gao, Zhaosheng Feng,
   Huiying Liu, "Quasi-periodic response solutions of nonlinear plate models with nonlocal
   energy damping", arXiv:2401.02628 (v3), https://arxiv.org/abs/2401.02628. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2401_02628.NashMoserIteration

/-!
# Inductive Nash–Moser Iteration (`Lemma 4.1`) and $H^{\rho_0/2, s}_0$ Convergence

This module completes Section 4 (`\section{Proof of the main theorem}`, Subsections 4.1–4.2,
lines 752–995) of Bochao Chen, Yixian Gao, Zhaosheng Feng, and Huiying Liu, *Quasi-periodic
response solutions of nonlinear plate models with nonlocal energy damping* (`arXiv:2401.02628v3`):

1. Bridges to `Lemma 4.2` (`lemma_4_2_init_contraction`), `Corollary 4.3`
   (`corollary_4_3_trunc_inv`, deducing invertibility of $\mathcal{L}_{n+1}(\varepsilon,\omega,v_n)$
   from the a priori bound `\eqref{prior}`), and `Lemma 4.4` (`lemma_4_4_step_contraction`).
2. `Lemma 4.1` (`\label{le:iterative}`, `lemma_4_1_iterative`): inductive construction of the
   Galerkin approximations $v_n \in H_{N_n}(\rho_n, s)$ solving `(\mathcal{P}_n)` on the
   Baldi–Berti strip sequence $\rho_{n+1} = \rho_n - \theta/(n+1)^2 > \rho_0/2$, together with
   $\|v_n\|_{\rho_n, s+4} \le 1$, `\eqref{prior}` ($\|v_n\|_{\rho_{n+1}, s+\tau+6} \le 1$ via
   `norm_galerkinUpgrade_stripLoss_le` and `chiDecaySup`), `\eqref{initial}`, and
   `\eqref{iteration}`.
3. Generalization of `tendsto_galerkinOrthProj_zero` to arbitrary strip widths (including
   $0 \le \rho$ and $\rho_0 / 2$), Cauchy convergence of $v_n$ in
   $\widetilde{H}^{\rho_0/2, s+m}_0$ for every $m \in \mathbb{N}$ via strip-loss Sobolev gain
   and `summable_chi_decay`, and proof that the limit $u = v_0 + \sum_{n=1}^\infty h_n \in
   \widetilde{H}^{\rho_0/2, s}_0$ solves `beamNonlinearOp = 0`
   (`exists_smooth_zeroMean_beam_sol`).

## Main declarations

- `priorSobolevConst`, `nashMoserSmallConst`
- `lemma_4_2_init_contraction`, `corollary_4_3_trunc_inv`, `lemma_4_4_step_contraction`
- `lemma_4_1_galerkin_seq`, `lemma_4_1_iterative`, `lemma_4_1_iterative_of_small`
- `tendsto_galerkinOrthProj_zero`, `exists_smooth_zeroMean_beam_sol`,
  `exists_smooth_zeroMean_beam_sol_of_small`

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`, Section 4, lines 752–995):
- Lines 752–776 (`Lemma 4.1`), lines 791–823 (`Lemma 4.2`),
  lines 854–864 (`Corollary 4.3`), lines 878–964 (`Lemma 4.4`),
  lines 966–980 (`C(\tau)` and `\eqref{prior}`): `priorSobolevConst`,
  `lemma_4_2_init_contraction`, `corollary_4_3_trunc_inv`, `lemma_4_4_step_contraction`,
  `lemma_4_1_iterative`.
- Lines 982–995 (`Proof of Theorem 2.2` / `Theorem 2.1` limit in $\widetilde{H}^{\rho_0/2, s}_0$):
  `tendsto_galerkinOrthProj_zero`, `exists_smooth_zeroMean_beam_sol`.
-/

public section

namespace Papers.arxiv_2401_02628

open Dynamics Filter Topology
open scoped ENNReal NNReal

section InductiveConvergence

/-! ### Part 1 — A priori constant $C(\tau)$ and smallness thresholds -/

/-- A priori Sobolev strip-loss constant
$C(\tau) \ge ((\tau + 6)/e)^{\tau + 6} \theta^{-(\tau + 6)}
(1 + \sum_{l=1}^\infty (l + 1)^{2(\tau + 6)} \exp(-(3/2)^l))$ dominating the inductive sum
for `\eqref{prior}` (`main.tex` line 968). -/
noncomputable def priorSobolevConst (ρ₀ τ : ℝ) : ℝ :=
  initStripGainConst ρ₀ τ * (1 + chiDecaySup (2 * (τ + 6)))

lemma priorSobolevConst_def (ρ₀ τ : ℝ) :
    priorSobolevConst ρ₀ τ =
      initStripGainConst ρ₀ τ * (1 + chiDecaySup (2 * (τ + 6))) := by rfl

theorem priorSobolevConst_pos {ρ₀ τ : ℝ} (hρ₀ : 0 < ρ₀) (hτ : -6 < τ) :
    0 < priorSobolevConst ρ₀ τ := by
  rw [priorSobolevConst_def]
  exact mul_pos (initStripGainConst_pos hρ₀ hτ)
    (by linarith [chiDecaySup_pos (2 * (τ + 6))])

lemma initStripGainConst_le_priorSobolevConst {ρ₀ τ : ℝ} (hρ₀ : 0 < ρ₀) (hτ : -6 < τ) :
    initStripGainConst ρ₀ τ ≤ priorSobolevConst ρ₀ τ := by
  rw [priorSobolevConst_def]
  have h1 : 1 ≤ 1 + chiDecaySup (2 * (τ + 6)) :=
    by linarith [(chiDecaySup_pos (2 * (τ + 6))).le]
  exact le_mul_of_one_le_right (initStripGainConst_pos hρ₀ hτ).le h1

/-- Unified smallness threshold constant combining Step 1 (`initSmallConst`), Step 2
(`stepSmallConst`), and the `\eqref{prior}` constant `priorSobolevConst`. -/
noncomputable def nashMoserSmallConst (ν d : ℕ) {ρ₀ s : ℝ} (lam mu α τ N₀ : ℝ)
    (f : BeamZeroMeanSpace ν d ρ₀ s) : ℝ :=
  max (initSmallConst ν d lam mu α N₀ f)
    (max (stepSmallConst ν d lam mu α N₀ f)
      (priorSobolevConst ρ₀ τ * initRadiusConst lam mu α f * N₀ ^ 12))

lemma nashMoserSmallConst_def (ν d : ℕ) {ρ₀ s : ℝ} (lam mu α τ N₀ : ℝ)
    (f : BeamZeroMeanSpace ν d ρ₀ s) :
    nashMoserSmallConst ν d lam mu α τ N₀ f =
      max (initSmallConst ν d lam mu α N₀ f)
        (max (stepSmallConst ν d lam mu α N₀ f)
          (priorSobolevConst ρ₀ τ * initRadiusConst lam mu α f * N₀ ^ 12)) := by rfl

lemma one_le_nashMoserSmallConst (ν d : ℕ) {ρ₀ s : ℝ} (lam mu α τ N₀ : ℝ)
    (f : BeamZeroMeanSpace ν d ρ₀ s) :
    1 ≤ nashMoserSmallConst ν d lam mu α τ N₀ f :=
  (one_le_initSmallConst ν d lam mu α N₀ f).trans (le_max_left _ _)

lemma small_bounds_of_nashMoserSmallConst {ν d : ℕ} {ρ₀ s lam mu α p τ δ N₀ : ℝ}
    (hδ : 0 < δ) (f : BeamZeroMeanSpace ν d ρ₀ s)
    (hsmall : δ ^ min (2 * p - 1) (1 - p) * nashMoserSmallConst ν d lam mu α τ N₀ f ≤ 1) :
    (δ ^ min (2 * p - 1) (1 - p) * initSmallConst ν d lam mu α N₀ f ≤ 1) ∧
      (δ ^ min (2 * p - 1) (1 - p) * stepSmallConst ν d lam mu α N₀ f ≤ 1) ∧
      (δ ^ min (2 * p - 1) (1 - p) *
        (priorSobolevConst ρ₀ τ * initRadiusConst lam mu α f * N₀ ^ 12) ≤ 1) := by
  have hδm : 0 ≤ δ ^ min (2 * p - 1) (1 - p) := Real.rpow_nonneg hδ.le _
  rw [nashMoserSmallConst_def] at hsmall
  refine ⟨?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hδm).trans hsmall
  · exact (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hδm).trans
      hsmall
  · exact (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hδm).trans
      hsmall

lemma stepBallRadius_le_init {ν d : ℕ} {ρ₀ s lam mu α p δ N₀ : ℝ} (hs : (ν : ℝ) / 2 < s)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α) (hδ : 0 < δ) (hN₀ : 0 ≤ N₀)
    (f : BeamZeroMeanSpace ν d ρ₀ s) (l : ℕ) :
    stepBallRadius lam mu α p δ N₀ f l ≤
      δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 12 *
        Real.exp (-(3 / 2 : ℝ) ^ (l + 1)) := by
  have hΘ : stepRadiusConst lam mu α f ≤ initRadiusConst lam mu α f := by
    rw [stepRadiusConst_def, initRadiusConst_def]
    have hK₀ := (beamDiagInvConst_pos hlam hmu).le
    have hCnl := (beamNonlinConst_pos d hs lam).le
    have hnn : 0 ≤ beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam + ‖f‖) :=
      mul_nonneg hK₀ (add_nonneg (mul_nonneg hα.le hCnl) (norm_nonneg f))
    nlinarith
  rw [stepBallRadius_def]
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hΘ (Real.rpow_nonneg hδ.le _)) (pow_nonneg hN₀ 12))
    (Real.exp_nonneg _)

/-! ### Part 2 — `Lemma 4.2`, `Corollary 4.3`, and `Lemma 4.4` bridges -/

/-- **Lemma 4.2** (`main.tex` lines 791–823): contraction of the initialization mapping
$\mathcal{U}_0$ on $\overline{B}(0, \eta_0) \subset H_{N_0}(\rho_0, s)$. -/
theorem lemma_4_2_init_contraction {ν d : ℕ} {ρ₀ s lam mu α p δ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hs : (ν : ℝ) / 2 < s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ε : ℝ)
    (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (f : BeamZeroMeanSpace ν d ρ₀ s) {N₀ : ℝ} (hN₀ : 1 ≤ N₀)
    (hinit : δ ^ min (2 * p - 1) (1 - p) * initSmallConst ν d lam mu α N₀ f ≤ 1) :
    ∃ hmaps : Set.MapsTo (initContractionMap hρ₀ hs lam mu α p ε hlam hmu hδ hδ1 hε ω f N₀)
        (Metric.closedBall 0 (initBallRadius lam mu α p δ N₀ f))
        (Metric.closedBall 0 (initBallRadius lam mu α p δ N₀ f)),
      ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict _ _ _) :=
  ⟨mapsTo_initContractionMap hρ₀ hs hlam hmu hα hp1 hp2 hδ hδ1 ε hε hω f hN₀ hinit,
    contractingWith_initContractionMap hρ₀ hs hlam hmu hα hp1 hp2 hδ hδ1 ε hε hω f hN₀ hinit⟩

/-- **Corollary 4.3** (`\label{L:inverse1}`, `main.tex` lines 854–864): given the inductive a
priori bound `\eqref{prior}` $\|v_n\|_{\rho_{n+1}, s + \tau + 6} \le 1$ ($\tau > \nu - 1$), the
Galerkin-truncated linearized operator $\mathcal{L}_{N_{n+1}}(\varepsilon, \omega, v_n)$ on
$H_{N_{n+1}}(\rho_{n+1}, s)$ is invertible with uniform bound
$\|\mathcal{L}_{N_{n+1}}^{-1} g\|_{\rho_{n+1}, s} \le 2 K_0 \delta^{-1} \|g\|_{\rho_{n+1}, s}$. -/
theorem corollary_4_3_trunc_inv {ν d : ℕ} {ρ₀ s lam mu α p τ δ : ℝ} (hρ₀ : 0 < ρ₀)
    (hs : (ν : ℝ) / 2 < s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hτ : (ν : ℝ) - 1 < τ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ε : ℝ) (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω)
    (htrunc : truncPerturbConst ν d s lam mu α * δ ^ (2 * p - 1) ≤ 1 / 2)
    {N₀ : ℝ} (n : ℕ) (v_n : galerkinSubspace ν d (analyticStripSeq ρ₀ n) s (galerkinScale N₀ n))
    (hv_prior : ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ (n + 1)) (s' := s + τ + 6)
      v_n.1 (mem_galerkinSubspace_iff.mp v_n.2)‖ ≤ 1) :
    let ρ_next := analyticStripSeq ρ₀ (n + 1)
    let hρ_next : 0 ≤ ρ_next := (analyticStripSeq_pos hρ₀ (n + 1)).le
    let N_next := galerkinScale N₀ (n + 1)
    let v_hi : BeamZeroMeanSpace ν d ρ_next (s + 4) :=
      inclusionZeroMean (analyticStripSeq_succ_le hρ₀ n) (le_refl (s + 4))
        (galerkinUpgrade (ρ' := analyticStripSeq ρ₀ n) (s' := s + 4)
          v_n.1 (mem_galerkinSubspace_iff.mp v_n.2))
    let inv := invTruncLinearizedOp hρ_next hs lam mu α p ε ω hlam hmu hδ
      (hδ1.trans (by norm_num)) hε v_hi N_next
    let op := truncLinearizedOp hρ_next hs lam mu α p ε ω v_hi N_next
    (∀ g : galerkinSubspace ν d ρ_next s N_next,
      op (inv g) = g ∧ inv (op g) = g ∧ ‖inv g‖ ≤ 2 * beamDiagInvConst lam mu * δ⁻¹ * ‖g‖) := by
  intro ρ_next hρ_next N_next v_hi inv op g
  have hν : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
  have hs_le : s + 4 ≤ s + τ + 6 := by linarith
  have hv_incl : v_hi = inclusionZeroMean le_rfl hs_le
      (galerkinUpgrade (ρ' := ρ_next) (s' := s + τ + 6)
        v_n.1 (mem_galerkinSubspace_iff.mp v_n.2)) := by
    ext q; rfl
  have hv_hi_norm : ‖v_hi‖ ≤ 1 := by
    rw [hv_incl]
    exact (norm_inclusionZeroMean_le _ _ _).trans hv_prior
  have hsmall := truncPerturb_small_of_norm_le_one hs hlam hmu hα hδ hv_hi_norm htrunc
  refine ⟨truncLinearizedOp_invTruncLinearizedOp hρ_next hs lam mu α p ε hlam hmu hα hp1 hδ
      (hδ1.trans (by norm_num)) hε hω v_hi hsmall N_next g,
    invTruncLinearizedOp_truncLinearizedOp hρ_next hs lam mu α p ε hlam hmu hα hp1 hδ
      (hδ1.trans (by norm_num)) hε hω v_hi hsmall N_next g,
    norm_invTruncLinearizedOp_le hρ_next hs lam mu α p ε hlam hmu hα hp1 hδ
      (hδ1.trans (by norm_num)) hε hω v_hi hsmall N_next g⟩

/-- **Lemma 4.4** (`main.tex` lines 878–964): contraction of the step fixed-point map
$\mathcal{U}_{n+1}$ on $\overline{B}(0, \eta_{n+1}) \subset H_{N_{n+1}}(\rho_{n+1}, s)$. -/
theorem lemma_4_4_step_contraction {ν d : ℕ} {ρ₀ s lam mu α p δ : ℝ} (hρ₀ : 0 < ρ₀)
    (hs : (ν : ℝ) / 2 < s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ε : ℝ) (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (f : BeamZeroMeanSpace ν d ρ₀ s) {N₀ : ℝ}
    (hN₀ : initBaseCutoff ν d ρ₀ s lam mu α ≤ N₀)
    (hstep : δ ^ min (2 * p - 1) (1 - p) * stepSmallConst ν d lam mu α N₀ f ≤ 1) (n : ℕ)
    (v_n : BeamZeroMeanSpace ν d (analyticStripSeq ρ₀ n) (s + 4)) (hv_n : ‖v_n‖ ≤ 1) :
    let ρ_n := analyticStripSeq ρ₀ n
    let ρ_next := analyticStripSeq ρ₀ (n + 1)
    let hρ_n : 0 ≤ ρ_n := (analyticStripSeq_pos hρ₀ n).le
    let hρ_next : 0 ≤ ρ_next := (analyticStripSeq_pos hρ₀ (n + 1)).le
    let hρ_le : ρ_next ≤ ρ_n := analyticStripSeq_succ_le hρ₀ n
    let f_n : BeamZeroMeanSpace ν d ρ_n s :=
      inclusionZeroMean (analyticStripSeq_le_init hρ₀ n) (le_refl s) f
    ∃ hmaps : Set.MapsTo
        (stepContractionMap hρ_n hρ_next hρ_le hs lam mu α p ε hlam hmu hδ hδ1 hε ω f_n v_n
          (galerkinScale N₀ n) (galerkinScale N₀ (n + 1)))
        (Metric.closedBall 0 (stepBallRadius lam mu α p δ N₀ f n))
        (Metric.closedBall 0 (stepBallRadius lam mu α p δ N₀ f n)),
      ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict _ _ _) :=
  ⟨mapsTo_stepContractionMap hρ₀ hs hlam hmu hα hp1 hp2 hδ hδ1 ε hε hω f hN₀ hstep n v_n hv_n,
    contractingWith_stepContractionMap hρ₀ hs hlam hmu hα hp1 hp2 hδ hδ1 ε hε hω f hN₀ hstep n
      v_n hv_n⟩

/-! ### Part 3 — `Lemma 4.1`: inductive Nash–Moser construction -/

private theorem exists_initGalerkinSol_core {ν d : ℕ} {ρ₀ s lam mu α p δ : ℝ} (hρ₀ : 0 < ρ₀)
    (hs : (ν : ℝ) / 2 < s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ε : ℝ) (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (f : BeamZeroMeanSpace ν d ρ₀ s) {N₀ : ℝ} (hN₀ : 1 ≤ N₀)
    (hinit : δ ^ min (2 * p - 1) (1 - p) * initSmallConst ν d lam mu α N₀ f ≤ 1) :
    ∃ v₀ : galerkinSubspace ν d ρ₀ s N₀,
      galerkinBeamResidual hρ₀.le hs lam mu α p ε ω f N₀ v₀ = 0 ∧
      ‖v₀‖ ≤ δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 12 ∧
      ‖galerkinUpgrade (ρ' := ρ₀) (s' := s + 4) v₀.1 v₀.2‖ ≤
        δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 16 ∧
      ‖galerkinUpgrade (ρ' := ρ₀) (s' := s + 4) v₀.1 v₀.2‖ ≤ 1 := by
  have hmaps := mapsTo_initContractionMap hρ₀.le hs hlam hmu hα hp1 hp2 hδ hδ1 ε hε hω f hN₀ hinit
  have hcontr :=
    contractingWith_initContractionMap hρ₀.le hs hlam hmu hα hp1 hp2 hδ hδ1 ε hε hω f hN₀ hinit
  have hcomp : IsComplete (Metric.closedBall (0 : galerkinSubspace ν d ρ₀ s N₀)
      (initBallRadius lam mu α p δ N₀ f)) := Metric.isClosed_closedBall.isComplete
  have hmem0 : (0 : galerkinSubspace ν d ρ₀ s N₀) ∈
      Metric.closedBall 0 (initBallRadius lam mu α p δ N₀ f) :=
    Metric.mem_closedBall_self (initBallRadius_pos hs hlam hmu hα hδ hN₀ f).le
  obtain ⟨v₀, hv₀_mem, hv₀_fix, _⟩ :=
    hcontr.exists_fixedPoint' hcomp hmaps hmem0 (edist_ne_top 0 _)
  rw [Metric.mem_closedBall, dist_zero_right, initBallRadius_def] at hv₀_mem
  have hres : galerkinBeamResidual hρ₀.le hs lam mu α p ε ω f N₀ v₀ = 0 := by
    have happ := congr_arg (constBeamOpSubspace lam mu ε ω N₀) hv₀_fix
    rw [initContractionMap_def, constBeamOpSubspace_constBeamInvSubspace] at happ
    rw [galerkinBeamResidual_def, ← happ]; abel
  have hbound4 : δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 16 ≤ 1 := by
    have hδm : 0 ≤ δ ^ min (2 * p - 1) (1 - p) := Real.rpow_nonneg hδ.le _
    rw [initSmallConst_def] at hinit
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hδm).trans_eq' (by ring) |>.trans hinit
  have hv₀_up4 : ‖galerkinUpgrade (ρ' := ρ₀) (s' := s + 4) v₀.1 v₀.2‖ ≤
      δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 16 := by
    calc ‖galerkinUpgrade (ρ' := ρ₀) (s' := s + 4) v₀.1 v₀.2‖
        ≤ N₀ ^ 4 * ‖v₀‖ := by
          simpa [galerkinUpgradeSubspace_apply] using norm_galerkinUpgradeSubspace_four_le hN₀ v₀
      _ ≤ N₀ ^ 4 * (δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 12) :=
          mul_le_mul_of_nonneg_left hv₀_mem (by positivity)
      _ = δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 16 := by ring
  exact ⟨v₀, hres, hv₀_mem, hv₀_up4, hv₀_up4.trans hbound4⟩

/-- Core inductive Galerkin sequence construction for `Lemma 4.1` without the `\tau`-dependent
`\eqref{prior}` bound, used both by `lemma_4_1_iterative` and `exists_smooth_zeroMean_beam_sol`.
-/
theorem lemma_4_1_galerkin_seq {ν d : ℕ} {ρ₀ s lam mu α p δ : ℝ} (hρ₀ : 0 < ρ₀)
    (hs : (ν : ℝ) / 2 < s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ε : ℝ) (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (f : BeamZeroMeanSpace ν d ρ₀ s) {N₀ : ℝ}
    (hN₀ : initBaseCutoff ν d ρ₀ s lam mu α ≤ N₀)
    (hinit : δ ^ min (2 * p - 1) (1 - p) * initSmallConst ν d lam mu α N₀ f ≤ 1)
    (hstep : δ ^ min (2 * p - 1) (1 - p) * stepSmallConst ν d lam mu α N₀ f ≤ 1) :
    ∃ vSeq : ∀ n : ℕ, galerkinSubspace ν d (analyticStripSeq ρ₀ n) s (galerkinScale N₀ n),
      (∀ n : ℕ,
        galerkinBeamResidual (analyticStripSeq_pos hρ₀ n).le hs lam mu α p ε ω
          (inclusionZeroMean (analyticStripSeq_le_init hρ₀ n) (le_refl s) f)
          (galerkinScale N₀ n) (vSeq n) = 0) ∧
      (∀ n : ℕ,
        ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ n) (s' := s + 4)
          (vSeq n).1 (mem_galerkinSubspace_iff.mp (vSeq n).2)‖ ≤ 1) ∧
      ‖vSeq 0‖ ≤ δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 12 ∧
      (∀ l : ℕ,
        ‖(vSeq (l + 1)).1 -
          inclusionZeroMean (analyticStripSeq_succ_le hρ₀ l) (le_refl s) (vSeq l).1‖ ≤
          stepBallRadius lam mu α p δ N₀ f l) := by
  have hN₀_1 : 1 ≤ N₀ := (one_le_initBaseCutoff ν d ρ₀ s lam mu α).trans hN₀
  have hN₀_nn : 0 ≤ N₀ := zero_le_one.trans hN₀_1
  let term4 (m : ℕ) : ℝ :=
    16 * δ ^ min (2 * p - 1) (1 - p) * stepRadiusConst lam mu α f * N₀ ^ 12 *
      (galerkinScale N₀ m ^ 4 * Real.exp (-(3 / 2 : ℝ) ^ (m + 1)))
  have hsum4 : Summable term4 := by
    have hs4 := (summable_galerkin_chi_decay N₀ 4).mul_left
      (16 * δ ^ min (2 * p - 1) (1 - p) * stepRadiusConst lam mu α f * N₀ ^ 12)
    refine hs4.congr fun m ↦ ?_
    dsimp only [term4]
    rw [Real.rpow_ofNat]
  have htsum4 : ∑' m : ℕ, term4 m =
      16 * δ ^ min (2 * p - 1) (1 - p) * stepRadiusConst lam mu α f * N₀ ^ 12 *
        galerkinChiDecaySup N₀ 4 := by
    dsimp only [term4]
    rw [galerkinChiDecaySup_def, tsum_mul_left]
    congr 1
    refine tsum_congr fun m ↦ ?_
    rw [Real.rpow_ofNat]
  obtain ⟨_, _, _, _, _, _, hbound4⟩ :=
    step_small_bounds hs hlam hmu hα hp1 hδ hδ1 hN₀_1 f hstep 0
  have hpartial_le_one : ∀ n : ℕ,
      δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 16 +
        ∑ m ∈ Finset.range n, term4 m ≤ 1 := by
    intro n
    have hΘ₁ := (stepRadiusConst_pos hs hlam hmu hα f).le
    have hs_le : ∑ m ∈ Finset.range n, term4 m ≤ ∑' m : ℕ, term4 m :=
      hsum4.sum_le_tsum (Finset.range n) fun m _ ↦ by
        dsimp only [term4]
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hδ.le _)) hΘ₁)
            (pow_nonneg hN₀_nn 12))
          (mul_nonneg (pow_nonneg (galerkinScale_pos hN₀_1 m).le 4) (Real.exp_nonneg _))
    linarith
  let StepState (n : ℕ) :=
    { v_n : galerkinSubspace ν d (analyticStripSeq ρ₀ n) s (galerkinScale N₀ n) //
      galerkinBeamResidual (analyticStripSeq_pos hρ₀ n).le hs lam mu α p ε ω
        (inclusionZeroMean (analyticStripSeq_le_init hρ₀ n) (le_refl s) f)
        (galerkinScale N₀ n) v_n = 0 ∧
      ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ n) (s' := s + 4)
          v_n.1 (mem_galerkinSubspace_iff.mp v_n.2)‖ ≤
        δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 16 +
          ∑ m ∈ Finset.range n, term4 m }
  have h0_ex :
      ∃ v₀ : galerkinSubspace ν d (analyticStripSeq ρ₀ 0) s (galerkinScale N₀ 0),
        galerkinBeamResidual (analyticStripSeq_pos hρ₀ 0).le hs lam mu α p ε ω
          (inclusionZeroMean (analyticStripSeq_le_init hρ₀ 0) (le_refl s) f)
          (galerkinScale N₀ 0) v₀ = 0 ∧
        ‖v₀‖ ≤ δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 12 ∧
        ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ 0) (s' := s + 4)
            v₀.1 (mem_galerkinSubspace_iff.mp v₀.2)‖ ≤
          δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 16 ∧
        ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ 0) (s' := s + 4)
            v₀.1 (mem_galerkinSubspace_iff.mp v₀.2)‖ ≤ 1 := by
    obtain ⟨v₀, hres₀, hv₀_12, hv₀_16, hv₀_1⟩ :=
      exists_initGalerkinSol_core hρ₀ hs hlam hmu hα hp1 hp2 hδ hδ1 ε hε hω f hN₀_1 hinit
    let v₀' : galerkinSubspace ν d (analyticStripSeq ρ₀ 0) s (galerkinScale N₀ 0) :=
      ⟨inclusionZeroMean (analyticStripSeq_le_init hρ₀ 0) (le_refl s) v₀.1,
        fun k j hgt ↦ by
          rw [coeff_inclusionZeroMean]
          exact (mem_galerkinSubspace_iff.mp v₀.2) k j
            (by simpa only [galerkinScale_zero] using hgt)⟩
    refine ⟨v₀', ?_, ?_, ?_, ?_⟩
    · have hup_eq :
          galerkinUpgrade (ρ' := analyticStripSeq ρ₀ 0) (s' := s + 4)
              v₀'.1 (mem_galerkinSubspace_iff.mp v₀'.2) =
            inclusionZeroMean (analyticStripSeq_le_init hρ₀ 0) (le_refl (s + 4))
              (galerkinUpgrade (ρ' := ρ₀) (s' := s + 4)
                v₀.1 (mem_galerkinSubspace_iff.mp v₀.2)) := by
        ext q; rfl
      have hnonlin_eq :
          beamNonlin (analyticStripSeq_pos hρ₀ 0).le hs lam ω
              (galerkinUpgrade (ρ' := analyticStripSeq ρ₀ 0) (s' := s + 4)
                v₀'.1 (mem_galerkinSubspace_iff.mp v₀'.2)) =
            inclusionZeroMean (analyticStripSeq_le_init hρ₀ 0) (le_refl s)
              (beamNonlin hρ₀.le hs lam ω
                (galerkinUpgrade (ρ' := ρ₀) (s' := s + 4)
                  v₀.1 (mem_galerkinSubspace_iff.mp v₀.2))) := by
        rw [hup_eq]
        exact (beamNonlin_inclusion hρ₀.le (analyticStripSeq_pos hρ₀ 0).le
          (analyticStripSeq_le_init hρ₀ 0) hs hs (le_refl s) lam ω _).symm
      ext ⟨k, j⟩
      have hc := congr_arg (fun z : galerkinSubspace ν d ρ₀ s N₀ ↦ z.1.coeff (k, j)) hres₀
      rw [Submodule.coe_zero, coe_galerkinBeamResidual, BeamZeroMeanSpace.coeff_sub,
        BeamZeroMeanSpace.coeff_add, BeamZeroMeanSpace.coeff_smul, BeamZeroMeanSpace.coeff_smul,
        BeamZeroMeanSpace.coeff_zero] at hc
      rw [Submodule.coe_zero, coe_galerkinBeamResidual, hnonlin_eq,
        BeamZeroMeanSpace.coeff_sub, BeamZeroMeanSpace.coeff_add,
        BeamZeroMeanSpace.coeff_smul, BeamZeroMeanSpace.coeff_smul, BeamZeroMeanSpace.coeff_zero]
      simp only [galerkinScale_zero, coeff_galerkinProj, coeff_constBeamOp,
        coeff_galerkinUpgrade, coeff_inclusionZeroMean] at hc ⊢
      exact hc
    · exact (norm_inclusionZeroMean_le (analyticStripSeq_le_init hρ₀ 0) (le_refl s) v₀.1).trans
        hv₀_12
    · have hup_eq :
          galerkinUpgrade (ρ' := analyticStripSeq ρ₀ 0) (s' := s + 4)
              v₀'.1 (mem_galerkinSubspace_iff.mp v₀'.2) =
            inclusionZeroMean (analyticStripSeq_le_init hρ₀ 0) (le_refl (s + 4))
              (galerkinUpgrade (ρ' := ρ₀) (s' := s + 4)
                v₀.1 (mem_galerkinSubspace_iff.mp v₀.2)) := by
        ext q; rfl
      rw [hup_eq]
      exact (norm_inclusionZeroMean_le _ _ _).trans hv₀_16
    · have hup_eq :
          galerkinUpgrade (ρ' := analyticStripSeq ρ₀ 0) (s' := s + 4)
              v₀'.1 (mem_galerkinSubspace_iff.mp v₀'.2) =
            inclusionZeroMean (analyticStripSeq_le_init hρ₀ 0) (le_refl (s + 4))
              (galerkinUpgrade (ρ' := ρ₀) (s' := s + 4)
                v₀.1 (mem_galerkinSubspace_iff.mp v₀.2)) := by
        ext q; rfl
      rw [hup_eq]
      exact (norm_inclusionZeroMean_le _ _ _).trans hv₀_1
  let s₀ : StepState 0 :=
    ⟨Classical.choose h0_ex,
      (Classical.choose_spec h0_ex).1,
      by
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        exact (Classical.choose_spec h0_ex).2.2.1⟩
  let nextAux : ∀ (n : ℕ) (st : StepState n),
      { v_next :
          galerkinSubspace ν d (analyticStripSeq ρ₀ (n + 1)) s (galerkinScale N₀ (n + 1)) //
        galerkinBeamResidual (analyticStripSeq_pos hρ₀ (n + 1)).le hs lam mu α p ε ω
          (inclusionZeroMean (analyticStripSeq_le_init hρ₀ (n + 1)) (le_refl s) f)
          (galerkinScale N₀ (n + 1)) v_next = 0 ∧
        ‖v_next.1 - inclusionZeroMean (analyticStripSeq_succ_le hρ₀ n) (le_refl s) st.1.1‖ ≤
          stepBallRadius lam mu α p δ N₀ f n } := fun n st ↦
    let hex := exists_nextGalerkinSol hρ₀ hs hlam hmu hα hp1 hp2 hδ hδ1 ε hε hω f hN₀ hstep n
      st.1 st.2.1 (st.2.2.trans (hpartial_le_one n))
    ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let build : ∀ n : ℕ, StepState n := fun n ↦
    Nat.rec s₀
      (fun k st_k ↦
        ⟨(nextAux k st_k).1, (nextAux k st_k).2.1, by
          let v_prev_sub : galerkinSubspace ν d (analyticStripSeq ρ₀ (k + 1)) s
              (galerkinScale N₀ (k + 1)) :=
            ⟨inclusionZeroMean (analyticStripSeq_succ_le hρ₀ k) (le_refl s) st_k.1.1,
              fun k' j' hgt ↦ by
                rw [coeff_inclusionZeroMean]
                exact (mem_galerkinSubspace_iff.mp st_k.1.2) k' j'
                  ((galerkinScale_mono hN₀_1 (Nat.le_succ k)).trans_lt hgt)⟩
          let h_diff : galerkinSubspace ν d (analyticStripSeq ρ₀ (k + 1)) s
              (galerkinScale N₀ (k + 1)) := (nextAux k st_k).1 - v_prev_sub
          have hsplit :
              galerkinUpgrade (ρ' := analyticStripSeq ρ₀ (k + 1)) (s' := s + 4)
                  (nextAux k st_k).1.1 (mem_galerkinSubspace_iff.mp (nextAux k st_k).1.2) =
                inclusionZeroMean (analyticStripSeq_succ_le hρ₀ k) (le_refl (s + 4))
                  (galerkinUpgrade (ρ' := analyticStripSeq ρ₀ k) (s' := s + 4)
                    st_k.1.1 (mem_galerkinSubspace_iff.mp st_k.1.2)) +
                galerkinUpgrade (ρ' := analyticStripSeq ρ₀ (k + 1)) (s' := s + 4)
                  h_diff.1 (mem_galerkinSubspace_iff.mp h_diff.2) := by
            ext q
            rw [BeamZeroMeanSpace.coeff_add, coeff_galerkinUpgrade, coeff_inclusionZeroMean,
              coeff_galerkinUpgrade, coeff_galerkinUpgrade]
            change (nextAux k st_k).1.1.coeff q =
              st_k.1.1.coeff q + ((nextAux k st_k).1.1.coeff q - st_k.1.1.coeff q)
            ring
          have h4 :=
            norm_galerkinUpgradeSubspace_four_le (one_le_galerkinScale hN₀_1 (k + 1)) h_diff
          have hdiff_bound :
              ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ (k + 1)) (s' := s + 4)
                  h_diff.1 (mem_galerkinSubspace_iff.mp h_diff.2)‖ ≤ term4 k := by
            calc ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ (k + 1)) (s' := s + 4)
                    h_diff.1 (mem_galerkinSubspace_iff.mp h_diff.2)‖
                ≤ galerkinScale N₀ (k + 1) ^ 4 * ‖h_diff‖ := by
                  simpa [galerkinUpgradeSubspace_apply] using h4
              _ ≤ galerkinScale N₀ (k + 1) ^ 4 * stepBallRadius lam mu α p δ N₀ f k :=
                  mul_le_mul_of_nonneg_left (nextAux k st_k).2.2
                    (pow_nonneg (galerkinScale_pos hN₀_1 (k + 1)).le 4)
              _ = term4 k := by
                  rw [stepBallRadius_def]; dsimp only [term4]; rw [galerkinScale_succ]; ring
          rw [hsplit, Finset.sum_range_succ, ← add_assoc]
          exact (norm_add_le _ _).trans
            (add_le_add ((norm_inclusionZeroMean_le _ _ _).trans st_k.2.2) hdiff_bound)⟩)
      n
  refine ⟨fun n ↦ (build n).1,
    fun n ↦ (build n).2.1,
    fun n ↦ (build n).2.2.trans (hpartial_le_one n),
    (Classical.choose_spec h0_ex).2.1,
    fun l ↦ (nextAux l (build l)).2.2⟩

/-- **Lemma 4.1 (Inductive lemma)** (`\label{le:iterative}`, `main.tex` lines 752–776, 966–980):
for $\rho_0 > 0$, $s > \nu / 2$, $\lambda > 0$, $\mu \ge 0$, $\alpha > 0$, $p \in (1/2, 1)$,
$\tau > \nu - 1$, $N_0 \ge \mathrm{initBaseCutoff}$, $0 < \delta \le 1$,
$\varepsilon \in \Lambda_\delta = [\delta/2, \delta]$, $|\omega| \le 1$, and sufficiently small
$\delta^{\min\{2p-1, 1-p\}}$, there exists a sequence $v_n \in H_{N_n}(\rho_n, s)$ solving
`(\mathcal{P}_n)` for all $n \in \mathbb{N}$ such that $\|v_n\|_{\rho_n, s+4} \le 1$,
`\eqref{prior}` ($\|v_n\|_{\rho_{n+1}, s+\tau+6} \le 1$), `\eqref{initial}`, and
`\eqref{iteration}` hold for all $n, l \in \mathbb{N}$. -/
theorem lemma_4_1_iterative {ν d : ℕ} {ρ₀ s lam mu α p τ δ : ℝ} (hρ₀ : 0 < ρ₀)
    (hs : (ν : ℝ) / 2 < s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (hτ : (ν : ℝ) - 1 < τ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ε : ℝ) (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (f : BeamZeroMeanSpace ν d ρ₀ s) {N₀ : ℝ}
    (hN₀ : initBaseCutoff ν d ρ₀ s lam mu α ≤ N₀)
    (hinit : δ ^ min (2 * p - 1) (1 - p) * initSmallConst ν d lam mu α N₀ f ≤ 1)
    (hstep : δ ^ min (2 * p - 1) (1 - p) * stepSmallConst ν d lam mu α N₀ f ≤ 1)
    (hprior : δ ^ min (2 * p - 1) (1 - p) *
      (priorSobolevConst ρ₀ τ * initRadiusConst lam mu α f * N₀ ^ 12) ≤ 1) :
    ∃ vSeq : ∀ n : ℕ, galerkinSubspace ν d (analyticStripSeq ρ₀ n) s (galerkinScale N₀ n),
      (∀ n : ℕ,
        galerkinBeamResidual (analyticStripSeq_pos hρ₀ n).le hs lam mu α p ε ω
          (inclusionZeroMean (analyticStripSeq_le_init hρ₀ n) (le_refl s) f)
          (galerkinScale N₀ n) (vSeq n) = 0) ∧
      (∀ n : ℕ,
        ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ n) (s' := s + 4)
          (vSeq n).1 (mem_galerkinSubspace_iff.mp (vSeq n).2)‖ ≤ 1) ∧
      (∀ n : ℕ,
        ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ (n + 1)) (s' := s + τ + 6)
          (vSeq n).1 (mem_galerkinSubspace_iff.mp (vSeq n).2)‖ ≤ 1) ∧
      ‖vSeq 0‖ ≤ δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 12 ∧
      (∀ l : ℕ,
        ‖(vSeq (l + 1)).1 -
          inclusionZeroMean (analyticStripSeq_succ_le hρ₀ l) (le_refl s) (vSeq l).1‖ ≤
          stepBallRadius lam mu α p δ N₀ f l) := by
  obtain ⟨vSeq, hres, hbound4, hv0, hincr⟩ :=
    lemma_4_1_galerkin_seq hρ₀ hs hlam hmu hα hp1 hp2 hδ hδ1 ε hε hω f hN₀ hinit hstep
  have hN₀_1 : 1 ≤ N₀ := (one_le_initBaseCutoff ν d ρ₀ s lam mu α).trans hN₀
  have hN₀_nn : 0 ≤ N₀ := zero_le_one.trans hN₀_1
  have hν : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
  have hτ6_pos : 0 < τ + 6 := by linarith
  have hs_le : s ≤ s + τ + 6 := by linarith
  have hs_diff : s + τ + 6 - s = τ + 6 := by ring
  have hθ_pos : 0 < stripStepConst ρ₀ := stripStepConst_pos hρ₀
  have hgain_pos : 0 < initStripGainConst ρ₀ τ := initStripGainConst_pos hρ₀ (by linarith)
  have hΘ₀_pos : 0 < initRadiusConst lam mu α f := initRadiusConst_pos hs hlam hmu hα f
  let A : ℝ := δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 12
  have hA_nn : 0 ≤ A := by positivity
  refine ⟨vSeq, hres, hbound4, fun n ↦ ?_, hv0, hincr⟩
  have hpartial_prior : ∀ m : ℕ, m ≤ n →
      ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ (n + 1)) (s' := s + τ + 6)
          (vSeq m).1 (mem_galerkinSubspace_iff.mp (vSeq m).2)‖ ≤
        initStripGainConst ρ₀ τ * A *
          (1 + ∑ l ∈ Finset.range m, (l + 2 : ℝ) ^ (2 * (τ + 6)) *
            Real.exp (-(3 / 2 : ℝ) ^ (l + 1))) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, mul_one]
      have hρ_lt : analyticStripSeq ρ₀ (n + 1) < analyticStripSeq ρ₀ 0 :=
        (analyticStripSeq_antitone hρ₀ (Nat.succ_le_succ (Nat.zero_le n))).trans_lt
          (analyticStripSeq_succ_lt hρ₀ 0)
      have hloss := norm_galerkinUpgrade_stripLoss_le hρ_lt hs_le
        (mem_galerkinSubspace_iff.mp (vSeq 0).2)
      rw [hs_diff] at hloss
      have hsub_ge : stripStepConst ρ₀ ≤
          analyticStripSeq ρ₀ 0 - analyticStripSeq ρ₀ (n + 1) := by
        have h1 : analyticStripSeq ρ₀ (n + 1) ≤ analyticStripSeq ρ₀ 1 :=
          analyticStripSeq_antitone hρ₀ (Nat.succ_le_succ (Nat.zero_le n))
        have h01 : analyticStripSeq ρ₀ 0 - analyticStripSeq ρ₀ 1 = stripStepConst ρ₀ := by
          rw [analyticStripSeq_sub_succ]; simp
        linarith
      have hrpow_le : (analyticStripSeq ρ₀ 0 - analyticStripSeq ρ₀ (n + 1)) ^ (-(τ + 6)) ≤
          stripStepConst ρ₀ ^ (-(τ + 6)) :=
        Real.rpow_le_rpow_of_nonpos hθ_pos hsub_ge (by linarith)
      have hconst_le : ((τ + 6) / Real.exp 1) ^ (τ + 6) *
          (analyticStripSeq ρ₀ 0 - analyticStripSeq ρ₀ (n + 1)) ^ (-(τ + 6)) ≤
          initStripGainConst ρ₀ τ := by
        rw [initStripGainConst_def]
        exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      calc ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ (n + 1)) (s' := s + τ + 6)
              (vSeq 0).1 (mem_galerkinSubspace_iff.mp (vSeq 0).2)‖
          ≤ ((τ + 6) / Real.exp 1) ^ (τ + 6) *
              (analyticStripSeq ρ₀ 0 - analyticStripSeq ρ₀ (n + 1)) ^ (-(τ + 6)) *
              ‖vSeq 0‖ := hloss
        _ ≤ initStripGainConst ρ₀ τ * A :=
            mul_le_mul hconst_le hv0 (norm_nonneg _) hgain_pos.le
    | succ m ih =>
      have hm_le : m ≤ n := Nat.le_of_succ_le hm
      have ih_m := ih hm_le
      let d_m : galerkinSubspace ν d (analyticStripSeq ρ₀ (m + 1)) s
          (galerkinScale N₀ (m + 1)) :=
        ⟨(vSeq (m + 1)).1 -
            inclusionZeroMean (analyticStripSeq_succ_le hρ₀ m) (le_refl s) (vSeq m).1,
          sub_mem (vSeq (m + 1)).2
            (fun k j hgt ↦ by
              rw [coeff_inclusionZeroMean]
              exact (mem_galerkinSubspace_iff.mp (vSeq m).2) k j
                ((galerkinScale_mono hN₀_1 (Nat.le_succ m)).trans_lt hgt))⟩
      have hsplit :
          galerkinUpgrade (ρ' := analyticStripSeq ρ₀ (n + 1)) (s' := s + τ + 6)
              (vSeq (m + 1)).1 (mem_galerkinSubspace_iff.mp (vSeq (m + 1)).2) =
            galerkinUpgrade (ρ' := analyticStripSeq ρ₀ (n + 1)) (s' := s + τ + 6)
              (vSeq m).1 (mem_galerkinSubspace_iff.mp (vSeq m).2) +
            galerkinUpgrade (ρ' := analyticStripSeq ρ₀ (n + 1)) (s' := s + τ + 6)
              d_m.1 (mem_galerkinSubspace_iff.mp d_m.2) := by
        ext q
        simp only [BeamZeroMeanSpace.coeff_add, coeff_galerkinUpgrade]
        change (vSeq (m + 1)).1.coeff q =
          (vSeq m).1.coeff q + ((vSeq (m + 1)).1.coeff q - (vSeq m).1.coeff q)
        ring
      have hρ_lt : analyticStripSeq ρ₀ (n + 1) < analyticStripSeq ρ₀ (m + 1) :=
        (analyticStripSeq_antitone hρ₀ (Nat.succ_le_succ hm)).trans_lt
          (analyticStripSeq_succ_lt hρ₀ (m + 1))
      have hloss := norm_galerkinUpgrade_stripLoss_le hρ_lt hs_le
        (mem_galerkinSubspace_iff.mp d_m.2)
      rw [hs_diff] at hloss
      have hm2_pos : (0 : ℝ) < ((m + 2 : ℝ) ^ 2) := by positivity
      have hsub_ge : stripStepConst ρ₀ / ((m + 2 : ℝ) ^ 2) ≤
          analyticStripSeq ρ₀ (m + 1) - analyticStripSeq ρ₀ (n + 1) := by
        have hle : analyticStripSeq ρ₀ (n + 1) ≤ analyticStripSeq ρ₀ (m + 2) :=
          analyticStripSeq_antitone hρ₀ (Nat.succ_le_succ hm)
        have hstep_sub : analyticStripSeq ρ₀ (m + 1) - analyticStripSeq ρ₀ (m + 2) =
            stripStepConst ρ₀ / ((m + 2 : ℝ) ^ 2) := by
          rw [analyticStripSeq_sub_succ]
          congr 1; push_cast; ring
        linarith
      have hdiv_pos : 0 < stripStepConst ρ₀ / ((m + 2 : ℝ) ^ 2) := div_pos hθ_pos hm2_pos
      have hrpow_le : (analyticStripSeq ρ₀ (m + 1) - analyticStripSeq ρ₀ (n + 1)) ^ (-(τ + 6)) ≤
          stripStepConst ρ₀ ^ (-(τ + 6)) * (m + 2 : ℝ) ^ (2 * (τ + 6)) := by
        calc (analyticStripSeq ρ₀ (m + 1) - analyticStripSeq ρ₀ (n + 1)) ^ (-(τ + 6))
            ≤ (stripStepConst ρ₀ / ((m + 2 : ℝ) ^ 2)) ^ (-(τ + 6)) :=
              Real.rpow_le_rpow_of_nonpos hdiv_pos hsub_ge (by linarith)
          _ = stripStepConst ρ₀ ^ (-(τ + 6)) * ((m + 2 : ℝ) ^ 2) ^ (τ + 6) := by
              rw [Real.rpow_neg hdiv_pos.le, Real.div_rpow hθ_pos.le hm2_pos.le, inv_div,
                div_eq_mul_inv, ← Real.rpow_neg hθ_pos.le, mul_comm]
          _ = stripStepConst ρ₀ ^ (-(τ + 6)) * (m + 2 : ℝ) ^ (2 * (τ + 6)) := by
              congr 1
              rw [← Real.rpow_natCast ((m : ℝ) + 2) 2, ← Real.rpow_mul (by linarith)]
              ring_nf
      have hd_norm : ‖d_m‖ ≤ A * Real.exp (-(3 / 2 : ℝ) ^ (m + 1)) := by
        have h1 : ‖d_m‖ ≤ stepBallRadius lam mu α p δ N₀ f m := hincr m
        have h2 := stepBallRadius_le_init (p := p) hs hlam hmu hα hδ hN₀_nn f m
        exact h1.trans h2
      have hd_bound :
          ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ (n + 1)) (s' := s + τ + 6)
              d_m.1 (mem_galerkinSubspace_iff.mp d_m.2)‖ ≤
            initStripGainConst ρ₀ τ * A *
              ((m + 2 : ℝ) ^ (2 * (τ + 6)) * Real.exp (-(3 / 2 : ℝ) ^ (m + 1))) := by
        have hc_le : ((τ + 6) / Real.exp 1) ^ (τ + 6) *
            (analyticStripSeq ρ₀ (m + 1) - analyticStripSeq ρ₀ (n + 1)) ^ (-(τ + 6)) ≤
            initStripGainConst ρ₀ τ * (m + 2 : ℝ) ^ (2 * (τ + 6)) := by
          rw [initStripGainConst_def, mul_assoc]
          exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
        calc ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ (n + 1)) (s' := s + τ + 6)
                d_m.1 (mem_galerkinSubspace_iff.mp d_m.2)‖
            ≤ ((τ + 6) / Real.exp 1) ^ (τ + 6) *
                (analyticStripSeq ρ₀ (m + 1) - analyticStripSeq ρ₀ (n + 1)) ^ (-(τ + 6)) *
                ‖d_m‖ := hloss
          _ ≤ (initStripGainConst ρ₀ τ * (m + 2 : ℝ) ^ (2 * (τ + 6))) *
                (A * Real.exp (-(3 / 2 : ℝ) ^ (m + 1))) :=
              mul_le_mul hc_le hd_norm (norm_nonneg _) (by positivity)
          _ = initStripGainConst ρ₀ τ * A *
                ((m + 2 : ℝ) ^ (2 * (τ + 6)) * Real.exp (-(3 / 2 : ℝ) ^ (m + 1))) := by ring
      rw [hsplit]
      calc ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ (n + 1)) (s' := s + τ + 6)
              (vSeq m).1 (mem_galerkinSubspace_iff.mp (vSeq m).2) +
            galerkinUpgrade (ρ' := analyticStripSeq ρ₀ (n + 1)) (s' := s + τ + 6)
              d_m.1 (mem_galerkinSubspace_iff.mp d_m.2)‖
          ≤ ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ (n + 1)) (s' := s + τ + 6)
                (vSeq m).1 (mem_galerkinSubspace_iff.mp (vSeq m).2)‖ +
              ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ (n + 1)) (s' := s + τ + 6)
                d_m.1 (mem_galerkinSubspace_iff.mp d_m.2)‖ := norm_add_le _ _
        _ ≤ initStripGainConst ρ₀ τ * A *
              (1 + ∑ l ∈ Finset.range m, (l + 2 : ℝ) ^ (2 * (τ + 6)) *
                Real.exp (-(3 / 2 : ℝ) ^ (l + 1))) +
              initStripGainConst ρ₀ τ * A *
                ((m + 2 : ℝ) ^ (2 * (τ + 6)) * Real.exp (-(3 / 2 : ℝ) ^ (m + 1))) :=
            add_le_add ih_m hd_bound
        _ = initStripGainConst ρ₀ τ * A *
              (1 + ∑ l ∈ Finset.range (m + 1), (l + 2 : ℝ) ^ (2 * (τ + 6)) *
                Real.exp (-(3 / 2 : ℝ) ^ (l + 1))) := by
            rw [Finset.sum_range_succ]; ring
  have hsum_le := sum_succ_chi_decay_le (2 * (τ + 6)) n
  calc ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ (n + 1)) (s' := s + τ + 6)
          (vSeq n).1 (mem_galerkinSubspace_iff.mp (vSeq n).2)‖
      ≤ initStripGainConst ρ₀ τ * A *
          (1 + ∑ l ∈ Finset.range n, (l + 2 : ℝ) ^ (2 * (τ + 6)) *
            Real.exp (-(3 / 2 : ℝ) ^ (l + 1))) := hpartial_prior n le_rfl
    _ ≤ initStripGainConst ρ₀ τ * A * (1 + chiDecaySup (2 * (τ + 6))) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hsum_le 1) (by positivity)
    _ = δ ^ min (2 * p - 1) (1 - p) *
          (priorSobolevConst ρ₀ τ * initRadiusConst lam mu α f * N₀ ^ 12) := by
        dsimp only [A]; rw [priorSobolevConst_def]; ring
    _ ≤ 1 := hprior

/-- Convenient `nashMoserSmallConst` specialization of `lemma_4_1_iterative`. -/
theorem lemma_4_1_iterative_of_small {ν d : ℕ} {ρ₀ s lam mu α p τ δ : ℝ} (hρ₀ : 0 < ρ₀)
    (hs : (ν : ℝ) / 2 < s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (hτ : (ν : ℝ) - 1 < τ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ε : ℝ) (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (f : BeamZeroMeanSpace ν d ρ₀ s) {N₀ : ℝ}
    (hN₀ : initBaseCutoff ν d ρ₀ s lam mu α ≤ N₀)
    (hsmall : δ ^ min (2 * p - 1) (1 - p) * nashMoserSmallConst ν d lam mu α τ N₀ f ≤ 1) :
    ∃ vSeq : ∀ n : ℕ, galerkinSubspace ν d (analyticStripSeq ρ₀ n) s (galerkinScale N₀ n),
      (∀ n : ℕ,
        galerkinBeamResidual (analyticStripSeq_pos hρ₀ n).le hs lam mu α p ε ω
          (inclusionZeroMean (analyticStripSeq_le_init hρ₀ n) (le_refl s) f)
          (galerkinScale N₀ n) (vSeq n) = 0) ∧
      (∀ n : ℕ,
        ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ n) (s' := s + 4)
          (vSeq n).1 (mem_galerkinSubspace_iff.mp (vSeq n).2)‖ ≤ 1) ∧
      (∀ n : ℕ,
        ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ (n + 1)) (s' := s + τ + 6)
          (vSeq n).1 (mem_galerkinSubspace_iff.mp (vSeq n).2)‖ ≤ 1) ∧
      ‖vSeq 0‖ ≤ δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 12 ∧
      (∀ l : ℕ,
        ‖(vSeq (l + 1)).1 -
          inclusionZeroMean (analyticStripSeq_succ_le hρ₀ l) (le_refl s) (vSeq l).1‖ ≤
          stepBallRadius lam mu α p δ N₀ f l) := by
  obtain ⟨hinit, hstep, hprior⟩ := small_bounds_of_nashMoserSmallConst hδ f hsmall
  exact lemma_4_1_iterative hρ₀ hs hlam hmu hα hp1 hp2 hτ hδ hδ1 ε hε hω f hN₀ hinit hstep
    hprior

/-! ### Part 4 — Analytic $H^{\rho_0/2, s}_0$ and $C^\infty$ PDE convergence -/

/-- Strong $\widetilde{H}^{\rho, s}_0$ tail convergence $\mathcal{P}_{N_n}^\perp u \to 0$ as
$N_n \to \infty$ for arbitrary $\rho, s \in \mathbb{R}$ (in particular $0 \le \rho$ and
$\rho = \rho_0 / 2$). -/
theorem tendsto_galerkinOrthProj_zero {ν d : ℕ} {ρ s : ℝ}
    (u : BeamZeroMeanSpace ν d ρ s) {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ galerkinOrthProj ν d ρ s (N n) u) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let f : (Fin ν → ℤ) × (Fin d → ℤ) → ℝ := fun p ↦
    ‖u.coeff p * (spaceWeight ρ s p : ℂ)‖ ^ (2 : ℝ≥0∞).toReal
  have hf_nonneg : ∀ p, 0 ≤ f p := fun _ ↦ by positivity
  have hsum : Summable f := u.mem_weighted_l2.summable (by norm_num)
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp hsum.hasSum (ε ^ 2 / 2) (by positivity))
  have hS0 := hS S le_rfl
  rw [Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (hsum.sum_le_tsum S fun _ _ ↦ hf_nonneg _))] at hS0
  let M_supp : ℝ := ∑ p ∈ S, spatiotemporalBracket p.1 p.2
  refine (hN.eventually_ge_atTop M_supp).mono fun n hn ↦ ?_
  rw [dist_zero_right]
  have hnorm_sq : ‖galerkinOrthProj ν d ρ s (N n) u‖ ^ 2 ≤ ε ^ 2 / 2 := by
    have hsum_proj : Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
        ‖(galerkinOrthProj ν d ρ s (N n) u).coeff p * (spaceWeight ρ s p : ℂ)‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (galerkinOrthProj ν d ρ s (N n) u).mem_weighted_l2.summable (by norm_num)
    have hsq_eq : ‖galerkinOrthProj ν d ρ s (N n) u‖ ^ 2 =
        ∑' p, ‖(galerkinOrthProj ν d ρ s (N n) u).coeff p * (spaceWeight ρ s p : ℂ)‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        (BeamSpace.toLpHom (galerkinOrthProj ν d ρ s (N n) u).toBeamSpace)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
      exact h
    rw [hsq_eq]
    refine hsum_proj.tsum_le_of_sum_le fun T ↦ ?_
    have hsub :
        ∑ p ∈ T, ‖(galerkinOrthProj ν d ρ s (N n) u).coeff p * (spaceWeight ρ s p : ℂ)‖ ^ 2 ≤
        ∑ p ∈ T \ S, f p := by
      conv_lhs =>
        rw [← Finset.sdiff_union_inter T S, Finset.sum_union (Finset.disjoint_sdiff_inter T S)]
      have hinter : ∑ p ∈ T ∩ S,
          ‖(galerkinOrthProj ν d ρ s (N n) u).coeff p * (spaceWeight ρ s p : ℂ)‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hpS : p ∈ S := (Finset.mem_inter.mp hp).2
        have hbr : spatiotemporalBracket p.1 p.2 ≤ N n :=
          (Finset.single_le_sum (fun q _ ↦ (spatiotemporalBracket_pos q.1 q.2).le) hpS).trans hn
        simp [coeff_galerkinOrthProj, not_lt.mpr hbr]
      rw [hinter, add_zero]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      dsimp only [f]
      rw [coeff_galerkinOrthProj]
      split_ifs <;> simp [sq_nonneg]
    have hdiff_le : ∑ p ∈ T \ S, f p ≤ (∑' p, f p) - ∑ p ∈ S, f p := by
      have hdisj : Disjoint (T \ S) S := Finset.sdiff_disjoint
      have hunion := hsum.sum_le_tsum (T \ S ∪ S) fun _ _ ↦ hf_nonneg _
      rw [Finset.sum_union hdisj] at hunion
      linarith
    exact hsub.trans (hdiff_le.trans hS0.le)
  have hlt_sq : ‖galerkinOrthProj ν d ρ s (N n) u‖ ^ 2 < ε ^ 2 := by linarith [sq_pos_of_pos hε]
  nlinarith [norm_nonneg (galerkinOrthProj ν d ρ s (N n) u)]

private lemma tendsto_galerkinScale_atTop {N₀ : ℝ} (hN₀ : 1 ≤ N₀) :
    Tendsto (galerkinScale N₀) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  rw [galerkinScale_def]
  exact le_mul_of_one_le_left (pow_nonneg zero_le_two n) hN₀

/-- **Analytic ($H^{\rho_0/2, s}_0$) and $C^\infty$ zero-spatial-mean solution of the nonlinear
plate PDE** (`main.tex` lines 982–995): under the hypotheses of `lemma_4_1_galerkin_seq`, the
Nash–Moser approximations $v_n$ converge in $\widetilde{H}^{\rho_0/2, s+k}_0$ for every
$k \in \mathbb{N}$ to a compatible family $v(k) \in \widetilde{H}^{\rho_0/2, s+k}_0$ solving
$\mathcal{F}(\varepsilon, \omega, v(4)) = 0$ in $\widetilde{H}^{\rho_0/2, s}_0$. -/
theorem exists_smooth_zeroMean_beam_sol {ν d : ℕ} {ρ₀ s lam mu α p δ : ℝ} (hρ₀ : 0 < ρ₀)
    (hs : (ν : ℝ) / 2 < s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ε : ℝ) (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (f : BeamZeroMeanSpace ν d ρ₀ s) {N₀ : ℝ}
    (hN₀ : initBaseCutoff ν d ρ₀ s lam mu α ≤ N₀)
    (hinit : δ ^ min (2 * p - 1) (1 - p) * initSmallConst ν d lam mu α N₀ f ≤ 1)
    (hstep : δ ^ min (2 * p - 1) (1 - p) * stepSmallConst ν d lam mu α N₀ f ≤ 1) :
    ∃ v : ∀ k : ℕ, BeamZeroMeanSpace ν d (ρ₀ / 2) (s + (k : ℝ)),
      (∀ k : ℕ, ∀ q, (v k).coeff q = (v 0).coeff q) ∧
      beamNonlinearOp (half_pos hρ₀).le hs lam mu α p ε ω
        (inclusionZeroMean (half_le_self hρ₀.le) (le_refl s) f) (v 4) = 0 := by
  obtain ⟨vSeq, hres, _, _, hincr⟩ :=
    lemma_4_1_galerkin_seq hρ₀ hs hlam hmu hα hp1 hp2 hδ hδ1 ε hε hω f hN₀ hinit hstep
  have hN₀_1 : 1 ≤ N₀ := (one_le_initBaseCutoff ν d ρ₀ s lam mu α).trans hN₀
  have hρ_half_pos : 0 < ρ₀ / 2 := half_pos hρ₀
  let uSeq (k n : ℕ) : BeamZeroMeanSpace ν d (ρ₀ / 2) (s + (k : ℝ)) :=
    inclusionZeroMean (half_lt_analyticStripSeq hρ₀ n).le (le_refl _)
      (galerkinUpgrade (ρ' := analyticStripSeq ρ₀ n) (s' := s + (k : ℝ))
        (vSeq n).1 (mem_galerkinSubspace_iff.mp (vSeq n).2))
  have huSeq_coeff : ∀ (k n : ℕ) (q : (Fin ν → ℤ) × (Fin d → ℤ)),
      (uSeq k n).coeff q = (vSeq n).1.coeff q := fun _ _ _ ↦ rfl
  have hcauchy : ∀ k : ℕ, CauchySeq (uSeq k) := by
    intro k
    let C_k : ℝ := δ ^ min (2 * p - 1) (1 - p) * stepRadiusConst lam mu α f * N₀ ^ 12 *
      ((k : ℝ) / Real.exp 1) ^ (k : ℝ) * stripStepConst ρ₀ ^ (-(k : ℝ))
    have hC_k : 0 ≤ C_k := by
      have hΘ₁ := (stepRadiusConst_pos hs hlam hmu hα f).le
      have hθ := (stripStepConst_pos hρ₀).le
      positivity
    have hsum_chi : Summable fun n : ℕ ↦
        (n + 2 : ℝ) ^ (2 * (k : ℝ)) * Real.exp (-(3 / 2 : ℝ) ^ (n + 1)) := by
      have hshift := (summable_nat_add_iff
        (f := fun m : ℕ ↦ (m + 1 : ℝ) ^ (2 * (k : ℝ)) * Real.exp (-(3 / 2 : ℝ) ^ m)) 1).mpr
        (summable_chi_decay (2 * (k : ℝ)))
      refine hshift.congr fun n ↦ ?_
      rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n + 2 : ℝ) by push_cast; ring]
    have hsum_step : Summable fun n : ℕ ↦
        C_k * ((n + 2 : ℝ) ^ (2 * (k : ℝ)) * Real.exp (-(3 / 2 : ℝ) ^ (n + 1))) :=
      hsum_chi.mul_left C_k
    refine cauchySeq_of_summable_dist (Summable.of_nonneg_of_le
      (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hsum_step)
    rw [dist_comm, dist_eq_norm]
    let d_sub : galerkinSubspace ν d (analyticStripSeq ρ₀ (n + 1)) s
        (galerkinScale N₀ (n + 1)) :=
      ⟨(vSeq (n + 1)).1 -
          inclusionZeroMean (analyticStripSeq_succ_le hρ₀ n) (le_refl s) (vSeq n).1,
        sub_mem (vSeq (n + 1)).2
          (fun k' j' hgt ↦ by
            rw [coeff_inclusionZeroMean]
            exact (mem_galerkinSubspace_iff.mp (vSeq n).2) k' j'
              ((galerkinScale_mono hN₀_1 (Nat.le_succ n)).trans_lt hgt))⟩
    have hup_eq : uSeq k (n + 1) - uSeq k n =
        galerkinUpgrade (ρ' := ρ₀ / 2) (s' := s + (k : ℝ))
          d_sub.1 (mem_galerkinSubspace_iff.mp d_sub.2) := by
      ext q; rfl
    rw [hup_eq]
    have hρ_lt : ρ₀ / 2 < analyticStripSeq ρ₀ (n + 1) := half_lt_analyticStripSeq hρ₀ (n + 1)
    have hloss := norm_galerkinUpgrade_stripLoss_le hρ_lt
      (le_add_of_nonneg_right (Nat.cast_nonneg k)) (mem_galerkinSubspace_iff.mp d_sub.2)
    rw [show s + (k : ℝ) - s = (k : ℝ) by ring] at hloss
    have hsub_ge : stripStepConst ρ₀ / ((n + 2 : ℝ) ^ 2) ≤
        analyticStripSeq ρ₀ (n + 1) - ρ₀ / 2 := by
      have h := analyticStripSeq_sub_half_ge hρ₀ (n + 1)
      rwa [show ((n + 1 : ℕ) : ℝ) + 1 = (n + 2 : ℝ) by push_cast; ring] at h
    have hθ := stripStepConst_pos hρ₀
    have hn2_sq : (0 : ℝ) < (n + 2 : ℝ) ^ 2 := by positivity
    have hdiv_pos : 0 < stripStepConst ρ₀ / ((n + 2 : ℝ) ^ 2) := div_pos hθ hn2_sq
    have hrpow_le : (analyticStripSeq ρ₀ (n + 1) - ρ₀ / 2) ^ (-(k : ℝ)) ≤
        stripStepConst ρ₀ ^ (-(k : ℝ)) * (n + 2 : ℝ) ^ (2 * (k : ℝ)) := by
      calc (analyticStripSeq ρ₀ (n + 1) - ρ₀ / 2) ^ (-(k : ℝ))
          ≤ (stripStepConst ρ₀ / ((n + 2 : ℝ) ^ 2)) ^ (-(k : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hdiv_pos hsub_ge (by linarith [Nat.cast_nonneg (α := ℝ) k])
        _ = stripStepConst ρ₀ ^ (-(k : ℝ)) * ((n + 2 : ℝ) ^ 2) ^ (k : ℝ) := by
            rw [Real.rpow_neg hdiv_pos.le, Real.div_rpow hθ.le hn2_sq.le, inv_div,
              div_eq_mul_inv, ← Real.rpow_neg hθ.le, mul_comm]
        _ = stripStepConst ρ₀ ^ (-(k : ℝ)) * (n + 2 : ℝ) ^ (2 * (k : ℝ)) := by
            congr 1
            rw [← Real.rpow_natCast ((n : ℝ) + 2) 2, ← Real.rpow_mul (by linarith)]
            ring_nf
    calc ‖galerkinUpgrade (ρ' := ρ₀ / 2) (s' := s + (k : ℝ))
            d_sub.1 (mem_galerkinSubspace_iff.mp d_sub.2)‖
        ≤ ((k : ℝ) / Real.exp 1) ^ (k : ℝ) *
            (analyticStripSeq ρ₀ (n + 1) - ρ₀ / 2) ^ (-(k : ℝ)) * ‖d_sub‖ := hloss
      _ ≤ ((k : ℝ) / Real.exp 1) ^ (k : ℝ) *
            (stripStepConst ρ₀ ^ (-(k : ℝ)) * (n + 2 : ℝ) ^ (2 * (k : ℝ))) *
            stepBallRadius lam mu α p δ N₀ f n :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
            (hincr n) (norm_nonneg _) (by positivity)
      _ = C_k * ((n + 2 : ℝ) ^ (2 * (k : ℝ)) * Real.exp (-(3 / 2 : ℝ) ^ (n + 1))) := by
          rw [stepBallRadius_def]; dsimp only [C_k]; ring
  let v : ∀ k : ℕ, BeamZeroMeanSpace ν d (ρ₀ / 2) (s + (k : ℝ)) :=
    fun k ↦ Classical.choose (cauchySeq_tendsto_of_complete (hcauchy k))
  have hv_lim : ∀ k : ℕ, Tendsto (uSeq k) atTop (𝓝 (v k)) :=
    fun k ↦ Classical.choose_spec (cauchySeq_tendsto_of_complete (hcauchy k))
  have hcoeff_compat : ∀ (k : ℕ) (q : (Fin ν → ℤ) × (Fin d → ℤ)),
      (v k).coeff q = (v 0).coeff q := by
    intro k q
    have hcont_eval : ∀ r : ℝ,
        Continuous fun u : BeamZeroMeanSpace ν d (ρ₀ / 2) r ↦ u.coeff q := by
      intro r
      refine (LipschitzWith.of_dist_le_mul
        (K := Real.toNNReal (spaceWeight (ρ₀ / 2) r q)⁻¹) fun u w ↦ ?_).continuous
      rw [dist_eq_norm, dist_eq_norm, ← BeamZeroMeanSpace.coeff_sub]
      have hbd := BeamZeroMeanSpace.norm_coeff_le (u - w) q
      have hw := spaceWeight_pos (ρ₀ / 2) r q
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hw.le)]
      refine (le_inv_mul_iff₀ hw).mpr ?_
      simpa [spaceWeight_def, mul_comm, mul_left_comm, mul_assoc] using hbd
    have ht1 : Tendsto (fun n ↦ (uSeq k n).coeff q) atTop (𝓝 ((v k).coeff q)) :=
      (hcont_eval (s + (k : ℝ))).continuousAt.tendsto.comp (hv_lim k)
    have ht0 : Tendsto (fun n ↦ (uSeq 0 n).coeff q) atTop (𝓝 ((v 0).coeff q)) :=
      (hcont_eval (s + (0 : ℕ))).continuousAt.tendsto.comp (hv_lim 0)
    have heq_fn : (fun n ↦ (uSeq k n).coeff q) = (fun n ↦ (uSeq 0 n).coeff q) := by
      ext n; simp [huSeq_coeff]
    rw [heq_fn] at ht1
    exact tendsto_nhds_unique ht1 ht0
  let f_half : BeamZeroMeanSpace ν d (ρ₀ / 2) s :=
    inclusionZeroMean (half_le_self hρ₀.le) (le_refl s) f
  have hlim_L :
      Tendsto (fun n ↦ constBeamOp lam mu ε ω (uSeq 4 n)) atTop
        (𝓝 (constBeamOp lam mu ε ω (v 4))) :=
    (constBeamOp lam mu ε ω).continuous.continuousAt.tendsto.comp (hv_lim 4)
  have hlim_F_raw :
      Tendsto (fun n ↦ beamNonlin hρ_half_pos.le hs lam ω (uSeq 4 n)) atTop
        (𝓝 (beamNonlin hρ_half_pos.le hs lam ω (v 4))) :=
    (hasFDerivAt_beamNonlin hρ_half_pos.le hs lam hω (v 4)).continuousAt.tendsto.comp (hv_lim 4)
  have hlim_F :
      Tendsto (fun n ↦ galerkinProj ν d (ρ₀ / 2) s (galerkinScale N₀ n)
          (beamNonlin hρ_half_pos.le hs lam ω (uSeq 4 n))) atTop
        (𝓝 (beamNonlin hρ_half_pos.le hs lam ω (v 4))) := by
    rw [Metric.tendsto_nhds]
    intro ε' hε'
    have horth := Metric.tendsto_nhds.mp
      (tendsto_galerkinOrthProj_zero (beamNonlin hρ_half_pos.le hs lam ω (v 4))
        (tendsto_galerkinScale_atTop hN₀_1)) (ε' / 2) (half_pos hε')
    have hraw := Metric.tendsto_nhds.mp hlim_F_raw (ε' / 2) (half_pos hε')
    refine (horth.and hraw).mono fun n ⟨ho, hr⟩ ↦ ?_
    rw [dist_zero_right] at ho
    rw [dist_eq_norm] at hr ⊢
    have hdecomp :
        galerkinProj ν d (ρ₀ / 2) s (galerkinScale N₀ n)
            (beamNonlin hρ_half_pos.le hs lam ω (uSeq 4 n)) -
          beamNonlin hρ_half_pos.le hs lam ω (v 4) =
        galerkinProj ν d (ρ₀ / 2) s (galerkinScale N₀ n)
            (beamNonlin hρ_half_pos.le hs lam ω (uSeq 4 n) -
              beamNonlin hρ_half_pos.le hs lam ω (v 4)) -
          galerkinOrthProj ν d (ρ₀ / 2) s (galerkinScale N₀ n)
            (beamNonlin hρ_half_pos.le hs lam ω (v 4)) := by
      have hsplit := galerkinProj_add_galerkinOrthProj
        (N := galerkinScale N₀ n) (beamNonlin hρ_half_pos.le hs lam ω (v 4))
      calc galerkinProj ν d (ρ₀ / 2) s (galerkinScale N₀ n)
              (beamNonlin hρ_half_pos.le hs lam ω (uSeq 4 n)) -
            beamNonlin hρ_half_pos.le hs lam ω (v 4)
          = galerkinProj ν d (ρ₀ / 2) s (galerkinScale N₀ n)
              (beamNonlin hρ_half_pos.le hs lam ω (uSeq 4 n)) -
              (galerkinProj ν d (ρ₀ / 2) s (galerkinScale N₀ n)
                  (beamNonlin hρ_half_pos.le hs lam ω (v 4)) +
                galerkinOrthProj ν d (ρ₀ / 2) s (galerkinScale N₀ n)
                  (beamNonlin hρ_half_pos.le hs lam ω (v 4))) := by
            rw [hsplit]
        _ = galerkinProj ν d (ρ₀ / 2) s (galerkinScale N₀ n)
              (beamNonlin hρ_half_pos.le hs lam ω (uSeq 4 n) -
                beamNonlin hρ_half_pos.le hs lam ω (v 4)) -
            galerkinOrthProj ν d (ρ₀ / 2) s (galerkinScale N₀ n)
              (beamNonlin hρ_half_pos.le hs lam ω (v 4)) := by
            rw [map_sub]; abel
    rw [hdecomp]
    have h1 := (norm_sub_le _ _).trans_lt
      (add_lt_add ((norm_galerkinProj_le (N := galerkinScale N₀ n) _).trans_lt hr) ho)
    linarith
  have hlim_f :
      Tendsto (fun n ↦ galerkinProj ν d (ρ₀ / 2) s (galerkinScale N₀ n) f_half) atTop
        (𝓝 f_half) := by
    rw [Metric.tendsto_nhds]
    intro ε' hε'
    have horth := Metric.tendsto_nhds.mp
      (tendsto_galerkinOrthProj_zero f_half (tendsto_galerkinScale_atTop hN₀_1)) ε' hε'
    refine horth.mono fun n ho ↦ ?_
    rw [dist_zero_right] at ho
    rw [dist_eq_norm]
    have hsub : galerkinProj ν d (ρ₀ / 2) s (galerkinScale N₀ n) f_half - f_half =
        -galerkinOrthProj ν d (ρ₀ / 2) s (galerkinScale N₀ n) f_half := by
      have hsplit := galerkinProj_add_galerkinOrthProj (N := galerkinScale N₀ n) f_half
      calc galerkinProj ν d (ρ₀ / 2) s (galerkinScale N₀ n) f_half - f_half
          = galerkinProj ν d (ρ₀ / 2) s (galerkinScale N₀ n) f_half -
              (galerkinProj ν d (ρ₀ / 2) s (galerkinScale N₀ n) f_half +
                galerkinOrthProj ν d (ρ₀ / 2) s (galerkinScale N₀ n) f_half) := by rw [hsplit]
        _ = -galerkinOrthProj ν d (ρ₀ / 2) s (galerkinScale N₀ n) f_half := by abel
    rw [hsub, norm_neg]
    exact ho
  have hlim_res :
      Tendsto (fun n ↦
          constBeamOp lam mu ε ω (uSeq 4 n) +
            (ε ^ (2 * p) * α) •
              galerkinProj ν d (ρ₀ / 2) s (galerkinScale N₀ n)
                (beamNonlin hρ_half_pos.le hs lam ω (uSeq 4 n)) -
            (ε ^ (2 - p)) •
              galerkinProj ν d (ρ₀ / 2) s (galerkinScale N₀ n) f_half) atTop
        (𝓝 (beamNonlinearOp hρ_half_pos.le hs lam mu α p ε ω f_half (v 4))) := by
    rw [beamNonlinearOp_def]
    exact (hlim_L.add (hlim_F.const_smul (ε ^ (2 * p) * α))).sub
      (hlim_f.const_smul (ε ^ (2 - p)))
  have hzero_seq : ∀ n : ℕ,
      constBeamOp lam mu ε ω (uSeq 4 n) +
        (ε ^ (2 * p) * α) •
          galerkinProj ν d (ρ₀ / 2) s (galerkinScale N₀ n)
            (beamNonlin hρ_half_pos.le hs lam ω (uSeq 4 n)) -
        (ε ^ (2 - p)) •
          galerkinProj ν d (ρ₀ / 2) s (galerkinScale N₀ n) f_half = 0 := by
    intro n
    have h0 := congr_arg (fun z : galerkinSubspace ν d (analyticStripSeq ρ₀ n) s
        (galerkinScale N₀ n) ↦ z.1) (hres n)
    ext q
    have hq := congr_arg (fun w : BeamZeroMeanSpace ν d (analyticStripSeq ρ₀ n) s ↦
      w.coeff q) h0
    rw [coe_galerkinBeamResidual, BeamZeroMeanSpace.coeff_sub, BeamZeroMeanSpace.coeff_add,
      BeamZeroMeanSpace.coeff_smul, BeamZeroMeanSpace.coeff_smul] at hq
    simp only [Submodule.coe_zero, BeamZeroMeanSpace.coeff_zero] at hq
    rw [BeamZeroMeanSpace.coeff_sub, BeamZeroMeanSpace.coeff_add,
      BeamZeroMeanSpace.coeff_smul, BeamZeroMeanSpace.coeff_smul, BeamZeroMeanSpace.coeff_zero]
    have hL_eq : (constBeamOp lam mu ε ω (uSeq 4 n)).coeff q =
        (constBeamOp lam mu ε ω (galerkinUpgrade (ρ' := analyticStripSeq ρ₀ n) (s' := s + 4)
          (vSeq n).1 (vSeq n).2)).coeff q := rfl
    have hF_eq : (galerkinProj ν d (ρ₀ / 2) s (galerkinScale N₀ n)
        (beamNonlin hρ_half_pos.le hs lam ω (uSeq 4 n))).coeff q =
        (galerkinProj ν d (analyticStripSeq ρ₀ n) s (galerkinScale N₀ n)
          (beamNonlin (analyticStripSeq_pos hρ₀ n).le hs lam ω
            (galerkinUpgrade (ρ' := analyticStripSeq ρ₀ n) (s' := s + 4)
              (vSeq n).1 (vSeq n).2))).coeff q := by
      have hincl :
          beamNonlin hρ_half_pos.le hs lam ω (uSeq 4 n) =
            inclusionZeroMean (half_lt_analyticStripSeq hρ₀ n).le (le_refl s)
              (beamNonlin (analyticStripSeq_pos hρ₀ n).le hs lam ω
                (galerkinUpgrade (ρ' := analyticStripSeq ρ₀ n) (s' := s + 4)
                  (vSeq n).1 (vSeq n).2)) :=
        (beamNonlin_inclusion (analyticStripSeq_pos hρ₀ n).le hρ_half_pos.le
          (half_lt_analyticStripSeq hρ₀ n).le hs hs (le_refl s) lam ω _).symm
      rw [hincl, coeff_galerkinProj, coeff_galerkinProj, coeff_inclusionZeroMean]
    have hf_eq : (galerkinProj ν d (ρ₀ / 2) s (galerkinScale N₀ n) f_half).coeff q =
        (galerkinProj ν d (analyticStripSeq ρ₀ n) s (galerkinScale N₀ n)
          (inclusionZeroMean (analyticStripSeq_le_init hρ₀ n) (le_refl s) f)).coeff q := by
      simp only [coeff_galerkinProj]; rfl
    rw [hL_eq, hF_eq, hf_eq]
    exact hq
  have hfn_eq :
      (fun n : ℕ ↦
        constBeamOp lam mu ε ω (uSeq 4 n) +
          (ε ^ (2 * p) * α) •
            galerkinProj ν d (ρ₀ / 2) s (galerkinScale N₀ n)
              (beamNonlin hρ_half_pos.le hs lam ω (uSeq 4 n)) -
          (ε ^ (2 - p)) •
            galerkinProj ν d (ρ₀ / 2) s (galerkinScale N₀ n) f_half) =
      fun _ : ℕ ↦ (0 : BeamZeroMeanSpace ν d (ρ₀ / 2) s) := funext hzero_seq
  rw [hfn_eq] at hlim_res
  exact ⟨v, hcoeff_compat, tendsto_nhds_unique hlim_res tendsto_const_nhds⟩

/-- Convenient `nashMoserSmallConst` specialization of `exists_smooth_zeroMean_beam_sol`. -/
theorem exists_smooth_zeroMean_beam_sol_of_small {ν d : ℕ} {ρ₀ s lam mu α p τ δ : ℝ}
    (hρ₀ : 0 < ρ₀) (hs : (ν : ℝ) / 2 < s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ε : ℝ) (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (f : BeamZeroMeanSpace ν d ρ₀ s) {N₀ : ℝ}
    (hN₀ : initBaseCutoff ν d ρ₀ s lam mu α ≤ N₀)
    (hsmall : δ ^ min (2 * p - 1) (1 - p) * nashMoserSmallConst ν d lam mu α τ N₀ f ≤ 1) :
    ∃ v : ∀ k : ℕ, BeamZeroMeanSpace ν d (ρ₀ / 2) (s + (k : ℝ)),
      (∀ k : ℕ, ∀ q, (v k).coeff q = (v 0).coeff q) ∧
      beamNonlinearOp (half_pos hρ₀).le hs lam mu α p ε ω
        (inclusionZeroMean (half_le_self hρ₀.le) (le_refl s) f) (v 4) = 0 := by
  obtain ⟨hinit, hstep, _⟩ := small_bounds_of_nashMoserSmallConst hδ f hsmall
  exact exists_smooth_zeroMean_beam_sol hρ₀ hs hlam hmu hα hp1 hp2 hδ hδ1 ε hε hω f hN₀ hinit
    hstep

end InductiveConvergence

end Papers.arxiv_2401_02628
