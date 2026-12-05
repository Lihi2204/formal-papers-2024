module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Delplancke, Kris Thielemans,
   Matthias J. Ehrhardt, "Accelerated Convergent Motion Compensated Image Reconstruction",
   arXiv:2410.10503 (v1), https://arxiv.org/abs/2410.10503. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10503.Convergence

/-!
# Deterministic PDHG Linear Convergence and Main Theorem 1

Formalizes the deterministic PDHG linear convergence bound (`summary.tex:398, 405-406`), combines
it with the stochastic SPDHG linear convergence bound (`Convergence.lean`) and per-epoch rate
strict-inequality comparison (`RateComparison.lean`) into the complete **Theorem 1** of
Delplancke, Thielemans, and Ehrhardt (`arXiv:2410.10503v1`, Section 2.2, `summary.tex:396-409`),
and constructs a non-degenerate Hilbert-space witness with nonzero data and nonzero saddle point.

## Main declarations

- Optimal deterministic PDHG step sizes (`summary.tex:405-406`): `pdhgOptimalTheta`,
  `pdhgOptimalTau`, `pdhgOptimalSigma`, `pdhgOptimalTheta_eq_pdhgEpochRate`.
- Deterministic PDHG Lyapunov analysis and epoch-$K$ convergence (`summary.tex:398`):
  `pdhgLyapunovEnergy`, `pdhgLyapunovEnergy_succ_le`, `pdhg_epoch_error_le`.
- Main combined theorem (`summary.tex:396-409`): `theorem1_mcir_convergence_rates`.
- Non-degenerate intended-domain witness: `exists_mcir_theorem1_witness`.
-/

public section

namespace Papers.arxiv_2410_10503

open scoped NNReal RealInnerProductSpace

/-! ### 1. Optimal Deterministic PDHG Step Sizes -/

section PDHGStepSizes

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Optimal extrapolation parameter $\theta_{\mathrm{PDHG}} =
1 - \frac{2}{1 + \sqrt{1 + \kappa^{\mathrm{PDHG}}_N}}$ for full-batch deterministic PDHG
(`summary.tex:405-406`, Chambolle–Ehrhardt–Richtárik–Schönlieb 2018, Example 3). -/
@[expose] noncomputable def pdhgOptimalTheta (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) : ℝ :=
  1 - 2 / (1 + Real.sqrt (1 + pdhgCondNumber α A D))

/-- Optimal primal step size $\tau_{\mathrm{PDHG}}$ for deterministic PDHG. -/
@[expose] noncomputable def pdhgOptimalTau (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) : ℝ≥0 :=
  if pdhgCondNumber α A D = 0 then
    1
  else
    Real.toNNReal (1 / ((2 * α) *
      (Real.sqrt (1 + pdhgCondNumber α A D) - 1)))

/-- Optimal dual step size $\sigma_{\mathrm{PDHG}}$ for deterministic PDHG. -/
@[expose] noncomputable def pdhgOptimalSigma (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) : ℝ≥0 :=
  if pdhgCondNumber α A D = 0 then
    1
  else
    Real.toNNReal (2 / ((N : ℝ) *
      (Real.sqrt (1 + pdhgCondNumber α A D) - 1)))

/-- For deterministic PDHG (1 iteration per epoch), `pdhgOptimalTheta` equals
`pdhgEpochRate`: $\theta_{\mathrm{PDHG}} = l(\kappa^{\mathrm{PDHG}}_N, 1) = r^{\mathrm{PDHG}}_N$. -/
theorem pdhgOptimalTheta_eq_pdhgEpochRate (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    pdhgOptimalTheta α A D = pdhgEpochRate α A D := by
  simp only [pdhgOptimalTheta, pdhgEpochRate_apply, rateFactor_one]
  ring

private lemma pdhgOptimalStepSize_props {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N)
    {A : X →L[ℝ] Y} {D : Fin N → (X →L[ℝ] X)} (hL : 0 < ‖stackedGateOp A D‖) :
    let θ := pdhgOptimalTheta α A D
    let τ := pdhgOptimalTau α A D
    let σ := pdhgOptimalSigma α A D
    0 < θ ∧ θ < 1 ∧ 0 < τ ∧ 0 < σ ∧
    1 / (1 + 2 * (τ : ℝ) * (2 * α)) = θ ∧
    1 / (1 + 2 * (σ : ℝ) * ((N : ℝ) / 2)) = θ ∧
    θ ^ 2 * (τ : ℝ) * (σ : ℝ) * ‖stackedGateOp A D‖ ^ 2 ≤ θ ∧
    (σ : ℝ) * ‖stackedGateOp A D‖ ^ 2 ≤ 2 * (1 / (2 * (τ : ℝ)) + 2 * α) := by
  intro θ τ σ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set κ := pdhgCondNumber α A D
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    rw [pdhgCondNumber_apply]
    positivity
  have hκ_ne : κ ≠ 0 := hκ_pos.ne'
  set r := Real.sqrt (1 + κ)
  have hr_gt1 : 1 < r := by
    have : Real.sqrt 1 < Real.sqrt (1 + κ) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    simpa [r] using this
  have hr_sub1_pos : 0 < r - 1 := by linarith
  have hr_sq : r ^ 2 = 1 + κ := Real.sq_sqrt (by linarith)
  have hθ_eq : θ = (r - 1) / (r + 1) := by
    dsimp only [θ, pdhgOptimalTheta, r, κ]
    have hr1_ne : 1 + r ≠ 0 := by linarith
    field_simp [hr1_ne]
    ring
  have hθ_pos : 0 < θ := by rw [hθ_eq]; positivity
  have hθ_lt1 : θ < 1 := by
    rw [hθ_eq, div_lt_one (by linarith)]; linarith
  have hτ_val : (τ : ℝ) = 1 / ((2 * α) * (r - 1)) := by
    dsimp only [τ, pdhgOptimalTau, r, κ]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hκ_ne]
    exact Real.coe_toNNReal _ (by positivity)
  have hτ_pos : 0 < τ := by rw [← NNReal.coe_pos, hτ_val]; positivity
  have hσ_val : (σ : ℝ) = 2 / ((N : ℝ) * (r - 1)) := by
    dsimp only [σ, pdhgOptimalSigma, r, κ]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hκ_ne]
    exact Real.coe_toNNReal _ (by positivity)
  have hσ_pos : 0 < σ := by rw [← NNReal.coe_pos, hσ_val]; positivity
  have hprimal_ratio : 1 / (1 + 2 * (τ : ℝ) * (2 * α)) = θ := by
    rw [hτ_val, hθ_eq]
    have hr1_ne : r + 1 ≠ 0 := by linarith
    field_simp [hα.ne', hr_sub1_pos.ne', hr1_ne]
    ring
  have hdual_ratio : 1 / (1 + 2 * (σ : ℝ) * ((N : ℝ) / 2)) = θ := by
    rw [hσ_val, hθ_eq]
    have hr1_ne : r + 1 ≠ 0 := by linarith
    field_simp [hN_pos.ne', hr_sub1_pos.ne', hr1_ne]
    ring
  have hL_sq : ‖stackedGateOp A D‖ ^ 2 = α * (N : ℝ) * κ := by
    have hκ_def : κ * (α * (N : ℝ)) = ‖stackedGateOp A D‖ ^ 2 := by
      dsimp only [κ]; rw [pdhgCondNumber_apply]; exact div_mul_cancel₀ _ (by positivity)
    linarith [show κ * (α * (N : ℝ)) = α * (N : ℝ) * κ by ring]
  have hκ_fac : κ = (r - 1) * (r + 1) := by linarith [hr_sq]
  refine ⟨hθ_pos, hθ_lt1, hτ_pos, hσ_pos, hprimal_ratio, hdual_ratio, ?_, ?_⟩
  · have hr1_ne : r + 1 ≠ 0 := by linarith
    have heq : θ ^ 2 * (τ : ℝ) * (σ : ℝ) * ‖stackedGateOp A D‖ ^ 2 = θ := by
      rw [hθ_eq, hτ_val, hσ_val, hL_sq, hκ_fac]
      field_simp [hα.ne', hN_pos.ne', hr_sub1_pos.ne', hr1_ne]
    exact heq.le
  · have heq : (σ : ℝ) * ‖stackedGateOp A D‖ ^ 2 = 2 * (1 / (2 * (τ : ℝ)) + 2 * α) := by
      rw [hσ_val, hτ_val, hL_sq, hκ_fac]
      field_simp [hα.ne', hN_pos.ne', hr_sub1_pos.ne']
      ring
    exact heq.le

end PDHGStepSizes

/-! ### 2. Deterministic PDHG Lyapunov Contraction and Epoch-$K$ Convergence -/

section PDHGConvergence

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Dual increment $\delta y^k = y_{\mathrm{PDHG}}^k - y_{\mathrm{PDHG}}^{k-1}$ along
deterministic PDHG, initialized at $\delta y^0 = 0$. -/
@[expose] noncomputable def pdhgDualDiff (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y)
    (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) :
    ℕ → PiLp 2 (fun _ : Fin N ↦ Y)
  | 0 => 0
  | k + 1 =>
      (pdhgIter α A D d σ τ θ (k + 1)).y - (pdhgIter α A D d σ τ θ k).y

/-- Dual-adjoint invariant $z^k = \sum_{i=1}^N A_i^* y_i^k$ along deterministic PDHG. -/
theorem pdhgIter_z_eq_sum_adjoint (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y)
    (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (k : ℕ) :
    (pdhgIter α A D d σ τ θ k).z =
      ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
        ((pdhgIter α A D d σ τ θ k).y.ofLp i) := by
  rw [pdhgIter_eq_spdhgIter]
  exact spdhgIter_z_eq_sum_adjoint α A D d σ τ θ (fun _ ↦ 1) (fun _ ↦ Finset.univ) k

/-- Extrapolation invariant $\bar{z}^k - z^k = \theta \sum_{i=1}^N A_i^* (\delta y^k_i)$ along
deterministic PDHG ($p_i = 1$). -/
theorem pdhgIter_zBar_sub_z (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y)
    (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (k : ℕ) :
    (pdhgIter α A D d σ τ θ k).zBar - (pdhgIter α A D d σ τ θ k).z =
      θ • ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
        ((pdhgDualDiff α A D d σ τ θ k).ofLp i) := by
  induction k with
  | zero => simp [pdhgIter_zero, pdhgDualDiff]
  | succ k _ =>
      have hstep : pdhgIter α A D d σ τ θ (k + 1) =
          pdhgStep α A D d σ τ θ (pdhgIter α A D d σ τ θ k) := rfl
      rw [hstep, pdhgStep_eq_spdhgStep, spdhgStep_zBar, spdhgStep_z]
      have hdiff : ∀ i : Fin N,
          ((spdhgStep α A D d σ τ θ (fun _ ↦ (1 : ℝ)) Finset.univ
            (pdhgIter α A D d σ τ θ k)).y - (pdhgIter α A D d σ τ θ k).y).ofLp i =
          (pdhgDualDiff α A D d σ τ θ (k + 1)).ofLp i := by
        intro i
        simp only [pdhgDualDiff, pdhgIter_succ, pdhgStep_eq_spdhgStep]
      simp only [div_one, Finset.smul_sum, add_sub_cancel_left]
      refine Finset.sum_congr (M := X) rfl fun i _ ↦ ?_
      congr 2
      rw [← hdiff i]
      simp [sub_eq_add_neg]

/-- Lyapunov energy functional for deterministic PDHG around saddle point `(xStar, yStar)`:
$\mathcal{E}_{\mathrm{PDHG}}(s, \delta y) = \bigl(\frac{1}{2\tau} + 2\alpha\bigr)\|s.x - x^*\|^2 +
\bigl(\frac{1}{2\sigma} + \frac{N}{2}\bigr)\|s.y - y^*\|^2 -
\langle (A_1, \dots, A_N)(s.x - x^*), \delta y \rangle + \frac{1}{2\sigma}\|\delta y\|^2$. -/
@[expose] noncomputable def pdhgLyapunovEnergy (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (σ τ : ℝ≥0)
    (xStar : X) (yStar : PiLp 2 (fun _ : Fin N ↦ Y))
    (s : SPDHGState X Y N) (δy : PiLp 2 (fun _ : Fin N ↦ Y)) : ℝ :=
  (1 / (2 * (τ : ℝ)) + 2 * α) * ‖s.x - xStar‖ ^ 2 +
    (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * ‖s.y - yStar‖ ^ 2 -
    ⟪stackedGateOp A D (s.x - xStar), δy⟫ +
    (1 / (2 * (σ : ℝ))) * ‖δy‖ ^ 2

private lemma inner_stackedGateOp_eq_sum_adjoint {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (u : X) (v : PiLp 2 (fun _ : Fin N ↦ Y)) :
    ⟪stackedGateOp A D u, v⟫ =
      ⟪∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (v.ofLp i), u⟫ := by
  rw [PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [stackedGateOp_apply_ofLp, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

/-- **One-Step Deterministic PDHG Lyapunov Contraction**:
under optimal step sizes $(\sigma, \tau, \theta_{\mathrm{PDHG}})$,
$\mathcal{E}_{\mathrm{PDHG}}(s_{k+1}, y_{k+1} - y_k) \le
\theta_{\mathrm{PDHG}} \, \mathcal{E}_{\mathrm{PDHG}}(s_k, y_k - y_{k-1})$. -/
theorem pdhgLyapunovEnergy_succ_le {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N)
    {A : X →L[ℝ] Y} {D : Fin N → (X →L[ℝ] X)} {d : Fin N → Y}
    {xStar : X} {yStar : PiLp 2 (fun _ : Fin N ↦ Y)}
    (hs : IsMCIRSaddlePoint α A D d xStar yStar) (hL : 0 < ‖stackedGateOp A D‖)
    (s : SPDHGState X Y N) (δy : PiLp 2 (fun _ : Fin N ↦ Y))
    (hz : s.z = ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (s.y.ofLp i))
    (hzBar : s.zBar - s.z = pdhgOptimalTheta α A D •
      ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (δy.ofLp i)) :
    let θ := pdhgOptimalTheta α A D
    let τ := pdhgOptimalTau α A D
    let σ := pdhgOptimalSigma α A D
    let s' := pdhgStep α A D d (fun _ ↦ σ) τ θ s
    pdhgLyapunovEnergy α A D σ τ xStar yStar s' (s'.y - s.y) ≤
      θ * pdhgLyapunovEnergy α A D σ τ xStar yStar s δy := by
  intro θ τ σ s'
  obtain ⟨hθ_pos, _, hτ_pos, hσ_pos, hprimal_ratio, hdual_ratio, hcoupl, _⟩ :=
    pdhgOptimalStepSize_props hα hN hL
  have hτ_r : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ_pos
  have hσ_r : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr hσ_pos
  have hs'_x : s'.x = TauCeti.proximalMap (tikhonovRegEReal α) τ (s.x - (τ : ℝ) • s.zBar) := by
    dsimp only [s']; rw [pdhgStep_eq_spdhgStep, spdhgStep_x]
  have hs'_y : ∀ i : Fin N, s'.y.ofLp i =
      TauCeti.proximalMap (gateDataFidelityConjEReal N d i) σ
        (s.y.ofLp i + (σ : ℝ) • gateOp A D i s'.x) := by
    intro i
    dsimp only [s', hs'_x]
    simp only [pdhgStep_eq_spdhgStep, spdhgStep_y_ofLp, Finset.mem_univ, ↓reduceIte,
      spdhgStep_x]
  set zStar : X := ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (yStar.ofLp i)
  have hprim := primal_step_identity hα hs hτ_pos s
  rw [← hs'_x] at hprim
  change (1 / (2 * (τ : ℝ)) + 2 * α) * ‖s'.x - xStar‖ ^ 2 +
      (1 / (2 * (τ : ℝ))) * ‖s'.x - s.x‖ ^ 2 =
    (1 / (2 * (τ : ℝ))) * ‖s.x - xStar‖ ^ 2 - ⟪s.zBar - zStar, s'.x - xStar⟫ at hprim
  have hzBar_split : ⟪s.zBar - zStar, s'.x - xStar⟫ =
      ⟪s.z - zStar, s'.x - xStar⟫ + θ * ⟪stackedGateOp A D (s.x - xStar), δy⟫ -
        θ * ⟪stackedGateOp A D (s.x - s'.x), δy⟫ := by
    have hsub : s.zBar - zStar = (s.z - zStar) + (s.zBar - s.z) := by abel
    have hsplit_x : s'.x - xStar = (s.x - xStar) - (s.x - s'.x) := by abel
    have hlin : ⟪stackedGateOp A D ((s.x - xStar) - (s.x - s'.x)), δy⟫ =
        ⟪stackedGateOp A D (s.x - xStar), δy⟫ - ⟪stackedGateOp A D (s.x - s'.x), δy⟫ := by
      rw [map_sub, inner_sub_left]
    rw [hsub, inner_add_left, hzBar, real_inner_smul_left, hsplit_x, inner_sub_right,
      ← inner_stackedGateOp_eq_sum_adjoint, hlin]
    ring
  have hdual_sum :
      (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * ‖s'.y - yStar‖ ^ 2 +
        (1 / (2 * (σ : ℝ))) * ‖s'.y - s.y‖ ^ 2 =
      (1 / (2 * (σ : ℝ))) * ‖s.y - yStar‖ ^ 2 +
        ⟪s.z - zStar, s'.x - xStar⟫ +
        ⟪stackedGateOp A D (s'.x - xStar), s'.y - s.y⟫ := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin N,
        (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * ‖(s'.y - yStar).ofLp i‖ ^ 2 +
          (1 / (2 * (σ : ℝ))) * ‖(s'.y - s.y).ofLp i‖ ^ 2 =
        (1 / (2 * (σ : ℝ))) * ‖s.y.ofLp i - yStar.ofLp i‖ ^ 2 +
          ⟪ContinuousLinearMap.adjoint (gateOp A D i) (s.y.ofLp i - yStar.ofLp i),
            s'.x - xStar⟫ +
          ⟪gateOp A D i (s'.x - xStar), s'.y.ofLp i - s.y.ofLp i⟫ := by
      intro i
      have hi := dual_coord_step_identity hα hs hσ_pos i s'.x (s.y.ofLp i)
      dsimp only at hi
      rw [← hs'_y i] at hi
      simp only [PiLp.sub_apply]
      have hysplit : s'.y.ofLp i - yStar.ofLp i =
          (s.y.ofLp i - yStar.ofLp i) + (s'.y.ofLp i - s.y.ofLp i) := by abel
      rw [hi, hysplit, inner_add_right, ContinuousLinearMap.adjoint_inner_left,
        real_inner_comm (gateOp A D i (s'.x - xStar)) (s.y.ofLp i - yStar.ofLp i)]
      dsimp only [σ]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner]
    have hnorm_y : ∑ i : Fin N, ‖s.y.ofLp i - yStar.ofLp i‖ ^ 2 = ‖s.y - yStar‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; rfl
    have hz_diff : ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
        (s.y.ofLp i - yStar.ofLp i) = s.z - zStar := by
      rw [hz]; simp only [zStar, map_sub, Finset.sum_sub_distrib]
    have hinner_y : ∑ i : Fin N, ⟪gateOp A D i (s'.x - xStar), s'.y.ofLp i - s.y.ofLp i⟫ =
        ⟪stackedGateOp A D (s'.x - xStar), s'.y - s.y⟫ := by
      rw [PiLp.inner_apply]; rfl
    rw [hnorm_y, hz_diff, hinner_y]
  have hcs_prev : θ * ⟪stackedGateOp A D (s.x - s'.x), δy⟫ ≤
      (1 / (2 * (τ : ℝ))) * ‖s'.x - s.x‖ ^ 2 +
        θ * ((1 / (2 * (σ : ℝ))) * ‖δy‖ ^ 2) := by
    have hbound1 : ⟪stackedGateOp A D (s.x - s'.x), δy⟫ ≤
        ‖stackedGateOp A D‖ * ‖δy‖ * ‖s'.x - s.x‖ := by
      calc ⟪stackedGateOp A D (s.x - s'.x), δy⟫
          ≤ ‖stackedGateOp A D (s.x - s'.x)‖ * ‖δy‖ := real_inner_le_norm _ _
        _ ≤ (‖stackedGateOp A D‖ * ‖s.x - s'.x‖) * ‖δy‖ :=
            mul_le_mul_of_nonneg_right ((stackedGateOp A D).le_opNorm _) (norm_nonneg _)
        _ = ‖stackedGateOp A D‖ * ‖δy‖ * ‖s'.x - s.x‖ := by rw [norm_sub_rev]; ring
    have hyoung : 0 ≤ ((1 / Real.sqrt (τ : ℝ)) * ‖s'.x - s.x‖ -
        Real.sqrt (τ : ℝ) * (θ * ‖stackedGateOp A D‖ * ‖δy‖)) ^ 2 := sq_nonneg _
    have hsq_τ : Real.sqrt (τ : ℝ) ^ 2 = (τ : ℝ) := Real.sq_sqrt hτ_r.le
    have hinv_τ : (1 / Real.sqrt (τ : ℝ)) ^ 2 = 1 / (τ : ℝ) := by
      rw [one_div, inv_pow, hsq_τ, one_div]
    have hsr_ne : Real.sqrt (τ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hτ_r).ne'
    have hcross_cancel : 2 * ((1 / Real.sqrt (τ : ℝ)) * ‖s'.x - s.x‖) *
        (Real.sqrt (τ : ℝ) * (θ * ‖stackedGateOp A D‖ * ‖δy‖)) =
        2 * (θ * (‖stackedGateOp A D‖ * ‖δy‖ * ‖s'.x - s.x‖)) := by
      field_simp [hsr_ne]
    have hmul : (Real.sqrt (τ : ℝ) * (θ * ‖stackedGateOp A D‖ * ‖δy‖)) ^ 2 =
        (θ ^ 2 * (τ : ℝ)) * ‖stackedGateOp A D‖ ^ 2 * ‖δy‖ ^ 2 := by
      calc (Real.sqrt (τ : ℝ) * (θ * ‖stackedGateOp A D‖ * ‖δy‖)) ^ 2
          = Real.sqrt (τ : ℝ) ^ 2 * (θ * ‖stackedGateOp A D‖ * ‖δy‖) ^ 2 := by ring
        _ = (τ : ℝ) * (θ * ‖stackedGateOp A D‖ * ‖δy‖) ^ 2 := by rw [hsq_τ]
        _ = (θ ^ 2 * (τ : ℝ)) * ‖stackedGateOp A D‖ ^ 2 * ‖δy‖ ^ 2 := by ring
    have hyoung_exp : 0 ≤ (1 / (2 * (τ : ℝ))) * ‖s'.x - s.x‖ ^ 2 +
        (θ ^ 2 * (τ : ℝ) / 2) * ‖stackedGateOp A D‖ ^ 2 * ‖δy‖ ^ 2 -
        θ * (‖stackedGateOp A D‖ * ‖δy‖ * ‖s'.x - s.x‖) := by
      have hexp : ((1 / Real.sqrt (τ : ℝ)) * ‖s'.x - s.x‖ -
          Real.sqrt (τ : ℝ) * (θ * ‖stackedGateOp A D‖ * ‖δy‖)) ^ 2 =
        2 * ((1 / (2 * (τ : ℝ))) * ‖s'.x - s.x‖ ^ 2 +
          (θ ^ 2 * (τ : ℝ) / 2) * ‖stackedGateOp A D‖ ^ 2 * ‖δy‖ ^ 2 -
          θ * (‖stackedGateOp A D‖ * ‖δy‖ * ‖s'.x - s.x‖)) := by
        calc ((1 / Real.sqrt (τ : ℝ)) * ‖s'.x - s.x‖ -
              Real.sqrt (τ : ℝ) * (θ * ‖stackedGateOp A D‖ * ‖δy‖)) ^ 2
            = (1 / Real.sqrt (τ : ℝ)) ^ 2 * ‖s'.x - s.x‖ ^ 2 -
                2 * ((1 / Real.sqrt (τ : ℝ)) * ‖s'.x - s.x‖) *
                  (Real.sqrt (τ : ℝ) * (θ * ‖stackedGateOp A D‖ * ‖δy‖)) +
                (Real.sqrt (τ : ℝ) * (θ * ‖stackedGateOp A D‖ * ‖δy‖)) ^ 2 := by ring
          _ = (1 / (τ : ℝ)) * ‖s'.x - s.x‖ ^ 2 -
                2 * (θ * (‖stackedGateOp A D‖ * ‖δy‖ * ‖s'.x - s.x‖)) +
                (θ ^ 2 * (τ : ℝ)) * ‖stackedGateOp A D‖ ^ 2 * ‖δy‖ ^ 2 := by
                rw [hinv_τ, hcross_cancel, hmul]
          _ = 2 * ((1 / (2 * (τ : ℝ))) * ‖s'.x - s.x‖ ^ 2 +
                (θ ^ 2 * (τ : ℝ) / 2) * ‖stackedGateOp A D‖ ^ 2 * ‖δy‖ ^ 2 -
                θ * (‖stackedGateOp A D‖ * ‖δy‖ * ‖s'.x - s.x‖)) := by ring
      linarith
    have hdy_bound : (θ ^ 2 * (τ : ℝ) / 2) * ‖stackedGateOp A D‖ ^ 2 * ‖δy‖ ^ 2 ≤
        θ * ((1 / (2 * (σ : ℝ))) * ‖δy‖ ^ 2) := by
      have hdiv : (θ ^ 2 * (τ : ℝ) * (σ : ℝ) * ‖stackedGateOp A D‖ ^ 2) / (2 * (σ : ℝ)) ≤
          θ * (1 / (2 * (σ : ℝ))) := by
        calc (θ ^ 2 * (τ : ℝ) * (σ : ℝ) * ‖stackedGateOp A D‖ ^ 2) / (2 * (σ : ℝ))
            ≤ θ / (2 * (σ : ℝ)) := div_le_div_of_nonneg_right hcoupl (by positivity)
          _ = θ * (1 / (2 * (σ : ℝ))) := by ring
      have heq1 : (θ ^ 2 * (τ : ℝ) / 2) * ‖stackedGateOp A D‖ ^ 2 =
          (θ ^ 2 * (τ : ℝ) * (σ : ℝ) * ‖stackedGateOp A D‖ ^ 2) / (2 * (σ : ℝ)) := by
        field_simp [hσ_r.ne']
      rw [heq1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
    calc θ * ⟪stackedGateOp A D (s.x - s'.x), δy⟫
        ≤ θ * (‖stackedGateOp A D‖ * ‖δy‖ * ‖s'.x - s.x‖) :=
          mul_le_mul_of_nonneg_left hbound1 hθ_pos.le
      _ ≤ (1 / (2 * (τ : ℝ))) * ‖s'.x - s.x‖ ^ 2 +
            (θ ^ 2 * (τ : ℝ) / 2) * ‖stackedGateOp A D‖ ^ 2 * ‖δy‖ ^ 2 := by linarith
      _ ≤ (1 / (2 * (τ : ℝ))) * ‖s'.x - s.x‖ ^ 2 +
            θ * ((1 / (2 * (σ : ℝ))) * ‖δy‖ ^ 2) := add_le_add_right hdy_bound _
  have hprimal_coeff : 1 / (2 * (τ : ℝ)) = θ * (1 / (2 * (τ : ℝ)) + 2 * α) := by
    have hden_ne : 1 + 2 * (τ : ℝ) * (2 * α) ≠ 0 := by positivity
    have heq : 1 = θ * (1 + 2 * (τ : ℝ) * (2 * α)) := (div_eq_iff hden_ne).mp hprimal_ratio
    have hscale : (2 * (τ : ℝ)) * (1 / (2 * (τ : ℝ))) = 1 := by field_simp [hτ_r.ne']
    have hscale2 : (2 * (τ : ℝ)) * (θ * (1 / (2 * (τ : ℝ)) + 2 * α)) =
        θ * (1 + 2 * (τ : ℝ) * (2 * α)) := by field_simp [hτ_r.ne']
    have h2τ : (2 * (τ : ℝ)) * (1 / (2 * (τ : ℝ))) =
        (2 * (τ : ℝ)) * (θ * (1 / (2 * (τ : ℝ)) + 2 * α)) := by linarith
    exact mul_left_cancel₀ (by positivity : (2 * (τ : ℝ)) ≠ 0) h2τ
  have hdual_coeff : 1 / (2 * (σ : ℝ)) = θ * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) := by
    have hden_ne : 1 + 2 * (σ : ℝ) * ((N : ℝ) / 2) ≠ 0 := by positivity
    have heq : 1 = θ * (1 + 2 * (σ : ℝ) * ((N : ℝ) / 2)) := (div_eq_iff hden_ne).mp hdual_ratio
    have hscale : (2 * (σ : ℝ)) * (1 / (2 * (σ : ℝ))) = 1 := by field_simp [hσ_r.ne']
    have hscale2 : (2 * (σ : ℝ)) * (θ * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2)) =
        θ * (1 + 2 * (σ : ℝ) * ((N : ℝ) / 2)) := by field_simp [hσ_r.ne']
    have h2σ : (2 * (σ : ℝ)) * (1 / (2 * (σ : ℝ))) =
        (2 * (σ : ℝ)) * (θ * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2)) := by linarith
    exact mul_left_cancel₀ (by positivity : (2 * (σ : ℝ)) ≠ 0) h2σ
  dsimp only [pdhgLyapunovEnergy, zStar] at *
  have hθ_dist :
      θ * ((1 / (2 * (τ : ℝ)) + 2 * α) * ‖s.x - xStar‖ ^ 2 +
        (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * ‖s.y - yStar‖ ^ 2 -
        ⟪stackedGateOp A D (s.x - xStar), δy⟫ +
        (1 / (2 * (σ : ℝ))) * ‖δy‖ ^ 2) =
      (θ * (1 / (2 * (τ : ℝ)) + 2 * α)) * ‖s.x - xStar‖ ^ 2 +
        (θ * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2)) * ‖s.y - yStar‖ ^ 2 -
        θ * ⟪stackedGateOp A D (s.x - xStar), δy⟫ +
        θ * ((1 / (2 * (σ : ℝ))) * ‖δy‖ ^ 2) := by ring
  rw [hθ_dist, ← hprimal_coeff, ← hdual_coeff]
  linarith

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma pdhgLyapunovEnergy_bounds {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N)
    {A : X →L[ℝ] Y} {D : Fin N → (X →L[ℝ] X)} (hL : 0 < ‖stackedGateOp A D‖)
    (xStar : X) (yStar : PiLp 2 (fun _ : Fin N ↦ Y))
    (s : SPDHGState X Y N) (δy : PiLp 2 (fun _ : Fin N ↦ Y)) :
    let τ := pdhgOptimalTau α A D
    let σ := pdhgOptimalSigma α A D
    0 ≤ pdhgLyapunovEnergy α A D σ τ xStar yStar s δy ∧
      (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * ‖s.y - yStar‖ ^ 2 ≤
        pdhgLyapunovEnergy α A D σ τ xStar yStar s δy ∧
      α * ‖s.x - xStar‖ ^ 2 ≤
        pdhgLyapunovEnergy α A D σ τ xStar yStar s δy +
          (‖stackedGateOp A D‖ ^ 2 / (4 * (1 / (2 * (τ : ℝ)) + α))) * ‖δy‖ ^ 2 := by
  intro τ σ
  obtain ⟨_, _, hτ_pos, hσ_pos, _, _, _, hcoerc⟩ := pdhgOptimalStepSize_props hα hN hL
  have hτ_r : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ_pos
  have hσ_r : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr hσ_pos
  have hbound1 : ⟪stackedGateOp A D (s.x - xStar), δy⟫ ≤
      ‖stackedGateOp A D‖ * ‖δy‖ * ‖s.x - xStar‖ := by
    calc ⟪stackedGateOp A D (s.x - xStar), δy⟫
        ≤ ‖stackedGateOp A D (s.x - xStar)‖ * ‖δy‖ := real_inner_le_norm _ _
      _ ≤ (‖stackedGateOp A D‖ * ‖s.x - xStar‖) * ‖δy‖ :=
          mul_le_mul_of_nonneg_right ((stackedGateOp A D).le_opNorm _) (norm_nonneg _)
      _ = ‖stackedGateOp A D‖ * ‖δy‖ * ‖s.x - xStar‖ := by ring
  have young_cs (w : ℝ) (hw : 0 < w) :
      ⟪stackedGateOp A D (s.x - xStar), δy⟫ ≤
        w * ‖s.x - xStar‖ ^ 2 + (‖stackedGateOp A D‖ ^ 2 / (4 * w)) * ‖δy‖ ^ 2 := by
    have hy : 0 ≤ (Real.sqrt w * ‖s.x - xStar‖ -
        (‖stackedGateOp A D‖ * ‖δy‖) / (2 * Real.sqrt w)) ^ 2 := sq_nonneg _
    have hsq_w : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw.le
    have hsw_ne : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
    have hcc : 2 * (Real.sqrt w * ‖s.x - xStar‖) *
        ((‖stackedGateOp A D‖ * ‖δy‖) / (2 * Real.sqrt w)) =
        ‖stackedGateOp A D‖ * ‖δy‖ * ‖s.x - xStar‖ := by field_simp [hsw_ne]
    have hsq_rhs : ((‖stackedGateOp A D‖ * ‖δy‖) / (2 * Real.sqrt w)) ^ 2 =
        (‖stackedGateOp A D‖ ^ 2 / (4 * w)) * ‖δy‖ ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hw.le]
      ring
    have hexp : (Real.sqrt w * ‖s.x - xStar‖ -
        (‖stackedGateOp A D‖ * ‖δy‖) / (2 * Real.sqrt w)) ^ 2 =
      w * ‖s.x - xStar‖ ^ 2 + (‖stackedGateOp A D‖ ^ 2 / (4 * w)) * ‖δy‖ ^ 2 -
        ‖stackedGateOp A D‖ * ‖δy‖ * ‖s.x - xStar‖ := by
      calc (Real.sqrt w * ‖s.x - xStar‖ -
            (‖stackedGateOp A D‖ * ‖δy‖) / (2 * Real.sqrt w)) ^ 2
          = Real.sqrt w ^ 2 * ‖s.x - xStar‖ ^ 2 -
              2 * (Real.sqrt w * ‖s.x - xStar‖) *
                ((‖stackedGateOp A D‖ * ‖δy‖) / (2 * Real.sqrt w)) +
              ((‖stackedGateOp A D‖ * ‖δy‖) / (2 * Real.sqrt w)) ^ 2 := by ring
        _ = w * ‖s.x - xStar‖ ^ 2 + (‖stackedGateOp A D‖ ^ 2 / (4 * w)) * ‖δy‖ ^ 2 -
              ‖stackedGateOp A D‖ * ‖δy‖ * ‖s.x - xStar‖ := by
            rw [hsq_w, hcc, hsq_rhs]; ring
    linarith
  set w : ℝ := 1 / (2 * (τ : ℝ)) + 2 * α
  have hw_pos : 0 < w := by positivity
  have hdiv_le : ‖stackedGateOp A D‖ ^ 2 / (4 * w) ≤ 1 / (2 * (σ : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show ‖stackedGateOp A D‖ ^ 2 * (2 * (σ : ℝ)) =
      2 * ((σ : ℝ) * ‖stackedGateOp A D‖ ^ 2) by ring,
      show 1 * (4 * w) = 2 * (2 * w) by ring]
  have hcs1 : ⟪stackedGateOp A D (s.x - xStar), δy⟫ ≤
      w * ‖s.x - xStar‖ ^ 2 + (1 / (2 * (σ : ℝ))) * ‖δy‖ ^ 2 :=
    (young_cs w hw_pos).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)) _)
  set w₁ : ℝ := 1 / (2 * (τ : ℝ)) + α
  have hw₁_pos : 0 < w₁ := by positivity
  have hcs2 := young_cs w₁ hw₁_pos
  have hdual_nn : 0 ≤ (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * ‖s.y - yStar‖ ^ 2 := by positivity
  have hdy_nn : 0 ≤ (1 / (2 * (σ : ℝ))) * ‖δy‖ ^ 2 := by positivity
  dsimp only [pdhgLyapunovEnergy]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Deterministic PDHG Epoch-$K$ Linear Convergence** (`summary.tex:398, 405-406`):
for $N \ge 1$, $\alpha > 0$, $\|(A_1, \dots, A_N)\| > 0$, and optimal step sizes $(\sigma, \tau,
\theta_{\mathrm{PDHG}})$, there exists $C \ge 0$ independent of $K$ such that at every epoch
$K \ge 0$ ($K$ full-batch PDHG iterations),
$\|(x_{\mathrm{PDHG}}^K, y_{\mathrm{PDHG}}^K) - (x^*, y^*)\|^2 \le C \, (r^{\mathrm{PDHG}}_N)^K$
with $r^{\mathrm{PDHG}}_N = l(\kappa^{\mathrm{PDHG}}_N, 1)$. -/
theorem pdhg_epoch_error_le {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y)
    {xStar : X} {yStar : PiLp 2 (fun _ : Fin N ↦ Y)}
    (hs : IsMCIRSaddlePoint α A D d xStar yStar) (hL : 0 < ‖stackedGateOp A D‖) :
    let θ := pdhgOptimalTheta α A D
    let τ := pdhgOptimalTau α A D
    let σ := pdhgOptimalSigma α A D
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ,
      ‖(pdhgIter α A D d (fun _ ↦ σ) τ θ K).x - xStar‖ ^ 2 +
        ‖(pdhgIter α A D d (fun _ ↦ σ) τ θ K).y - yStar‖ ^ 2 ≤
        C * (pdhgEpochRate α A D) ^ K := by
  intro θ τ σ
  obtain ⟨hθ_pos, _, hτ_pos, hσ_pos, _, _, _, _⟩ := pdhgOptimalStepSize_props hα hN hL
  have hτ_r : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ_pos
  have hσ_r : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr hσ_pos
  set E0 : ℝ := pdhgLyapunovEnergy α A D σ τ xStar yStar spdhgInit 0
  have hE0_nn : 0 ≤ E0 := (pdhgLyapunovEnergy_bounds hα hN hL xStar yStar spdhgInit 0).1
  have hE_decay (k : ℕ) :
      pdhgLyapunovEnergy α A D σ τ xStar yStar
        (pdhgIter α A D d (fun _ ↦ σ) τ θ k)
        (pdhgDualDiff α A D d (fun _ ↦ σ) τ θ k) ≤ θ ^ k * E0 := by
    induction k with
    | zero => simp [pdhgIter_zero, pdhgDualDiff, E0]
    | succ k ih =>
        calc pdhgLyapunovEnergy α A D σ τ xStar yStar
                (pdhgIter α A D d (fun _ ↦ σ) τ θ (k + 1))
                (pdhgDualDiff α A D d (fun _ ↦ σ) τ θ (k + 1))
            ≤ θ * pdhgLyapunovEnergy α A D σ τ xStar yStar
                (pdhgIter α A D d (fun _ ↦ σ) τ θ k)
                (pdhgDualDiff α A D d (fun _ ↦ σ) τ θ k) :=
              pdhgLyapunovEnergy_succ_le hα hN hs hL
                (pdhgIter α A D d (fun _ ↦ σ) τ θ k)
                (pdhgDualDiff α A D d (fun _ ↦ σ) τ θ k)
                (pdhgIter_z_eq_sum_adjoint α A D d (fun _ ↦ σ) τ θ k)
                (pdhgIter_zBar_sub_z α A D d (fun _ ↦ σ) τ θ k)
          _ ≤ θ * (θ ^ k * E0) := mul_le_mul_of_nonneg_left ih hθ_pos.le
          _ = θ ^ (k + 1) * E0 := by ring
  set wy : ℝ := 1 / (2 * (σ : ℝ)) + (N : ℝ) / 2
  have hwy_pos : 0 < wy := by positivity
  set c_dy : ℝ := ‖stackedGateOp A D‖ ^ 2 / (4 * (1 / (2 * (τ : ℝ)) + α))
  have hcdy_nn : 0 ≤ c_dy := by dsimp only [c_dy]; positivity
  set C : ℝ := (1 / α + 1 / wy + (2 * c_dy / α) * (1 / wy) * (1 + θ⁻¹)) * E0
  refine ⟨C, by dsimp only [C]; positivity, fun K ↦ ?_⟩
  rw [← pdhgOptimalTheta_eq_pdhgEpochRate]
  have hy_bound (k : ℕ) :
      ‖(pdhgIter α A D d (fun _ ↦ σ) τ θ k).y - yStar‖ ^ 2 ≤ (1 / wy) * (θ ^ k * E0) := by
    have h2 := (pdhgLyapunovEnergy_bounds hα hN hL xStar yStar
      (pdhgIter α A D d (fun _ ↦ σ) τ θ k)
      (pdhgDualDiff α A D d (fun _ ↦ σ) τ θ k)).2.1
    have hle : wy * ‖(pdhgIter α A D d (fun _ ↦ σ) τ θ k).y - yStar‖ ^ 2 ≤ θ ^ k * E0 :=
      h2.trans (hE_decay k)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hwy_pos, mul_comm]
    exact hle
  have hdy_bound :
      ‖pdhgDualDiff α A D d (fun _ ↦ σ) τ θ K‖ ^ 2 ≤
        2 * (1 / wy) * (1 + θ⁻¹) * (θ ^ K * E0) := by
    cases K with
    | zero =>
        simp only [pdhgDualDiff, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
        positivity
    | succ m =>
        have hsplit : pdhgDualDiff α A D d (fun _ ↦ σ) τ θ (m + 1) =
            ((pdhgIter α A D d (fun _ ↦ σ) τ θ (m + 1)).y - yStar) -
              ((pdhgIter α A D d (fun _ ↦ σ) τ θ m).y - yStar) := by
          dsimp only [pdhgDualDiff]; abel
        have hnorm_le : ‖pdhgDualDiff α A D d (fun _ ↦ σ) τ θ (m + 1)‖ ≤
            ‖(pdhgIter α A D d (fun _ ↦ σ) τ θ (m + 1)).y - yStar‖ +
              ‖(pdhgIter α A D d (fun _ ↦ σ) τ θ m).y - yStar‖ := by
          rw [hsplit]; exact norm_sub_le _ _
        have htri : ‖pdhgDualDiff α A D d (fun _ ↦ σ) τ θ (m + 1)‖ ^ 2 ≤
            2 * ‖(pdhgIter α A D d (fun _ ↦ σ) τ θ (m + 1)).y - yStar‖ ^ 2 +
              2 * ‖(pdhgIter α A D d (fun _ ↦ σ) τ θ m).y - yStar‖ ^ 2 := by
          nlinarith [norm_nonneg (pdhgDualDiff α A D d (fun _ ↦ σ) τ θ (m + 1)),
            norm_nonneg ((pdhgIter α A D d (fun _ ↦ σ) τ θ (m + 1)).y - yStar),
            norm_nonneg ((pdhgIter α A D d (fun _ ↦ σ) τ θ m).y - yStar),
            sq_nonneg (‖(pdhgIter α A D d (fun _ ↦ σ) τ θ (m + 1)).y - yStar‖ -
              ‖(pdhgIter α A D d (fun _ ↦ σ) τ θ m).y - yStar‖)]
        have hm1 := hy_bound (m + 1)
        have hm0 := hy_bound m
        have hpow_rel : θ ^ m = θ⁻¹ * θ ^ (m + 1) := by
          rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hθ_pos.ne', one_mul]
        calc ‖pdhgDualDiff α A D d (fun _ ↦ σ) τ θ (m + 1)‖ ^ 2
            ≤ 2 * ((1 / wy) * (θ ^ (m + 1) * E0)) + 2 * ((1 / wy) * (θ ^ m * E0)) := by
              linarith
          _ = 2 * (1 / wy) * (1 + θ⁻¹) * (θ ^ (m + 1) * E0) := by
              rw [hpow_rel]; ring
  have hx_bound :
      ‖(pdhgIter α A D d (fun _ ↦ σ) τ θ K).x - xStar‖ ^ 2 ≤
        (1 / α + (2 * c_dy / α) * (1 / wy) * (1 + θ⁻¹)) * (θ ^ K * E0) := by
    have h3 := (pdhgLyapunovEnergy_bounds hα hN hL xStar yStar
      (pdhgIter α A D d (fun _ ↦ σ) τ θ K)
      (pdhgDualDiff α A D d (fun _ ↦ σ) τ θ K)).2.2
    have hEK := hE_decay K
    have hcombined : α * ‖(pdhgIter α A D d (fun _ ↦ σ) τ θ K).x - xStar‖ ^ 2 ≤
        (1 + c_dy * 2 * (1 / wy) * (1 + θ⁻¹)) * (θ ^ K * E0) := by
      have hmul_dy : c_dy * ‖pdhgDualDiff α A D d (fun _ ↦ σ) τ θ K‖ ^ 2 ≤
          c_dy * (2 * (1 / wy) * (1 + θ⁻¹) * (θ ^ K * E0)) :=
        mul_le_mul_of_nonneg_left hdy_bound hcdy_nn
      dsimp only [c_dy] at hmul_dy ⊢
      linarith [show (‖stackedGateOp A D‖ ^ 2 / (4 * (1 / (2 * (τ : ℝ)) + α))) *
          (2 * (1 / wy) * (1 + θ⁻¹) * (θ ^ K * E0)) =
        (‖stackedGateOp A D‖ ^ 2 / (4 * (1 / (2 * (τ : ℝ)) + α))) *
          2 * (1 / wy) * (1 + θ⁻¹) * (θ ^ K * E0) by ring]
    rw [mul_comm, ← le_div_iff₀ hα] at hcombined
    calc ‖(pdhgIter α A D d (fun _ ↦ σ) τ θ K).x - xStar‖ ^ 2
        ≤ (1 + c_dy * 2 * (1 / wy) * (1 + θ⁻¹)) * (θ ^ K * E0) / α := hcombined
      _ = (1 / α + (2 * c_dy / α) * (1 / wy) * (1 + θ⁻¹)) * (θ ^ K * E0) := by
          field_simp [hα.ne']
  have hy_K := hy_bound K
  dsimp only [C]
  linarith

end PDHGConvergence

/-! ### 3. Combined Theorem 1 and Non-Degenerate Hilbert-Space Witness -/

section MainTheorem

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Theorem 1** of Delplancke, Thielemans, and Ehrhardt (`arXiv:2410.10503v1`, Section 2.2,
`summary.tex:396-409`): for $N \ge 2$ motion gates, regularization parameter $\alpha > 0$,
forward operator $A : X \toL[\mathbb{R}] Y$, displacement operators $D_i : X \toL[\mathbb{R}] X$
with $A_i = A D_i$ and $\|(A_1, \dots, A_N)\| > 0$, and observed gated data $d_i \in Y$:

1. **Condition numbers and per-epoch convergence rates** (`summary.tex:405-406`):
   $$\kappa^{\mathrm{SPDHG}}_N = \frac{\max_i \|A_i\|^2}{\alpha N}, \quad
     \kappa^{\mathrm{PDHG}}_N = \frac{\|(A_1, \dots, A_N)\|^2}{\alpha N}, \quad
     r^{\mathrm{SPDHG}}_N = l(\kappa^{\mathrm{SPDHG}}_N, N), \quad
     r^{\mathrm{PDHG}}_N = l(\kappa^{\mathrm{PDHG}}_N, 1).$$
2. **Deterministic PDHG linear convergence** (`summary.tex:398`): at epoch $K$,
   $\|(x_{\mathrm{PDHG}}^K, y_{\mathrm{PDHG}}^K) - (x^*, y^*)\|^2 \le C (r^{\mathrm{PDHG}}_N)^K$.
3. **Stochastic SPDHG linear convergence** (`summary.tex:399`): at epoch $K$ ($N K$ single-gate
   iterations),
   $\mathbb{E}\bigl[\|(x_{\mathrm{SPDHG}}^{N K}, y_{\mathrm{SPDHG}}^{N K}) - (x^*, y^*)\|^2\bigr]
   \le \tilde{C} (\tilde{r}^{\mathrm{SPDHG}}_N)^K$ with
   $\tilde{r}^{\mathrm{SPDHG}}_N = l(N \kappa^{\mathrm{SPDHG}}_N, N)$.
4. **Strict per-epoch acceleration under norm-preserving displacements** (`summary.tex:409`):
   when $\kappa = \|A\|^2 / \alpha \ge 10$ and $\|A (D_i x)\| = \|A x\|$ for every gate $i$,
   $r^{\mathrm{SPDHG}}_N < r^{\mathrm{PDHG}}_N$. -/
theorem theorem1_mcir_convergence_rates {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 2 ≤ N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y)
    {xStar : X} {yStar : PiLp 2 (fun _ : Fin N ↦ Y)}
    (hs : IsMCIRSaddlePoint α A D d xStar yStar) (hL : 0 < ‖stackedGateOp A D‖) :
    let hNpos : 0 < N := by omega
    let θ_s := spdhgOptimalTheta α hNpos A D
    let τ_s := spdhgOptimalTau α hNpos A D
    let σ_s := spdhgOptimalSigma α hNpos A D
    let θ_p := pdhgOptimalTheta α A D
    let τ_p := pdhgOptimalTau α A D
    let σ_p := pdhgOptimalSigma α A D
    spdhgCondNumber α hNpos A D =
      (Finset.univ.sup' ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩ (fun i ↦ ‖gateOp A D i‖ ^ 2)) /
        (α * (N : ℝ)) ∧
    pdhgCondNumber α A D = ‖stackedGateOp A D‖ ^ 2 / (α * (N : ℝ)) ∧
    spdhgEpochRate α hNpos A D = rateFactor (spdhgCondNumber α hNpos A D) N ∧
    pdhgEpochRate α A D = rateFactor (pdhgCondNumber α A D) 1 ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ,
      ‖(pdhgIter α A D d (fun _ ↦ σ_p) τ_p θ_p K).x - xStar‖ ^ 2 +
        ‖(pdhgIter α A D d (fun _ ↦ σ_p) τ_p θ_p K).y - yStar‖ ^ 2 ≤
        C * (pdhgEpochRate α A D) ^ K) ∧
    (∃ C_tilde : ℝ, 0 ≤ C_tilde ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ]
        {ξ : ℕ → Ω → Fin N} (_ : ∀ m : ℕ, Measurable (ξ m))
        (_ : ∀ (m : ℕ) (i : Fin N), μ {ω | ξ m ω = i} = ENNReal.ofReal ((N : ℝ)⁻¹))
        (_ : ∀ m : ℕ, ProbabilityTheory.IndepFun (ξ m) (fun ω (r : Fin m) ↦ ξ r.1 ω) μ)
        (K : ℕ),
        ∫ ω, (‖(randomSpdhgIter α A D d (fun _ ↦ σ_s) τ_s θ_s ξ (N * K) ω).x - xStar‖ ^ 2 +
            ‖(randomSpdhgIter α A D d (fun _ ↦ σ_s) τ_s θ_s ξ (N * K) ω).y - yStar‖ ^ 2) ∂μ ≤
          C_tilde * (spdhgEffEpochRate α hNpos A D) ^ K) ∧
    (10 ≤ ‖A‖ ^ 2 / α → (∀ i : Fin N, ∀ x : X, ‖A (D i x)‖ = ‖A x‖) →
      spdhgEpochRate α hNpos A D < pdhgEpochRate α A D) := by
  intro hNpos θ_s τ_s σ_s θ_p τ_p σ_p
  refine ⟨spdhgCondNumber_apply α hNpos A D, pdhgCondNumber_apply α A D,
    spdhgEpochRate_apply α hNpos A D, pdhgEpochRate_apply α A D,
    pdhg_epoch_error_le hα hNpos A D d hs hL,
    integral_spdhg_epoch_error_le hα hN A D d hs hL,
    fun hκ hpres ↦ (spdhgEpochRate_lt_pdhgEpochRate_of_norm_preserving hN A D hκ hpres).2.2⟩

/-- Non-degenerate intended-domain witness on `EuclideanSpace ℝ (Fin 2)` with $N = 2$ gates
($D_0 = I$, $D_1 = -I$, $A = \sqrt{10} I$, $\alpha = 1$), nonzero gated observations $d_0 \neq 0$,
and a nonzero primal–dual saddle point $(x^*, y^*) \neq (0, 0)$ jointly satisfying every
hypothesis of `theorem1_mcir_convergence_rates` together with strict per-epoch acceleration
$r^{\mathrm{SPDHG}}_2 < r^{\mathrm{PDHG}}_2$. -/
theorem exists_mcir_theorem1_witness :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (D : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (d : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2))
      (yStar : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))),
      xStar ≠ 0 ∧
      yStar ≠ 0 ∧
      0 < ‖stackedGateOp A D‖ ∧
      10 ≤ ‖A‖ ^ 2 / (1 : ℝ) ∧
      (∀ i : Fin 2, ∀ x : EuclideanSpace ℝ (Fin 2), ‖A (D i x)‖ = ‖A x‖) ∧
      IsMCIRSaddlePoint (1 : ℝ) A D d xStar yStar ∧
      spdhgEpochRate (1 : ℝ) (by omega) A D < pdhgEpochRate (1 : ℝ) A D := by
  let E := EuclideanSpace ℝ (Fin 2)
  let id2 : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  let A : E →L[ℝ] E := Real.sqrt 10 • id2
  let D : Fin 2 → (E →L[ℝ] E) := fun i ↦ if i = 0 then id2 else -id2
  let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : E ↦ v.ofLp 0) h
    simp [e₀] at h0
  let s : ℝ := Real.sqrt 10
  have hs_ne : s ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hss_inv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs_ne
  let xStar : E := e₀
  let yStar : PiLp 2 (fun _ : Fin 2 ↦ E) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (-s⁻¹) • e₀ else s⁻¹ • e₀)
  let d : Fin 2 → E :=
    fun i ↦ if i = 0 then (s + s⁻¹) • e₀ else (-s - s⁻¹) • e₀
  have hnorm_id : ‖id2‖ = 1 := ContinuousLinearMap.norm_id
  have hnorm_A : ‖A‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 10), hnorm_id, mul_one]
  have hκ : 10 ≤ ‖A‖ ^ 2 / (1 : ℝ) := by
    rw [hnorm_A, Real.sq_sqrt (by norm_num), div_one]
  have hpres : ∀ i : Fin 2, ∀ x : E, ‖A (D i x)‖ = ‖A x‖ := by
    intro i x
    fin_cases i
    · simp [D, id2]
    · simp [D, id2, norm_neg]
  have hL_pos : 0 < ‖stackedGateOp A D‖ := by
    have hsq : ‖stackedGateOp A D‖ ^ 2 = (2 : ℕ) * ‖A‖ ^ 2 :=
      norm_stackedGateOp_sq_of_norm_preserving A D hpres
    rw [hnorm_A, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
    nlinarith [norm_nonneg (stackedGateOp A D)]
  have hyStar_ne : yStar ≠ 0 := by
    intro h
    have h0 : (yStar.ofLp 0).ofLp 0 = ((0 : PiLp 2 (fun _ : Fin 2 ↦ E)).ofLp 0).ofLp 0 := by
      rw [h]
    simp only [yStar, ↓reduceIte, PiLp.zero_apply] at h0
    rw [PiLp.smul_apply] at h0
    simp [e₀, hs_ne] at h0
  have hsaddle : IsMCIRSaddlePoint (1 : ℝ) A D d xStar yStar := by
    rw [isMCIRSaddlePoint_iff (by norm_num : (0 : ℝ) ≤ 1)]
    refine ⟨?_, ?_⟩
    · rw [Fin.sum_univ_two]
      have hadj : ContinuousLinearMap.adjoint A = A := by
        dsimp only [A, id2]
        rw [map_smul, ContinuousLinearMap.adjoint_id]
      have hadj0 : ContinuousLinearMap.adjoint (gateOp A D 0) = A := by
        rw [gateOp_def]
        dsimp only [D, id2]
        simp [hadj]
      have hadj1 : ContinuousLinearMap.adjoint (gateOp A D 1) = -A := by
        rw [gateOp_def]
        dsimp only [D, id2]
        simp [hadj]
      rw [hadj0, hadj1]
      have hsq_ne : Real.sqrt 10 ≠ 0 := hs_ne
      have hvec : (2 - Real.sqrt 10 * (Real.sqrt 10)⁻¹ * 2) • e₀ = 0 := by
        rw [mul_inv_cancel₀ hsq_ne]
        norm_num
      dsimp only [yStar, xStar, A, id2, s]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, neg_apply, FunLike.coe_smul,
        ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq, smul_smul, neg_smul]
      rw [← hvec]
      module
    · intro i
      fin_cases i
      · simp [gateOp_apply, A, D, d, xStar, yStar, id2]
        module
      · simp [gateOp_apply, A, D, d, xStar, yStar, id2]
        module
  refine ⟨A, D, d, xStar, yStar, he₀_ne, hyStar_ne, hL_pos, hκ, hpres, hsaddle, ?_⟩
  exact (spdhgEpochRate_lt_pdhgEpochRate_of_norm_preserving
    (by omega : 2 ≤ 2) A D hκ hpres).2.2

end MainTheorem

end Papers.arxiv_2410_10503
