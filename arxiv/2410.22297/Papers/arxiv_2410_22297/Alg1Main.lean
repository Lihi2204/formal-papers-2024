/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Trang H. Tran, Lam M.
   Nguyen, "Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax Optimization",
   arXiv:2410.22297, https://arxiv.org/abs/2410.22297. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22297.Alg1Convergence
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Algorithm 1: Multi-Epoch Convergence Theorems and KKT Complexity Bounds

Formalizes the multi-epoch telescoping convergence analysis (`le:main_result1_detail`,
`th:main_result1`, `th:main_result1_short`) and approximate-KKT complexity reductions
(`co:app_KKT_for_nonconvex_linear_case`) for **Algorithm 1** (`alg:SGM1`) from Tran-Dinh,
Tran, and Nguyen, *"Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax
Optimization"* (`arXiv:2410.22297`, NeurIPS 2024, CC BY 4.0).

## Main declarations

- **Smoothed objective bounds & quadratic smoothness**:
  `NLSetup.PsiGamma_real_ge_sub_gamma_mul_Bphi0`, `NLSetup.PsiGamma_real_le_Psi0_toReal`,
  `NLSetup.LPsi_le_four_mul_QGamma_sq`,
  `NLSetup.step_conditions_of_le_inv_eight_QGamma_sqrt_Lambda0`.
- **Multi-epoch deterministic & randomized convergence** (`le:main_result1_detail`):
  `NLSetup.alg1_lyapunov_det`, `NLSetup.alg1_convergence_det_detail`,
  `NLSetup.alg1_lyapunov_rand_step`, `NLSetup.alg1Trajectory`,
  `NLSetup.alg1_convergence_rand_detail`.
- **Main convergence theorems & KKT reductions** (`th:main_result1`, `th:main_result1_short`,
  `co:app_KKT_for_nonconvex_linear_case`):
  `NLSetup.alg1_convergence_det`, `NLSetup.alg1_convergence_rand`,
  `NLSetup.alg1_kkt_complexity_stronglyConvex_det`,
  `NLSetup.alg1_kkt_complexity_stronglyConvex_rand`,
  `NLSetup.alg1_kkt_complexity_convex_det`,
  `NLSetup.alg1_kkt_complexity_convex_rand`.

## Source correspondence

- `sections/SGM_main_paper_alg1.tex`: `th:main_result1_short`,
  `co:app_KKT_for_nonconvex_linear_case`.
- `suppdocs/SGM_supp_docs_part2.tex`: `le:main_result1_detail`,
  `th:main_result1`, proof of `co:app_KKT_for_nonconvex_linear_case`.

## Formalization notes

See `Papers/arxiv_2410_22297/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2410_22297/Counterexamples.lean`:
- **Constant $L_\Psi$ vs $Q_\gamma$ (`th:main_result1`)**:
  $L_\Psi := C_1 + 2 C_2 L_F^2 \le 4 Q_\gamma^2$ scales quadratically (not linearly) in $Q_\gamma$
  (with constant $4$ rather than $2$),
  so `4 L_{Φ_γ} η + 8 L_Ψ Λ₀ η² ≤ 1` requires $0 < \eta \le \frac{1}{8 Q_\gamma \sqrt{\Lambda_0}}$
  (or $\frac{1}{4\sqrt{L_\Psi \Lambda_0}}$), and `alg1_convergence_det` / `alg1_convergence_rand`
  state the exact step-size and `L_Psi`-exact bounds over `t ∈ Fin T` (and over `Fin (T + 1)` when
  shifted by `1` epoch).
- **Index range `T` vs `T+1` (`le:main_result1_detail` / `th:main_result1`)**:
  Telescoping $T$ transitions `0 ≤ t < T` yields
  $\frac{1}{T} \sum_{t=0}^{T-1} \|\mathcal{G}_\eta(\widetilde{w}_t)\|^2 \le
  \frac{4}{T \eta}[\Psi_\gamma(\widetilde{w}_0) - \Psi_\gamma^\star]
  + 8 L_\Psi (2 C_2 \sigma_J^2 + \Lambda_1) \eta^2$ (averaging over `Fin T`, or over
  `Fin (T + 1)` using `T + 1` epochs; both are documented explicitly in
  `README.md` `## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology VariationalAnalysis
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22297

namespace NLSetup

variable {p q m n : ℕ} (S : NLSetup p q m n)

/-! ### Smoothed objective sandwich bounds (`le:psi_eta_pro1`(c) lifted to `PsiGamma`) -/

private lemma phiGamma_coe_toReal_eq {μh γ : ℝ} (hμh : IsStronglyConvexWith μh S.h)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ) (w : Euc p) :
    S.phiGamma γ (S.FAvg w) = (S.PhiGamma γ w : EReal) := by
  have hmax := S.uStarGamma_isMax hμh hγ hpos (S.FAvg w)
  have hsm : S.hSmoothed γ (S.uStarGamma γ (S.FAvg w)) =
      (((S.h (S.uStarGamma γ (S.FAvg w))).toReal +
        γ * S.b (S.uStarGamma γ (S.FAvg w)) : ℝ) : EReal) := by
    simp only [hSmoothed_apply]
    rw [← EReal.coe_toReal hmax.1 (S.hh.isProperPotential.ne_bot _)]
    rfl
  have hval : S.phiGamma γ (S.FAvg w) =
      ((⟪S.FAvg w, S.K (S.uStarGamma γ (S.FAvg w))⟫ -
        ((S.h (S.uStarGamma γ (S.FAvg w))).toReal +
          γ * S.b (S.uStarGamma γ (S.FAvg w))) : ℝ) : EReal) := by
    rw [hmax.2.1, hsm, ← EReal.coe_sub]
  change S.phiGamma γ (S.FAvg w) = (((S.phiGamma γ (S.FAvg w)).toReal : ℝ) : EReal)
  rw [hval, EReal.toReal_coe]

/-- If `S.f w ≠ ⊤` and $0 \le b(u) \le B_{\phi_0}$ for all $u \in \mathrm{dom}(h)$, then
$\Psi_0^\star - \gamma B_{\phi_0} \le \Phi_\gamma(w) + f(w).\mathrm{toReal}$ whenever
$\Psi_0^\star$ is bounded below by `psi0Star` (and $\gamma \ge 0$). -/
theorem PsiGamma_real_ge_sub_gamma_mul_Bphi0
    {μh γ Bphi0 psi0Star : ℝ} (hμh : IsStronglyConvexWith μh S.h)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ)
    (hb_bd : ∀ u : Euc q, S.h u ≠ ⊤ → S.b u ≤ Bphi0)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ S.toMinimaxProblem.Psi0 z)
    {w : Euc p} (hfw : S.f w ≠ ⊤) :
    psi0Star - γ * Bphi0 ≤ S.PhiGamma γ w + (S.f w).toReal := by
  have hphi0 := S.phi0_le_phiGamma_add hγ hb_bd (S.FAvg w)
  have hPhi0_eq : S.phi0 (S.FAvg w) = S.toMinimaxProblem.Phi0 w := S.phi0_FAvg_eq_Phi0 w
  have hPhiGamma_eq := S.phiGamma_coe_toReal_eq hμh hγ hpos w
  have hle_Psi0 : (psi0Star : EReal) ≤ S.toMinimaxProblem.Phi0 w + S.f w := by
    simpa only [MinimaxProblem.Psi0_apply, toMinimaxProblem_f] using hPsi0_lb w
  have hfw_coe : S.f w = ((S.f w).toReal : EReal) :=
    (EReal.coe_toReal hfw (S.hf.isProperPotential.ne_bot w)).symm
  have hadd : S.toMinimaxProblem.Phi0 w + S.f w ≤
      ((S.PhiGamma γ w + (S.f w).toReal + γ * Bphi0 : ℝ) : EReal) := by
    rw [← hPhi0_eq]
    have h1 : S.phi0 (S.FAvg w) + S.f w ≤
        (S.phiGamma γ (S.FAvg w) + ((γ * Bphi0 : ℝ) : EReal)) + S.f w :=
      add_le_add_left hphi0 (S.f w)
    calc S.phi0 (S.FAvg w) + S.f w
        ≤ (S.phiGamma γ (S.FAvg w) + ((γ * Bphi0 : ℝ) : EReal)) + S.f w := h1
      _ = ((S.PhiGamma γ w : ℝ) : EReal) + ((γ * Bphi0 : ℝ) : EReal) +
            ((S.f w).toReal : EReal) := by rw [hPhiGamma_eq, ← hfw_coe]
      _ = ((S.PhiGamma γ w + (S.f w).toReal + γ * Bphi0 : ℝ) : EReal) := by
            simp only [← EReal.coe_add]; congr 1; ring
  have hcoe : (psi0Star : EReal) ≤
      ((S.PhiGamma γ w + (S.f w).toReal + γ * Bphi0 : ℝ) : EReal) := hle_Psi0.trans hadd
  rw [EReal.coe_le_coe_iff] at hcoe
  linarith

/-- If $0 \le b(u)$ for all $u \in \mathrm{dom}(h)$ and $\gamma \ge 0$, then at any $w$ with
`S.f w ≠ ⊤` and finite $\Psi_0(w)$ (`S.toMinimaxProblem.Phi0 w ≠ ⊤`),
$\Phi_\gamma(w) + f(w).\mathrm{toReal} \le (\Psi_0(w)).\mathrm{toReal}$. -/
theorem PsiGamma_real_le_Psi0_toReal
    {μh γ : ℝ} (hμh : IsStronglyConvexWith μh S.h)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ)
    (hb_nonneg : ∀ u : Euc q, S.h u ≠ ⊤ → 0 ≤ S.b u)
    {w : Euc p} (hfw : S.f w ≠ ⊤) (hPhi0_top : S.toMinimaxProblem.Phi0 w ≠ ⊤) :
    S.PhiGamma γ w + (S.f w).toReal ≤ (S.toMinimaxProblem.Psi0 w).toReal := by
  have hle := S.phiGamma_le_phi0 hγ hb_nonneg (S.FAvg w)
  rw [S.phi0_FAvg_eq_Phi0 w] at hle
  have hPhiGamma_eq := S.phiGamma_coe_toReal_eq hμh hγ hpos w
  have hPhi0_eq : S.toMinimaxProblem.Phi0 w = ((S.toMinimaxProblem.Phi0 w).toReal : EReal) := by
    refine (EReal.coe_toReal hPhi0_top ?_).symm
    obtain ⟨u0, hu0⟩ := S.hh.exists_ne_top
    have hgt : (⊥ : EReal) < (S.toMinimaxProblem.HAvg w u0 : EReal) - S.h u0 := by
      rw [← EReal.coe_toReal hu0 (S.hh.isProperPotential.ne_bot u0), ← EReal.coe_sub]
      exact EReal.bot_lt_coe _
    exact ne_of_gt (hgt.trans_le (by
      rw [MinimaxProblem.Phi0_apply, toMinimaxProblem_h]
      exact le_iSup (fun u ↦ (S.toMinimaxProblem.HAvg w u : EReal) - S.h u) u0))
  rw [hPhiGamma_eq, hPhi0_eq, EReal.coe_le_coe_iff] at hle
  have hfw_coe : S.f w = ((S.f w).toReal : EReal) :=
    (EReal.coe_toReal hfw (S.hf.isProperPotential.ne_bot w)).symm
  have hPsi_eq : (S.toMinimaxProblem.Psi0 w).toReal =
      (S.toMinimaxProblem.Phi0 w).toReal + (S.f w).toReal := by
    have hsum : S.toMinimaxProblem.Psi0 w =
        (((S.toMinimaxProblem.Phi0 w).toReal + (S.f w).toReal : ℝ) : EReal) := by
      rw [MinimaxProblem.Psi0_apply, toMinimaxProblem_f, hPhi0_eq, hfw_coe]
      rfl
    rw [hsum, EReal.toReal_coe]
  linarith

/-! ### Helper algebraic bounds linking `L_Phi`, `L_Psi`, and `Q_gamma` -/

/-- The quadratic smoothness bound $L_\Psi \le 4 Q_\gamma^2$ (sharp when $M_F = 0$, where
$L_\Psi = 4 M_h^2 \|K\|^2 L_F^2 = 4 Q_\gamma^2$; see `README.md` `## Formalization Notes` for why
$L_\Psi \le 2 Q_\gamma$ in the source proof requires both squaring $Q_\gamma$ and the constant
$4$). -/
theorem LPsi_le_four_mul_QGamma_sq {MF LF Knorm μh γ Mh : ℝ}
    (_hMF : 0 ≤ MF) (_hLF : 0 ≤ LF) (_hK : 0 ≤ Knorm) (_hMh : 0 ≤ Mh) (hpos : 0 < μh + γ) :
    let Q := MF ^ 2 * Knorm ^ 2 / (μh + γ) + Mh * LF * Knorm
    let C₁ := 2 * MF ^ 4 * Knorm ^ 4 / (μh + γ) ^ 2
    let C₂ := 2 * Mh ^ 2 * Knorm ^ 2
    C₁ + 2 * C₂ * LF ^ 2 ≤ 4 * Q ^ 2 := by
  intro Q C₁ C₂
  dsimp only [Q, C₁, C₂]
  have hcross : 0 ≤ 8 * (MF ^ 2 * Knorm ^ 2 / (μh + γ)) * (Mh * LF * Knorm) +
      2 * MF ^ 4 * Knorm ^ 4 / (μh + γ) ^ 2 := by
    positivity
  have hid : 2 * MF ^ 4 * Knorm ^ 4 / (μh + γ) ^ 2 + 2 * (2 * Mh ^ 2 * Knorm ^ 2) * LF ^ 2 +
      (8 * (MF ^ 2 * Knorm ^ 2 / (μh + γ)) * (Mh * LF * Knorm) +
        2 * MF ^ 4 * Knorm ^ 4 / (μh + γ) ^ 2) =
      4 * (MF ^ 2 * Knorm ^ 2 / (μh + γ) + Mh * LF * Knorm) ^ 2 := by
    field_simp [hpos.ne']
    ring
  exact (le_add_of_nonneg_right hcross).trans_eq hid

/-- Under $0 \le \eta \le \frac{1}{8 Q_\gamma \sqrt{\Lambda_0}}$ (with $\Lambda_0 \ge 1$), both
small-step conditions $(2 C_1 + 4 C_2 L_F^2)\eta^2 \le \frac{1}{2}$ and
$4 L_{\Phi_\gamma}\eta + 8 L_\Psi \Lambda_0 \eta^2 \le 1$ hold. -/
theorem step_conditions_of_le_inv_eight_QGamma_sqrt_Lambda0
    {MF LF Knorm μh γ Mh Λ₀ η : ℝ}
    (hMF : 0 ≤ MF) (hLF : 0 ≤ LF) (hK : 0 ≤ Knorm) (hMh : 0 ≤ Mh) (hpos : 0 < μh + γ)
    (hΛ₀ : 1 ≤ Λ₀) (hη0 : 0 ≤ η)
    (hη_ub : 8 * (MF ^ 2 * Knorm ^ 2 / (μh + γ) + Mh * LF * Knorm) * Real.sqrt Λ₀ * η ≤ 1) :
    let L_Phi := Mh * Knorm * LF + MF ^ 2 * Knorm ^ 2 / (μh + γ)
    let C₁ := 2 * MF ^ 4 * Knorm ^ 4 / (μh + γ) ^ 2
    let C₂ := 2 * Mh ^ 2 * Knorm ^ 2
    let L_Psi := C₁ + 2 * C₂ * LF ^ 2
    (2 * C₁ + 4 * C₂ * LF ^ 2) * η ^ 2 ≤ 1 / 2 ∧
      4 * L_Phi * η + 8 * L_Psi * Λ₀ * η ^ 2 ≤ 1 := by
  intro L_Phi C₁ C₂ L_Psi
  set Q := MF ^ 2 * Knorm ^ 2 / (μh + γ) + Mh * LF * Knorm
  have hQ0 : 0 ≤ Q := by dsimp only [Q]; positivity
  have hLPsi_le : L_Psi ≤ 4 * Q ^ 2 := LPsi_le_four_mul_QGamma_sq hMF hLF hK hMh hpos
  have hLPhi_eq : L_Phi = Q := by dsimp only [L_Phi, Q]; ring
  have hsqrt1 : 1 ≤ Real.sqrt Λ₀ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hΛ₀
  have hQη : 8 * Q * η ≤ 1 := by
    have hmul : 8 * Q * η * 1 ≤ 8 * Q * η * Real.sqrt Λ₀ :=
      mul_le_mul_of_nonneg_left hsqrt1 (by positivity)
    linarith [hη_ub, show 8 * Q * η * Real.sqrt Λ₀ = 8 * Q * Real.sqrt Λ₀ * η by ring]
  have hsq : (8 * Q * Real.sqrt Λ₀ * η) ^ 2 ≤ 1 := by
    nlinarith [show 0 ≤ 8 * Q * Real.sqrt Λ₀ * η by positivity]
  have hΛ₀_sq : Real.sqrt Λ₀ ^ 2 = Λ₀ := Real.sq_sqrt (by linarith)
  have hQsq : 32 * Q ^ 2 * Λ₀ * η ^ 2 ≤ 1 / 2 := by
    have hid : 64 * Q ^ 2 * Λ₀ * η ^ 2 = (8 * Q * Real.sqrt Λ₀ * η) ^ 2 := by
      calc 64 * Q ^ 2 * Λ₀ * η ^ 2
          = 64 * Q ^ 2 * (Real.sqrt Λ₀ ^ 2) * η ^ 2 := by rw [hΛ₀_sq]
        _ = (8 * Q * Real.sqrt Λ₀ * η) ^ 2 := by ring
    linarith
  have hLPsi_nn : 0 ≤ L_Psi := by dsimp only [L_Psi, C₁, C₂]; positivity
  have hterm1 : (2 * C₁ + 4 * C₂ * LF ^ 2) * η ^ 2 ≤ 1 / 2 := by
    have h2 : 2 * C₁ + 4 * C₂ * LF ^ 2 = 2 * L_Psi := by dsimp only [L_Psi]; ring
    have h1 : 2 * L_Psi * η ^ 2 ≤ 8 * Q ^ 2 * η ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hLPsi_le]) (sq_nonneg η)
    have h3 : 8 * Q ^ 2 * η ^ 2 ≤ 32 * Q ^ 2 * Λ₀ * η ^ 2 := by
      have h4 : 8 * Q ^ 2 * η ^ 2 * 1 ≤ 8 * Q ^ 2 * η ^ 2 * (4 * Λ₀) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    linarith
  have hterm2 : 4 * L_Phi * η + 8 * L_Psi * Λ₀ * η ^ 2 ≤ 1 := by
    have h1 : 4 * L_Phi * η ≤ 1 / 2 := by rw [hLPhi_eq]; linarith
    have h2 : 8 * L_Psi * Λ₀ * η ^ 2 ≤ 32 * Q ^ 2 * Λ₀ * η ^ 2 := by
      have h' : 8 * L_Psi ≤ 32 * Q ^ 2 := by linarith [hLPsi_le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h' (by linarith)) (sq_nonneg η)
    linarith
  exact ⟨hterm1, hterm2⟩

/-! ### Multi-epoch deterministic convergence (`le:main_result1_detail`, det.) -/

private lemma lyapunov_coeff_bounds {n : ℕ} (hn : 0 < n)
    {L_Phi L_Psi Λ₀ η C₂ sigmaJ Λ₁ nDiv gradPhiSq gradSq driftSum : ℝ}
    (hη : 0 < η) (hLPsi : 0 ≤ L_Psi) (hΛ₀ : 1 ≤ Λ₀)
    (hstep2 : 4 * L_Phi * η + 8 * L_Psi * Λ₀ * η ^ 2 ≤ 1)
    (hdrift : (n : ℝ)⁻¹ * driftSum ≤ 4 * η ^ 2 * (gradPhiSq + 2 * C₂ * sigmaJ ^ 2 / nDiv))
    (hA3 : gradPhiSq ≤ Λ₀ * gradSq + Λ₁) :
    0 ≤ 1 - L_Phi * η ∧
      η / 4 ≤ η * (1 - 2 * L_Phi * η) / 2 - 2 * L_Psi * Λ₀ * η ^ 3 ∧
      (L_Psi * η / (2 * n)) * driftSum ≤
        2 * L_Psi * Λ₀ * η ^ 3 * gradSq + 2 * L_Psi * (2 * C₂ * sigmaJ ^ 2 / nDiv +
          Λ₁) * η ^ 3 := by
  have h1 : 0 ≤ 1 - L_Phi * η := by
    have h4 : 0 ≤ 8 * L_Psi * Λ₀ * η ^ 2 := by positivity
    linarith [hstep2]
  have h2 : η / 4 ≤ η * (1 - 2 * L_Phi * η) / 2 - 2 * L_Psi * Λ₀ * η ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_left hstep2 (div_nonneg hη.le (by norm_num : (0 : ℝ) ≤ 4))
    linarith
  have hdrift2 : (n : ℝ)⁻¹ * driftSum ≤
      4 * η ^ 2 * (Λ₀ * gradSq + 2 * C₂ * sigmaJ ^ 2 / nDiv + Λ₁) :=
    hdrift.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hmul := mul_le_mul_of_nonneg_left hdrift2
    (div_nonneg (mul_nonneg hLPsi hη.le) (by norm_num : (0 : ℝ) ≤ 2))
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hL : (L_Psi * η / 2) * ((n : ℝ)⁻¹ * driftSum) = (L_Psi * η / (2 * n)) * driftSum := by
    field_simp [hn0]
  have hR : (L_Psi * η / 2) * (4 * η ^ 2 * (Λ₀ * gradSq + 2 * C₂ * sigmaJ ^ 2 / nDiv + Λ₁)) =
      2 * L_Psi * Λ₀ * η ^ 3 * gradSq +
        2 * L_Psi * (2 * C₂ * sigmaJ ^ 2 / nDiv + Λ₁) * η ^ 3 := by
    ring
  exact ⟨h1, h2, by linarith⟩

private lemma div_sum_le_of_T_eta_cube {T η sumVal diff L_Psi err : ℝ} (hT : 0 < T) (hη : 0 < η)
    (h : (η / 4) * sumVal ≤ diff + T * (2 * L_Psi * err * η ^ 3)) :
    T⁻¹ * sumVal ≤ 4 / (T * η) * diff + 8 * L_Psi * err * η ^ 2 := by
  have hT0 : T ≠ 0 := hT.ne'
  have hη0 : η ≠ 0 := hη.ne'
  have hdiv := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 / (T * η))
  have hL : (4 / (T * η)) * ((η / 4) * sumVal) = T⁻¹ * sumVal := by
    field_simp [hT0, hη0]
  have hR : 4 / (T * η) * (diff + T * (2 * L_Psi * err * η ^ 3)) =
      4 / (T * η) * diff + 8 * L_Psi * err * η ^ 2 := by
    field_simp [hT0, hη0]; ring
  rwa [hL, hR] at hdiv

/-- One-epoch Lyapunov descent for deterministic permutations $\pi^{(t)}, \hat{\pi}^{(t)}$:
combines `alg1_descent_per_epoch`, `alg1_drift_det_le`, and `AssumptionA3`. -/
theorem alg1_lyapunov_det
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {LFcomp MFcomp : Fin n → ℝ} {sigmaJ μh Mh γ : ℝ}
    (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ)
    (hμh : IsStronglyConvexWith μh S.h)
    (hMh : ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) (hMh0 : 0 ≤ Mh)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ)
    {η : ℝ≥0} (hη : 0 < η) {Λ₀ Λ₁ : ℝ}
    (hA3 : S.toMinimaxProblem.AssumptionA3 (S.gradPhiGammaUpper JComp γ) η Λ₀ Λ₁)
    {useOpt1 : Bool} {wPrev : Euc p} (hwPrev : S.f wPrev ≠ ⊤)
    {tr : Alg1EpochTrace p m n} (he : S.IsAlg1Epoch JComp γ η useOpt1 wPrev tr)
    (hstep1 : (2 * (2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2) +
        4 * (2 * Mh ^ 2 * ‖S.K‖ ^ 2) * AssumptionA1.LFMax LFcomp S.hn ^ 2) * (η : ℝ) ^ 2 ≤
      1 / 2)
    (hstep2 : 4 * (Mh * ‖S.K‖ * AssumptionA1.LFMax LFcomp S.hn +
          AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / (μh + γ)) * (η : ℝ) +
        8 * (2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2 +
          2 * (2 * Mh ^ 2 * ‖S.K‖ ^ 2) * AssumptionA1.LFMax LFcomp S.hn ^ 2) *
          Λ₀ * (η : ℝ) ^ 2 ≤ 1) :
    let C₁ : ℝ := 2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2
    let C₂ : ℝ := 2 * Mh ^ 2 * ‖S.K‖ ^ 2
    let L_Psi : ℝ := C₁ + 2 * C₂ * AssumptionA1.LFMax LFcomp S.hn ^ 2
    S.f tr.wNext ≠ ⊤ ∧
      S.PhiGamma γ tr.wNext + (S.f tr.wNext).toReal ≤
        (S.PhiGamma γ wPrev + (S.f wPrev).toReal) -
          ((η : ℝ) / 4) *
            ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η wPrev‖ ^ 2 +
          2 * L_Psi * (2 * C₂ * sigmaJ ^ 2 + Λ₁) * (η : ℝ) ^ 3 := by
  intro C₁ C₂ L_Psi
  set L_Phi : ℝ := Mh * ‖S.K‖ * AssumptionA1.LFMax LFcomp S.hn +
    AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / (μh + γ)
  have hdesc := S.alg1_descent_per_epoch hA1 hμh hMh hMh0 hγ hpos hη hwPrev he
  refine ⟨hdesc.1, ?_⟩
  have hdrift := S.alg1_drift_det_le hA1 hμh hMh hMh0 hγ hpos he hstep1
  have hA3_w := hA3.bound wPrev (by rwa [toMinimaxProblem_f])
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  have hLPsi_nn : 0 ≤ L_Psi := by dsimp only [L_Psi, C₁, C₂]; positivity
  have hcb := lyapunov_coeff_bounds S.hn (nDiv := 1) hη_pos hLPsi_nn hA3.lambda0_ge_one hstep2
    (by simpa only [div_one] using hdrift) hA3_w
  have hnext_drop : 0 ≤ ((1 - L_Phi * (η : ℝ)) / (2 * (η : ℝ))) * ‖tr.wNext - wPrev‖ ^ 2 :=
    mul_nonneg (div_nonneg hcb.1 (by positivity)) (sq_nonneg _)
  have hgrad_le := mul_le_mul_of_nonneg_right hcb.2.1
    (sq_nonneg ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η wPrev‖)
  have hdrift_scaled := hcb.2.2
  simp only [div_one] at hdrift_scaled
  linarith [hdesc.2.2, hnext_drop, hdrift_scaled, hgrad_le]

/-- Multi-epoch deterministic convergence bound (`le:main_result1_detail`):
For any $T \ge 1$ epochs of Algorithm 1 with constant learning rate $\eta > 0$ satisfying
the step conditions,
$\frac{1}{T} \sum_{t=0}^{T-1} \|\mathcal{G}_\eta(\widetilde{w}_t)\|^2 \le
\frac{4}{T \eta} [\Psi_\gamma(\widetilde{w}_0) - \Psi_\gamma^\star] +
8 L_\Psi (2 C_2 \sigma_J^2 + \Lambda_1) \eta^2$
(where $\Psi_\gamma(\widetilde{w}_0) - \Psi_\gamma^\star$ is bounded above via
$\Psi_\gamma(\widetilde{w}_0) - \psi_{\mathrm{lb}}$ whenever $\psi_{\mathrm{lb}} \le
\Psi_\gamma(w)$ for all $w$ with $f(w) \ne \top$). -/
theorem alg1_convergence_det_detail
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {LFcomp MFcomp : Fin n → ℝ} {sigmaJ μh Mh γ : ℝ}
    (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ)
    (hμh : IsStronglyConvexWith μh S.h)
    (hMh : ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) (hMh0 : 0 ≤ Mh)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ)
    {η : ℝ≥0} (hη : 0 < η) {Λ₀ Λ₁ psiGammaLb : ℝ}
    (hA3 : S.toMinimaxProblem.AssumptionA3 (S.gradPhiGammaUpper JComp γ) η Λ₀ Λ₁)
    (hPsiGamma_lb : ∀ w : Euc p, S.f w ≠ ⊤ → psiGammaLb ≤ S.PhiGamma γ w + (S.f w).toReal)
    {useOpt1 : Bool} {T : ℕ} (hT : 0 < T)
    (wSeq : Fin (T + 1) → Euc p) (hw0 : S.f (wSeq 0) ≠ ⊤)
    (trSeq : Fin T → Alg1EpochTrace p m n)
    (heSeq : ∀ t : Fin T,
      S.IsAlg1Epoch JComp γ η useOpt1 (wSeq t.castSucc) (trSeq t) ∧
        (trSeq t).wNext = wSeq t.succ)
    (hstep1 : (2 * (2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2) +
        4 * (2 * Mh ^ 2 * ‖S.K‖ ^ 2) * AssumptionA1.LFMax LFcomp S.hn ^ 2) * (η : ℝ) ^ 2 ≤
      1 / 2)
    (hstep2 : 4 * (Mh * ‖S.K‖ * AssumptionA1.LFMax LFcomp S.hn +
          AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / (μh + γ)) * (η : ℝ) +
        8 * (2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2 +
          2 * (2 * Mh ^ 2 * ‖S.K‖ ^ 2) * AssumptionA1.LFMax LFcomp S.hn ^ 2) *
          Λ₀ * (η : ℝ) ^ 2 ≤ 1) :
    let C₁ : ℝ := 2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2
    let C₂ : ℝ := 2 * Mh ^ 2 * ‖S.K‖ ^ 2
    let L_Psi : ℝ := C₁ + 2 * C₂ * AssumptionA1.LFMax LFcomp S.hn ^ 2
    (T : ℝ)⁻¹ * ∑ t : Fin T,
        ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η (wSeq t.castSucc)‖ ^ 2 ≤
      4 / ((T : ℝ) * (η : ℝ)) * ((S.PhiGamma γ (wSeq 0) + (S.f (wSeq 0)).toReal) - psiGammaLb) +
        8 * L_Psi * (2 * C₂ * sigmaJ ^ 2 + Λ₁) * (η : ℝ) ^ 2 := by
  intro C₁ C₂ L_Psi
  have hwSeq_dom : ∀ k : ℕ, (hk : k ≤ T) → S.f (wSeq ⟨k, Nat.lt_succ_of_le hk⟩) ≠ ⊤ := by
    intro k
    induction k with
    | zero => intro _; exact hw0
    | succ k ih =>
      intro hk
      have hk_le : k ≤ T := Nat.le_of_succ_le hk
      have hk_lt : k < T := hk
      let fk : Fin T := ⟨k, hk_lt⟩
      have hly := S.alg1_lyapunov_det hA1 hμh hMh hMh0 hγ hpos hη hA3
        (ih hk_le) (heSeq fk).1 hstep1 hstep2
      have heq : wSeq ⟨k + 1, Nat.lt_succ_of_le hk⟩ = (trSeq fk).wNext := (heSeq fk).2.symm
      rw [heq]
      exact hly.1
  let Ψ : Fin (T + 1) → ℝ := fun k ↦ S.PhiGamma γ (wSeq k) + (S.f (wSeq k)).toReal
  have hstep_dec : ∀ t : Fin T,
      ((η : ℝ) / 4) *
          ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η (wSeq t.castSucc)‖ ^ 2 ≤
        (Ψ t.castSucc - Ψ t.succ) + 2 * L_Psi * (2 * C₂ * sigmaJ ^ 2 + Λ₁) * (η : ℝ) ^ 3 := by
    intro t
    have hly := S.alg1_lyapunov_det hA1 hμh hMh hMh0 hγ hpos hη hA3
      (hwSeq_dom (t : ℕ) (Nat.le_of_lt t.isLt)) (heSeq t).1 hstep1 hstep2
    have hnext := (heSeq t).2
    have hly2 := hly.2
    rw [hnext] at hly2
    change Ψ t.succ ≤ Ψ t.castSucc -
      ((η : ℝ) / 4) *
        ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η (wSeq t.castSucc)‖ ^ 2 +
      2 * L_Psi * (2 * C₂ * sigmaJ ^ 2 + Λ₁) * (η : ℝ) ^ 3 at hly2
    linarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hstep_dec t
  have htelesc : ∑ t : Fin T, (Ψ t.castSucc - Ψ t.succ) =
      Ψ 0 - Ψ ⟨T, Nat.lt_succ_self T⟩ := by
    have hgen : ∀ (k : ℕ) (f : Fin (k + 1) → ℝ),
        ∑ t : Fin k, (f t.castSucc - f t.succ) = f 0 - f ⟨k, Nat.lt_succ_self k⟩ := by
      intro k
      induction k with
      | zero => intro f; simp
      | succ k ih =>
        intro f
        rw [Fin.sum_univ_castSucc, show (∑ i : Fin k, (f i.castSucc.castSucc - f i.castSucc.succ))
          = ∑ i : Fin k, (f i.castSucc.castSucc - f i.succ.castSucc) from rfl,
          ih fun j ↦ f j.castSucc]
        change f 0 - f ⟨k, Nat.lt_succ_of_le (Nat.le_succ k)⟩ +
          (f ⟨k, Nat.lt_succ_of_le (Nat.le_succ k)⟩ - f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
          f 0 - f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
        ring
    exact hgen T Ψ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, htelesc, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hT_lb : psiGammaLb ≤ Ψ ⟨T, Nat.lt_succ_self T⟩ :=
    hPsiGamma_lb (wSeq ⟨T, Nat.lt_succ_self T⟩) (hwSeq_dom T le_rfl)
  exact div_sum_le_of_T_eta_cube (Nat.cast_pos.mpr hT) (NNReal.coe_pos.mpr hη) (by linarith)

/-! ### Multi-epoch randomized convergence (`le:main_result1_detail`, rand.) -/

section RandomizedTrajectory

open ProbabilityTheory

/-- One randomized epoch executed over the finite probability space `(Ω_t := Perm × Perm)`
equipped with the product of uniform permutation measures `uniformMeasure ×ˢ uniformMeasure`.
Given `wPrev`, `tr (π, πHat)` executes `IsAlg1Epoch` using `π` and `πHat`. -/
theorem alg1_lyapunov_rand_step
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {LFcomp MFcomp : Fin n → ℝ} {sigmaJ μh Mh γ : ℝ}
    (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ)
    (hμh : IsStronglyConvexWith μh S.h)
    (hMh : ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) (hMh0 : 0 ≤ Mh)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {η : ℝ≥0} (hη : 0 < η) {Λ₀ Λ₁ : ℝ}
    (hA3 : S.toMinimaxProblem.AssumptionA3 (S.gradPhiGammaUpper JComp γ) η Λ₀ Λ₁)
    {useOpt1 : Bool} {wPrev : Euc p} (hwPrev : S.f wPrev ≠ ⊤)
    (tr : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Alg1EpochTrace p m n)
    (hpiHat : ∀ π πHat, (tr π πHat).piHat = πHat)
    (he : ∀ π πHat, S.IsAlg1Epoch JComp γ η useOpt1 wPrev (tr π πHat))
    (hstep1 : (2 * (2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2) +
        4 * (2 * Mh ^ 2 * ‖S.K‖ ^ 2) * AssumptionA1.LFMax LFcomp S.hn ^ 2) * (η : ℝ) ^ 2 ≤
      1 / 2)
    (hstep2 : 4 * (Mh * ‖S.K‖ * AssumptionA1.LFMax LFcomp S.hn +
          AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / (μh + γ)) * (η : ℝ) +
        8 * (2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2 +
          2 * (2 * Mh ^ 2 * ‖S.K‖ ^ 2) * AssumptionA1.LFMax LFcomp S.hn ^ 2) *
          Λ₀ * (η : ℝ) ^ 2 ≤ 1) :
    let μ := (Equiv.Perm.uniformMeasure (Fin n)).prod (Equiv.Perm.uniformMeasure (Fin n))
    let C₁ : ℝ := 2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2
    let C₂ : ℝ := 2 * Mh ^ 2 * ‖S.K‖ ^ 2
    let L_Psi : ℝ := C₁ + 2 * C₂ * AssumptionA1.LFMax LFcomp S.hn ^ 2
    (∀ π πHat, S.f (tr π πHat).wNext ≠ ⊤) ∧
      ∫ z : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          (S.PhiGamma γ (tr z.1 z.2).wNext + (S.f (tr z.1 z.2).wNext).toReal) ∂μ ≤
        (S.PhiGamma γ wPrev + (S.f wPrev).toReal) -
          ((η : ℝ) / 4) *
            ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η wPrev‖ ^ 2 +
          2 * L_Psi * (2 * C₂ * sigmaJ ^ 2 / n + Λ₁) * (η : ℝ) ^ 3 := by
  intro μ C₁ C₂ L_Psi
  set L_Phi : ℝ := Mh * ‖S.K‖ * AssumptionA1.LFMax LFcomp S.hn +
    AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / (μh + γ)
  have hdesc : ∀ π πHat, S.f (tr π πHat).wNext ≠ ⊤ ∧ _ := fun π πHat ↦
    S.alg1_descent_per_epoch hA1 hμh hMh hMh0 hγ hpos hη hwPrev (he π πHat)
  refine ⟨fun π πHat ↦ (hdesc π πHat).1, ?_⟩
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  have hLPsi_nn : 0 ≤ L_Psi := by dsimp only [L_Psi, C₁, C₂]; positivity
  have hA3_w := hA3.bound wPrev (by rwa [toMinimaxProblem_f])
  have hcb : ∀ π : Equiv.Perm (Fin n),
      0 ≤ 1 - L_Phi * (η : ℝ) ∧
        (η : ℝ) / 4 ≤ (η : ℝ) * (1 - 2 * L_Phi * (η : ℝ)) / 2 - 2 * L_Psi * Λ₀ * (η : ℝ) ^ 3 ∧
        (L_Psi * (η : ℝ) / (2 * n)) *
            ∑ r : Fin n, ∫ πHat, ‖(tr π πHat).wInner r.castSucc - wPrev‖ ^ 2
              ∂(Equiv.Perm.uniformMeasure (Fin n)) ≤
          2 * L_Psi * Λ₀ * (η : ℝ) ^ 3 *
              ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η wPrev‖ ^ 2 +
            2 * L_Psi * (2 * C₂ * sigmaJ ^ 2 / n + Λ₁) * (η : ℝ) ^ 3 := fun π ↦
    lyapunov_coeff_bounds S.hn hη_pos hLPsi_nn hA3.lambda0_ge_one hstep2
      (S.alg1_drift_rand_le hA1 hμh hMh hMh0 hγ hpos (tr π) (hpiHat π) (he π) hstep1) hA3_w
  let ν := Equiv.Perm.uniformMeasure (Fin n)
  have hpw : ∀ z : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      S.PhiGamma γ (tr z.1 z.2).wNext + (S.f (tr z.1 z.2).wNext).toReal ≤
        (S.PhiGamma γ wPrev + (S.f wPrev).toReal) -
          ((η : ℝ) * (1 - 2 * L_Phi * (η : ℝ)) / 2) *
            ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η wPrev‖ ^ 2 +
          (L_Psi * (η : ℝ) / (2 * n)) *
            ∑ r : Fin n, ‖(tr z.1 z.2).wInner r.castSucc - wPrev‖ ^ 2 := by
    intro ⟨π, πHat⟩
    have hdrop : 0 ≤ ((1 - L_Phi * (η : ℝ)) / (2 * (η : ℝ))) * ‖(tr π πHat).wNext - wPrev‖ ^ 2 :=
      mul_nonneg (div_nonneg (hcb 1).1 (by positivity)) (sq_nonneg _)
    linarith [(hdesc π πHat).2.2]
  let lhsFun : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ := fun z ↦
    S.PhiGamma γ (tr z.1 z.2).wNext + (S.f (tr z.1 z.2).wNext).toReal
  let rhsFun : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ := fun z ↦
    (S.PhiGamma γ wPrev + (S.f wPrev).toReal) -
      ((η : ℝ) * (1 - 2 * L_Phi * (η : ℝ)) / 2) *
        ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η wPrev‖ ^ 2 +
      (L_Psi * (η : ℝ) / (2 * n)) *
        ∑ r : Fin n, ‖(tr z.1 z.2).wInner r.castSucc - wPrev‖ ^ 2
  let _ : MeasurableSpace (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) := inferInstance
  have hMeasSingProd : MeasurableSingletonClass (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
    inferInstance
  have hint_le : ∫ z, lhsFun z ∂μ ≤ ∫ z, rhsFun z ∂μ :=
    integral_mono Integrable.of_finite Integrable.of_finite hpw
  have hprob_μ : (μ.real Set.univ) = 1 := by simp [μ]
  have hprob_ν : (ν.real Set.univ) = 1 := by simp [ν]
  have hrhs_eq : ∫ z, rhsFun z ∂μ =
      (S.PhiGamma γ wPrev + (S.f wPrev).toReal) -
        ((η : ℝ) * (1 - 2 * L_Phi * (η : ℝ)) / 2) *
          ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η wPrev‖ ^ 2 +
        (L_Psi * (η : ℝ) / (2 * n)) *
          ∫ π, ∑ r : Fin n, ∫ πHat, ‖(tr π πHat).wInner r.castSucc - wPrev‖ ^ 2 ∂ν ∂ν := by
    dsimp only [rhsFun]
    rw [integral_add (integrable_const _) Integrable.of_finite,
      integral_const, smul_eq_mul, hprob_μ, one_mul, integral_const_mul]
    congr 2
    rw [MeasureTheory.integral_prod _ Integrable.of_finite]
    refine MeasureTheory.integral_congr_ae (ae_of_all ν fun π ↦ ?_)
    exact MeasureTheory.integral_finsetSum _ fun r _ ↦ Equiv.Perm.integrable_uniformMeasure _
  have havg_drift : (L_Psi * (η : ℝ) / (2 * n)) *
        ∫ π, ∑ r : Fin n, ∫ πHat, ‖(tr π πHat).wInner r.castSucc - wPrev‖ ^ 2 ∂ν ∂ν ≤
      2 * L_Psi * Λ₀ * (η : ℝ) ^ 3 *
          ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η wPrev‖ ^ 2 +
        2 * L_Psi * (2 * C₂ * sigmaJ ^ 2 / n + Λ₁) * (η : ℝ) ^ 3 := by
    rw [← integral_const_mul]
    calc ∫ π, (L_Psi * (η : ℝ) / (2 * n)) *
            ∑ r : Fin n, ∫ πHat, ‖(tr π πHat).wInner r.castSucc - wPrev‖ ^ 2 ∂ν ∂ν
        ≤ ∫ _π : Equiv.Perm (Fin n),
            (2 * L_Psi * Λ₀ * (η : ℝ) ^ 3 *
              ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η wPrev‖ ^ 2 +
            2 * L_Psi * (2 * C₂ * sigmaJ ^ 2 / n + Λ₁) * (η : ℝ) ^ 3) ∂ν :=
          integral_mono (Equiv.Perm.integrable_uniformMeasure _) (integrable_const _)
            fun π ↦ (hcb π).2.2
      _ = _ := by rw [integral_const, smul_eq_mul, hprob_ν, one_mul]
  have hgrad_le := mul_le_mul_of_nonneg_right (hcb 1).2.1
    (sq_nonneg ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η wPrev‖)
  linarith [hint_le, hrhs_eq, havg_drift, hgrad_le]

/-- Inductive outer-iterate sequence driven by a per-epoch transition rule
`stepEpoch w π πHat` and a sequence of permutation pairs `ω : Fin T → Perm (Fin n) × Perm (Fin n)`.
Specifically, `alg1Trajectory stepEpoch w0 ω k` gives $\widetilde{w}_k(\omega)$ for $k \le T$. -/
def alg1Trajectory (stepEpoch : Euc p → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) →
      Alg1EpochTrace p m n) (w0 : Euc p) :
    ∀ {T : ℕ}, (Fin T → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) → Fin (T + 1) → Euc p
  | 0, _, _ => w0
  | _ + 1, ω, k =>
      Fin.lastCases
        ((stepEpoch (alg1Trajectory stepEpoch w0 (fun j ↦ ω j.castSucc) (Fin.last _))
          (ω (Fin.last _)).1 (ω (Fin.last _)).2).wNext)
        (fun j ↦ alg1Trajectory stepEpoch w0 (fun i ↦ ω i.castSucc) j) k

@[simp]
theorem alg1Trajectory_zero (stepEpoch : Euc p → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) →
      Alg1EpochTrace p m n) (w0 : Euc p) {T : ℕ}
    (ω : Fin T → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    alg1Trajectory stepEpoch w0 ω 0 = w0 := by
  induction T with
  | zero => rfl
  | succ T ih =>
    simp only [alg1Trajectory]
    change Fin.lastCases _ _ ((0 : Fin (T + 1)).castSucc) = w0
    rw [Fin.lastCases_castSucc]
    exact ih _

@[simp]
theorem alg1Trajectory_last_succ (stepEpoch : Euc p → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) →
      Alg1EpochTrace p m n) (w0 : Euc p) {T : ℕ}
    (ω : Fin (T + 1) → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    alg1Trajectory stepEpoch w0 ω (Fin.last (T + 1)) =
      (stepEpoch (alg1Trajectory stepEpoch w0 (fun j ↦ ω j.castSucc) (Fin.last T))
        (ω (Fin.last T)).1 (ω (Fin.last T)).2).wNext := by
  simp [alg1Trajectory]

theorem alg1Trajectory_castSucc (stepEpoch : Euc p → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) →
      Alg1EpochTrace p m n) (w0 : Euc p) {T : ℕ}
    (ω : Fin (T + 1) → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) (k : Fin (T + 1)) :
    alg1Trajectory stepEpoch w0 ω k.castSucc =
      alg1Trajectory stepEpoch w0 (fun i ↦ ω i.castSucc) k := by
  simp [alg1Trajectory]

private lemma pi_pairPerm_splitLast {n T : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (ν : Measure (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))) [IsProbabilityMeasure ν]
    (F : (Fin (T + 1) → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) → ℝ) :
    ∫ ω, F ω ∂Measure.pi (fun _ : Fin (T + 1) ↦ ν) =
      ∫ ω₀ : Fin T → Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        ∫ z : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          F (Fin.snoc ω₀ z) ∂ν ∂Measure.pi (fun _ : Fin T ↦ ν) := by
  have he : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ Equiv.Perm (Fin n) ×
        Equiv.Perm (Fin n)) (Fin.last T))
      (Measure.pi (fun _ : Fin (T + 1) ↦ ν))
      (ν.prod (Measure.pi fun _ : Fin T ↦ ν)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) ↦ ν) (Fin.last T)
  have h1 : ∫ ω, F ω ∂Measure.pi (fun _ : Fin (T + 1) ↦ ν) =
      ∫ p : (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) ×
          (Fin T → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)),
        F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦
          Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) (Fin.last T)).symm p)
        ∂(ν.prod (Measure.pi fun _ : Fin T ↦ ν)) := by
    rw [← he.symm.integral_comp']
  rw [h1, MeasureTheory.integral_prod_symm _ Integrable.of_finite]
  refine integral_congr_ae (ae_of_all _ fun ω₀ ↦ ?_)
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  refine congr_arg F (funext fun i ↦ ?_)
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  · simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

private lemma pi_pairPerm_dropLast_marginal {n T : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (ν : Measure (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))) [IsProbabilityMeasure ν]
    (G : (Fin T → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) → ℝ) :
    ∫ ω : Fin (T + 1) → Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        G (fun i ↦ ω i.castSucc) ∂Measure.pi (fun _ : Fin (T + 1) ↦ ν) =
      ∫ ω₀ : Fin T → Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        G ω₀ ∂Measure.pi (fun _ : Fin T ↦ ν) := by
  rw [pi_pairPerm_splitLast ν]
  refine integral_congr_ae (ae_of_all _ fun ω₀ ↦ ?_)
  have hconst : ∀ z : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      G (fun i : Fin T ↦
        (Fin.snoc (α := fun _ : Fin (T + 1) ↦ Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
          ω₀ z) i.castSucc) = G ω₀ := fun z ↦ by
    congr 1; funext i; exact Fin.snoc_castSucc _ _ i
  simp_rw [hconst, integral_const, smul_eq_mul]
  simp

/-- Multi-epoch randomized convergence bound (`le:main_result1_detail`):
For a trajectory of $T \ge 1$ epochs over the canonical product probability space
`Measure.pi (fun _ : Fin T ↦ uniformMeasure ×ˢ uniformMeasure)`,
$\frac{1}{T} \sum_{t=0}^{T-1} \mathbb{E}\bigl[\|\mathcal{G}_\eta(\widetilde{w}_t)\|^2\bigr] \le
\frac{4}{T \eta} [\Psi_\gamma(\widetilde{w}_0) - \Psi_\gamma^\star] +
8 L_\Psi \bigl(2 C_2 \frac{\sigma_J^2}{n} + \Lambda_1\bigr) \eta^2$. -/
theorem alg1_convergence_rand_detail
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {LFcomp MFcomp : Fin n → ℝ} {sigmaJ μh Mh γ : ℝ}
    (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ)
    (hμh : IsStronglyConvexWith μh S.h)
    (hMh : ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) (hMh0 : 0 ≤ Mh)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {η : ℝ≥0} (hη : 0 < η) {Λ₀ Λ₁ psiGammaLb : ℝ}
    (hA3 : S.toMinimaxProblem.AssumptionA3 (S.gradPhiGammaUpper JComp γ) η Λ₀ Λ₁)
    (hPsiGamma_lb : ∀ w : Euc p, S.f w ≠ ⊤ → psiGammaLb ≤ S.PhiGamma γ w + (S.f w).toReal)
    {useOpt1 : Bool} {T : ℕ} (hT : 0 < T)
    (w0 : Euc p) (hw0 : S.f w0 ≠ ⊤)
    (stepEpoch : Euc p → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Alg1EpochTrace p m n)
    (hstepEpoch_piHat : ∀ w π πHat, (stepEpoch w π πHat).piHat = πHat)
    (hstepEpoch : ∀ w π πHat, S.IsAlg1Epoch JComp γ η useOpt1 w (stepEpoch w π πHat))
    (hstep1 : (2 * (2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2) +
        4 * (2 * Mh ^ 2 * ‖S.K‖ ^ 2) * AssumptionA1.LFMax LFcomp S.hn ^ 2) * (η : ℝ) ^ 2 ≤
      1 / 2)
    (hstep2 : 4 * (Mh * ‖S.K‖ * AssumptionA1.LFMax LFcomp S.hn +
          AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / (μh + γ)) * (η : ℝ) +
        8 * (2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2 +
          2 * (2 * Mh ^ 2 * ‖S.K‖ ^ 2) * AssumptionA1.LFMax LFcomp S.hn ^ 2) *
          Λ₀ * (η : ℝ) ^ 2 ≤ 1) :
    let ν := (Equiv.Perm.uniformMeasure (Fin n)).prod (Equiv.Perm.uniformMeasure (Fin n))
    let μT := Measure.pi (fun _ : Fin T ↦ ν)
    let C₁ : ℝ := 2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2
    let C₂ : ℝ := 2 * Mh ^ 2 * ‖S.K‖ ^ 2
    let L_Psi : ℝ := C₁ + 2 * C₂ * AssumptionA1.LFMax LFcomp S.hn ^ 2
    (T : ℝ)⁻¹ * ∑ t : Fin T,
        ∫ ω, ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η
            (alg1Trajectory stepEpoch w0 ω t.castSucc)‖ ^ 2 ∂μT ≤
      4 / ((T : ℝ) * (η : ℝ)) * ((S.PhiGamma γ w0 + (S.f w0).toReal) - psiGammaLb) +
        8 * L_Psi * (2 * C₂ * sigmaJ ^ 2 / n + Λ₁) * (η : ℝ) ^ 2 := by
  intro ν μT C₁ C₂ L_Psi
  have htraj_dom : ∀ (k : ℕ) (ω : Fin k → Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
      (i : Fin (k + 1)), S.f (alg1Trajectory stepEpoch w0 ω i) ≠ ⊤ := by
    intro k
    induction k with
    | zero => intro ω i; rw [Fin.eq_zero i, alg1Trajectory_zero]; exact hw0
    | succ k ih =>
      intro ω i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [alg1Trajectory_last_succ]
        exact (S.alg1_lyapunov_rand_step hA1 hμh hMh hMh0 hγ hpos hη hA3
          (ih (fun r ↦ ω r.castSucc) (Fin.last k)) (stepEpoch _) (hstepEpoch_piHat _)
          (hstepEpoch _) hstep1 hstep2).1 _ _
      · rw [alg1Trajectory_castSucc]; exact ih _ j
  have hsum_bound : ∀ k : ℕ,
      (η : ℝ) / 4 * ∑ t : Fin k,
          ∫ ω, ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η
              (alg1Trajectory stepEpoch w0 ω t.castSucc)‖ ^ 2
            ∂(Measure.pi fun _ : Fin k ↦ ν) ≤
        ((S.PhiGamma γ w0 + (S.f w0).toReal) -
          ∫ ω, (S.PhiGamma γ (alg1Trajectory stepEpoch w0 ω (Fin.last k)) +
            (S.f (alg1Trajectory stepEpoch w0 ω (Fin.last k))).toReal)
            ∂(Measure.pi fun _ : Fin k ↦ ν)) +
          (k : ℝ) * (2 * L_Psi * (2 * C₂ * sigmaJ ^ 2 / n + Λ₁) * (η : ℝ) ^ 3) := by
    intro k
    induction k with
    | zero =>
      simp only [Fin.sum_univ_zero, CharP.cast_eq_zero, zero_mul, add_zero, mul_zero]
      have hconst : (fun _ : Fin 0 → Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
          S.PhiGamma γ w0 + (S.f w0).toReal) =
          fun ω ↦ S.PhiGamma γ (alg1Trajectory stepEpoch w0 ω 0) +
            (S.f (alg1Trajectory stepEpoch w0 ω 0)).toReal := by
        ext ω; simp
      have hlast0 : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [hlast0, ← hconst, integral_const, smul_eq_mul]
      simp
    | succ k ih =>
      let wLast : (Fin k → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) → Euc p :=
        fun ω₀ ↦ alg1Trajectory stepEpoch w0 ω₀ (Fin.last k)
      have hstep_dec : ∫ ω₀ : Fin k → Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            ∫ z : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
              (S.PhiGamma γ (stepEpoch (wLast ω₀) z.1 z.2).wNext +
                (S.f (stepEpoch (wLast ω₀) z.1 z.2).wNext).toReal) ∂ν
            ∂(Measure.pi fun _ : Fin k ↦ ν) ≤
          ∫ ω₀ : Fin k → Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            ((S.PhiGamma γ (wLast ω₀) + (S.f (wLast ω₀)).toReal) -
              ((η : ℝ) / 4) *
                ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η
                  (wLast ω₀)‖ ^ 2 +
              2 * L_Psi * (2 * C₂ * sigmaJ ^ 2 / n + Λ₁) * (η : ℝ) ^ 3)
            ∂(Measure.pi fun _ : Fin k ↦ ν) := by
        refine integral_mono Integrable.of_finite Integrable.of_finite fun ω₀ ↦ ?_
        exact (S.alg1_lyapunov_rand_step hA1 hμh hMh hMh0 hγ hpos hη hA3
          (htraj_dom k ω₀ (Fin.last k)) (stepEpoch (wLast ω₀))
          (hstepEpoch_piHat (wLast ω₀)) (hstepEpoch (wLast ω₀)) hstep1 hstep2).2
      have hLHS_eq : ∫ ω : Fin (k + 1) → Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            (S.PhiGamma γ (alg1Trajectory stepEpoch w0 ω (Fin.last (k + 1))) +
              (S.f (alg1Trajectory stepEpoch w0 ω (Fin.last (k + 1)))).toReal)
            ∂(Measure.pi fun _ : Fin (k + 1) ↦ ν) =
          ∫ ω₀ : Fin k → Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            ∫ z : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
              (S.PhiGamma γ (stepEpoch (wLast ω₀) z.1 z.2).wNext +
                (S.f (stepEpoch (wLast ω₀) z.1 z.2).wNext).toReal) ∂ν
            ∂(Measure.pi fun _ : Fin k ↦ ν) := by
        rw [pi_pairPerm_splitLast ν]
        refine integral_congr_ae (ae_of_all _ fun ω₀ ↦ ?_)
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        have hsnoc : (fun j : Fin k ↦
            Fin.snoc (α := fun _ : Fin (k + 1) ↦ Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
              ω₀ z j.castSucc) = ω₀ := by
          funext j; exact Fin.snoc_castSucc _ _ j
        have hlast_snoc :
            Fin.snoc (α := fun _ : Fin (k + 1) ↦ Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
              ω₀ z (Fin.last k) = z := Fin.snoc_last _ _
        simp only [alg1Trajectory_last_succ, wLast, hsnoc, hlast_snoc]
      rw [← hLHS_eq] at hstep_dec
      have hRHS_eq : ∫ ω₀ : Fin k → Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            ((S.PhiGamma γ (wLast ω₀) + (S.f (wLast ω₀)).toReal) -
              ((η : ℝ) / 4) *
                ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η
                  (wLast ω₀)‖ ^ 2 +
              2 * L_Psi * (2 * C₂ * sigmaJ ^ 2 / n + Λ₁) * (η : ℝ) ^ 3)
            ∂(Measure.pi fun _ : Fin k ↦ ν) =
          ∫ ω₀, (S.PhiGamma γ (wLast ω₀) + (S.f (wLast ω₀)).toReal)
              ∂(Measure.pi fun _ : Fin k ↦ ν) -
            ((η : ℝ) / 4) *
              ∫ ω₀, ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η
                (wLast ω₀)‖ ^ 2 ∂(Measure.pi fun _ : Fin k ↦ ν) +
            2 * L_Psi * (2 * C₂ * sigmaJ ^ 2 / n + Λ₁) * (η : ℝ) ^ 3 := by
        rw [integral_add Integrable.of_finite (integrable_const _),
          integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
          integral_const, smul_eq_mul]
        simp
      rw [hRHS_eq] at hstep_dec
      have hsum_split : ∑ t : Fin (k + 1),
            ∫ ω, ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η
                (alg1Trajectory stepEpoch w0 ω t.castSucc)‖ ^ 2
              ∂(Measure.pi fun _ : Fin (k + 1) ↦ ν) =
          (∑ t : Fin k,
            ∫ ω₀, ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η
                (alg1Trajectory stepEpoch w0 ω₀ t.castSucc)‖ ^ 2
              ∂(Measure.pi fun _ : Fin k ↦ ν)) +
            ∫ ω₀, ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η
              (wLast ω₀)‖ ^ 2 ∂(Measure.pi fun _ : Fin k ↦ ν) := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun t _ ↦ ?_
          have h1 : ∀ ω : Fin (k + 1) → Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
              alg1Trajectory stepEpoch w0 ω t.castSucc.castSucc =
                alg1Trajectory stepEpoch w0 (fun i ↦ ω i.castSucc) t.castSucc := fun ω ↦
            alg1Trajectory_castSucc stepEpoch w0 ω t.castSucc
          simp_rw [h1]
          exact pi_pairPerm_dropLast_marginal ν fun ω₀ ↦
            ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η
              (alg1Trajectory stepEpoch w0 ω₀ t.castSucc)‖ ^ 2
        · have h2 : ∀ ω : Fin (k + 1) → Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
              alg1Trajectory stepEpoch w0 ω (Fin.last k).castSucc =
                wLast (fun i ↦ ω i.castSucc) := fun ω ↦
            alg1Trajectory_castSucc stepEpoch w0 ω (Fin.last k)
          simp_rw [h2]
          exact pi_pairPerm_dropLast_marginal ν fun ω₀ ↦
            ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η (wLast ω₀)‖ ^ 2
      rw [hsum_split, mul_add]
      push_cast
      linarith
  have hT_bd := hsum_bound T
  have hPsi_lb_int : psiGammaLb ≤
      ∫ ω, (S.PhiGamma γ (alg1Trajectory stepEpoch w0 ω (Fin.last T)) +
        (S.f (alg1Trajectory stepEpoch w0 ω (Fin.last T))).toReal) ∂μT := by
    have hconst : ∫ _ω : Fin T → Equiv.Perm (Fin n) × Equiv.Perm (Fin n), psiGammaLb ∂μT =
        psiGammaLb := by
      rw [integral_const, smul_eq_mul]; simp [μT]
    rw [← hconst]
    exact integral_mono (integrable_const _) Integrable.of_finite fun ω ↦
      hPsiGamma_lb _ (htraj_dom T ω (Fin.last T))
  exact div_sum_le_of_T_eta_cube (Nat.cast_pos.mpr hT) (NNReal.coe_pos.mpr hη) (by linarith)

end RandomizedTrajectory

/-! ### Main convergence theorems (`th:main_result1`, `th:main_result1_short`) -/

private lemma variance_term_le_half_eps_sq {MF LF Knorm μh γ Mh sigmaJ Λ₁ η ε nDiv : ℝ}
    (hMF : 0 ≤ MF) (hLF : 0 ≤ LF) (hK : 0 ≤ Knorm) (hMh : 0 ≤ Mh) (hpos : 0 < μh + γ)
    (hnDiv : 0 < nDiv) (hΛ₁ : 0 ≤ Λ₁)
    (hη_var : 32 * (MF ^ 2 * Knorm ^ 2 / (μh + γ) + Mh * LF * Knorm) ^ 2 *
      (4 * Mh ^ 2 * Knorm ^ 2 * sigmaJ ^ 2 / nDiv + Λ₁) * η ^ 2 ≤ ε ^ 2 / 2) :
    let C₁ := 2 * MF ^ 4 * Knorm ^ 4 / (μh + γ) ^ 2
    let C₂ := 2 * Mh ^ 2 * Knorm ^ 2
    let L_Psi := C₁ + 2 * C₂ * LF ^ 2
    8 * L_Psi * (2 * C₂ * sigmaJ ^ 2 / nDiv + Λ₁) * η ^ 2 ≤ ε ^ 2 / 2 := by
  intro C₁ C₂ L_Psi
  set Q := MF ^ 2 * Knorm ^ 2 / (μh + γ) + Mh * LF * Knorm
  have hLPsi_le : L_Psi ≤ 4 * Q ^ 2 := LPsi_le_four_mul_QGamma_sq hMF hLF hK hMh hpos
  have hC2_eq : 2 * C₂ * sigmaJ ^ 2 / nDiv + Λ₁ =
      4 * Mh ^ 2 * Knorm ^ 2 * sigmaJ ^ 2 / nDiv + Λ₁ := by
    dsimp only [C₂]; ring
  have hvar_nn : 0 ≤ 4 * Mh ^ 2 * Knorm ^ 2 * sigmaJ ^ 2 / nDiv + Λ₁ := by positivity
  have h1 : 8 * L_Psi * (2 * C₂ * sigmaJ ^ 2 / nDiv + Λ₁) * η ^ 2 ≤
      8 * (4 * Q ^ 2) * (4 * Mh ^ 2 * Knorm ^ 2 * sigmaJ ^ 2 / nDiv + Λ₁) * η ^ 2 := by
    rw [hC2_eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hvar_nn) (sq_nonneg η)
  have h2 : 8 * (4 * Q ^ 2) * (4 * Mh ^ 2 * Knorm ^ 2 * sigmaJ ^ 2 / nDiv + Λ₁) * η ^ 2 =
      32 * Q ^ 2 * (4 * Mh ^ 2 * Knorm ^ 2 * sigmaJ ^ 2 / nDiv + Λ₁) * η ^ 2 := by ring
  linarith

private lemma PhiGamma_zero_eq_Phi0 {μh : ℝ} (hμh : IsStronglyConvexWith μh S.h)
    (hpos : 0 < μh + 0) (w : Euc p) :
    (S.PhiGamma 0 w : EReal) = S.toMinimaxProblem.Phi0 w := by
  have hsm : S.hSmoothed 0 = S.h := by ext u; simp [NLSetup.hSmoothed_apply]
  have hphi0_eq : S.phiGamma 0 (S.FAvg w) = S.phi0 (S.FAvg w) := by
    simp only [NLSetup.phiGamma_apply, NLSetup.phi0_apply, hsm]
  rw [← S.phiGamma_coe_toReal_eq hμh le_rfl hpos w, hphi0_eq, S.phi0_FAvg_eq_Phi0 w]

private lemma Psi0_toReal_eq_PhiGamma_zero {μh : ℝ} (hμh : IsStronglyConvexWith μh S.h)
    (hpos : 0 < μh + 0) {w : Euc p} (hw : S.f w ≠ ⊤) :
    S.PhiGamma 0 w + (S.f w).toReal = (S.toMinimaxProblem.Psi0 w).toReal := by
  have hfw_coe : S.f w = ((S.f w).toReal : EReal) :=
    (EReal.coe_toReal hw (S.hf.isProperPotential.ne_bot w)).symm
  have h1 : S.toMinimaxProblem.Psi0 w =
      (((S.PhiGamma 0 w + (S.f w).toReal : ℝ) : EReal)) := by
    rw [MinimaxProblem.Psi0_apply, toMinimaxProblem_f, ← S.PhiGamma_zero_eq_Phi0 hμh hpos,
      hfw_coe]
    rfl
  rw [h1, EReal.toReal_coe]

private lemma exists_epoch_gradMapping_le {T : ℕ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε)
    {g : Fin T → ℝ} (havg : (T : ℝ)⁻¹ * ∑ t : Fin T, (g t) ^ 2 ≤ ε ^ 2)
    (hgnn : ∀ t : Fin T, 0 ≤ g t) :
    ∃ tStar : Fin T, g tStar ≤ ε := by
  by_contra hnot
  push Not at hnot
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum_gt : (T : ℝ) * ε ^ 2 < ∑ t : Fin T, (g t) ^ 2 := by
    calc (T : ℝ) * ε ^ 2 = ∑ _t : Fin T, ε ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ < _ := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hT⟩, Finset.mem_univ _⟩ fun t _ ↦
            pow_lt_pow_left₀ (hnot t) hε.le two_ne_zero
  have havg_gt : ε ^ 2 < (T : ℝ)⁻¹ * ∑ t : Fin T, (g t) ^ 2 := by
    have hm := mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hT_pos)
    rwa [← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul] at hm
  have _ := hgnn
  linarith

private lemma convergence_bound_le_eps_sq
    {MF LF Knorm μh γ Mh sigmaJ Λ₁ η ε Bphi0 psi0Star T a b nDiv avg : ℝ}
    (hMF : 0 ≤ MF) (hLF : 0 ≤ LF) (hK : 0 ≤ Knorm) (hMh : 0 ≤ Mh) (hpos : 0 < μh + γ)
    (hnDiv : 0 < nDiv) (hΛ₁ : 0 ≤ Λ₁) (hT : 0 < T) (hη : 0 < η) (hab : a ≤ b)
    (hT_lb : 8 * (b - psi0Star + γ * Bphi0) ≤ T * η * ε ^ 2)
    (hη_var : 32 * (MF ^ 2 * Knorm ^ 2 / (μh + γ) + Mh * LF * Knorm) ^ 2 *
      (4 * Mh ^ 2 * Knorm ^ 2 * sigmaJ ^ 2 / nDiv + Λ₁) * η ^ 2 ≤ ε ^ 2 / 2)
    (havg : avg ≤ 4 / (T * η) * (a - (psi0Star - γ * Bphi0)) +
      8 * (2 * MF ^ 4 * Knorm ^ 4 / (μh + γ) ^ 2 + 2 * (2 * Mh ^ 2 * Knorm ^ 2) * LF ^ 2) *
        (2 * (2 * Mh ^ 2 * Knorm ^ 2) * sigmaJ ^ 2 / nDiv + Λ₁) * η ^ 2) :
    avg ≤ ε ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left
    (by linarith : a - (psi0Star - γ * Bphi0) ≤ b - psi0Star + γ * Bphi0)
    (by positivity : 0 ≤ 4 / (T * η))
  have h2 : 4 / (T * η) * (b - psi0Star + γ * Bphi0) ≤ ε ^ 2 / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hterm2 := variance_term_le_half_eps_sq hMF hLF hK hMh hpos hnDiv hΛ₁ hη_var
  dsimp only at hterm2
  linarith

private lemma PsiGamma_zero_real_ge_of_Psi0_lb {μh psi0Star : ℝ}
    (hμh : IsStronglyConvexWith μh S.h) (hpos : 0 < μh + 0)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ S.toMinimaxProblem.Psi0 z)
    {w : Euc p} (hw : S.f w ≠ ⊤) :
    psi0Star ≤ S.PhiGamma 0 w + (S.f w).toReal := by
  have h1 : (psi0Star : EReal) ≤ S.toMinimaxProblem.Phi0 w + S.f w := by
    simpa only [MinimaxProblem.Psi0_apply, toMinimaxProblem_f] using hPsi0_lb w
  rw [← S.PhiGamma_zero_eq_Phi0 hμh hpos w,
    ← EReal.coe_toReal hw (S.hf.isProperPotential.ne_bot w), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h1
  exact h1

/-- Main deterministic convergence bound (`th:main_result1`):
Under Assumptions A.0, A.1, A.2, A.3 and $0 \le b(u) \le B_{\phi_0}$ on $\mathrm{dom}(h)$,
let $Q_\gamma := \frac{M_F^2 \|K\|^2}{\mu_h + \gamma} + M_h \|K\| L_F$ and
$L_\Psi := C_1 + 2 C_2 L_F^2 \le 4 Q_\gamma^2$. For any target tolerance $\varepsilon > 0$
such that $0 < \eta \le \min\{\frac{1}{8 Q_\gamma \sqrt{\Lambda_0}},
\frac{\varepsilon}{8 Q_\gamma \sqrt{4 M_h^2 \|K\|^2 \sigma_J^2 + \Lambda_1}}\}$ (where the
second bound gives $32 Q_\gamma^2 (4 M_h^2 \|K\|^2 \sigma_J^2 + \Lambda_1)\eta^2 \le
\frac{\varepsilon^2}{2}$), running Algorithm 1 for
$T \ge \frac{8 [(\Psi_0(\widetilde{w}_0)).\mathrm{toReal} - \psi_0^\star + \gamma B_{\phi_0}]}
{\eta \varepsilon^2}$ epochs guarantees
$\frac{1}{T} \sum_{t=0}^{T-1} \|\mathcal{G}_\eta(\widetilde{w}_t)\|^2 \le \varepsilon^2$.

In particular, when $4 M_h^2 \|K\|^2 \sigma_J^2 + \Lambda_1 > 0$, choosing
$\eta = \frac{\varepsilon}{8 Q_\gamma \sqrt{4 M_h^2 \|K\|^2 \sigma_J^2 + \Lambda_1}}$
yields $T = O(\varepsilon^{-3})$. (See `README.md` `## Formalization Notes` for why
$L_\Psi \le 4 Q_\gamma^2$ rather than $2 Q_\gamma$ and the $\sqrt{\Lambda_0}$ step-size factor
are required here.) -/
theorem alg1_convergence_det
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {LFcomp MFcomp : Fin n → ℝ} {sigmaJ μh Mh γ Bphi0 psi0Star : ℝ}
    (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ)
    (hμh : IsStronglyConvexWith μh S.h)
    (hMh : ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) (hMh0 : 0 ≤ Mh)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ)
    (hb_nonneg : ∀ u : Euc q, S.h u ≠ ⊤ → 0 ≤ S.b u)
    (hb_bd : ∀ u : Euc q, S.h u ≠ ⊤ → S.b u ≤ Bphi0)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ S.toMinimaxProblem.Psi0 z)
    {η : ℝ≥0} (hη : 0 < η) {Λ₀ Λ₁ ε : ℝ} (_hε : 0 < ε)
    (hA3 : S.toMinimaxProblem.AssumptionA3 (S.gradPhiGammaUpper JComp γ) η Λ₀ Λ₁)
    (hη_step : 8 * (AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / (μh + γ) +
        Mh * AssumptionA1.LFMax LFcomp S.hn * ‖S.K‖) * Real.sqrt Λ₀ * (η : ℝ) ≤ 1)
    (hη_var : 32 * (AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / (μh + γ) +
        Mh * AssumptionA1.LFMax LFcomp S.hn * ‖S.K‖) ^ 2 *
        (4 * Mh ^ 2 * ‖S.K‖ ^ 2 * sigmaJ ^ 2 + Λ₁) * (η : ℝ) ^ 2 ≤ ε ^ 2 / 2)
    {useOpt1 : Bool} {T : ℕ} (hT : 0 < T)
    (wSeq : Fin (T + 1) → Euc p) (hw0 : S.f (wSeq 0) ≠ ⊤)
    (hPhi0_top : S.toMinimaxProblem.Phi0 (wSeq 0) ≠ ⊤)
    (hT_lb : 8 * ((S.toMinimaxProblem.Psi0 (wSeq 0)).toReal - psi0Star + γ * Bphi0) ≤
        (T : ℝ) * (η : ℝ) * ε ^ 2)
    (trSeq : Fin T → Alg1EpochTrace p m n)
    (heSeq : ∀ t : Fin T,
      S.IsAlg1Epoch JComp γ η useOpt1 (wSeq t.castSucc) (trSeq t) ∧
        (trSeq t).wNext = wSeq t.succ) :
    (T : ℝ)⁻¹ * ∑ t : Fin T,
        ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η (wSeq t.castSucc)‖ ^ 2 ≤
      ε ^ 2 := by
  have hsteps := step_conditions_of_le_inv_eight_QGamma_sqrt_Lambda0
    hA1.MFMax_nonneg hA1.LFMax_nonneg (norm_nonneg S.K) hMh0 hpos hA3.lambda0_ge_one
    (NNReal.coe_nonneg η) hη_step
  have hdet := S.alg1_convergence_det_detail hA1 hμh hMh hMh0 hγ hpos hη hA3
    (fun w hw ↦ S.PsiGamma_real_ge_sub_gamma_mul_Bphi0 hμh hγ hpos hb_bd hPsi0_lb hw)
    hT wSeq hw0 trSeq heSeq hsteps.1
    (by simpa only [mul_assoc, mul_comm (‖S.K‖) (AssumptionA1.LFMax LFcomp S.hn)] using hsteps.2)
  exact convergence_bound_le_eps_sq hA1.MFMax_nonneg hA1.LFMax_nonneg (norm_nonneg S.K) hMh0 hpos
    zero_lt_one hA3.lambda1_nonneg (Nat.cast_pos.mpr hT) (NNReal.coe_pos.mpr hη)
    (S.PsiGamma_real_le_Psi0_toReal hμh hγ hpos hb_nonneg hw0 hPhi0_top) hT_lb
    (by simpa only [div_one, mul_assoc, mul_comm (‖S.K‖) (AssumptionA1.LFMax LFcomp S.hn)]
      using hη_var)
    (by simpa only [div_one] using hdet)

/-- Main randomized convergence bound (`th:main_result1`):
Under the same assumptions with independent uniform random permutations `(π^{(t)}, \hat{\pi}^{(t)})`
on `Measure.pi (fun _ : Fin T ↦ uniformMeasure ×ˢ uniformMeasure)`, when $\eta > 0$ satisfies
$8 Q_\gamma \sqrt{\Lambda_0} \eta \le 1$ and
$32 Q_\gamma^2 (4 M_h^2 \|K\|^2 \frac{\sigma_J^2}{n} + \Lambda_1) \eta^2 \le
\frac{\varepsilon^2}{2}$
and $T \ge \frac{8 [(\Psi_0(\widetilde{w}_0)).\mathrm{toReal} - \psi_0^\star + \gamma B_{\phi_0}]}
{\eta \varepsilon^2}$, we obtain
$\frac{1}{T} \sum_{t=0}^{T-1} \mathbb{E}\bigl[\|\mathcal{G}_\eta(\widetilde{w}_t)\|^2\bigr] \le
\varepsilon^2$. -/
theorem alg1_convergence_rand
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {LFcomp MFcomp : Fin n → ℝ} {sigmaJ μh Mh γ Bphi0 psi0Star : ℝ}
    (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ)
    (hμh : IsStronglyConvexWith μh S.h)
    (hMh : ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) (hMh0 : 0 ≤ Mh)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hb_nonneg : ∀ u : Euc q, S.h u ≠ ⊤ → 0 ≤ S.b u)
    (hb_bd : ∀ u : Euc q, S.h u ≠ ⊤ → S.b u ≤ Bphi0)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ S.toMinimaxProblem.Psi0 z)
    {η : ℝ≥0} (hη : 0 < η) {Λ₀ Λ₁ ε : ℝ} (_hε : 0 < ε)
    (hA3 : S.toMinimaxProblem.AssumptionA3 (S.gradPhiGammaUpper JComp γ) η Λ₀ Λ₁)
    (hη_step : 8 * (AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / (μh + γ) +
        Mh * AssumptionA1.LFMax LFcomp S.hn * ‖S.K‖) * Real.sqrt Λ₀ * (η : ℝ) ≤ 1)
    (hη_var : 32 * (AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / (μh + γ) +
        Mh * AssumptionA1.LFMax LFcomp S.hn * ‖S.K‖) ^ 2 *
        (4 * Mh ^ 2 * ‖S.K‖ ^ 2 * sigmaJ ^ 2 / n + Λ₁) * (η : ℝ) ^ 2 ≤ ε ^ 2 / 2)
    {useOpt1 : Bool} {T : ℕ} (hT : 0 < T)
    (w0 : Euc p) (hw0 : S.f w0 ≠ ⊤)
    (hPhi0_top : S.toMinimaxProblem.Phi0 w0 ≠ ⊤)
    (hT_lb : 8 * ((S.toMinimaxProblem.Psi0 w0).toReal - psi0Star + γ * Bphi0) ≤
        (T : ℝ) * (η : ℝ) * ε ^ 2)
    (stepEpoch : Euc p → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Alg1EpochTrace p m n)
    (hstepEpoch_piHat : ∀ w π πHat, (stepEpoch w π πHat).piHat = πHat)
    (hstepEpoch : ∀ w π πHat, S.IsAlg1Epoch JComp γ η useOpt1 w (stepEpoch w π πHat)) :
    let ν := (Equiv.Perm.uniformMeasure (Fin n)).prod (Equiv.Perm.uniformMeasure (Fin n))
    let μT := Measure.pi (fun _ : Fin T ↦ ν)
    (T : ℝ)⁻¹ * ∑ t : Fin T,
        ∫ ω, ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η
            (alg1Trajectory stepEpoch w0 ω t.castSucc)‖ ^ 2 ∂μT ≤
      ε ^ 2 := by
  have hsteps := step_conditions_of_le_inv_eight_QGamma_sqrt_Lambda0
    hA1.MFMax_nonneg hA1.LFMax_nonneg (norm_nonneg S.K) hMh0 hpos hA3.lambda0_ge_one
    (NNReal.coe_nonneg η) hη_step
  have hrand := S.alg1_convergence_rand_detail hA1 hμh hMh hMh0 hγ hpos hη hA3
    (fun w hw ↦ S.PsiGamma_real_ge_sub_gamma_mul_Bphi0 hμh hγ hpos hb_bd hPsi0_lb hw)
    hT w0 hw0 stepEpoch hstepEpoch_piHat hstepEpoch hsteps.1
    (by simpa only [mul_assoc, mul_comm (‖S.K‖) (AssumptionA1.LFMax LFcomp S.hn)] using hsteps.2)
  exact convergence_bound_le_eps_sq hA1.MFMax_nonneg hA1.LFMax_nonneg (norm_nonneg S.K) hMh0 hpos
    (Nat.cast_pos.mpr S.hn) hA3.lambda1_nonneg (Nat.cast_pos.mpr hT) (NNReal.coe_pos.mpr hη)
    (S.PsiGamma_real_le_Psi0_toReal hμh hγ hpos hb_nonneg hw0 hPhi0_top) hT_lb
    (by simpa only [mul_assoc, mul_comm (‖S.K‖) (AssumptionA1.LFMax LFcomp S.hn)] using hη_var)
    hrand

/-! ### KKT stationary-point reduction and oracle complexity
(`co:app_KKT_for_nonconvex_linear_case`) -/

private lemma stronglyConvex_kkt_pointwise
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)} {μh LPhi0 : ℝ}
    (hμh : IsStronglyConvexWith μh S.h) (hpos : 0 < μh + 0)
    (hLip : TauCeti.HasLipschitzGrad LPhi0 (S.PhiGamma 0) (S.gradPhiGammaUpper JComp 0))
    {η : ℝ≥0} (hη : 0 < η) (wHat : Euc p) :
    let wBar := proximalOp S.f η (wHat - (η : ℝ) • S.gradPhiGammaUpper JComp 0 wHat)
    let uBar := S.uStarGamma 0 (S.FAvg wBar)
    ∃ rw : Euc p,
      (rw - MinimaxProblem.gradWAvg (fun i w _ ↦ (JComp i w).adjoint (S.K uBar)) wBar uBar) ∈
        TauCeti.subdifferential (innerₗ (Euc p)) S.f wBar ∧
      S.K.adjoint (S.FAvg wBar) ∈ TauCeti.subdifferential (innerₗ (Euc q)) S.h uBar ∧
      ‖rw‖ ≤ (1 + LPhi0 * (η : ℝ)) *
        ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp 0) η wHat‖ := by
  intro wBar uBar
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  set gT := S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp 0) η wHat
  set rw : Euc p := gT + S.gradPhiGammaUpper JComp 0 wBar - S.gradPhiGammaUpper JComp 0 wHat
  have hgT_def : wHat - wBar = (η : ℝ) • gT := by
    simp only [gT, MinimaxProblem.gradMapping_apply, toMinimaxProblem_f, wBar, smul_smul,
      mul_inv_cancel₀ hη_pos.ne', one_smul]
  have hw_sub : (η : ℝ)⁻¹ • (wHat - (η : ℝ) • S.gradPhiGammaUpper JComp 0 wHat - wBar) ∈
      TauCeti.subdifferential (innerₗ (Euc p)) S.f wBar :=
    smul_sub_proximalOp_mem_subdifferential S.hf.isProperPotential S.hf.convex_epigraph
      S.hf.lowerSemicontinuous hη _
  have hrw_eq : (η : ℝ)⁻¹ • (wHat - (η : ℝ) • S.gradPhiGammaUpper JComp 0 wHat - wBar) =
      rw - S.gradPhiGammaUpper JComp 0 wBar := by
    rw [show wHat - (η : ℝ) • S.gradPhiGammaUpper JComp 0 wHat - wBar =
        (wHat - wBar) - (η : ℝ) • S.gradPhiGammaUpper JComp 0 wHat by abel,
      smul_sub, hgT_def, smul_smul, smul_smul, inv_mul_cancel₀ hη_pos.ne', one_smul]
    simp only [rw, one_smul]; abel
  rw [hrw_eq] at hw_sub
  have hgrad_w_eq :
      MinimaxProblem.gradWAvg (fun i w _ ↦ (JComp i w).adjoint (S.K uBar)) wBar uBar =
        S.gradPhiGammaUpper JComp 0 wBar := by
    simp only [MinimaxProblem.gradWAvg_apply, gradPhiGammaUpper_apply, gradPhiGamma_apply,
      AssumptionA1.JAvg_apply, uBar]
    ext k
    simp only [map_smul, map_sum, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
      Finset.sum_apply]
  have hmax := S.uStarGamma_isMax hμh le_rfl hpos (S.FAvg wBar)
  have hu_sub : S.K.adjoint (S.FAvg wBar) ∈
      TauCeti.subdifferential (innerₗ (Euc q)) S.h uBar := by
    have hsm : S.hSmoothed 0 = S.h := by ext u; simp [NLSetup.hSmoothed_apply]
    have hmem := hmax.2.2.2
    rwa [hsm] at hmem
  have hrw_norm : ‖rw‖ ≤ (1 + LPhi0 * (η : ℝ)) * ‖gT‖ := by
    have h1 : rw = gT + (S.gradPhiGammaUpper JComp 0 wBar - S.gradPhiGammaUpper JComp 0 wHat) := by
      simp only [rw]; abel
    have hdist : ‖wBar - wHat‖ = (η : ℝ) * ‖gT‖ := by
      rw [norm_sub_rev, hgT_def, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg η)]
    calc ‖rw‖ ≤ ‖gT‖ + ‖S.gradPhiGammaUpper JComp 0 wBar - S.gradPhiGammaUpper JComp 0 wHat‖ := by
          rw [h1]; exact norm_add_le _ _
      _ ≤ ‖gT‖ + LPhi0 * ‖wBar - wHat‖ := add_le_add le_rfl (hLip.lipschitz wBar wHat)
      _ = (1 + LPhi0 * (η : ℝ)) * ‖gT‖ := by rw [hdist]; ring
  exact ⟨rw, hgrad_w_eq ▸ hw_sub, hu_sub, hrw_norm⟩

private lemma avg_integral_sq_le_of_pointwise {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {T : ℕ} {u v : Ω → Fin T → ℝ}
    (hpw : ∀ ω t, 0 ≤ u ω t ∧ u ω t ≤ v ω t) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ω, (u ω t) ^ 2 ∂μ ≤
      (T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ω, (v ω t) ^ 2 ∂μ :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun t _ ↦ integral_mono Integrable.of_finite Integrable.of_finite
      fun ω ↦ pow_le_pow_left₀ (hpw ω t).1 (hpw ω t).2 2)
    (inv_nonneg.mpr (Nat.cast_nonneg T))

private lemma avg_integral_sq_le_mul {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {T : ℕ}
    {u g : Ω → Fin T → ℝ} {C B : ℝ} (hpw : ∀ ω t, 0 ≤ u ω t ∧ u ω t ≤ C * g ω t)
    (havg : (T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ω, (g ω t) ^ 2 ∂μ ≤ B ^ 2) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ω, (u ω t) ^ 2 ∂μ ≤ C ^ 2 * B ^ 2 := by
  have hle := avg_integral_sq_le_of_pointwise μ hpw
  have heq : (T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ω, (C * g ω t) ^ 2 ∂μ =
      C ^ 2 * ((T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ω, (g ω t) ^ 2 ∂μ) := by
    simp_rw [mul_pow, integral_const_mul, ← Finset.mul_sum]; ring
  rw [heq] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left havg (sq_nonneg C))

private lemma avg_integral_sq_le_const {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {T : ℕ} (hT : 0 < T)
    {u : Ω → Fin T → ℝ} {B : ℝ} (hpw : ∀ ω t, 0 ≤ u ω t ∧ u ω t ≤ B) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ω, (u ω t) ^ 2 ∂μ ≤ B ^ 2 := by
  have hle := avg_integral_sq_le_of_pointwise μ (v := fun _ _ ↦ B) hpw
  have hT0 : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  have heq : (T : ℝ)⁻¹ * ∑ _t : Fin T, ∫ _ω : Ω, B ^ 2 ∂μ = B ^ 2 := by
    simp only [integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hT0]
  exact hle.trans_eq heq

/-- Approximate-KKT complexity bound, strongly convex $h$ and deterministic shuffling
(`co:app_KKT_for_nonconvex_linear_case`):
If $h$ is $\mu_h$-strongly convex ($\mu_h > 0$), setting $\gamma = 0$ and selecting
$\widehat{w}_T := \widetilde{w}_{t_*}$ at $t_* \in \arg\min_{0 \le t < T} \|\mathcal{G}_\eta
(\widetilde{w}_t)\|$ yields an $\hat{\varepsilon}$-KKT point $(\overline{w}_T, \overline{u}_T)$
of the unsmoothed minimax problem with residual
$\|r_w\| \le (1 + L_{\Phi_0}\eta)\varepsilon$ and $r_u = 0$. -/
theorem alg1_kkt_complexity_stronglyConvex_det
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {LFcomp MFcomp : Fin n → ℝ} {sigmaJ μh Mh psi0Star : ℝ}
    (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ)
    (hμh : IsStronglyConvexWith μh S.h)
    (hMh : ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) (hMh0 : 0 ≤ Mh)
    (_hμh_pos : 0 < μh)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ S.toMinimaxProblem.Psi0 z)
    {η : ℝ≥0} (hη : 0 < η) {Λ₀ Λ₁ ε : ℝ} (hε : 0 < ε)
    (hA3 : S.toMinimaxProblem.AssumptionA3 (S.gradPhiGammaUpper JComp 0) η Λ₀ Λ₁)
    (hη_step : 8 * (AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / μh +
        Mh * AssumptionA1.LFMax LFcomp S.hn * ‖S.K‖) * Real.sqrt Λ₀ * (η : ℝ) ≤ 1)
    (hη_var : 32 * (AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / μh +
        Mh * AssumptionA1.LFMax LFcomp S.hn * ‖S.K‖) ^ 2 *
        (4 * Mh ^ 2 * ‖S.K‖ ^ 2 * sigmaJ ^ 2 + Λ₁) * (η : ℝ) ^ 2 ≤ ε ^ 2 / 2)
    {useOpt1 : Bool} {T : ℕ} (hT : 0 < T)
    (wSeq : Fin (T + 1) → Euc p) (hw0 : S.f (wSeq 0) ≠ ⊤)
    (hT_lb : 8 * ((S.toMinimaxProblem.Psi0 (wSeq 0)).toReal - psi0Star) ≤
        (T : ℝ) * (η : ℝ) * ε ^ 2)
    (trSeq : Fin T → Alg1EpochTrace p m n)
    (heSeq : ∀ t : Fin T,
      S.IsAlg1Epoch JComp 0 η useOpt1 (wSeq t.castSucc) (trSeq t) ∧
        (trSeq t).wNext = wSeq t.succ) :
    let L_Phi0 := Mh * ‖S.K‖ * AssumptionA1.LFMax LFcomp S.hn +
      AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / μh
    ∃ tStar : Fin T,
      let wHat := wSeq tStar.castSucc
      let wBar := proximalOp S.f η (wHat - (η : ℝ) • S.gradPhiGammaUpper JComp 0 wHat)
      let uBar := S.uStarGamma 0 (S.FAvg wBar)
      ∃ (rw : Euc p),
        (rw - MinimaxProblem.gradWAvg (fun i w _ ↦ (JComp i w).adjoint (S.K uBar)) wBar uBar) ∈
          TauCeti.subdifferential (innerₗ (Euc p)) S.f wBar ∧
        S.K.adjoint (S.FAvg wBar) ∈ TauCeti.subdifferential (innerₗ (Euc q)) S.h uBar ∧
        ‖rw‖ ≤ (1 + L_Phi0 * (η : ℝ)) * ε := by
  intro L_Phi0
  have hpos : 0 < μh + 0 := by linarith
  have hsteps := step_conditions_of_le_inv_eight_QGamma_sqrt_Lambda0 hA1.MFMax_nonneg
    hA1.LFMax_nonneg (norm_nonneg S.K) hMh0 hpos hA3.lambda0_ge_one (NNReal.coe_nonneg η)
    (by simpa only [add_zero] using hη_step)
  have hconv := S.alg1_convergence_det_detail hA1 hμh hMh hMh0 le_rfl hpos hη hA3
    (fun _ hw ↦ S.PsiGamma_zero_real_ge_of_Psi0_lb hμh hpos hPsi0_lb hw)
    hT wSeq hw0 trSeq heSeq hsteps.1
    (by simpa only [mul_assoc, mul_comm (‖S.K‖) (AssumptionA1.LFMax LFcomp S.hn)] using hsteps.2)
  have havg : (T : ℝ)⁻¹ * ∑ t : Fin T,
        ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp 0) η (wSeq t.castSucc)‖ ^ 2 ≤
      ε ^ 2 :=
    convergence_bound_le_eps_sq (γ := 0) (Bphi0 := 0) hA1.MFMax_nonneg hA1.LFMax_nonneg
      (norm_nonneg S.K) hMh0 hpos zero_lt_one hA3.lambda1_nonneg (Nat.cast_pos.mpr hT)
      (NNReal.coe_pos.mpr hη) (le_of_eq (S.Psi0_toReal_eq_PhiGamma_zero hμh hpos hw0))
      (by simpa only [zero_mul, add_zero] using hT_lb)
      (by simpa only [div_one, add_zero, mul_assoc,
        mul_comm (‖S.K‖) (AssumptionA1.LFMax LFcomp S.hn)] using hη_var)
      (by simpa only [div_one, zero_mul, sub_zero] using hconv)
  obtain ⟨tStar, htStar⟩ := exists_epoch_gradMapping_le hT hε havg fun _ ↦ norm_nonneg _
  have hLip : TauCeti.HasLipschitzGrad L_Phi0 (S.PhiGamma 0) (S.gradPhiGammaUpper JComp 0) := by
    simpa only [L_Phi0, add_zero] using S.PhiGamma_hasLipschitzGrad hA1 hμh hMh hMh0 le_rfl hpos
  obtain ⟨rw, hw_sub, hu_sub, hrw_le⟩ :=
    S.stronglyConvex_kkt_pointwise hμh hpos hLip hη (wSeq tStar.castSucc)
  refine ⟨tStar, rw, hw_sub, hu_sub, hrw_le.trans ?_⟩
  exact mul_le_mul_of_nonneg_left htStar
    (add_nonneg zero_le_one (mul_nonneg hLip.nonneg (NNReal.coe_nonneg η)))

/-- Approximate-KKT complexity bound, merely convex $h$ and deterministic shuffling
(`co:app_KKT_for_nonconvex_linear_case`):
If $h$ is merely convex ($\mu_h = 0$) and $\|\nabla b(u)\| \le D_b$ on $\mathrm{dom}(h)$, setting
$\gamma := \varepsilon$ guarantees an $\hat{\varepsilon}$-KKT point $(\overline{w}_T,
\overline{u}_T)$ with $\|r_w\| \le (1 + L_{\Phi_\gamma}\eta)\varepsilon$ and
$\|r_u\| \le \varepsilon D_b$ in $T = O(\varepsilon^{-4})$ epochs ($O(n \varepsilon^{-4})$
evaluations) under the repaired quadratic bound $L_\Psi \le 4 Q_\gamma^2$ (see `README.md`
`## Formalization Notes`, Note 4). -/
theorem alg1_kkt_complexity_convex_det
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {LFcomp MFcomp : Fin n → ℝ} {sigmaJ Mh Bphi0 psi0Star Db : ℝ}
    (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ)
    (hμh : IsStronglyConvexWith 0 S.h)
    (hMh : ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) (hMh0 : 0 ≤ Mh)
    (hb_nonneg : ∀ u : Euc q, S.h u ≠ ⊤ → 0 ≤ S.b u)
    (hb_bd : ∀ u : Euc q, S.h u ≠ ⊤ → S.b u ≤ Bphi0)
    (hDb : ∀ u : Euc q, S.h u ≠ ⊤ → ‖S.gradB u‖ ≤ Db)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ S.toMinimaxProblem.Psi0 z)
    {η : ℝ≥0} (hη : 0 < η) {Λ₀ Λ₁ ε : ℝ} (hε : 0 < ε)
    (hA3 : S.toMinimaxProblem.AssumptionA3 (S.gradPhiGammaUpper JComp ε) η Λ₀ Λ₁)
    (hη_step : 8 * (AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / ε +
        Mh * AssumptionA1.LFMax LFcomp S.hn * ‖S.K‖) * Real.sqrt Λ₀ * (η : ℝ) ≤ 1)
    (hη_var : 32 * (AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / ε +
        Mh * AssumptionA1.LFMax LFcomp S.hn * ‖S.K‖) ^ 2 *
        (4 * Mh ^ 2 * ‖S.K‖ ^ 2 * sigmaJ ^ 2 + Λ₁) * (η : ℝ) ^ 2 ≤ ε ^ 2 / 2)
    {useOpt1 : Bool} {T : ℕ} (hT : 0 < T)
    (wSeq : Fin (T + 1) → Euc p) (hw0 : S.f (wSeq 0) ≠ ⊤)
    (hPhi0_top : S.toMinimaxProblem.Phi0 (wSeq 0) ≠ ⊤)
    (hT_lb : 8 * ((S.toMinimaxProblem.Psi0 (wSeq 0)).toReal - psi0Star + ε * Bphi0) ≤
        (T : ℝ) * (η : ℝ) * ε ^ 2)
    (trSeq : Fin T → Alg1EpochTrace p m n)
    (heSeq : ∀ t : Fin T,
      S.IsAlg1Epoch JComp ε η useOpt1 (wSeq t.castSucc) (trSeq t) ∧
        (trSeq t).wNext = wSeq t.succ) :
    let L_PhiEps := Mh * ‖S.K‖ * AssumptionA1.LFMax LFcomp S.hn +
      AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / ε
    ∃ tStar : Fin T,
      let wHat := wSeq tStar.castSucc
      let wBar := proximalOp S.f η (wHat - (η : ℝ) • S.gradPhiGammaUpper JComp ε wHat)
      let uBar := S.uStarGamma ε (S.FAvg wBar)
      ∃ (rw : Euc p) (ru : Euc q),
        (rw - MinimaxProblem.gradWAvg (fun i w _ ↦ (JComp i w).adjoint (S.K uBar)) wBar uBar) ∈
          TauCeti.subdifferential (innerₗ (Euc p)) S.f wBar ∧
        (ru - (-(S.K.adjoint (S.FAvg wBar)))) ∈
          TauCeti.subdifferential (innerₗ (Euc q)) S.h uBar ∧
        ‖rw‖ ≤ (1 + L_PhiEps * (η : ℝ)) * ε ∧
        ‖ru‖ ≤ ε * Db := by
  intro L_PhiEps
  have hpos : 0 < 0 + ε := by linarith
  have hconv := S.alg1_convergence_det hA1 hμh hMh hMh0 hε.le hpos hb_nonneg hb_bd hPsi0_lb
    hη hε hA3 (by simpa only [zero_add] using hη_step)
    (by simpa only [zero_add] using hη_var) hT wSeq hw0 hPhi0_top hT_lb trSeq heSeq
  obtain ⟨tStar, htStar⟩ := exists_epoch_gradMapping_le hT hε hconv fun _ ↦ norm_nonneg _
  have hLip : TauCeti.HasLipschitzGrad L_PhiEps (S.PhiGamma ε) (S.gradPhiGammaUpper JComp ε) := by
    simpa only [L_PhiEps, zero_add] using S.PhiGamma_hasLipschitzGrad hA1 hμh hMh hMh0 hε.le hpos
  exact ⟨tStar, S.isEpsKKTPoint_of_norm_gradMapping_le_NL hμh hε.le hpos
    hDb hLip hη htStar⟩

/-- Approximate-KKT complexity bound, strongly convex $h$ and randomized shuffling
(`co:app_KKT_for_nonconvex_linear_case`):
With $\mu_h > 0$, $\gamma = 0$, and independent uniform random permutations,
$\frac{1}{T}\sum_{t=0}^{T-1} \mathbb{E}[\|\mathcal{G}_\eta(\widetilde{w}_t)\|^2] \le
\varepsilon^2$ in $T = O(n^{-1/2}\varepsilon^{-3})$ epochs when $\Lambda_1 = O(1/n)$, and
the proximal iterates $(\overline{w}_t(\omega), \overline{u}_t(\omega))$ admit unsmoothed KKT
residual witnesses with $r_u = 0$ and
$\frac{1}{T}\sum_{t=0}^{T-1} \mathbb{E}[\|r_w(\omega, t)\|^2] \le
(1 + L_{\Phi_0}\eta)^2 \varepsilon^2$. -/
theorem alg1_kkt_complexity_stronglyConvex_rand
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {LFcomp MFcomp : Fin n → ℝ} {sigmaJ μh Mh psi0Star : ℝ}
    (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ)
    (hμh : IsStronglyConvexWith μh S.h)
    (hMh : ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) (hMh0 : 0 ≤ Mh)
    (_hμh_pos : 0 < μh)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ S.toMinimaxProblem.Psi0 z)
    {η : ℝ≥0} (hη : 0 < η) {Λ₀ Λ₁ ε : ℝ} (_hε : 0 < ε)
    (hA3 : S.toMinimaxProblem.AssumptionA3 (S.gradPhiGammaUpper JComp 0) η Λ₀ Λ₁)
    (hη_step : 8 * (AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / μh +
        Mh * AssumptionA1.LFMax LFcomp S.hn * ‖S.K‖) * Real.sqrt Λ₀ * (η : ℝ) ≤ 1)
    (hη_var : 32 * (AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / μh +
        Mh * AssumptionA1.LFMax LFcomp S.hn * ‖S.K‖) ^ 2 *
        (4 * Mh ^ 2 * ‖S.K‖ ^ 2 * sigmaJ ^ 2 / n + Λ₁) * (η : ℝ) ^ 2 ≤ ε ^ 2 / 2)
    {useOpt1 : Bool} {T : ℕ} (hT : 0 < T)
    (w0 : Euc p) (hw0 : S.f w0 ≠ ⊤)
    (hT_lb : 8 * ((S.toMinimaxProblem.Psi0 w0).toReal - psi0Star) ≤
        (T : ℝ) * (η : ℝ) * ε ^ 2)
    (stepEpoch : Euc p → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Alg1EpochTrace p m n)
    (hstepEpoch_piHat : ∀ w π πHat, (stepEpoch w π πHat).piHat = πHat)
    (hstepEpoch : ∀ w π πHat, S.IsAlg1Epoch JComp 0 η useOpt1 w (stepEpoch w π πHat)) :
    let ν := (Equiv.Perm.uniformMeasure (Fin n)).prod (Equiv.Perm.uniformMeasure (Fin n))
    let μT := Measure.pi (fun _ : Fin T ↦ ν)
    let L_Phi0 := Mh * ‖S.K‖ * AssumptionA1.LFMax LFcomp S.hn +
      AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / μh
    ((T : ℝ)⁻¹ * ∑ t : Fin T,
        ∫ ω, ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp 0) η
            (alg1Trajectory stepEpoch w0 ω t.castSucc)‖ ^ 2 ∂μT) ≤ ε ^ 2 ∧
    ∃ (wBar : (Fin T → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) → Fin T → Euc p)
      (uBar : (Fin T → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) → Fin T → Euc q)
      (rw : (Fin T → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) → Fin T → Euc p),
      (∀ ω t,
        wBar ω t = proximalOp S.f η (alg1Trajectory stepEpoch w0 ω t.castSucc -
          (η : ℝ) • S.gradPhiGammaUpper JComp 0 (alg1Trajectory stepEpoch w0 ω t.castSucc)) ∧
        uBar ω t = S.uStarGamma 0 (S.FAvg (wBar ω t)) ∧
        (rw ω t - MinimaxProblem.gradWAvg (fun i w _ ↦ (JComp i w).adjoint (S.K (uBar ω t)))
            (wBar ω t) (uBar ω t)) ∈ TauCeti.subdifferential (innerₗ (Euc p)) S.f (wBar ω t) ∧
        S.K.adjoint (S.FAvg (wBar ω t)) ∈ TauCeti.subdifferential (innerₗ (Euc q)) S.h (uBar ω t)) ∧
      ((T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ω, ‖rw ω t‖ ^ 2 ∂μT) ≤
        (1 + L_Phi0 * (η : ℝ)) ^ 2 * ε ^ 2 := by
  intro ν μT L_Phi0
  have hpos : 0 < μh + 0 := by linarith
  have hsteps := step_conditions_of_le_inv_eight_QGamma_sqrt_Lambda0 hA1.MFMax_nonneg
    hA1.LFMax_nonneg (norm_nonneg S.K) hMh0 hpos hA3.lambda0_ge_one (NNReal.coe_nonneg η)
    (by simpa only [add_zero] using hη_step)
  have hrand := S.alg1_convergence_rand_detail hA1 hμh hMh hMh0 le_rfl hpos hη hA3
    (fun _ hw ↦ S.PsiGamma_zero_real_ge_of_Psi0_lb hμh hpos hPsi0_lb hw)
    hT w0 hw0 stepEpoch hstepEpoch_piHat hstepEpoch hsteps.1
    (by simpa only [mul_assoc, mul_comm (‖S.K‖) (AssumptionA1.LFMax LFcomp S.hn)] using hsteps.2)
  have havg : ((T : ℝ)⁻¹ * ∑ t : Fin T,
        ∫ ω, ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp 0) η
            (alg1Trajectory stepEpoch w0 ω t.castSucc)‖ ^ 2 ∂μT) ≤ ε ^ 2 :=
    convergence_bound_le_eps_sq (γ := 0) (Bphi0 := 0) hA1.MFMax_nonneg hA1.LFMax_nonneg
      (norm_nonneg S.K) hMh0 hpos (Nat.cast_pos.mpr S.hn) hA3.lambda1_nonneg
      (Nat.cast_pos.mpr hT) (NNReal.coe_pos.mpr hη)
      (le_of_eq (S.Psi0_toReal_eq_PhiGamma_zero hμh hpos hw0))
      (by simpa only [zero_mul, add_zero] using hT_lb)
      (by simpa only [add_zero, mul_assoc,
        mul_comm (‖S.K‖) (AssumptionA1.LFMax LFcomp S.hn)] using hη_var)
      (by simpa only [zero_mul, sub_zero] using hrand)
  have hLip : TauCeti.HasLipschitzGrad L_Phi0 (S.PhiGamma 0) (S.gradPhiGammaUpper JComp 0) := by
    simpa only [L_Phi0, add_zero] using S.PhiGamma_hasLipschitzGrad hA1 hμh hMh hMh0 le_rfl hpos
  let wBar := fun ω (t : Fin T) ↦ proximalOp S.f η (alg1Trajectory stepEpoch w0 ω t.castSucc -
    (η : ℝ) • S.gradPhiGammaUpper JComp 0 (alg1Trajectory stepEpoch w0 ω t.castSucc))
  let uBar := fun ω (t : Fin T) ↦ S.uStarGamma 0 (S.FAvg (wBar ω t))
  have hpt := fun ω (t : Fin T) ↦
    S.stronglyConvex_kkt_pointwise hμh hpos hLip hη (alg1Trajectory stepEpoch w0 ω t.castSucc)
  let rw := fun ω (t : Fin T) ↦ (hpt ω t).choose
  have hrw_spec := fun ω (t : Fin T) ↦ (hpt ω t).choose_spec
  have hnorm_rw := avg_integral_sq_le_mul μT (fun ω t ↦ ⟨norm_nonneg _, (hrw_spec ω t).2.2⟩) havg
  exact ⟨havg, wBar, uBar, rw, fun ω t ↦ ⟨rfl, rfl, (hrw_spec ω t).1, (hrw_spec ω t).2.1⟩,
    hnorm_rw⟩

/-- Approximate-KKT complexity bound, merely convex $h$ and randomized shuffling
(`co:app_KKT_for_nonconvex_linear_case`):
With $\mu_h = 0$, $\gamma = \varepsilon$, $\|\nabla b(u)\| \le D_b$ on $\mathrm{dom}(h)$, and
independent uniform random permutations,
$\frac{1}{T}\sum_{t=0}^{T-1} \mathbb{E}[\|\mathcal{G}_\eta(\widetilde{w}_t)\|^2] \le
\varepsilon^2$ in $T = O(n^{-1/2}\varepsilon^{-4})$ epochs ($O(\sqrt{n}\varepsilon^{-4})$
evaluations) when $\Lambda_1 = O(1/n)$ under the repaired quadratic bound
$L_\Psi \le 4 Q_\gamma^2$ (see `README.md` `## Formalization Notes`, Note 4), and the proximal
iterates $(\overline{w}_t(\omega), \overline{u}_t(\omega))$ admit KKT residual witnesses
with $\|r_u(\omega, t)\| \le \varepsilon D_b$,
$\frac{1}{T}\sum_{t=0}^{T-1} \mathbb{E}[\|r_w(\omega, t)\|^2] \le
(1 + L_{\Phi_\varepsilon}\eta)^2 \varepsilon^2$, and
$\frac{1}{T}\sum_{t=0}^{T-1} \mathbb{E}[\|r_u(\omega, t)\|^2] \le (\varepsilon D_b)^2$. -/
theorem alg1_kkt_complexity_convex_rand
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {LFcomp MFcomp : Fin n → ℝ} {sigmaJ Mh Bphi0 psi0Star Db : ℝ}
    (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ)
    (hμh : IsStronglyConvexWith 0 S.h)
    (hMh : ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) (hMh0 : 0 ≤ Mh)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hb_nonneg : ∀ u : Euc q, S.h u ≠ ⊤ → 0 ≤ S.b u)
    (hb_bd : ∀ u : Euc q, S.h u ≠ ⊤ → S.b u ≤ Bphi0)
    (hDb : ∀ u : Euc q, S.h u ≠ ⊤ → ‖S.gradB u‖ ≤ Db)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ S.toMinimaxProblem.Psi0 z)
    {η : ℝ≥0} (hη : 0 < η) {Λ₀ Λ₁ ε : ℝ} (hε : 0 < ε)
    (hA3 : S.toMinimaxProblem.AssumptionA3 (S.gradPhiGammaUpper JComp ε) η Λ₀ Λ₁)
    (hη_step : 8 * (AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / ε +
        Mh * AssumptionA1.LFMax LFcomp S.hn * ‖S.K‖) * Real.sqrt Λ₀ * (η : ℝ) ≤ 1)
    (hη_var : 32 * (AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / ε +
        Mh * AssumptionA1.LFMax LFcomp S.hn * ‖S.K‖) ^ 2 *
        (4 * Mh ^ 2 * ‖S.K‖ ^ 2 * sigmaJ ^ 2 / n + Λ₁) * (η : ℝ) ^ 2 ≤ ε ^ 2 / 2)
    {useOpt1 : Bool} {T : ℕ} (hT : 0 < T)
    (w0 : Euc p) (hw0 : S.f w0 ≠ ⊤)
    (hPhi0_top : S.toMinimaxProblem.Phi0 w0 ≠ ⊤)
    (hT_lb : 8 * ((S.toMinimaxProblem.Psi0 w0).toReal - psi0Star + ε * Bphi0) ≤
        (T : ℝ) * (η : ℝ) * ε ^ 2)
    (stepEpoch : Euc p → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Alg1EpochTrace p m n)
    (hstepEpoch_piHat : ∀ w π πHat, (stepEpoch w π πHat).piHat = πHat)
    (hstepEpoch : ∀ w π πHat, S.IsAlg1Epoch JComp ε η useOpt1 w (stepEpoch w π πHat)) :
    let ν := (Equiv.Perm.uniformMeasure (Fin n)).prod (Equiv.Perm.uniformMeasure (Fin n))
    let μT := Measure.pi (fun _ : Fin T ↦ ν)
    let L_PhiEps := Mh * ‖S.K‖ * AssumptionA1.LFMax LFcomp S.hn +
      AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / ε
    ((T : ℝ)⁻¹ * ∑ t : Fin T,
        ∫ ω, ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp ε) η
            (alg1Trajectory stepEpoch w0 ω t.castSucc)‖ ^ 2 ∂μT) ≤ ε ^ 2 ∧
    ∃ (wBar : (Fin T → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) → Fin T → Euc p)
      (uBar : (Fin T → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) → Fin T → Euc q)
      (rw : (Fin T → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) → Fin T → Euc p)
      (ru : (Fin T → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) → Fin T → Euc q),
      (∀ ω t,
        wBar ω t = proximalOp S.f η (alg1Trajectory stepEpoch w0 ω t.castSucc -
          (η : ℝ) • S.gradPhiGammaUpper JComp ε (alg1Trajectory stepEpoch w0 ω t.castSucc)) ∧
        uBar ω t = S.uStarGamma ε (S.FAvg (wBar ω t)) ∧
        (rw ω t - MinimaxProblem.gradWAvg (fun i w _ ↦ (JComp i w).adjoint (S.K (uBar ω t)))
            (wBar ω t) (uBar ω t)) ∈ TauCeti.subdifferential (innerₗ (Euc p)) S.f (wBar ω t) ∧
        (ru ω t - (-(S.K.adjoint (S.FAvg (wBar ω t))))) ∈
          TauCeti.subdifferential (innerₗ (Euc q)) S.h (uBar ω t) ∧
        ‖ru ω t‖ ≤ ε * Db) ∧
      ((T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ω, ‖rw ω t‖ ^ 2 ∂μT) ≤
        (1 + L_PhiEps * (η : ℝ)) ^ 2 * ε ^ 2 ∧
      ((T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ω, ‖ru ω t‖ ^ 2 ∂μT) ≤ (ε * Db) ^ 2 := by
  intro ν μT L_PhiEps
  have hpos : 0 < 0 + ε := by linarith
  have havg : ((T : ℝ)⁻¹ * ∑ t : Fin T,
        ∫ ω, ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp ε) η
            (alg1Trajectory stepEpoch w0 ω t.castSucc)‖ ^ 2 ∂μT) ≤ ε ^ 2 :=
    S.alg1_convergence_rand hA1 hμh hMh hMh0 hε.le hpos hb_nonneg hb_bd hPsi0_lb
      hη hε hA3 (by simpa only [zero_add] using hη_step)
      (by simpa only [zero_add] using hη_var) hT w0 hw0 hPhi0_top hT_lb stepEpoch
      hstepEpoch_piHat hstepEpoch
  have hLip : TauCeti.HasLipschitzGrad L_PhiEps (S.PhiGamma ε) (S.gradPhiGammaUpper JComp ε) := by
    simpa only [L_PhiEps, zero_add] using S.PhiGamma_hasLipschitzGrad hA1 hμh hMh hMh0 hε.le hpos
  let wBar := fun ω (t : Fin T) ↦ proximalOp S.f η (alg1Trajectory stepEpoch w0 ω t.castSucc -
    (η : ℝ) • S.gradPhiGammaUpper JComp ε (alg1Trajectory stepEpoch w0 ω t.castSucc))
  let uBar := fun ω (t : Fin T) ↦ S.uStarGamma ε (S.FAvg (wBar ω t))
  have hpt := fun ω (t : Fin T) ↦
    S.isEpsKKTPoint_of_norm_gradMapping_le_NL hμh hε.le hpos hDb hLip hη
      (le_rfl : ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp ε) η
        (alg1Trajectory stepEpoch w0 ω t.castSucc)‖ ≤ _)
  let rw := fun ω (t : Fin T) ↦ (hpt ω t).choose
  let ru := fun ω (t : Fin T) ↦ (hpt ω t).choose_spec.choose
  have hspec := fun ω (t : Fin T) ↦ (hpt ω t).choose_spec.choose_spec
  have hnorm_rw := avg_integral_sq_le_mul μT (fun ω t ↦ ⟨norm_nonneg _, (hspec ω t).2.2.1⟩) havg
  have hnorm_ru := avg_integral_sq_le_const μT hT (fun ω t ↦ ⟨norm_nonneg _, (hspec ω t).2.2.2⟩)
  exact ⟨havg, wBar, uBar, rw, ru,
    fun ω t ↦ ⟨rfl, rfl, (hspec ω t).1, (hspec ω t).2.1, (hspec ω t).2.2.2⟩,
    hnorm_rw, hnorm_ru⟩

end NLSetup

end Papers.arxiv_2410_22297
