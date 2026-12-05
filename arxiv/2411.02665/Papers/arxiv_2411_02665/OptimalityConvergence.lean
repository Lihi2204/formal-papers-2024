module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeng Sun, Jorge Nocedal, "A Trust-Region
   Algorithm for Noisy Equality Constrained Optimization", arXiv:2411.02665 (v1),
   https://arxiv.org/abs/2411.02665. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02665.FeasibilityConvergence
public import Papers.arxiv_2411_02665.OptimalityBounds

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection

/-!
# Optimality Convergence and Final Result for the Noisy Byrd–Omojokun Method

Formalization of Sections 3.3–3.4 (`\label{gZ_diff_bd}`–Theorem 2) of `arXiv:2411.02665v1`
(`Noisy_BO.tex`): reduced-gradient noise perturbation bound (Lemma 11),
infinitely-often entry into Critical Region I of optimality (Proposition 3),
displacement bound outside Critical Region I of optimality (Lemma 12),
remaining in Critical Region II of optimality (Proposition 4), and the unified
four-part global convergence theorem (Final Result, Theorem 2).

## Main declarations

- **Optimality Region II thresholds**: `phiBarGZI`, `gradBarGZI`, `optErrorBar`, `optRegionIIBound`.
- **Lemma 11**: `reducedGrad_diff_le`.
- **Proposition 3**: `tangGrad_gt_of_not_mem_criticalRegionGZI`,
  `exists_ge_mem_criticalRegionGZI_of_mem_AcII`, `frequently_mem_criticalRegionGZI_of_mem_AcII`,
  `frequently_mem_criticalRegionGZI`, `frequently_mem_criticalRegionGZI_shiftObjective`.
- **Lemma 12**: `displacement_bound_optimality`.
- **Proposition 4**: `meritPhi_le_optRegionIIBound`,
  `remaining_criticalRegionGZII`.
- **Theorem 2 (Final Result)**: `final_convergence_feasibility`, `final_convergence_theorem`,
  `final_convergence_theorem_of_nonneg`.

## Source correspondence

- `Noisy_BO.tex` (`arXiv:2411.02665v1`): Lemma 11, Proposition 3, Lemma 12, Proposition 4, and
  Final Result (Theorem 2).

## Formalization Notes

- Proposition 3 uses `M_W` from Assumption 2 (written `L_W` in `\label{EgZI}`, `Noisy_BO.tex`
  L1804, and `\label{Wv_bd}`, L1818), explicit `HasBoundedGradIterates` (`‖g̃_k‖ ≤ M_g`), and
  bounds `‖c̃_k‖ ≤ E_{Ac}^{II} / σ_min` directly from `noisyAcNormSupII` and `vpred_k ≤ ‖c̃_k‖`,
  plus `BddAbove` hypotheses for `Ḡ_{Ac}^{II}` and `E_{Ac}^{II}` and `0 < M_W`, `ν_{-1} ≤ ν̄`.
- Proposition 4 repairs `P_{gZ}^{II}` (`excursionGZII`) with positive denominator `τ - 1` (in place
  of `1 - τ`), retains `(L_f + ν_{k''} L_c)`, bounds `‖D c(x_{k₁})‖ ≤ M_A + ε_A` instead of
  `E_{Ac}^{II}`, uses `criticalRegionGZII` (`φ(x, ν_{k''}) ≤ E_{gZ}^{II}`), and explicitly requires
  `k'' ≤ k₀` plus `BddAbove` for `φ̄_{gZ}^I` and `Ḡ_{gZ}^I`.
- Theorem 2 Part (iii) writes `E_{gZ}^I + ε_{gZ}` whereas `E_{gZ}^I` already includes `ε_{gZ}`.
-/

public section

open Filter InnerProductSpace Module

namespace Papers.arxiv_2411_02665

/-! ### 1. Optimality Region II Thresholds and Helpers -/

section RegionIIDefs

variable {E F K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Merit function upper bound `φ̄_{gZ}^I` on `C_{gZ}^I`
(`Noisy_BO.tex` `\label{phiIgZ}`, L1911). -/
noncomputable def phiBarGZI (P : NoisyEqualityProblem E F) (Z : E → (K →L[ℝ] E))
    (optBound nuSettled : ℝ) : ℝ :=
  sSup ((fun x ↦ meritPhi P x nuSettled) '' criticalRegionGZI P Z optBound)

theorem phiBarGZI_def (P : NoisyEqualityProblem E F) (Z : E → (K →L[ℝ] E))
    (optBound nuSettled : ℝ) :
    phiBarGZI P Z optBound nuSettled =
      sSup ((fun x ↦ meritPhi P x nuSettled) '' criticalRegionGZI P Z optBound) := by
  unfold phiBarGZI
  rfl

/-- Gradient norm upper bound `Ḡ_{gZ}^I` on `C_{gZ}^I` (`Noisy_BO.tex` L1913). -/
noncomputable def gradBarGZI (P : NoisyEqualityProblem E F) (Z : E → (K →L[ℝ] E))
    (optBound : ℝ) : ℝ :=
  sSup ((fun x ↦ ‖gradient P.f x‖) '' criticalRegionGZI P Z optBound)

theorem gradBarGZI_def (P : NoisyEqualityProblem E F) (Z : E → (K →L[ℝ] E)) (optBound : ℝ) :
    gradBarGZI P Z optBound =
      sSup ((fun x ↦ ‖gradient P.f x‖) '' criticalRegionGZI P Z optBound) := by
  unfold gradBarGZI
  rfl

/-- Settled merit noise bound `ε̄ = ε_f + ν̄ * ε_c` (`Noisy_BO.tex` `\label{defi1_h}`, L1573). -/
noncomputable def optErrorBar (C : ByrdOmojokunConstants) (nb : ℝ) : ℝ :=
  C.epsF + nb * C.epsC

theorem optErrorBar_def (C : ByrdOmojokunConstants) (nb : ℝ) :
    optErrorBar C nb = C.epsF + nb * C.epsC := by
  unfold optErrorBar
  rfl

lemma optErrorBar_nonneg (C : ByrdOmojokunConstants) {nb : ℝ} (hnb : 0 ≤ nb) :
    0 ≤ optErrorBar C nb := by
  rw [optErrorBar_def]
  exact add_nonneg C.epsF_nonneg (mul_nonneg hnb C.epsC_nonneg)

/-- Threshold `E_{gZ}^{II}` for Critical Region II of optimality
(Proposition 4, `Noisy_BO.tex` `\label{EgZII}`, L1947–1949). -/
noncomputable def optRegionIIBound (C : ByrdOmojokunConstants) (P : NoisyEqualityProblem E F)
    (Z : E → (K →L[ℝ] E)) (Lf MW Lc MA Mc Mg nu0 sigmaMin sigmaMax mu optBound
      nuSettled : ℝ) : ℝ :=
  phiBarGZI P Z optBound nuSettled +
    max (excursionGZII C Lf MW Lc MA Mc Mg nu0 sigmaMin sigmaMax mu nuSettled
          (gradBarGZI P Z optBound))
      (2 * optErrorBar C (nuBar C MW Mc Mg sigmaMin sigmaMax)) +
    2 * optErrorBar C (nuBar C MW Mc Mg sigmaMin sigmaMax)

theorem optRegionIIBound_def (C : ByrdOmojokunConstants) (P : NoisyEqualityProblem E F)
    (Z : E → (K →L[ℝ] E)) (Lf MW Lc MA Mc Mg nu0 sigmaMin sigmaMax mu optBound
      nuSettled : ℝ) :
    optRegionIIBound C P Z Lf MW Lc MA Mc Mg nu0 sigmaMin sigmaMax mu optBound nuSettled =
      phiBarGZI P Z optBound nuSettled +
        max (excursionGZII C Lf MW Lc MA Mc Mg nu0 sigmaMin sigmaMax mu nuSettled
              (gradBarGZI P Z optBound))
          (2 * optErrorBar C (nuBar C MW Mc Mg sigmaMin sigmaMax)) +
        2 * optErrorBar C (nuBar C MW Mc Mg sigmaMin sigmaMax) := by
  unfold optRegionIIBound
  rfl

end RegionIIDefs

/-! ### 2. Lemma 11: Reduced-Gradient Noise Perturbation Bound -/

section Lemma11

variable {E F K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- **Lemma 11 (`\label{gZ_diff_bd}`, `Noisy_BO.tex` L1784–1786)**: Under Assumptions 3 and 5,
for every `x ∈ C_{Ac}^{II}(k')` (provided `Ḡ_{Ac}^{II}(k')` is bounded above),
`‖Z(x)^* ∇ f(x) - Z̃(x)^* g̃(x)‖ ≤ ε_{gZ} = ε_g + ε_Z * Ḡ_{Ac}^{II}(k') + ε_g * ε_Z`. -/
theorem reducedGrad_diff_le {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {Z ZTilde : E → (K →L[ℝ] E)} {Lf MW Lc MA Mc nu0 nuAnchor mu epsZ : ℝ}
    (hNoise : HasBoundedNoise C P) (hZ : HasNullSpaceBasisBound P Z ZTilde epsZ)
    (hbdd_gradII : BddAbove ((fun x ↦ ‖gradient P.f x‖) ''
      criticalRegionAcII C P Lf MW Lc MA Mc nu0 nuAnchor mu))
    {x : E} (hx : x ∈ criticalRegionAcII C P Lf MW Lc MA Mc nu0 nuAnchor mu) :
    ‖(Z x).adjoint (gradient P.f x) - (ZTilde x).adjoint (P.gTilde x)‖ ≤
      reducedGradNoiseBound C (gradBarAcII C P Lf MW Lc MA Mc nu0 nuAnchor mu) epsZ := by
  set Zk := Z x; set ZT := ZTilde x; set g := gradient P.f x; set dg := P.deltaG x
  set dZ := ZT - Zk
  have hgT : P.gTilde x = g + dg := by dsimp only [dg]; rw [P.deltaG_apply]; abel
  have hZT : ZT = Zk + dZ := by dsimp only [dZ]; abel
  have hsub_adj : ZT.adjoint (P.gTilde x) - Zk.adjoint g =
      Zk.adjoint dg + dZ.adjoint g + dZ.adjoint dg := by
    rw [hZT, hgT, map_add, map_add]
    simp only [add_apply]
    abel
  have h1 : ‖Zk.adjoint dg‖ ≤ C.epsG := by
    have hnorm : ‖Zk.adjoint‖ = ‖Zk‖ :=
      (ContinuousLinearMap.adjoint : (K →L[ℝ] E) ≃ₗᵢ⋆[ℝ] (E →L[ℝ] K)).norm_map Zk
    have hmul : ‖Zk‖ * ‖dg‖ ≤ 1 * C.epsG :=
      mul_le_mul (hZ.Z_norm_le_one x) (hNoise.deltaG_bound x) (norm_nonneg dg) zero_le_one
    exact (Zk.adjoint.le_opNorm dg).trans (by rw [hnorm]; linarith only [hmul])
  have hdZ_le : ‖dZ‖ ≤ epsZ := hZ.deltaZ_bound x
  have hdZ_adj : ‖dZ.adjoint‖ = ‖dZ‖ :=
    (ContinuousLinearMap.adjoint : (K →L[ℝ] E) ≃ₗᵢ⋆[ℝ] (E →L[ℝ] K)).norm_map dZ
  have hg_le : ‖g‖ ≤ gradBarAcII C P Lf MW Lc MA Mc nu0 nuAnchor mu := by
    rw [gradBarAcII_def]; exact le_csSup hbdd_gradII ⟨x, hx, rfl⟩
  have h2 : ‖dZ.adjoint g‖ ≤ epsZ * gradBarAcII C P Lf MW Lc MA Mc nu0 nuAnchor mu :=
    (dZ.adjoint.le_opNorm g).trans (by
      rw [hdZ_adj]; exact mul_le_mul hdZ_le hg_le (norm_nonneg g) hZ.epsZ_nonneg)
  have h3 : ‖dZ.adjoint dg‖ ≤ C.epsG * epsZ :=
    (dZ.adjoint.le_opNorm dg).trans (by
      rw [hdZ_adj, mul_comm C.epsG epsZ]
      exact mul_le_mul hdZ_le (hNoise.deltaG_bound x) (norm_nonneg dg) hZ.epsZ_nonneg)
  rw [norm_sub_rev, hsub_adj, reducedGradNoiseBound_def]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by
    linarith only [h1, h2, h3])

end Lemma11

/-! ### 3. Proposition 3: Finite-Time Entry to Critical Region I of Optimality -/

section Proposition3

variable {E F K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Outside `C_{gZ}^I`, whenever `x_k ∈ C_{Ac}^{II}(k')`, the tangential reduced gradient satisfies
`‖Z̃_k^* (g̃_k + W̃_k v_k)‖ > E_h + γ̄`. -/
theorem tangGrad_gt_of_not_mem_criticalRegionGZI {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E} {Z ZTilde : E → (K →L[ℝ] E)}
    {Lf Lc MA MW Mc Mg fMin sigmaMin sigmaMax epsZ mu nuAnchor : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hNoise : HasBoundedNoise C P) (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (hZ : HasNullSpaceBasisBound P Z ZTilde epsZ)
    (hbdd_gradII : BddAbove ((fun x ↦ ‖gradient P.f x‖) ''
      criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu))
    (hbdd_acII : BddAbove ((fun x ↦ ‖(P.ATilde x).adjoint (P.cTilde x)‖) ''
      criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu))
    {k : ℕ} (hx_Ac2 : it.x k ∈ criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
    (hx_not : it.x k ∉ criticalRegionGZI P Z (optRegionIBound C Lf MW Lc Mc Mg (it.nu 0)
      sigmaMin sigmaMax mu
      (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
      (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu) epsZ)) :
    tangErrorLevel C MW Mc Mg (it.nu 0) sigmaMin sigmaMax +
        tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu <
      ‖(ZTilde (it.x k)).adjoint (P.gTilde (it.x k) + it.W k (it.v k))‖ := by
  set eAc2 := noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu
  set gBar2 := gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu
  set eGZ := reducedGradNoiseBound C gBar2 epsZ
  set optB := optRegionIBound C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu eAc2 gBar2 epsZ
  rw [mem_criticalRegionGZI_iff, not_le] at hx_not
  have hdiff := reducedGrad_diff_le hNoise hZ hbdd_gradII hx_Ac2
  have hgZ_gt : optB - eGZ < ‖(ZTilde (it.x k)).adjoint (P.gTilde (it.x k))‖ := by
    have htri := norm_sub_norm_le ((Z (it.x k)).adjoint (gradient P.f (it.x k)))
      ((ZTilde (it.x k)).adjoint (P.gTilde (it.x k)))
    linarith only [hx_not, hdiff, htri]
  have hac_le : ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ ≤ eAc2 := by
    dsimp only [eAc2]; rw [noisyAcNormSupII_def]
    exact le_csSup hbdd_acII ⟨it.x k, hx_Ac2, rfl⟩
  have hcT_le : ‖P.cTilde (it.x k)‖ ≤ eAc2 / sigmaMin :=
    (le_div_iff₀' hFull.sigmaMin_pos).mpr
      ((sigmaMin_mul_norm_le_norm_adjoint hFull k (P.cTilde (it.x k))).trans hac_le)
  have hvp_le : vpred P (it.x k) (it.p k) ≤ ‖P.cTilde (it.x k)‖ := by
    rw [vpred_apply]; linarith only [norm_nonneg (P.ATilde (it.x k) (it.p k) + P.cTilde (it.x k))]
  have hv_le : ‖it.v k‖ ≤ normalStepBound sigmaMin sigmaMax * (eAc2 / sigmaMin) :=
    (norm_v_le_normalStepBound_mul_vpred hRun hFull k).trans
      (mul_le_mul_of_nonneg_left (hvp_le.trans hcT_le)
        (normalStepBound_pos hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax).le)
  have hWv_le : ‖(ZTilde (it.x k)).adjoint (it.W k (it.v k))‖ ≤
      normalStepBound sigmaMin sigmaMax * MW * eAc2 / sigmaMin := by
    have hZ_adj : ‖(ZTilde (it.x k)).adjoint‖ ≤ 1 := by
      rw [(ContinuousLinearMap.adjoint : (K →L[ℝ] E) ≃ₗᵢ⋆[ℝ] (E →L[ℝ] K)).norm_map]
      exact hZ.ZTilde_norm_le_one (it.x k)
    have hW_le : ‖it.W k (it.v k)‖ ≤ MW * (normalStepBound sigmaMin sigmaMax * (eAc2 / sigmaMin)) :=
      ((it.W k).le_opNorm (it.v k)).trans (mul_le_mul (hBdd.W_bound k) hv_le (norm_nonneg _)
        hBdd.MW_nonneg)
    calc ‖(ZTilde (it.x k)).adjoint (it.W k (it.v k))‖
        ≤ ‖(ZTilde (it.x k)).adjoint‖ * ‖it.W k (it.v k)‖ :=
          (ZTilde (it.x k)).adjoint.le_opNorm _
      _ ≤ 1 * (MW * (normalStepBound sigmaMin sigmaMax * (eAc2 / sigmaMin))) :=
          mul_le_mul hZ_adj hW_le (norm_nonneg _) zero_le_one
      _ = normalStepBound sigmaMin sigmaMax * MW * eAc2 / sigmaMin := by ring
  have hsum_tri : ‖(ZTilde (it.x k)).adjoint (P.gTilde (it.x k))‖ -
      ‖(ZTilde (it.x k)).adjoint (it.W k (it.v k))‖ ≤
      ‖(ZTilde (it.x k)).adjoint (P.gTilde (it.x k) + it.W k (it.v k))‖ := by
    rw [map_add]
    have htri := norm_sub_le ((ZTilde (it.x k)).adjoint (P.gTilde (it.x k)) +
        (ZTilde (it.x k)).adjoint (it.W k (it.v k))) ((ZTilde (it.x k)).adjoint (it.W k (it.v k)))
    rw [add_sub_cancel_right] at htri
    linarith only [htri]
  have hopt_eq : optB = tangErrorLevel C MW Mc Mg (it.nu 0) sigmaMin sigmaMax +
      normalStepBound sigmaMin sigmaMax * MW * eAc2 / sigmaMin + eGZ +
      tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu :=
    optRegionIBound_def C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu eAc2 gBar2 epsZ
  linarith only [hgZ_gt, hWv_le, hsum_tri, hopt_eq]

/-- **Proposition 3 (`\label{prop3}`, Finite-Time Entry from `C_{Ac}^{II}(k')`)**:
Under Assumptions 1–5 and `HasBoundedGradIterates` (`0 < MW`, `C.nuInit ≤ ν̄`, `μ > 0`), once
`{x_k}` remains in `C_{Ac}^{II}(k')` for `k ≥ k₀`, for every `K : ℕ` there exists `k ≥ K` with
`x_k ∈ C_{gZ}^I`. -/
theorem exists_ge_mem_criticalRegionGZI_of_mem_AcII {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E} {Z ZTilde : E → (K →L[ℝ] E)}
    {Lf Lc MA MW Mc Mg fMin sigmaMin sigmaMax epsZ mu nuAnchor : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg) (hNoise : HasBoundedNoise C P)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (hZ : HasNullSpaceBasisBound P Z ZTilde epsZ) (hMW_pos : 0 < MW) (hmu : 0 < mu)
    (hInit : C.nuInit ≤ nuBar C MW Mc Mg sigmaMin sigmaMax) {k0 : ℕ}
    (hAc2 : ∀ k ≥ k0, it.x k ∈ criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
    (hbdd_gradII : BddAbove ((fun x ↦ ‖gradient P.f x‖) ''
      criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu))
    (hbdd_acII : BddAbove ((fun x ↦ ‖(P.ATilde x).adjoint (P.cTilde x)‖) ''
      criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)) (K : ℕ) :
    ∃ k ≥ K, it.x k ∈ criticalRegionGZI P Z (optRegionIBound C Lf MW Lc Mc Mg (it.nu 0)
      sigmaMin sigmaMax mu
      (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
      (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu) epsZ) := by
  by_contra! hnot
  obtain ⟨k'', hk''⟩ := exists_settling_iterate hRun hBdd hGrad hFull
  set K0 := max (max K k0) k''
  set gbar := tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
  set dhat := tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax gbar
  set eh := tangErrorLevel C MW Mc Mg (it.nu 0) sigmaMin sigmaMax
  set th := tangTheta C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax
  have hgbar_pos := tangGammaBar_pos C (Lc := Lc) hSmooth.Lf_nonneg hMW_pos hBdd.Mc_nonneg
    hGrad.Mg_nonneg (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax hmu
  have hdhat_pos := tangDeltaHat_pos C (Lc := Lc) hSmooth.Lf_nonneg hMW_pos hBdd.Mc_nonneg
    hGrad.Mg_nonneg (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax hgbar_pos
  have hth_pos := tangTheta_pos C (Lf := Lf) (Lc := Lc) hSmooth.Lf_nonneg hMW_pos hBdd.Mc_nonneg
    hGrad.Mg_nonneg (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax
  have hgrad_k : ∀ k ≥ K0, eh + gbar <
      ‖(ZTilde (it.x k)).adjoint (P.gTilde (it.x k) + it.W k (it.v k))‖ := fun k hk ↦
    tangGrad_gt_of_not_mem_criticalRegionGZI hRun hBdd hNoise hFull hZ hbdd_gradII hbdd_acII
      (hAc2 k ((le_max_right K k0).trans ((le_max_left _ k'').trans hk)))
      (hnot k ((le_max_left K k0).trans ((le_max_left _ k'').trans hk)))
  obtain ⟨KHat, hKHat_ge, hdel_lb⟩ := trustRegion_lower_bound_tangential hRun hSmooth hBdd hGrad
    hNoise hFull hZ.toHasNoisyNullSpaceBasis hMW_pos hInit hgbar_pos K0 hgrad_k
  set drop := th * mu ^ 2 + mu * Real.sqrt (th ^ 2 * eh ^ 2 +
    8 * th * (C.epsF + it.nu k'' * C.epsC))
  have hdrop_pos : 0 < drop := by
    have hnu_nn := (hRun.nu_pos k'').le; have := C.epsF_nonneg; have := C.epsC_nonneg
    dsimp only [drop]; positivity
  have hacc_drop : ∀ k ≥ KHat,
      C.pi0 < relaxedRatio C P (it.W k) (it.x k) (it.p k) (it.nu k) →
      noisyMeritPhi P (it.x (k + 1)) (it.nu (k + 1)) ≤
        noisyMeritPhi P (it.x k) (it.nu k) - drop := fun k hk hacc ↦ by
    have hk_ge_k'' : k'' ≤ k := (le_max_right _ k'').trans (hKHat_ge.trans hk)
    have hnu_succ : it.nu (k + 1) = it.nu k :=
      (hk'' (k + 1) (hk_ge_k''.trans (Nat.le_succ k))).trans (hk'' k hk_ge_k'').symm
    have hred := noisy_merit_reduction_tangential hRun hSmooth hBdd hGrad hFull
      hZ.toHasNoisyNullSpaceBasis hMW_pos hmu hInit hk_ge_k'' hk''
      (hgrad_k k (hKHat_ge.trans hk)) (hdel_lb k hk).le hacc
    rw [hnu_succ]; linarith only [hred]
  have hstep_dec : ∀ k ≥ KHat, noisyMeritPhi P (it.x (k + 1)) (it.nu (k + 1)) ≤
      noisyMeritPhi P (it.x k) (it.nu k) := fun k hk ↦ by
    rcases hRun.step_update k with ⟨hacc, _, _⟩ | ⟨_, hx, _⟩
    · linarith only [hacc_drop k hk hacc, hdrop_pos]
    · have hk_ge_k'' : k'' ≤ k := (le_max_right _ k'').trans (hKHat_ge.trans hk)
      have hnu_succ : it.nu (k + 1) = it.nu k :=
        (hk'' (k + 1) (hk_ge_k''.trans (Nat.le_succ k))).trans (hk'' k hk_ge_k'').symm
      rw [hx, hnu_succ]
  have hle_of_le : ∀ {a b : ℕ}, KHat ≤ a → a ≤ b →
      noisyMeritPhi P (it.x b) (it.nu b) ≤ noisyMeritPhi P (it.x a) (it.nu a) := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (hstep_dec m (ha.trans hm)).trans ih
  have hiter : ∀ n : ℕ, ∃ M ≥ KHat, noisyMeritPhi P (it.x M) (it.nu M) ≤
      noisyMeritPhi P (it.x KHat) (it.nu KHat) - (n : ℝ) * drop := fun n ↦ by
    induction n with
    | zero => exact ⟨KHat, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨M, hM_ge, hM_le⟩ := ih
      obtain ⟨k, hk_ge, hacc⟩ := not_all_rejected_of_delta_lower_bound hRun
        (div_pos hdhat_pos C.tau_pos) (fun j hj ↦ (hdel_lb j hj).le) M hM_ge
      refine ⟨k + 1, hM_ge.trans (hk_ge.trans (Nat.le_succ k)), ?_⟩
      push_cast
      linarith only [hacc_drop k (hM_ge.trans hk_ge) hacc, hle_of_le hM_ge hk_ge, hM_le]
  obtain ⟨n, hn⟩ :=
    exists_nat_gt ((noisyMeritPhi P (it.x KHat) (it.nu KHat) - fMin) / drop)
  obtain ⟨M, _, hM_le⟩ := hiter n
  have hM_lb : fMin ≤ noisyMeritPhi P (it.x M) (it.nu M) := by
    rw [noisyMeritPhi_apply]
    have hcn : 0 ≤ it.nu M * ‖P.cTilde (it.x M)‖ :=
      mul_nonneg (hRun.nu_pos M).le (norm_nonneg (P.cTilde (it.x M)))
    linarith only [hBdd.f_bddBelow M, hcn]
  linarith only [(div_lt_iff₀ hdrop_pos).mp hn, hM_le, hM_lb]

/-- **Proposition 3 (`\label{prop3}`, Infinitely-Often Entry from `C_{Ac}^{II}(k')`)**:
Under the hypotheses of `exists_ge_mem_criticalRegionGZI_of_mem_AcII`, the iterates `{x_k}` visit
`C_{gZ}^I` infinitely often. -/
theorem frequently_mem_criticalRegionGZI_of_mem_AcII {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E} {Z ZTilde : E → (K →L[ℝ] E)}
    {Lf Lc MA MW Mc Mg fMin sigmaMin sigmaMax epsZ mu nuAnchor : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg) (hNoise : HasBoundedNoise C P)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (hZ : HasNullSpaceBasisBound P Z ZTilde epsZ) (hMW_pos : 0 < MW) (hmu : 0 < mu)
    (hInit : C.nuInit ≤ nuBar C MW Mc Mg sigmaMin sigmaMax) {k0 : ℕ}
    (hAc2 : ∀ k ≥ k0, it.x k ∈ criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
    (hbdd_gradII : BddAbove ((fun x ↦ ‖gradient P.f x‖) ''
      criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu))
    (hbdd_acII : BddAbove ((fun x ↦ ‖(P.ATilde x).adjoint (P.cTilde x)‖) ''
      criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)) :
    Filter.Frequently (fun k ↦ it.x k ∈ criticalRegionGZI P Z (optRegionIBound C Lf MW Lc Mc Mg
      (it.nu 0) sigmaMin sigmaMax mu
      (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
      (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu) epsZ)) Filter.atTop :=
  frequently_atTop.mpr
    (exists_ge_mem_criticalRegionGZI_of_mem_AcII hRun hSmooth hBdd hGrad hNoise hFull hZ hMW_pos
      hmu hInit hAc2 hbdd_gradII hbdd_acII)

/-- **Proposition 3 (`\label{prop3}`, End-to-End via Proposition 2 when `f, f̃ ≥ 0`)**:
Under Assumptions 1–5 and `HasBoundedGradIterates` (`0 < MW`, `C.nuInit ≤ ν̄`, `μ > 0`), once
`x_{k₀} ∈ C_{Ac}^I(k')` for some `k₀ ≥ k'` (with `f(x_k), f̃(x_k) ≥ 0` for `k ≥ k'` and
`BddAbove` hypotheses), `{x_k}` visits `C_{gZ}^I` infinitely often. -/
theorem frequently_mem_criticalRegionGZI {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E} {Z ZTilde : E → (K →L[ℝ] E)}
    {Lf Lc MA MW Mc Mg fMin sigmaMin sigmaMax epsZ mu : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg) (hNoise : HasBoundedNoise C P)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (hZ : HasNullSpaceBasisBound P Z ZTilde epsZ) (hMW_pos : 0 < MW) (hmu : 0 < mu)
    (hInit : C.nuInit ≤ nuBar C MW Mc Mg sigmaMin sigmaMax) {k' k0 : ℕ} (hk0 : k' ≤ k0)
    (hx0 : it.x k0 ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
    (hf_nn : ∀ k ≥ k', 0 ≤ P.f (it.x k))
    (hfTilde_nn : ∀ k ≥ k', 0 ≤ P.fTilde (it.x k))
    (hbdd_phi : BddAbove {r | ∃ x ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu,
      ∃ nu ≥ it.nu k', r = rescaledMeritPhi P x nu})
    (hbdd_gradI : BddAbove ((fun x ↦ ‖gradient P.f x‖) ''
      criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu))
    (hbdd_gradII : BddAbove ((fun x ↦ ‖gradient P.f x‖) ''
      criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu))
    (hbdd_acII : BddAbove ((fun x ↦ ‖(P.ATilde x).adjoint (P.cTilde x)‖) ''
      criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)) :
    Filter.Frequently (fun k ↦ it.x k ∈ criticalRegionGZI P Z (optRegionIBound C Lf MW Lc Mc Mg
      (it.nu 0) sigmaMin sigmaMax mu
      (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
      (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) epsZ)) Filter.atTop :=
  frequently_mem_criticalRegionGZI_of_mem_AcII hRun hSmooth hBdd hGrad hNoise hFull hZ hMW_pos hmu
    hInit
    (remaining_criticalRegionAcII hRun hSmooth hBdd hNoise hmu hk0 hx0 hf_nn hfTilde_nn hbdd_phi
      hbdd_gradI)
    hbdd_gradII hbdd_acII

omit [FiniteDimensional ℝ F] in
private lemma gradient_shiftObjective_eq (P : NoisyEqualityProblem E F) (c₀ : ℝ) (x : E) :
    gradient (shiftObjective P c₀).f x = gradient P.f x := by
  rw [show (shiftObjective P c₀).f = fun z ↦ P.f z + c₀ from funext (shiftObjective_f P c₀)]
  simp [gradient]

omit [FiniteDimensional ℝ F] in
private lemma criticalRegionGZI_shiftObjective (P : NoisyEqualityProblem E F)
    (Z : E → (K →L[ℝ] E)) (bound c₀ : ℝ) :
    criticalRegionGZI (shiftObjective P c₀) Z bound = criticalRegionGZI P Z bound := by
  ext x
  simp only [mem_criticalRegionGZI_iff, gradient_shiftObjective_eq]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma hasBoundedGradIterates_shiftObjective {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} {Mg : ℝ}
    (hGrad : HasBoundedGradIterates P it Mg) (c₀ : ℝ) :
    HasBoundedGradIterates (shiftObjective P c₀) it Mg where
  Mg_nonneg := hGrad.Mg_nonneg
  g_bound k := by rw [shiftObjective_gTilde]; exact hGrad.g_bound k

private lemma hasFullRankJacobian_shiftObjective {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} {sigmaMin sigmaMax : ℝ}
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax) (c₀ : ℝ) :
    HasFullRankJacobian (shiftObjective P c₀) it sigmaMin sigmaMax where
  sigmaMin_pos := hFull.sigmaMin_pos
  sigmaMin_le_sigmaMax := hFull.sigmaMin_le_sigmaMax
  singularValues_ge k i hi := by rw [shiftObjective_ATilde]; exact hFull.singularValues_ge k i hi
  norm_le k := by rw [shiftObjective_ATilde]; exact hFull.norm_le k

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompleteSpace K] in
private lemma hasNullSpaceBasisBound_shiftObjective {P : NoisyEqualityProblem E F}
    {Z ZTilde : E → (K →L[ℝ] E)} {epsZ : ℝ}
    (hZ : HasNullSpaceBasisBound P Z ZTilde epsZ) (c₀ : ℝ) :
    HasNullSpaceBasisBound (shiftObjective P c₀) Z ZTilde epsZ where
  epsZ_nonneg := hZ.epsZ_nonneg
  Z_isometry := hZ.Z_isometry
  ZTilde_isometry := hZ.ZTilde_isometry
  Z_range x := by
    rw [show (shiftObjective P c₀).c = P.c from funext (shiftObjective_c P c₀)]
    exact hZ.Z_range x
  ZTilde_range x := by rw [shiftObjective_ATilde]; exact hZ.ZTilde_range x
  deltaZ_bound := hZ.deltaZ_bound

/-- **Proposition 3 (Shifted Objective Form)**: removes explicit `0 ≤ f, f̃` hypotheses by applying
Proposition 2 on `shiftObjective P (C.epsF - fMin)` while leaving `C_{gZ}^I` on `P` unchanged. -/
theorem frequently_mem_criticalRegionGZI_shiftObjective {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E} {Z ZTilde : E → (K →L[ℝ] E)}
    {Lf Lc MA MW Mc Mg fMin sigmaMin sigmaMax epsZ mu : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg) (hNoise : HasBoundedNoise C P)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (hZ : HasNullSpaceBasisBound P Z ZTilde epsZ) (hMW_pos : 0 < MW) (hmu : 0 < mu)
    (hInit : C.nuInit ≤ nuBar C MW Mc Mg sigmaMin sigmaMax) {k' k0 : ℕ} (hk0 : k' ≤ k0)
    (hx0 : it.x k0 ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
    (hbdd_phi : BddAbove
      {r | ∃ x ∈ criticalRegionAcI C (shiftObjective P (C.epsF - fMin))
          Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu,
        ∃ nu ≥ it.nu k', r = rescaledMeritPhi (shiftObjective P (C.epsF - fMin)) x nu})
    (hbdd_gradI : BddAbove
      ((fun x ↦ ‖gradient (shiftObjective P (C.epsF - fMin)).f x‖) ''
        criticalRegionAcI C (shiftObjective P (C.epsF - fMin))
          Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu))
    (hbdd_gradII : BddAbove
      ((fun x ↦ ‖gradient (shiftObjective P (C.epsF - fMin)).f x‖) ''
        criticalRegionAcII C (shiftObjective P (C.epsF - fMin))
          Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu))
    (hbdd_acII : BddAbove
      ((fun x ↦ ‖((shiftObjective P (C.epsF - fMin)).ATilde x).adjoint
          ((shiftObjective P (C.epsF - fMin)).cTilde x)‖) ''
        criticalRegionAcII C (shiftObjective P (C.epsF - fMin))
          Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)) :
    Filter.Frequently (fun k ↦ it.x k ∈ criticalRegionGZI P Z (optRegionIBound C Lf MW Lc Mc Mg
      (it.nu 0) sigmaMin sigmaMax mu
      (noisyAcNormSupII C (shiftObjective P (C.epsF - fMin))
        Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
      (gradBarAcII C (shiftObjective P (C.epsF - fMin))
        Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) epsZ)) Filter.atTop := by
  set c0 := C.epsF - fMin; set P' := shiftObjective P c0
  have hAc2' := remaining_criticalRegionAcII_shiftObjective hRun hSmooth hBdd hNoise hmu hk0 hx0
    hbdd_phi hbdd_gradI
  have hfreq := frequently_mem_criticalRegionGZI_of_mem_AcII
    (isByrdOmojokunRun_shiftObjective c0 hRun) (hasSmoothProblem_shiftObjective hSmooth c0)
    (hasBoundedIterates_shiftObjective hBdd c0) (hasBoundedGradIterates_shiftObjective hGrad c0)
    (hasBoundedNoise_shiftObjective hNoise c0) (hasFullRankJacobian_shiftObjective hFull c0)
    (hasNullSpaceBasisBound_shiftObjective hZ c0) hMW_pos hmu hInit hAc2' hbdd_gradII hbdd_acII
  simpa only [criticalRegionGZI_shiftObjective] using hfreq

end Proposition3

/-! ### 4. Lemma 12: Displacement Bound Outside Critical Region I of Optimality -/

section Lemma12

variable {E F K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- **Lemma 12 (`\label{disp_h}`, Displacement Bound Outside `C_{gZ}^I`)**:
Under Assumptions 1–5 and `HasBoundedGradIterates` (`0 < MW`, `C.nuInit ≤ ν̄`, `μ > 0`), if
`x_{k₁} ∈ C_{gZ}^I`, `x_{k₁+1} ∉ C_{gZ}^I`, `Δ_{k₁} < Δ̂(γ̄)`, and subsequent iterates stay in
`C_{Ac}^{II}(k')`, then there exists a minimal iterate `k₂ ≥ k₁ + 1` with `Δ_{k₂} ≥ Δ̂(γ̄)` or
`x_{k₂} ∈ C_{gZ}^I`, and for `k₁ ≤ k ≤ k₂`, `‖x_k - x_{k₁}‖ ≤ (τ / (τ - 1)) * Δ̂(γ̄)`. -/
theorem displacement_bound_optimality {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E} {Z ZTilde : E → (K →L[ℝ] E)}
    {Lf Lc MA MW Mc Mg fMin sigmaMin sigmaMax epsZ mu nuAnchor : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg) (hNoise : HasBoundedNoise C P)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (hZ : HasNullSpaceBasisBound P Z ZTilde epsZ) (hMW_pos : 0 < MW) (hmu : 0 < mu)
    (hInit : C.nuInit ≤ nuBar C MW Mc Mg sigmaMin sigmaMax)
    (hbdd_gradII : BddAbove ((fun x ↦ ‖gradient P.f x‖) ''
      criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu))
    (hbdd_acII : BddAbove ((fun x ↦ ‖(P.ATilde x).adjoint (P.cTilde x)‖) ''
      criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu))
    {k1 : ℕ} (hAc2 : ∀ j ≥ k1 + 1, it.x j ∈ criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0)
      nuAnchor mu)
    (hx1 : it.x k1 ∈ criticalRegionGZI P Z (optRegionIBound C Lf MW Lc Mc Mg (it.nu 0)
      sigmaMin sigmaMax mu
      (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
      (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu) epsZ))
    (hx1_succ : it.x (k1 + 1) ∉ criticalRegionGZI P Z (optRegionIBound C Lf MW Lc Mc Mg
      (it.nu 0) sigmaMin sigmaMax mu
      (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
      (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu) epsZ))
    (hdel1 : it.delta k1 < tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax
      (tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu)) :
    ∃ k2 ≥ k1 + 1,
      (tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax
          (tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu) ≤ it.delta k2 ∨
        it.x k2 ∈ criticalRegionGZI P Z (optRegionIBound C Lf MW Lc Mc Mg (it.nu 0)
          sigmaMin sigmaMax mu
          (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
          (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu) epsZ)) ∧
      (∀ j, k1 + 1 ≤ j → j < k2 →
        it.delta j < tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax
          (tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu) ∧
        it.x j ∉ criticalRegionGZI P Z (optRegionIBound C Lf MW Lc Mc Mg (it.nu 0)
          sigmaMin sigmaMax mu
          (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
          (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu) epsZ)) ∧
      ∀ k, k1 ≤ k → k ≤ k2 →
        ‖it.x k - it.x k1‖ ≤ (C.tau / (C.tau - 1)) *
          tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax
            (tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu) := by
  classical
  set gbar := tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
  set dhat := tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax gbar
  set optB := optRegionIBound C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
    (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
    (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu) epsZ
  set C1 := criticalRegionGZI P Z optB
  have hgbar_pos := tangGammaBar_pos C (Lc := Lc) hSmooth.Lf_nonneg hMW_pos hBdd.Mc_nonneg
    hGrad.Mg_nonneg (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax hmu
  have hex : ∃ m : ℕ, dhat ≤ it.delta (k1 + 1 + m) ∨ it.x (k1 + 1 + m) ∈ C1 := by
    by_contra! hnot
    have hpow : ∀ m : ℕ, it.delta (k1 + 1 + m) = C.tau ^ m * it.delta (k1 + 1) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hgrad_m := tangGrad_gt_of_not_mem_criticalRegionGZI hRun hBdd hNoise hFull hZ
          hbdd_gradII hbdd_acII (hAc2 (k1 + 1 + m) (by omega)) (hnot m).2
        have hinc := (trustRegion_increase_tangential hRun hSmooth hBdd hGrad hNoise hFull
          hZ.toHasNoisyNullSpaceBasis hMW_pos (k1 + 1 + m)
          (nu_le_nuBar hRun hBdd hGrad hFull hInit (k1 + 1 + m)) hgbar_pos
          hgrad_m (hnot m).1.le).2.2
        rw [← add_assoc, hinc, ih, pow_succ]; ring
    obtain ⟨m, hm⟩ := (tendsto_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt C.tau_gt_one).atTop_mul_const
        (hRun.delta_pos (k1 + 1))) dhat).exists
    linarith only [hm, hpow m ▸ (hnot m).1]
  set k2 := k1 + 1 + Nat.find hex
  have hk2_spec : dhat ≤ it.delta k2 ∨ it.x k2 ∈ C1 := Nat.find_spec hex
  have hk2_min : ∀ j, k1 + 1 ≤ j → j < k2 → it.delta j < dhat ∧ it.x j ∉ C1 := fun j hj1 hj2 ↦ by
    have hnot := Nat.find_min hex (m := j - (k1 + 1)) (by omega)
    rw [show k1 + 1 + (j - (k1 + 1)) = j by omega] at hnot
    push Not at hnot; exact hnot
  have hk1_acc : it.delta (k1 + 1) = C.tau * it.delta k1 := by
    rcases hRun.step_update k1 with ⟨_, _, hδ⟩ | ⟨_, hx, _⟩
    · exact hδ
    · exfalso; exact hx1_succ (hx ▸ hx1)
  have hstep_delta : ∀ j, k1 ≤ j → j < k2 → it.delta (j + 1) = C.tau * it.delta j := by
    intro j hj1 hj2
    rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
    · exact hk1_acc
    · obtain ⟨hdel_j, hnot_j⟩ := hk2_min j hlt hj2
      have hgrad_j := tangGrad_gt_of_not_mem_criticalRegionGZI hRun hBdd hNoise hFull hZ
        hbdd_gradII hbdd_acII (hAc2 j hlt) hnot_j
      exact (trustRegion_increase_tangential hRun hSmooth hBdd hGrad hNoise hFull
        hZ.toHasNoisyNullSpaceBasis hMW_pos j (nu_le_nuBar hRun hBdd hGrad hFull hInit j)
        hgbar_pos hgrad_j hdel_j.le).2.2
  set N := k2 - k1
  have hpow_k1 : ∀ i, i ≤ N - 1 → it.delta (k1 + i) = C.tau ^ i * it.delta k1 := fun i hi ↦ by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← add_assoc, hstep_delta (k1 + i) (Nat.le_add_right k1 i) (by omega),
        ih (Nat.le_of_succ_le hi), pow_succ]; ring
  have hdel_pred : it.delta (k2 - 1) ≤ dhat := by
    by_cases heq : k2 = k1 + 1
    · rw [heq, Nat.add_sub_cancel]; exact hdel1.le
    · exact (hk2_min (k2 - 1) (by omega) (by omega)).1.le
  have hdel_geom : ∀ i < N, it.delta (k1 + i) = (C.tau⁻¹) ^ (N - 1 - i) * it.delta (k2 - 1) := by
    intro i hi
    have hi_le : i ≤ N - 1 := Nat.le_pred_of_lt hi
    have h2 := (by omega : k2 - 1 = k1 + (N - 1)) ▸ hpow_k1 (N - 1) le_rfl
    have hpow_split : C.tau ^ (N - 1) = C.tau ^ (N - 1 - i) * C.tau ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi_le]
    rw [h2, hpow_split, mul_assoc, ← hpow_k1 i hi_le, inv_pow]
    field_simp [(pow_pos C.tau_pos _).ne']
  refine ⟨k2, by omega, hk2_spec, hk2_min, fun k hk_lo hk_hi ↦ ?_⟩
  have hnorm_sum : ‖it.x k - it.x k1‖ ≤ ∑ i ∈ Finset.range N, it.delta (k1 + i) := by
    have hsum := Finset.sum_range_sub (fun i ↦ it.x (k1 + i)) (k - k1)
    simp only [add_zero, show k1 + (k - k1) = k by omega] at hsum
    rw [← hsum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le_sub_right hk_hi k1))
        fun i _ _ ↦ (hRun.delta_pos (k1 + i)).le))
    rw [← add_assoc]; exact hRun.norm_step_le_delta (k1 + i)
  have hsum_eq : ∑ i ∈ Finset.range N, it.delta (k1 + i) =
      (∑ m ∈ Finset.range N, (C.tau⁻¹) ^ m) * it.delta (k2 - 1) := by
    rw [Finset.sum_congr rfl fun i hi ↦ hdel_geom i (Finset.mem_range.mp hi), ← Finset.sum_mul,
      Finset.sum_range_reflect (fun m ↦ (C.tau⁻¹) ^ m) N]
  have hgeom_le : ∑ m ∈ Finset.range N, (C.tau⁻¹) ^ m ≤ C.tau / (C.tau - 1) := by
    have hinv_lt : C.tau⁻¹ < 1 := inv_lt_one_of_one_lt₀ C.tau_gt_one
    have hden_pos : 0 < 1 - C.tau⁻¹ := sub_pos.mpr hinv_lt
    rw [geom_sum_eq hinv_lt.ne]
    calc ((C.tau⁻¹) ^ N - 1) / (C.tau⁻¹ - 1)
        = (1 - (C.tau⁻¹) ^ N) / (1 - C.tau⁻¹) := by
          field_simp [sub_ne_zero.mpr hinv_lt.ne, hden_pos.ne']; ring
      _ ≤ 1 / (1 - C.tau⁻¹) := div_le_div_of_nonneg_right
          (by linarith only [pow_nonneg (inv_nonneg.mpr C.tau_pos.le) N]) hden_pos.le
      _ = C.tau / (C.tau - 1) := by field_simp [C.tau_pos.ne', C.tau_sub_one_pos.ne']
  have hfinal := mul_le_mul hgeom_le hdel_pred (hRun.delta_pos (k2 - 1)).le
    (div_nonneg C.tau_pos.le C.tau_sub_one_pos.le)
  linarith only [hnorm_sum, hsum_eq, hfinal]

end Lemma12

/-! ### 5. Proposition 4: Remaining in Critical Region II of Optimality -/

section Proposition4

variable {E F K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

private lemma abs_noisyMeritPhi_sub_meritPhi_le {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {MA MW Mc Mg fMin sigmaMin sigmaMax : ℝ} (hRun : IsByrdOmojokunRun C P it)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg) (hNoise : HasBoundedNoise C P)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (hInit : C.nuInit ≤ nuBar C MW Mc Mg sigmaMin sigmaMax) (j : ℕ) :
    |noisyMeritPhi P (it.x j) (it.nu j) - meritPhi P (it.x j) (it.nu j)| ≤
      optErrorBar C (nuBar C MW Mc Mg sigmaMin sigmaMax) := by
  rw [noisyMeritPhi_apply, meritPhi_apply, optErrorBar_def]
  have hsplit : (P.fTilde (it.x j) + it.nu j * ‖P.cTilde (it.x j)‖) -
      (P.f (it.x j) + it.nu j * ‖P.c (it.x j)‖) =
      P.deltaF (it.x j) + it.nu j * (‖P.cTilde (it.x j)‖ - ‖P.c (it.x j)‖) := by
    rw [P.deltaF_apply]; ring
  have hc_term : |it.nu j * (‖P.cTilde (it.x j)‖ - ‖P.c (it.x j)‖)| ≤
      nuBar C MW Mc Mg sigmaMin sigmaMax * C.epsC := by
    rw [abs_mul, abs_of_pos (hRun.nu_pos j)]
    have hc : |‖P.cTilde (it.x j)‖ - ‖P.c (it.x j)‖| ≤ C.epsC :=
      (abs_norm_sub_norm_le (P.cTilde (it.x j)) (P.c (it.x j))).trans
        (by rw [← P.deltaC_apply]; exact hNoise.deltaC_bound (it.x j))
    exact mul_le_mul (nu_le_nuBar hRun hBdd hGrad hFull hInit j) hc (abs_nonneg _)
      (nuBar_nonneg C hBdd.MW_nonneg hBdd.Mc_nonneg hGrad.Mg_nonneg hFull.sigmaMin_pos
        hFull.sigmaMin_le_sigmaMax)
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add (hNoise.deltaF_bound (it.x j)) hc_term)

private lemma noisyMeritPhi_succ_le_of_accepted {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {MA MW Mc Mg fMin sigmaMin sigmaMax : ℝ} (hRun : IsByrdOmojokunRun C P it)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (hInit : C.nuInit ≤ nuBar C MW Mc Mg sigmaMin sigmaMax) (j : ℕ)
    (hacc : C.pi0 < relaxedRatio C P (it.W j) (it.x j) (it.p j) (it.nu j)) :
    noisyMeritPhi P (it.x (j + 1)) (it.nu j) ≤
      noisyMeritPhi P (it.x j) (it.nu j) +
        2 * optErrorBar C (nuBar C MW Mc Mg sigmaMin sigmaMax) := by
  set nuj := it.nu j; set nb := nuBar C MW Mc Mg sigmaMin sigmaMax
  have hnu_pos : 0 < nuj := hRun.nu_pos j
  have hx_next : it.x (j + 1) = it.x j + it.p j := by
    rcases hRun.step_update j with ⟨_, hx, _⟩ | ⟨hle, _, _⟩
    · exact hx
    · exact absurd hacc hle.not_gt
  set den := predRed P (it.W j) (it.x j) (it.p j) nuj + C.xi * (C.epsF + nuj * C.epsC)
  have hden_nn : 0 ≤ den := add_nonneg (hRun.pred_nonneg j)
    (mul_nonneg C.xi_pos.le (add_nonneg C.epsF_nonneg (mul_nonneg hnu_pos.le C.epsC_nonneg)))
  have hden_ne : den ≠ 0 := fun h0 ↦ by
    rw [relaxedRatio_apply] at hacc
    change (ared P (it.x j) (it.p j) nuj + C.xi * (C.epsF + nuj * C.epsC)) / den > C.pi0 at hacc
    rw [h0, div_zero] at hacc; exact C.pi0_pos.not_gt hacc
  rw [relaxedRatio_apply, lt_div_iff₀ (lt_of_le_of_ne hden_nn hden_ne.symm)] at hacc
  have hxi_eq : (C.pi0 - 1) * C.xi = -2 := by
    have : C.xi * (1 - C.pi0) = 2 := by
      rw [C.xi_def]; exact div_mul_cancel₀ 2 (sub_pos.mpr C.pi0_lt_one).ne'
    linarith only [this]
  have hared_gt : -2 * (C.epsF + nuj * C.epsC) < ared P (it.x j) (it.p j) nuj := by
    have hmul : C.pi0 * den - C.xi * (C.epsF + nuj * C.epsC) =
        C.pi0 * predRed P (it.W j) (it.x j) (it.p j) nuj - 2 * (C.epsF + nuj * C.epsC) := by
      dsimp only [den]; calc _ = C.pi0 * predRed P (it.W j) (it.x j) (it.p j) nuj +
            ((C.pi0 - 1) * C.xi) * (C.epsF + nuj * C.epsC) := by ring
        _ = _ := by rw [hxi_eq]; ring
    linarith only [hacc, hmul, mul_nonneg C.pi0_pos.le (hRun.pred_nonneg j)]
  have hphi_sub : -2 * optErrorBar C nb <
      noisyMeritPhi P (it.x j) nuj - noisyMeritPhi P (it.x (j + 1)) nuj := by
    rw [ared_apply, ← hx_next] at hared_gt
    have he_le : C.epsF + nuj * C.epsC ≤ optErrorBar C nb := by
      rw [optErrorBar_def]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (nu_le_nuBar hRun hBdd hGrad hFull hInit j) C.epsC_nonneg)
    linarith only [hared_gt, he_le]
  linarith only [hphi_sub]

private lemma noisyMeritPhi_le_of_tail_opt {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E} {Z ZTilde : E → (K →L[ℝ] E)}
    {Lf Lc MA MW Mc Mg fMin sigmaMin sigmaMax epsZ mu nuAnchor : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg) (hNoise : HasBoundedNoise C P)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (hZ : HasNullSpaceBasisBound P Z ZTilde epsZ) (hMW_pos : 0 < MW) (hmu : 0 < mu)
    (hInit : C.nuInit ≤ nuBar C MW Mc Mg sigmaMin sigmaMax)
    (hbdd_gradII : BddAbove ((fun x ↦ ‖gradient P.f x‖) ''
      criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu))
    (hbdd_acII : BddAbove ((fun x ↦ ‖(P.ATilde x).adjoint (P.cTilde x)‖) ''
      criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu))
    {k'' a b : ℕ} (ha : k'' ≤ a) (hab : a ≤ b)
    (hsettle : ∀ j ≥ k'', it.nu j = it.nu k'')
    (hdel_a : tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax
        (tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu) / C.tau ≤ it.delta a)
    (hAc2 : ∀ j, a ≤ j → j < b →
      it.x j ∈ criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
    (hout : ∀ j, a ≤ j → j < b → it.x j ∉ criticalRegionGZI P Z
      (optRegionIBound C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
        (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
        (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu) epsZ)) :
    noisyMeritPhi P (it.x b) (it.nu k'') ≤ noisyMeritPhi P (it.x a) (it.nu k'') := by
  set gbar := tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
  set dhat := tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax gbar
  set eh := tangErrorLevel C MW Mc Mg (it.nu 0) sigmaMin sigmaMax
  set th := tangTheta C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax
  have hgbar_pos := tangGammaBar_pos C (Lc := Lc) hSmooth.Lf_nonneg hMW_pos hBdd.Mc_nonneg
    hGrad.Mg_nonneg (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax hmu
  have hgrad_of : ∀ j, a ≤ j → j < b → eh + gbar <
      ‖(ZTilde (it.x j)).adjoint (P.gTilde (it.x j) + it.W j (it.v j))‖ :=
    fun j hj1 hj2 ↦ tangGrad_gt_of_not_mem_criticalRegionGZI hRun hBdd hNoise hFull hZ
      hbdd_gradII hbdd_acII (hAc2 j hj1 hj2) (hout j hj1 hj2)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hdel_ind : ∀ i ≤ m, dhat / C.tau ≤ it.delta (a + i) := fun i hi ↦ by
    induction i with
    | zero => simpa using hdel_a
    | succ i ih =>
      rw [← add_assoc]
      have hprev := ih (Nat.le_of_succ_le hi)
      by_cases hle : it.delta (a + i) ≤ dhat
      · rw [(trustRegion_increase_tangential hRun hSmooth hBdd hGrad hNoise hFull
          hZ.toHasNoisyNullSpaceBasis hMW_pos (a + i)
          (nu_le_nuBar hRun hBdd hGrad hFull hInit (a + i)) hgbar_pos
          (hgrad_of (a + i) (Nat.le_add_right a i) (by omega)) hle).2.2]
        exact hprev.trans (le_mul_of_one_le_left (hRun.delta_pos (a + i)).le C.tau_gt_one.le)
      · rcases hRun.step_update (a + i) with ⟨_, _, hδ⟩ | ⟨_, _, hδ⟩
        · rw [hδ]
          exact hprev.trans (le_mul_of_one_le_left (hRun.delta_pos (a + i)).le C.tau_gt_one.le)
        · rw [hδ]; exact (div_lt_div_of_pos_right (lt_of_not_ge hle) C.tau_pos).le
  have hphi_ind : ∀ i ≤ m,
      noisyMeritPhi P (it.x (a + i)) (it.nu k'') ≤ noisyMeritPhi P (it.x a) (it.nu k'') := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← add_assoc]
      have hstep : noisyMeritPhi P (it.x (a + i + 1)) (it.nu k'') ≤
          noisyMeritPhi P (it.x (a + i)) (it.nu k'') := by
        rcases hRun.step_update (a + i) with ⟨hacc, _, _⟩ | ⟨_, hx, _⟩
        · have hred := noisy_merit_reduction_tangential hRun hSmooth hBdd hGrad hFull
            hZ.toHasNoisyNullSpaceBasis hMW_pos hmu hInit (ha.trans (Nat.le_add_right a i)) hsettle
            (hgrad_of (a + i) (Nat.le_add_right a i) (by omega))
            (hdel_ind i (Nat.le_of_succ_le hi)) hacc
          have hnu_ai := hsettle (a + i) (ha.trans (Nat.le_add_right a i))
          rw [hnu_ai] at hred
          have hth_nn := (tangTheta_pos C (Lf := Lf) (Lc := Lc) hSmooth.Lf_nonneg hMW_pos
            hBdd.Mc_nonneg hGrad.Mg_nonneg (hRun.nu_pos 0) hFull.sigmaMin_pos
            hFull.sigmaMin_le_sigmaMax).le
          have h1 : 0 ≤ th * mu ^ 2 := mul_nonneg hth_nn (sq_nonneg mu)
          have h2 : 0 ≤ mu * Real.sqrt (th ^ 2 * eh ^ 2 +
              8 * th * (C.epsF + it.nu k'' * C.epsC)) := mul_nonneg hmu.le (Real.sqrt_nonneg _)
          linarith only [hred, h1, h2]
        · rw [hx]
      exact hstep.trans (ih (Nat.le_of_succ_le hi))
  exact hphi_ind m le_rfl

private lemma meritPhi_sub_le_excursionGZII {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E} {Z : E → (K →L[ℝ] E)}
    {Lf Lc MA MW Mc Mg fMin sigmaMin sigmaMax mu optBound nuSettled : ℝ}
    (hSmooth : HasSmoothProblem P Lf Lc) (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg)
    (hNoise : HasBoundedNoise C P) (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (hRun : IsByrdOmojokunRun C P it) (hMW_pos : 0 < MW) (hmu : 0 < mu)
    (hnu_nn : 0 ≤ nuSettled) {k1 m : ℕ}
    (hx1 : it.x k1 ∈ criticalRegionGZI P Z optBound)
    (hbdd_gradGZI : BddAbove ((fun x ↦ ‖gradient P.f x‖) '' criticalRegionGZI P Z optBound))
    (hdisp : ‖it.x m - it.x k1‖ ≤ (C.tau / (C.tau - 1)) *
      tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax
        (tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu)) :
    meritPhi P (it.x m) nuSettled ≤ meritPhi P (it.x k1) nuSettled +
      excursionGZII C Lf MW Lc MA Mc Mg (it.nu 0) sigmaMin sigmaMax mu nuSettled
        (gradBarGZI P Z optBound) := by
  set d := it.x m - it.x k1
  set step := (C.tau / (C.tau - 1)) * tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax
    (tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu)
  set gBar := gradBarGZI P Z optBound
  have hgbar_pos := tangGammaBar_pos C (Lc := Lc) hSmooth.Lf_nonneg hMW_pos hBdd.Mc_nonneg
    hGrad.Mg_nonneg (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax hmu
  have hstep_nn : 0 ≤ step := mul_nonneg (div_nonneg C.tau_pos.le C.tau_sub_one_pos.le)
    (tangDeltaHat_pos C (Lc := Lc) hSmooth.Lf_nonneg hMW_pos hBdd.Mc_nonneg hGrad.Mg_nonneg
      (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax hgbar_pos).le
  have hg_le : ‖gradient P.f (it.x k1)‖ ≤ gBar := by
    dsimp only [gBar]; rw [gradBarGZI_def]; exact le_csSup hbdd_gradGZI ⟨it.x k1, hx1, rfl⟩
  have hxm : it.x k1 + d = it.x m := by dsimp only [d]; abel
  have hsq : ‖d‖ ^ 2 ≤ step ^ 2 :=
    sq_le_sq' (by linarith only [norm_nonneg d, hstep_nn]) hdisp
  have hf_tay := Optimization.abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment
    (S := Set.univ) (x := it.x k1) (d := d) (α := 1) (L := Lf) zero_le_one
    (fun _ _ ↦ Set.mem_univ _) (fun z _ ↦ hSmooth.f_diff z) (fun y _ z _ ↦ hSmooth.grad_lip y z)
  rw [one_smul, hxm, one_mul, one_pow, mul_one] at hf_tay
  have hf_diff_le : P.f (it.x m) - P.f (it.x k1) ≤ gBar * step + Lf * step ^ 2 := by
    have h2 : inner ℝ (gradient P.f (it.x k1)) d ≤ gBar * step :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul hg_le hdisp (norm_nonneg d) ((norm_nonneg _).trans hg_le)))
    have h3 : (Lf / 2) * ‖d‖ ^ 2 ≤ Lf * step ^ 2 :=
      (mul_le_mul_of_nonneg_right (by linarith only [hSmooth.Lf_nonneg]) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hsq hSmooth.Lf_nonneg)
    linarith only [(abs_le.mp hf_tay).2, h2, h3]
  have hc_tay := Optimization.norm_sub_fderiv_le_of_fderiv_lipschitzOn_segment
    (S := Set.univ) (x := it.x k1) (d := d) (α := 1) (L := Lc) zero_le_one
    (fun _ _ ↦ Set.mem_univ _) (fun z _ ↦ hSmooth.c_diff z) (fun y _ z _ ↦ hSmooth.jac_lip y z)
  rw [one_smul, one_smul, hxm, one_pow, mul_one] at hc_tay
  have hjac_bd : ‖fderiv ℝ P.c (it.x k1)‖ ≤ MA + C.epsA := by
    rw [show fderiv ℝ P.c (it.x k1) = P.ATilde (it.x k1) - P.deltaA (it.x k1) by
      rw [P.deltaA_apply]; abel]
    exact (norm_sub_le _ _).trans (add_le_add (hBdd.A_bound k1) (hNoise.deltaA_bound (it.x k1)))
  have hc_diff_le : ‖P.c (it.x m)‖ - ‖P.c (it.x k1)‖ ≤ (MA + C.epsA) * step + Lc * step ^ 2 := by
    have htri : ‖P.c (it.x m) - P.c (it.x k1)‖ ≤
        ‖P.c (it.x m) - P.c (it.x k1) - fderiv ℝ P.c (it.x k1) d‖ +
          ‖fderiv ℝ P.c (it.x k1) d‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (P.c (it.x m) - P.c (it.x k1) - fderiv ℝ P.c (it.x k1) d)
          (fderiv ℝ P.c (it.x k1) d)
    have hfd : ‖fderiv ℝ P.c (it.x k1) d‖ ≤ (MA + C.epsA) * step :=
      ((fderiv ℝ P.c (it.x k1)).le_opNorm d).trans
        (mul_le_mul hjac_bd hdisp (norm_nonneg d) (add_nonneg hBdd.MA_nonneg C.epsA_nonneg))
    have hlc : (Lc / 2) * ‖d‖ ^ 2 ≤ Lc * step ^ 2 :=
      (mul_le_mul_of_nonneg_right (by linarith only [hSmooth.Lc_nonneg]) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hsq hSmooth.Lc_nonneg)
    linarith only [norm_sub_norm_le (P.c (it.x m)) (P.c (it.x k1)), htri, hc_tay, hfd, hlc]
  have hphi_sub : meritPhi P (it.x m) nuSettled - meritPhi P (it.x k1) nuSettled ≤
      (gBar * step + Lf * step ^ 2) + nuSettled * ((MA + C.epsA) * step + Lc * step ^ 2) := by
    rw [meritPhi_apply, meritPhi_apply]
    linarith only [hf_diff_le, mul_le_mul_of_nonneg_left hc_diff_le hnu_nn]
  have hex_eq : (gBar * step + Lf * step ^ 2) +
      nuSettled * ((MA + C.epsA) * step + Lc * step ^ 2) =
      excursionGZII C Lf MW Lc MA Mc Mg (it.nu 0) sigmaMin sigmaMax mu nuSettled gBar := by
    rw [excursionGZII_def]; ring
  linarith only [hphi_sub, hex_eq]

/-- **Proposition 4 (`\label{prop4}`, Merit Upper Bound)**: Under Assumptions 1–5 and
`HasBoundedGradIterates` (`0 < MW`, `C.nuInit ≤ ν̄`, `μ > 0`), once an iterate at `k₀ ≥ k''`
enters `C_{gZ}^I` while subsequent iterates remain in `C_{Ac}^{II}(k')` (with `BddAbove` for
`φ̄_{gZ}^I` and `Ḡ_{gZ}^I`), every `k ≥ k₀` satisfies `φ(x_k, ν_{k''}) ≤ E_{gZ}^{II}`. -/
theorem meritPhi_le_optRegionIIBound {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E} {Z ZTilde : E → (K →L[ℝ] E)}
    {Lf Lc MA MW Mc Mg fMin sigmaMin sigmaMax epsZ mu nuAnchor : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg) (hNoise : HasBoundedNoise C P)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (hZ : HasNullSpaceBasisBound P Z ZTilde epsZ) (hMW_pos : 0 < MW) (hmu : 0 < mu)
    (hInit : C.nuInit ≤ nuBar C MW Mc Mg sigmaMin sigmaMax) {k'' k0 : ℕ} (hk0 : k'' ≤ k0)
    (hsettle : ∀ j ≥ k'', it.nu j = it.nu k'')
    (hAc2 : ∀ k ≥ k0, it.x k ∈ criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
    (hbdd_gradII : BddAbove ((fun x ↦ ‖gradient P.f x‖) ''
      criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu))
    (hbdd_acII : BddAbove ((fun x ↦ ‖(P.ATilde x).adjoint (P.cTilde x)‖) ''
      criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu))
    (hx0 : it.x k0 ∈ criticalRegionGZI P Z (optRegionIBound C Lf MW Lc Mc Mg (it.nu 0)
      sigmaMin sigmaMax mu
      (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
      (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu) epsZ))
    (hbdd_phiGZI : BddAbove ((fun x ↦ meritPhi P x (it.nu k'')) ''
      criticalRegionGZI P Z (optRegionIBound C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
        (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
        (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu) epsZ)))
    (hbdd_gradGZI : BddAbove ((fun x ↦ ‖gradient P.f x‖) ''
      criticalRegionGZI P Z (optRegionIBound C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
        (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
        (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu) epsZ))) :
    ∀ k ≥ k0, meritPhi P (it.x k) (it.nu k'') ≤
      optRegionIIBound C P Z Lf MW Lc MA Mc Mg (it.nu 0) sigmaMin sigmaMax mu
        (optRegionIBound C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
          (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
          (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu) epsZ)
        (it.nu k'') := by
  classical
  intro k hk
  set optB := optRegionIBound C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
    (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
    (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu) epsZ
  set C1 := criticalRegionGZI P Z optB
  set phiBar := phiBarGZI P Z optB (it.nu k'')
  set gBar := gradBarGZI P Z optB
  set nb := nuBar C MW Mc Mg sigmaMin sigmaMax
  set exc := excursionGZII C Lf MW Lc MA Mc Mg (it.nu 0) sigmaMin sigmaMax mu (it.nu k'') gBar
  set ebar := optErrorBar C nb
  set gbar := tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
  set dhat := tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax gbar
  have hebar_nn : 0 ≤ ebar := optErrorBar_nonneg C (nuBar_nonneg C hBdd.MW_nonneg hBdd.Mc_nonneg
    hGrad.Mg_nonneg hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax)
  have hgbar_pos := tangGammaBar_pos C (Lc := Lc) hSmooth.Lf_nonneg hMW_pos hBdd.Mc_nonneg
    hGrad.Mg_nonneg (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax hmu
  have hdhat_nn : 0 ≤ dhat := (tangDeltaHat_pos C (Lc := Lc) hSmooth.Lf_nonneg hMW_pos
    hBdd.Mc_nonneg hGrad.Mg_nonneg (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax
    hgbar_pos).le
  have hphi_mem : ∀ {j}, it.x j ∈ C1 → meritPhi P (it.x j) (it.nu k'') ≤ phiBar :=
    fun {j} hmem ↦ by
      dsimp only [phiBar]; rw [phiBarGZI_def]
      exact le_csSup hbdd_phiGZI ⟨it.x j, hmem, rfl⟩
  have hE2_eq := optRegionIIBound_def C P Z Lf MW Lc MA Mc Mg (it.nu 0) sigmaMin sigmaMax mu
    optB (it.nu k'')
  by_cases hxk : it.x k ∈ C1
  · linarith only [hphi_mem hxk, le_max_right exc (2 * ebar), hebar_nn, hE2_eq]
  · set S := (Finset.Icc k0 k).filter (fun j ↦ it.x j ∈ C1)
    have hk0_mem : k0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, hx0⟩
    set k1 := S.max' ⟨k0, hk0_mem⟩
    have hk1_mem := Finset.mem_filter.mp (S.max'_mem ⟨k0, hk0_mem⟩)
    have hk1_lo : k0 ≤ k1 := (Finset.mem_Icc.mp hk1_mem.1).1
    have hk1_hi : k1 ≤ k := (Finset.mem_Icc.mp hk1_mem.1).2
    have hx1 : it.x k1 ∈ C1 := hk1_mem.2
    have hk1_lt : k1 < k := lt_of_le_of_ne hk1_hi (fun heq ↦ hxk (heq ▸ hx1))
    have hout : ∀ j, k1 < j → j ≤ k → it.x j ∉ C1 := fun j hj1 hj2 hj_mem ↦
      absurd (S.le_max' j (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hk1_lo.trans hj1.le, hj2⟩, hj_mem⟩)) hj1.not_ge
    have hx1_succ : it.x (k1 + 1) ∉ C1 := hout (k1 + 1) (Nat.lt_succ_self k1) hk1_lt
    have hk1_k'' : k'' ≤ k1 := hk0.trans hk1_lo
    have hdk : meritPhi P (it.x k) (it.nu k'') - noisyMeritPhi P (it.x k) (it.nu k'') ≤ ebar := by
      have := (abs_le.mp (abs_noisyMeritPhi_sub_meritPhi_le hRun hBdd hGrad hNoise hFull hInit k)).1
      rw [hsettle k (hk0.trans hk)] at this; linarith only [this]
    by_cases hdel_k1 : dhat ≤ it.delta k1
    · have hk1_acc : C.pi0 < relaxedRatio C P (it.W k1) (it.x k1) (it.p k1) (it.nu k1) := by
        rcases hRun.step_update k1 with ⟨hacc, _, _⟩ | ⟨_, hx, _⟩
        · exact hacc
        · exfalso; exact hx1_succ (hx ▸ hx1)
      have hdel_k1_succ : dhat / C.tau ≤ it.delta (k1 + 1) := by
        rcases hRun.step_update k1 with ⟨_, _, hδ⟩ | ⟨hle, _, _⟩
        · rw [hδ]
          exact (div_le_self hdhat_nn C.tau_gt_one.le).trans
            ((le_mul_of_one_le_left hdhat_nn C.tau_gt_one.le).trans
              (mul_le_mul_of_nonneg_left hdel_k1 C.tau_pos.le))
        · exact absurd hk1_acc hle.not_gt
      have htail := noisyMeritPhi_le_of_tail_opt hRun hSmooth hBdd hGrad hNoise hFull hZ hMW_pos
        hmu hInit hbdd_gradII hbdd_acII (a := k1 + 1) (b := k)
        (hk1_k''.trans (Nat.le_succ k1)) hk1_lt hsettle hdel_k1_succ
        (fun j hj1 _ ↦ hAc2 j (by omega)) (fun j hj1 hj2 ↦ hout j (by omega) hj2.le)
      have hsucc := noisyMeritPhi_succ_le_of_accepted hRun hBdd hGrad hFull hInit k1 hk1_acc
      rw [hsettle k1 hk1_k''] at hsucc
      have hdk1 : noisyMeritPhi P (it.x k1) (it.nu k'') -
          meritPhi P (it.x k1) (it.nu k'') ≤ ebar := by
        have := (abs_le.mp
          (abs_noisyMeritPhi_sub_meritPhi_le hRun hBdd hGrad hNoise hFull hInit k1)).2
        rw [hsettle k1 hk1_k''] at this; exact this
      linarith only [hdk, htail, hsucc, hdk1, hphi_mem hx1, le_max_right exc (2 * ebar), hE2_eq]
    · obtain ⟨k2, hk2_ge, hk2_spec, _, hdisp⟩ := displacement_bound_optimality hRun hSmooth hBdd
        hGrad hNoise hFull hZ hMW_pos hmu hInit hbdd_gradII hbdd_acII
        (fun j hj ↦ hAc2 j (hk1_lo.trans (Nat.le_of_succ_le hj)))
        hx1 hx1_succ (lt_of_not_ge hdel_k1)
      by_cases hk_le : k ≤ k2
      · have hexc := meritPhi_sub_le_excursionGZII hSmooth hBdd hGrad hNoise hFull hRun hMW_pos hmu
          (hRun.nu_pos k'').le hx1 hbdd_gradGZI (hdisp k hk1_lt.le hk_le)
        linarith only [hexc, hphi_mem hx1, le_max_left exc (2 * ebar), hebar_nn, hE2_eq]
      · have hk2_lt : k2 < k := lt_of_not_ge hk_le
        have hdel_k2 := hk2_spec.resolve_right (hout k2 (by omega) hk2_lt.le)
        have hk2_k'' : k'' ≤ k2 := hk1_k''.trans (Nat.le_of_succ_le hk2_ge)
        have htail := noisyMeritPhi_le_of_tail_opt hRun hSmooth hBdd hGrad hNoise hFull hZ hMW_pos
          hmu hInit hbdd_gradII hbdd_acII (a := k2) (b := k) hk2_k'' hk2_lt.le hsettle
          ((div_le_self hdhat_nn C.tau_gt_one.le).trans hdel_k2)
          (fun j hj1 _ ↦ hAc2 j (hk1_lo.trans ((Nat.le_of_succ_le hk2_ge).trans hj1)))
          (fun j hj1 hj2 ↦ hout j (by omega) hj2.le)
        have hdk2 : noisyMeritPhi P (it.x k2) (it.nu k'') -
            meritPhi P (it.x k2) (it.nu k'') ≤ ebar := by
          have := (abs_le.mp
            (abs_noisyMeritPhi_sub_meritPhi_le hRun hBdd hGrad hNoise hFull hInit k2)).2
          rw [hsettle k2 hk2_k''] at this; exact this
        have hexc2 := meritPhi_sub_le_excursionGZII hSmooth hBdd hGrad hNoise hFull hRun hMW_pos hmu
          (hRun.nu_pos k'').le hx1 hbdd_gradGZI (hdisp k2 (Nat.le_of_succ_le hk2_ge) le_rfl)
        linarith only [hdk, htail, hdk2, hexc2, hphi_mem hx1, le_max_left exc (2 * ebar), hE2_eq]

/-- **Proposition 4 (`\label{prop4}`, Remaining in `C_{gZ}^{II}`)**:
Under the hypotheses of `meritPhi_le_optRegionIIBound`, once an iterate at `k₀ ≥ k''` enters
`C_{gZ}^I`, every subsequent iterate remains in `C_{gZ}^{II}`. -/
theorem remaining_criticalRegionGZII {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E} {Z ZTilde : E → (K →L[ℝ] E)}
    {Lf Lc MA MW Mc Mg fMin sigmaMin sigmaMax epsZ mu nuAnchor : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg) (hNoise : HasBoundedNoise C P)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (hZ : HasNullSpaceBasisBound P Z ZTilde epsZ) (hMW_pos : 0 < MW) (hmu : 0 < mu)
    (hInit : C.nuInit ≤ nuBar C MW Mc Mg sigmaMin sigmaMax) {k'' k0 : ℕ} (hk0 : k'' ≤ k0)
    (hsettle : ∀ j ≥ k'', it.nu j = it.nu k'')
    (hAc2 : ∀ k ≥ k0, it.x k ∈ criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
    (hbdd_gradII : BddAbove ((fun x ↦ ‖gradient P.f x‖) ''
      criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu))
    (hbdd_acII : BddAbove ((fun x ↦ ‖(P.ATilde x).adjoint (P.cTilde x)‖) ''
      criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu))
    (hx0 : it.x k0 ∈ criticalRegionGZI P Z (optRegionIBound C Lf MW Lc Mc Mg (it.nu 0)
      sigmaMin sigmaMax mu
      (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
      (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu) epsZ))
    (hbdd_phiGZI : BddAbove ((fun x ↦ meritPhi P x (it.nu k'')) ''
      criticalRegionGZI P Z (optRegionIBound C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
        (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
        (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu) epsZ)))
    (hbdd_gradGZI : BddAbove ((fun x ↦ ‖gradient P.f x‖) ''
      criticalRegionGZI P Z (optRegionIBound C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
        (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
        (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu) epsZ))) :
    ∀ k ≥ k0, it.x k ∈ criticalRegionGZII P (it.nu k'')
      (optRegionIIBound C P Z Lf MW Lc MA Mc Mg (it.nu 0) sigmaMin sigmaMax mu
        (optRegionIBound C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
          (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu)
          (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) nuAnchor mu) epsZ)
        (it.nu k'')) := by
  intro k hk
  rw [mem_criticalRegionGZII_iff]
  exact meritPhi_le_optRegionIIBound hRun hSmooth hBdd hGrad hNoise hFull hZ hMW_pos hmu hInit hk0
    hsettle hAc2 hbdd_gradII hbdd_acII hx0 hbdd_phiGZI hbdd_gradGZI k hk

end Proposition4

/-! ### 6. Final Result (Theorem 2) -/

section FinalTheorem

variable {E F K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

private lemma criticalRegionAcI_shiftObjective' (C : ByrdOmojokunConstants)
    (P : NoisyEqualityProblem E F) (Lf MW Lc MA Mc nu0 nuAnchor mu c₀ : ℝ) :
    criticalRegionAcI C (shiftObjective P c₀) Lf MW Lc MA Mc nu0 nuAnchor mu =
      criticalRegionAcI C P Lf MW Lc MA Mc nu0 nuAnchor mu := by
  ext x
  have hc : (shiftObjective P c₀).c = P.c := funext (shiftObjective_c P c₀)
  simp only [mem_criticalRegionAcI_iff, hc]

private lemma rescaledMeritPhi_le_feasRegionIIBound_shiftObjective {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {Lf Lc MA MW Mc fMin mu : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin) (hNoise : HasBoundedNoise C P)
    (hmu : 0 < mu) {k' k0 : ℕ} (hk0 : k' ≤ k0)
    (hx0 : it.x k0 ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
    (hbdd_phi : BddAbove
      {r | ∃ x ∈ criticalRegionAcI C (shiftObjective P (C.epsF - fMin))
          Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu,
        ∃ nu ≥ it.nu k', r = rescaledMeritPhi (shiftObjective P (C.epsF - fMin)) x nu})
    (hbdd_grad : BddAbove
      ((fun x ↦ ‖gradient (shiftObjective P (C.epsF - fMin)).f x‖) ''
        criticalRegionAcI C (shiftObjective P (C.epsF - fMin))
          Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)) :
    ∀ k ≥ k0,
      rescaledMeritPhi (shiftObjective P (C.epsF - fMin)) (it.x k) (it.nu k) ≤
        feasRegionIIBound C (shiftObjective P (C.epsF - fMin))
          Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu := by
  set c0 := C.epsF - fMin
  set P' := shiftObjective P c0
  have hBdd' := hasBoundedIterates_shiftObjective hBdd c0
  have hNoise' := hasBoundedNoise_shiftObjective hNoise c0
  have hfTilde_nn : ∀ k ≥ k', 0 ≤ P'.fTilde (it.x k) := fun k _ ↦ by
    have h2 : fMin + c0 = C.epsF := by dsimp only [c0]; ring
    linarith only [hBdd'.f_bddBelow k, h2, C.epsF_nonneg]
  have hf_nn : ∀ k ≥ k', 0 ≤ P'.f (it.x k) := fun k _ ↦ by
    have h2 : P'.deltaF (it.x k) ≤ C.epsF := (abs_le.mp (hNoise'.deltaF_bound (it.x k))).2
    have h3 : P'.f (it.x k) = P'.fTilde (it.x k) - P'.deltaF (it.x k) := by
      rw [P'.deltaF_apply]; ring
    have h4 : fMin + c0 = C.epsF := by dsimp only [c0]; ring
    linarith only [hBdd'.f_bddBelow k, h2, h3, h4]
  have hx0' : it.x k0 ∈ criticalRegionAcI C P' Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu := by
    rwa [criticalRegionAcI_shiftObjective']
  exact rescaledMeritPhi_le_feasRegionIIBound_of_nonneg (isByrdOmojokunRun_shiftObjective c0 hRun)
    (hasSmoothProblem_shiftObjective hSmooth c0) hBdd' hNoise' hmu hk0 hx0' hf_nn hfTilde_nn
    hbdd_phi hbdd_grad

/-- **Theorem 2 (Final Result — Feasibility Parts (i)–(ii))**:
Under Assumptions 1–3 (`μ > 0`), for any anchor iterate `k'`, `{x_k}` visits `C_{Ac}^I(k')`
infinitely often (Part (i)), and for every entry iterate `k₀ ≥ k'` with `x_{k₀} ∈ C_{Ac}^I(k')`,
all subsequent iterates `k ≥ k₀` satisfy `Φ'(x_k, ν_k) ≤ E_{Ac}^{II}(k')` and remain in
`C_{Ac}^{II}(k')` for the shifted objective `shiftObjective P (C.epsF - fMin)` assuming
`BddAbove` on its shifted critical region (Part (ii)). -/
theorem final_convergence_feasibility {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {Lf Lc MA MW Mc fMin mu : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin) (hNoise : HasBoundedNoise C P)
    (hmu : 0 < mu) (k' : ℕ)
    (hbdd_phiI : BddAbove
      {r | ∃ x ∈ criticalRegionAcI C (shiftObjective P (C.epsF - fMin))
          Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu,
        ∃ nu ≥ it.nu k', r = rescaledMeritPhi (shiftObjective P (C.epsF - fMin)) x nu})
    (hbdd_gradI : BddAbove
      ((fun x ↦ ‖gradient (shiftObjective P (C.epsF - fMin)).f x‖) ''
        criticalRegionAcI C (shiftObjective P (C.epsF - fMin))
          Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)) :
    let P' := shiftObjective P (C.epsF - fMin)
    Filter.Frequently
        (fun k ↦ it.x k ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
        Filter.atTop ∧
      ∀ k0 ≥ k',
        it.x k0 ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu →
        ∀ k ≥ k0,
          rescaledMeritPhi P' (it.x k) (it.nu k) ≤
            feasRegionIIBound C P' Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu ∧
          it.x k ∈ criticalRegionAcII C P' Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu := by
  dsimp only
  refine ⟨frequently_mem_criticalRegionAcI hRun hSmooth hBdd hNoise hmu k',
    fun k0 hk0_ge hk0_mem k hk ↦
      ⟨rescaledMeritPhi_le_feasRegionIIBound_shiftObjective hRun hSmooth hBdd hNoise hmu hk0_ge
          hk0_mem hbdd_phiI hbdd_gradI k hk,
        remaining_criticalRegionAcII_shiftObjective hRun hSmooth hBdd hNoise hmu hk0_ge hk0_mem
          hbdd_phiI hbdd_gradI k hk⟩⟩

/-- **Theorem 2 (Final Result — Full Four-Part Convergence)**:
Let `{x_k}` be generated by Algorithm 1 under Assumptions 1–5 and `HasBoundedGradIterates`
(`0 < MW`, `C.nuInit ≤ ν̄`, `μ > 0`), with anchor iterate `k'`. Then:
(i) `{x_k}` visits `C_{Ac}^I(k')` infinitely often;
(ii) for every entry iterate `k₀ ≥ k'` with `x_{k₀} ∈ C_{Ac}^I(k')`, all iterates `k ≥ k₀`
satisfy `Φ'(x_k, ν_k) ≤ E_{Ac}^{II}(k')` and remain in `C_{Ac}^{II}(k')` (for the shifted
nonnegative problem `P' = shiftObjective P (C.epsF - fMin)`);
(iii) `{ν_k}` is uniformly bounded by `ν̄` and settles at some `k''`, and `{x_k}` visits `C_{gZ}^I`
infinitely often;
(iv) for any settling index `k''`, any entry iterate `k₀ ≥ k'` in `C_{Ac}^I(k')`, and any
optimality-entry iterate `k₁ ≥ max k₀ k''` in `C_{gZ}^I`, all iterates `k ≥ k₁` satisfy
`φ(x_k, ν_k) ≤ E_{gZ}^{II}` and remain in `C_{gZ}^{II}` for `P` at settled penalty `ν_{k''}`. -/
theorem final_convergence_theorem {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E} {Z ZTilde : E → (K →L[ℝ] E)}
    {Lf Lc MA MW Mc Mg fMin sigmaMin sigmaMax epsZ mu : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg) (hNoise : HasBoundedNoise C P)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (hZ : HasNullSpaceBasisBound P Z ZTilde epsZ) (hMW_pos : 0 < MW) (hmu : 0 < mu)
    (hInit : C.nuInit ≤ nuBar C MW Mc Mg sigmaMin sigmaMax) (k' : ℕ)
    (hbdd_phiI : BddAbove
      {r | ∃ x ∈ criticalRegionAcI C (shiftObjective P (C.epsF - fMin))
          Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu,
        ∃ nu ≥ it.nu k', r = rescaledMeritPhi (shiftObjective P (C.epsF - fMin)) x nu})
    (hbdd_gradI : BddAbove
      ((fun x ↦ ‖gradient (shiftObjective P (C.epsF - fMin)).f x‖) ''
        criticalRegionAcI C (shiftObjective P (C.epsF - fMin))
          Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu))
    (hbdd_gradII : BddAbove
      ((fun x ↦ ‖gradient (shiftObjective P (C.epsF - fMin)).f x‖) ''
        criticalRegionAcII C (shiftObjective P (C.epsF - fMin))
          Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu))
    (hbdd_acII : BddAbove
      ((fun x ↦ ‖((shiftObjective P (C.epsF - fMin)).ATilde x).adjoint
          ((shiftObjective P (C.epsF - fMin)).cTilde x)‖) ''
        criticalRegionAcII C (shiftObjective P (C.epsF - fMin))
          Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu))
    (hbdd_phiGZI : ∀ nu, it.nu 0 ≤ nu → nu ≤ nuBar C MW Mc Mg sigmaMin sigmaMax →
      BddAbove ((fun x ↦ meritPhi P x nu) '' criticalRegionGZI P Z
        (optRegionIBound C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
          (noisyAcNormSupII C (shiftObjective P (C.epsF - fMin))
            Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
          (gradBarAcII C (shiftObjective P (C.epsF - fMin))
            Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) epsZ)))
    (hbdd_gradGZI : BddAbove ((fun x ↦ ‖gradient P.f x‖) '' criticalRegionGZI P Z
      (optRegionIBound C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
        (noisyAcNormSupII C (shiftObjective P (C.epsF - fMin))
          Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
        (gradBarAcII C (shiftObjective P (C.epsF - fMin))
          Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) epsZ))) :
    let c0 := C.epsF - fMin
    let P' := shiftObjective P c0
    let optB := optRegionIBound C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
      (noisyAcNormSupII C P' Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
      (gradBarAcII C P' Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) epsZ
    Filter.Frequently
        (fun k ↦ it.x k ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
        Filter.atTop ∧
      (∀ k0 ≥ k',
        it.x k0 ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu →
        ∀ k ≥ k0,
          rescaledMeritPhi P' (it.x k) (it.nu k) ≤
            feasRegionIIBound C P' Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu ∧
          it.x k ∈ criticalRegionAcII C P' Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) ∧
      (∀ k, it.nu k ≤ nuBar C MW Mc Mg sigmaMin sigmaMax) ∧
      (∃ k'', ∀ j ≥ k'', it.nu j = it.nu k'') ∧
      Filter.Frequently (fun k ↦ it.x k ∈ criticalRegionGZI P Z optB) Filter.atTop ∧
      (∀ k'', (∀ j ≥ k'', it.nu j = it.nu k'') →
        ∀ k0 ≥ k',
          it.x k0 ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu →
          ∀ k1 ≥ max k0 k'',
            it.x k1 ∈ criticalRegionGZI P Z optB →
            ∀ k ≥ k1,
              meritPhi P (it.x k) (it.nu k) ≤
                optRegionIIBound C P Z Lf MW Lc MA Mc Mg (it.nu 0) sigmaMin sigmaMax mu
                  optB (it.nu k'') ∧
              it.x k ∈ criticalRegionGZII P (it.nu k'')
                (optRegionIIBound C P Z Lf MW Lc MA Mc Mg (it.nu 0) sigmaMin sigmaMax mu
                  optB (it.nu k''))) := by
  dsimp only
  set c0 := C.epsF - fMin; set P' := shiftObjective P c0
  set optB := optRegionIBound C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
    (noisyAcNormSupII C P' Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
    (gradBarAcII C P' Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) epsZ
  obtain ⟨hfreqI, hfeasII⟩ :=
    final_convergence_feasibility hRun hSmooth hBdd hNoise hmu k' hbdd_phiI hbdd_gradI
  obtain ⟨k0Init, hk0Init_ge, hk0Init_mem⟩ := frequently_atTop.mp hfreqI k'
  have hfreqGZI := frequently_mem_criticalRegionGZI_shiftObjective hRun hSmooth hBdd hGrad hNoise
    hFull hZ hMW_pos hmu hInit hk0Init_ge hk0Init_mem hbdd_phiI hbdd_gradI hbdd_gradII hbdd_acII
  have hRun' := isByrdOmojokunRun_shiftObjective c0 hRun
  have hSmooth' := hasSmoothProblem_shiftObjective hSmooth c0
  have hBdd' := hasBoundedIterates_shiftObjective hBdd c0
  have hGrad' := hasBoundedGradIterates_shiftObjective hGrad c0
  have hNoise' := hasBoundedNoise_shiftObjective hNoise c0
  have hFull' := hasFullRankJacobian_shiftObjective hFull c0
  have hZ' := hasNullSpaceBasisBound_shiftObjective hZ c0
  have hbdd_gradGZI' : BddAbove ((fun x ↦ ‖gradient P'.f x‖) '' criticalRegionGZI P' Z optB) := by
    obtain ⟨G, hG⟩ := hbdd_gradGZI
    refine ⟨G, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    rw [criticalRegionGZI_shiftObjective] at hx
    dsimp only; rw [gradient_shiftObjective_eq]
    exact hG ⟨x, hx, rfl⟩
  have hpart4 :
      ∀ k'', (∀ j ≥ k'', it.nu j = it.nu k'') →
        ∀ k0 ≥ k',
          it.x k0 ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu →
          ∀ k1 ≥ max k0 k'',
            it.x k1 ∈ criticalRegionGZI P Z optB →
            ∀ k ≥ k1,
              meritPhi P (it.x k) (it.nu k) ≤
                optRegionIIBound C P Z Lf MW Lc MA Mc Mg (it.nu 0) sigmaMin sigmaMax mu
                  optB (it.nu k'') ∧
              it.x k ∈ criticalRegionGZII P (it.nu k'')
                (optRegionIIBound C P Z Lf MW Lc MA Mc Mg (it.nu 0) sigmaMin sigmaMax mu
                  optB (it.nu k'')) := by
    intro k'' hsettle k0 hk0_ge hk0_mem k1 hk1_ge hk1_mem
    have hk1_mem' : it.x k1 ∈ criticalRegionGZI P' Z optB := by
      rwa [criticalRegionGZI_shiftObjective]
    have hbdd_phiGZI' : BddAbove ((fun x ↦ meritPhi P' x (it.nu k'')) ''
        criticalRegionGZI P' Z optB) := by
      obtain ⟨M, hM⟩ := hbdd_phiGZI (it.nu k'') (hRun.nu_zero_le k'')
        (nu_le_nuBar hRun hBdd hGrad hFull hInit k'')
      refine ⟨M + c0, ?_⟩
      rintro r ⟨x, hx, rfl⟩
      rw [criticalRegionGZI_shiftObjective] at hx
      have h1 := hM ⟨x, hx, rfl⟩
      dsimp only at h1 ⊢
      rw [meritPhi_apply] at h1 ⊢
      rw [shiftObjective_f, shiftObjective_c]
      linarith only [h1]
    have hremGZ2' := remaining_criticalRegionGZII hRun' hSmooth' hBdd' hGrad' hNoise' hFull' hZ'
      hMW_pos hmu hInit ((le_max_right k0 k'').trans hk1_ge) hsettle
      (fun j hj ↦ (hfeasII k0 hk0_ge hk0_mem j ((le_max_left k0 k'').trans (hk1_ge.trans hj))).2)
      hbdd_gradII hbdd_acII hk1_mem' hbdd_phiGZI' hbdd_gradGZI'
    have hremGZ2 : ∀ k ≥ k1, it.x k ∈ criticalRegionGZII P (it.nu k'')
        (optRegionIIBound C P Z Lf MW Lc MA Mc Mg (it.nu 0) sigmaMin sigmaMax mu
          optB (it.nu k'')) := fun k hk ↦ by
      have hm := hremGZ2' k hk
      rw [mem_criticalRegionGZII_iff, meritPhi_apply, shiftObjective_f, shiftObjective_c] at hm
      rw [mem_criticalRegionGZII_iff, meritPhi_apply]
      have hphiBar_eq :
          phiBarGZI P' Z optB (it.nu k'') = phiBarGZI P Z optB (it.nu k'') + c0 := by
        rw [phiBarGZI_def, phiBarGZI_def]
        have hbdd := hbdd_phiGZI (it.nu k'') (hRun.nu_zero_le k'')
          (nu_le_nuBar hRun hBdd hGrad hFull hInit k'')
        have hne' :
            ((fun x ↦ meritPhi P' x (it.nu k'')) '' criticalRegionGZI P' Z optB).Nonempty :=
          ⟨meritPhi P' (it.x k1) (it.nu k''), it.x k1, hk1_mem', rfl⟩
        have hne :
            ((fun x ↦ meritPhi P x (it.nu k'')) '' criticalRegionGZI P Z optB).Nonempty :=
          ⟨meritPhi P (it.x k1) (it.nu k''), it.x k1, hk1_mem, rfl⟩
        have hle1 : sSup ((fun x ↦ meritPhi P' x (it.nu k'')) '' criticalRegionGZI P' Z optB) ≤
            sSup ((fun x ↦ meritPhi P x (it.nu k'')) '' criticalRegionGZI P Z optB) + c0 :=
          csSup_le hne' (fun r ⟨x, hx, hr⟩ ↦ by
            rw [← hr]
            rw [criticalRegionGZI_shiftObjective] at hx
            have h1 := le_csSup hbdd ⟨x, hx, rfl⟩
            dsimp only at h1 ⊢
            rw [meritPhi_apply] at h1 ⊢
            rw [shiftObjective_f, shiftObjective_c]
            linarith only [h1])
        have hle2 : sSup ((fun x ↦ meritPhi P x (it.nu k'')) '' criticalRegionGZI P Z optB) ≤
            sSup ((fun x ↦ meritPhi P' x (it.nu k'')) '' criticalRegionGZI P' Z optB) - c0 :=
          csSup_le hne (fun r ⟨x, hx, hr⟩ ↦ by
            rw [← hr]
            have hmem' : x ∈ criticalRegionGZI P' Z optB := by
              rwa [criticalRegionGZI_shiftObjective]
            have h1 := le_csSup hbdd_phiGZI' ⟨x, hmem', rfl⟩
            dsimp only at h1 ⊢
            rw [meritPhi_apply] at h1 ⊢
            rw [shiftObjective_f, shiftObjective_c] at h1
            linarith only [h1])
        linarith only [hle1, hle2]
      have hgBar_eq : gradBarGZI P' Z optB = gradBarGZI P Z optB := by
        rw [gradBarGZI_def, gradBarGZI_def]
        congr 1; ext r; constructor
        · rintro ⟨x, hx, rfl⟩
          rw [criticalRegionGZI_shiftObjective] at hx
          exact ⟨x, hx, by dsimp only; rw [gradient_shiftObjective_eq]⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, by rwa [criticalRegionGZI_shiftObjective], by
            dsimp only; rw [gradient_shiftObjective_eq]⟩
      have hopt2_eq :
          optRegionIIBound C P' Z Lf MW Lc MA Mc Mg (it.nu 0) sigmaMin sigmaMax mu optB
              (it.nu k'') =
            optRegionIIBound C P Z Lf MW Lc MA Mc Mg (it.nu 0) sigmaMin sigmaMax mu
              optB (it.nu k'') + c0 := by
        rw [optRegionIIBound_def, optRegionIIBound_def, hphiBar_eq, hgBar_eq]; ring
      rw [hopt2_eq] at hm
      linarith only [hm]
    intro k hk
    have hmem := hremGZ2 k hk
    refine ⟨?_, hmem⟩
    rw [hsettle k ((le_max_right k0 k'').trans (hk1_ge.trans hk))]
    exact mem_criticalRegionGZII_iff.mp hmem
  exact ⟨hfreqI, hfeasII, nu_le_nuBar hRun hBdd hGrad hFull hInit,
    exists_settling_iterate hRun hBdd hGrad hFull, hfreqGZI, hpart4⟩

/-- **Theorem 2 (Direct Unshifted Form when `f, f̃ ≥ 0`)**:
Under Assumptions 1–5 and `HasBoundedGradIterates` (`0 < MW`, `C.nuInit ≤ ν̄`, `μ > 0`), when
`0 ≤ P.f (it.x k)` and `0 ≤ P.fTilde (it.x k)` for all `k ≥ k'`, all four convergence parts (with
universally quantified entry indices `k₀ ≥ k'`, `k₁ ≥ max k₀ k''` and direct iterate bounds) hold
directly on `P` without objective shifting. -/
theorem final_convergence_theorem_of_nonneg {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E} {Z ZTilde : E → (K →L[ℝ] E)}
    {Lf Lc MA MW Mc Mg fMin sigmaMin sigmaMax epsZ mu : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg) (hNoise : HasBoundedNoise C P)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (hZ : HasNullSpaceBasisBound P Z ZTilde epsZ) (hMW_pos : 0 < MW) (hmu : 0 < mu)
    (hInit : C.nuInit ≤ nuBar C MW Mc Mg sigmaMin sigmaMax) (k' : ℕ)
    (hf_nn : ∀ k ≥ k', 0 ≤ P.f (it.x k))
    (hfTilde_nn : ∀ k ≥ k', 0 ≤ P.fTilde (it.x k))
    (hbdd_phiI : BddAbove {r | ∃ x ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu,
      ∃ nu ≥ it.nu k', r = rescaledMeritPhi P x nu})
    (hbdd_gradI : BddAbove ((fun x ↦ ‖gradient P.f x‖) ''
      criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu))
    (hbdd_gradII : BddAbove ((fun x ↦ ‖gradient P.f x‖) ''
      criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu))
    (hbdd_acII : BddAbove ((fun x ↦ ‖(P.ATilde x).adjoint (P.cTilde x)‖) ''
      criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu))
    (hbdd_phiGZI : ∀ nu, it.nu 0 ≤ nu → nu ≤ nuBar C MW Mc Mg sigmaMin sigmaMax →
      BddAbove ((fun x ↦ meritPhi P x nu) '' criticalRegionGZI P Z
        (optRegionIBound C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
          (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
          (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) epsZ)))
    (hbdd_gradGZI : BddAbove ((fun x ↦ ‖gradient P.f x‖) '' criticalRegionGZI P Z
      (optRegionIBound C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
        (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
        (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) epsZ))) :
    let optB := optRegionIBound C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
      (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
      (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) epsZ
    Filter.Frequently
        (fun k ↦ it.x k ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
        Filter.atTop ∧
      (∀ k0 ≥ k',
        it.x k0 ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu →
        ∀ k ≥ k0,
          rescaledMeritPhi P (it.x k) (it.nu k) ≤
            feasRegionIIBound C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu ∧
          it.x k ∈ criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) ∧
      (∀ k, it.nu k ≤ nuBar C MW Mc Mg sigmaMin sigmaMax) ∧
      (∃ k'', ∀ j ≥ k'', it.nu j = it.nu k'') ∧
      Filter.Frequently (fun k ↦ it.x k ∈ criticalRegionGZI P Z optB) Filter.atTop ∧
      (∀ k'', (∀ j ≥ k'', it.nu j = it.nu k'') →
        ∀ k0 ≥ k',
          it.x k0 ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu →
          ∀ k1 ≥ max k0 k'',
            it.x k1 ∈ criticalRegionGZI P Z optB →
            ∀ k ≥ k1,
              meritPhi P (it.x k) (it.nu k) ≤
                optRegionIIBound C P Z Lf MW Lc MA Mc Mg (it.nu 0) sigmaMin sigmaMax mu
                  optB (it.nu k'') ∧
              it.x k ∈ criticalRegionGZII P (it.nu k'')
                (optRegionIIBound C P Z Lf MW Lc MA Mc Mg (it.nu 0) sigmaMin sigmaMax mu
                  optB (it.nu k''))) := by
  dsimp only
  set optB := optRegionIBound C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
    (noisyAcNormSupII C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
    (gradBarAcII C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) epsZ
  have hfreqI := frequently_mem_criticalRegionAcI hRun hSmooth hBdd hNoise hmu k'
  have hfeasII :
      ∀ k0 ≥ k',
        it.x k0 ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu →
        ∀ k ≥ k0,
          rescaledMeritPhi P (it.x k) (it.nu k) ≤
            feasRegionIIBound C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu ∧
          it.x k ∈ criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu :=
    fun k0 hk0_ge hk0_mem k hk ↦
      ⟨rescaledMeritPhi_le_feasRegionIIBound_of_nonneg hRun hSmooth hBdd hNoise hmu hk0_ge hk0_mem
          hf_nn hfTilde_nn hbdd_phiI hbdd_gradI k hk,
        remaining_criticalRegionAcII hRun hSmooth hBdd hNoise hmu hk0_ge hk0_mem hf_nn hfTilde_nn
          hbdd_phiI hbdd_gradI k hk⟩
  obtain ⟨k0Init, hk0Init_ge, hk0Init_mem⟩ := frequently_atTop.mp hfreqI k'
  have hfreqGZI := frequently_mem_criticalRegionGZI_of_mem_AcII hRun hSmooth hBdd hGrad hNoise hFull
    hZ hMW_pos hmu hInit (fun j hj ↦ (hfeasII k0Init hk0Init_ge hk0Init_mem j hj).2)
    hbdd_gradII hbdd_acII
  have hpart4 :
      ∀ k'', (∀ j ≥ k'', it.nu j = it.nu k'') →
        ∀ k0 ≥ k',
          it.x k0 ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu →
          ∀ k1 ≥ max k0 k'',
            it.x k1 ∈ criticalRegionGZI P Z optB →
            ∀ k ≥ k1,
              meritPhi P (it.x k) (it.nu k) ≤
                optRegionIIBound C P Z Lf MW Lc MA Mc Mg (it.nu 0) sigmaMin sigmaMax mu
                  optB (it.nu k'') ∧
              it.x k ∈ criticalRegionGZII P (it.nu k'')
                (optRegionIIBound C P Z Lf MW Lc MA Mc Mg (it.nu 0) sigmaMin sigmaMax mu
                  optB (it.nu k'')) := by
    intro k'' hsettle k0 hk0_ge hk0_mem k1 hk1_ge hk1_mem k hk
    have hremGZ2 := remaining_criticalRegionGZII hRun hSmooth hBdd hGrad hNoise hFull hZ hMW_pos
      hmu hInit ((le_max_right k0 k'').trans hk1_ge) hsettle
      (fun j hj ↦ (hfeasII k0 hk0_ge hk0_mem j ((le_max_left k0 k'').trans (hk1_ge.trans hj))).2)
      hbdd_gradII hbdd_acII hk1_mem
      (hbdd_phiGZI (it.nu k'') (hRun.nu_zero_le k'') (nu_le_nuBar hRun hBdd hGrad hFull hInit k''))
      hbdd_gradGZI k hk
    refine ⟨?_, hremGZ2⟩
    rw [hsettle k ((le_max_right k0 k'').trans (hk1_ge.trans hk))]
    exact mem_criticalRegionGZII_iff.mp hremGZ2
  exact ⟨hfreqI, hfeasII, nu_le_nuBar hRun hBdd hGrad hFull hInit,
    exists_settling_iterate hRun hBdd hGrad hFull, hfreqGZI, hpart4⟩

end FinalTheorem

end Papers.arxiv_2411_02665
