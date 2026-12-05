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

public import Papers.arxiv_2411_02665.FeasibilityBounds

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Feasibility Convergence for the Noisy Byrd–Omojokun Algorithm

Formalization of Sections 3.1–3.2 (`\label{prop1}`–`\label{cor2}`) of `arXiv:2411.02665v1`
(`Noisy_BO.tex`): finite-time entry into Critical Region I of feasibility (Proposition 1),
displacement bound outside Critical Region I (Lemma 5), remaining in Critical Region II of
feasibility (Proposition 2), and constraint-violation bounds under full-rank Jacobians
(Corollary 2).

## Main declarations

- **Shift invariance helpers**: `hasSmoothProblem_shiftObjective`,
  `hasBoundedIterates_shiftObjective`, `hasBoundedNoise_shiftObjective`,
  `bddAbove_rescaledMeritPhi_shiftObjective`, `bddAbove_grad_shiftObjective`.
- **Proposition 1**: `feasErrorLevel_add_feasGamma_lt_noisyAc`,
  `not_all_rejected_of_delta_lower_bound`, `exists_ge_noisyAc_le`, `frequently_noisyAc_le`,
  `exists_ge_mem_criticalRegionAcI`, `frequently_mem_criticalRegionAcI`.
- **Lemma 5**: `displacement_bound_feasibility`.
- **Proposition 2**:
  `rescaledMeritPhi_le_feasRegionIIBound_of_nonneg`, `remaining_criticalRegionAcII`,
  `remaining_criticalRegionAcII_shiftObjective`.
- **Corollary 2**: `norm_c_le_of_mem_criticalRegionAcI`,
  `frequently_norm_c_le_repaired`, `norm_c_le_of_noisyAc_le`, `frequently_norm_c_le_of_noisyAc`.

## Source correspondence

- `Noisy_BO.tex` (`arXiv:2411.02665v1`): Proposition 1,
  Lemma 5, Proposition 2,
  and Corollary 2.

## Formalization Notes

- Proposition 2 bounds `‖c(x_k)‖ - ‖c(x_{k₁})‖` using `M_A + ε_A` for `‖D c(x_{k₁})‖` rather
  than `E_{Ac}^I`, explicitly requires `k₀ ≥ k'` (for `ν_k ≥ ν_{k'}`), nonnegativity of `f` and
  `f̃` (via `shiftObjective P (C.epsF - fMin)`), and `BddAbove` assumptions for `Φ̄_{Ac}^I(k')`
  and `Ḡ_{Ac}^I(k')`.
- Corollary 2's proof claims `x_k ∈ C_{Ac}^I(k')` implies `‖Ã_k^* c̃_k‖ < E_v(k') + γ_{k'}`; the
  repaired statement on `C_{Ac}^I(k')` adds `(ε_A M_c + ε_c M_A + ε_A ε_c) / σ_min`
  (`norm_c_le_of_mem_criticalRegionAcI`), while the unaugmented bound holds on the infinite
  subsequence satisfying `‖Ã_k^* c̃_k‖ ≤ E_v(k') + γ_{k'}` (`frequently_norm_c_le_of_noisyAc`).
-/

public section

open Filter InnerProductSpace Module

namespace Papers.arxiv_2411_02665

/-! ### 1. Shift Invariance and Adjoint Discrepancy Helpers -/

section Helpers

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma norm_adjoint_apply_le [CompleteSpace E] [CompleteSpace F]
    (A : E →L[ℝ] F) (c : F) : ‖A.adjoint c‖ ≤ ‖A‖ * ‖c‖ := by
  have hnorm : ‖A.adjoint‖ = ‖A‖ :=
    (ContinuousLinearMap.adjoint : (E →L[ℝ] F) ≃ₗᵢ⋆[ℝ] (F →L[ℝ] E)).norm_map A
  simpa only [hnorm] using A.adjoint.le_opNorm c

private lemma abs_norm_noisyAc_sub_norm_exactAc_le [CompleteSpace E] [CompleteSpace F]
    {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {MA MW Mc fMin : ℝ} (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hNoise : HasBoundedNoise C P) (k : ℕ) :
    |‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ -
        ‖(fderiv ℝ P.c (it.x k)).adjoint (P.c (it.x k))‖| ≤
      C.epsA * Mc + C.epsC * MA + C.epsA * C.epsC := by
  set x := it.x k; set AT := P.ATilde x; set cT := P.cTilde x
  have hA_eq : fderiv ℝ P.c x = AT - P.deltaA x := by rw [P.deltaA_apply]; abel
  have hc_eq : P.c x = cT - P.deltaC x := by rw [P.deltaC_apply]; abel
  have hexp : AT.adjoint cT - (fderiv ℝ P.c x).adjoint (P.c x) =
      AT.adjoint (P.deltaC x) + (P.deltaA x).adjoint cT - (P.deltaA x).adjoint (P.deltaC x) := by
    simp only [hA_eq, hc_eq, map_sub, sub_apply]; abel
  have h1 : ‖AT.adjoint (P.deltaC x)‖ ≤ MA * C.epsC :=
    (norm_adjoint_apply_le AT (P.deltaC x)).trans
      (mul_le_mul (hBdd.A_bound k) (hNoise.deltaC_bound x) (norm_nonneg _) hBdd.MA_nonneg)
  have h2 : ‖(P.deltaA x).adjoint cT‖ ≤ C.epsA * Mc :=
    (norm_adjoint_apply_le (P.deltaA x) cT).trans
      (mul_le_mul (hNoise.deltaA_bound x) (hBdd.c_bound k) (norm_nonneg _) C.epsA_nonneg)
  have h3 : ‖(P.deltaA x).adjoint (P.deltaC x)‖ ≤ C.epsA * C.epsC :=
    (norm_adjoint_apply_le (P.deltaA x) (P.deltaC x)).trans
      (mul_le_mul (hNoise.deltaA_bound x) (hNoise.deltaC_bound x) (norm_nonneg _) C.epsA_nonneg)
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [hexp]
  refine (norm_sub_le _ _).trans ?_
  have hadd := norm_add_le (AT.adjoint (P.deltaC x)) ((P.deltaA x).adjoint cT)
  linarith only [hadd, h1, h2, h3, mul_comm MA C.epsC]

private lemma criticalRegionAcI_shiftObjective [CompleteSpace E] [CompleteSpace F]
    (C : ByrdOmojokunConstants) (P : NoisyEqualityProblem E F)
    (Lf MW Lc MA Mc nu0 nuAnchor mu c₀ : ℝ) :
    criticalRegionAcI C (shiftObjective P c₀) Lf MW Lc MA Mc nu0 nuAnchor mu =
      criticalRegionAcI C P Lf MW Lc MA Mc nu0 nuAnchor mu := by
  ext x
  have hc : (shiftObjective P c₀).c = P.c := funext (shiftObjective_c P c₀)
  simp only [mem_criticalRegionAcI_iff, hc]

private lemma gradient_shiftObjective [CompleteSpace E] (P : NoisyEqualityProblem E F)
    (c₀ : ℝ) (x : E) : gradient (shiftObjective P c₀).f x = gradient P.f x := by
  rw [show (shiftObjective P c₀).f = fun z ↦ P.f z + c₀ from funext (shiftObjective_f P c₀)]
  simp [gradient]

/-- Shifting both `f` and `f̃` by a constant preserves `HasSmoothProblem`. -/
lemma hasSmoothProblem_shiftObjective [CompleteSpace E] {P : NoisyEqualityProblem E F}
    {Lf Lc : ℝ} (hSmooth : HasSmoothProblem P Lf Lc) (c₀ : ℝ) :
    HasSmoothProblem (shiftObjective P c₀) Lf Lc where
  Lf_nonneg := hSmooth.Lf_nonneg
  Lc_nonneg := hSmooth.Lc_nonneg
  f_diff := by
    rw [show (shiftObjective P c₀).f = fun x ↦ P.f x + c₀ from funext (shiftObjective_f P c₀)]
    exact hSmooth.f_diff.add_const c₀
  c_diff := by
    rw [show (shiftObjective P c₀).c = P.c from funext (shiftObjective_c P c₀)]
    exact hSmooth.c_diff
  grad_lip x y := by
    rw [gradient_shiftObjective, gradient_shiftObjective]; exact hSmooth.grad_lip x y
  jac_lip x y := by
    rw [show (shiftObjective P c₀).c = P.c from funext (shiftObjective_c P c₀)]
    exact hSmooth.jac_lip x y

/-- Shifting both `f` and `f̃` by `c₀` preserves `HasBoundedIterates` with lower bound
`fMin + c₀`. -/
lemma hasBoundedIterates_shiftObjective {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} {MA MW Mc fMin : ℝ}
    (hBdd : HasBoundedIterates P it MA MW Mc fMin) (c₀ : ℝ) :
    HasBoundedIterates (shiftObjective P c₀) it MA MW Mc (fMin + c₀) where
  MA_nonneg := hBdd.MA_nonneg
  MW_nonneg := hBdd.MW_nonneg
  Mc_nonneg := hBdd.Mc_nonneg
  A_bound k := by rw [shiftObjective_ATilde]; exact hBdd.A_bound k
  W_bound := hBdd.W_bound
  c_bound k := by rw [shiftObjective_cTilde]; exact hBdd.c_bound k
  f_bddBelow k := by rw [shiftObjective_fTilde]; linarith only [hBdd.f_bddBelow k]

/-- Shifting both `f` and `f̃` by `c₀` preserves `HasBoundedNoise`. -/
lemma hasBoundedNoise_shiftObjective [CompleteSpace E] {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} (hNoise : HasBoundedNoise C P) (c₀ : ℝ) :
    HasBoundedNoise C (shiftObjective P c₀) where
  deltaF_bound x := by rw [shiftObjective_deltaF]; exact hNoise.deltaF_bound x
  deltaC_bound x := by rw [shiftObjective_deltaC]; exact hNoise.deltaC_bound x
  deltaG_bound x := by rw [shiftObjective_deltaG]; exact hNoise.deltaG_bound x
  deltaA_bound x := by rw [shiftObjective_deltaA]; exact hNoise.deltaA_bound x

/-- Upper boundedness of `rescaledMeritPhi` on `C_{Ac}^I(k') × [ν_{k'}, ∞)` transfers across
constant objective shifts `shiftObjective P c₀` when `0 < ν_{k'}`. -/
lemma bddAbove_rescaledMeritPhi_shiftObjective [CompleteSpace E] [CompleteSpace F]
    {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ} (hnu : 0 < nuAnchor) (c₀ : ℝ)
    (hbdd : BddAbove {r | ∃ x ∈ criticalRegionAcI C P Lf MW Lc MA Mc nu0 nuAnchor mu,
      ∃ nu ≥ nuAnchor, r = rescaledMeritPhi P x nu}) :
    BddAbove {r | ∃ x ∈ criticalRegionAcI C (shiftObjective P c₀) Lf MW Lc MA Mc nu0 nuAnchor mu,
      ∃ nu ≥ nuAnchor, r = rescaledMeritPhi (shiftObjective P c₀) x nu} := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨M + |c₀| / nuAnchor, ?_⟩
  rintro r ⟨x, hx, nu, hnu_ge, rfl⟩
  rw [criticalRegionAcI_shiftObjective] at hx
  have hshift :
      rescaledMeritPhi (shiftObjective P c₀) x nu = rescaledMeritPhi P x nu + c₀ / nu := by
    rw [rescaledMeritPhi_apply, rescaledMeritPhi_apply, shiftObjective_f, shiftObjective_c]; ring
  rw [hshift]
  exact add_le_add (hM ⟨x, hx, nu, hnu_ge, rfl⟩)
    ((div_le_div_of_nonneg_right (le_abs_self c₀) (hnu.trans_le hnu_ge).le).trans
      (div_le_div_of_nonneg_left (abs_nonneg c₀) hnu hnu_ge))

/-- Upper boundedness of `‖∇ f(x)‖` on `C_{Ac}^I(k')` transfers across constant objective shifts
`shiftObjective P c₀`. -/
lemma bddAbove_grad_shiftObjective [CompleteSpace E] [CompleteSpace F]
    {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ} (c₀ : ℝ)
    (hbdd : BddAbove ((fun x ↦ ‖gradient P.f x‖) ''
      criticalRegionAcI C P Lf MW Lc MA Mc nu0 nuAnchor mu)) :
    BddAbove ((fun x ↦ ‖gradient (shiftObjective P c₀).f x‖) ''
      criticalRegionAcI C (shiftObjective P c₀) Lf MW Lc MA Mc nu0 nuAnchor mu) := by
  obtain ⟨G, hG⟩ := hbdd
  refine ⟨G, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  rw [criticalRegionAcI_shiftObjective] at hx
  dsimp only; rw [gradient_shiftObjective]
  exact hG ⟨x, hx, rfl⟩

end Helpers

/-! ### 2. Proposition 1: Finite-Time Entry to Critical Region I of Feasibility -/

section Proposition1

/-- Outside `C_{Ac}^I(k')`, the noisy feasibility gradient `‖Ã_k^* c̃_k‖` strictly exceeds
`E_v(k') + γ_{k'}`. -/
theorem feasErrorLevel_add_feasGamma_lt_noisyAc {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {Lf Lc MA MW Mc fMin mu : ℝ}
    (hBdd : HasBoundedIterates P it MA MW Mc fMin) (hNoise : HasBoundedNoise C P)
    {nu0 nuAnchor : ℝ} {k : ℕ}
    (hx : it.x k ∉ criticalRegionAcI C P Lf MW Lc MA Mc nu0 nuAnchor mu) :
    feasErrorLevel C Mc nuAnchor + feasGamma C Lf MW Lc MA Mc nu0 nuAnchor mu <
      ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ := by
  rw [mem_criticalRegionAcI_iff, not_le, feasRegionIBound_def] at hx
  linarith only [hx, (abs_le.mp (abs_norm_noisyAc_sub_norm_exactAc_le hBdd hNoise k)).1]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- If the trust-region radii `{Δ_k}` remain bounded below by `r > 0` for all `k ≥ KHat`, then
infinitely many steps are accepted (`π₀ < ρ_k`). -/
theorem not_all_rejected_of_delta_lower_bound {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    (hRun : IsByrdOmojokunRun C P it) {r : ℝ} (hr : 0 < r) {KHat : ℕ}
    (hdel : ∀ k ≥ KHat, r ≤ it.delta k) :
    ∀ N ≥ KHat, ∃ k ≥ N, C.pi0 < relaxedRatio C P (it.W k) (it.x k) (it.p k) (it.nu k) := by
  intro N hN
  by_contra! hrej
  have hpow : ∀ m : ℕ, it.delta (N + m) = it.delta N / C.tau ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rcases hRun.step_update (N + m) with ⟨hacc, _, _⟩ | ⟨_, _, hδ⟩
      · exact absurd hacc (hrej (N + m) (Nat.le_add_right N m)).not_gt
      · rw [← add_assoc, hδ, ih, pow_succ, div_div]
  obtain ⟨m, hm⟩ := (tendsto_atTop.mp
    (tendsto_pow_atTop_atTop_of_one_lt C.tau_gt_one) (it.delta N / r + 1)).exists
  have hlt : it.delta N / C.tau ^ m < r := by
    rw [div_lt_iff₀ (pow_pos C.tau_pos m)]
    have : it.delta N / r < C.tau ^ m := by linarith only [hm]
    rwa [div_lt_iff₀ hr, mul_comm] at this
  linarith only [hlt, hpow m ▸ hdel (N + m) (hN.trans (Nat.le_add_right N m))]

/-- Under Assumptions 1–3, for every `k'` and `K : ℕ`, there exists `k ≥ K` where the noisy
stationarity residual satisfies `‖Ã_k^* c̃_k‖ ≤ E_v(k') + γ_{k'}`. -/
theorem exists_ge_noisyAc_le {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} {Lf Lc MA MW Mc fMin mu : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin) (hNoise : HasBoundedNoise C P)
    (hmu : 0 < mu) (k' K : ℕ) :
    ∃ k ≥ K, ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ ≤
      feasErrorLevel C Mc (it.nu k') + feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu := by
  by_contra! hgt
  set K0 := max K k'
  set gam := feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu
  set dbar := feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gam
  have hgam_pos : 0 < gam := feasGamma_pos C hBdd.Mc_nonneg (hRun.nu_pos k') hmu
  have hgrad_k : ∀ k ≥ K0, feasErrorLevel C Mc (it.nu k) + gam <
      ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ := fun k hk ↦ by
    have h1 := hgt k ((le_max_left K k').trans hk)
    have h2 := feasErrorLevel_antitone C hBdd.Mc_nonneg (hRun.nu_pos k')
      (hRun.nu_mono ((le_max_right K k').trans hk))
    linarith only [h1, h2]
  have hAc0 : gam < ‖(P.ATilde (it.x K0)).adjoint (P.cTilde (it.x K0))‖ :=
    lt_of_le_of_lt (le_add_of_nonneg_left
      (feasErrorLevel_nonneg C hBdd.Mc_nonneg (hRun.nu_pos K0))) (hgrad_k K0 le_rfl)
  have hA_ne : P.ATilde (it.x K0) ≠ 0 := fun h0 ↦
    hgam_pos.not_gt (by simpa [h0] using hAc0)
  have hc_ne : P.cTilde (it.x K0) ≠ 0 := fun h0 ↦
    hgam_pos.not_gt (by simpa [h0] using hAc0)
  have hMA_pos : 0 < MA := (norm_pos_iff.mpr hA_ne).trans_le (hBdd.A_bound K0)
  have hMc_pos : 0 < Mc := (norm_pos_iff.mpr hc_ne).trans_le (hBdd.c_bound K0)
  have hM_pos : 0 < feasStepScale Lf MW Lc MA (it.nu 0) := by
    rw [feasStepScale_def]
    exact (sq_pos_of_pos hMA_pos).trans_le ((le_max_right Lc _).trans (le_max_right _ _))
  have hdbar_pos : 0 < dbar := by
    dsimp only [dbar]; rw [feasDeltaBar_def]
    have hp1 := C.pi1_pos; have hz := C.zeta_pos; have hxi := C.xi_pos
    have hm1 : (0 : ℝ) < max 1 Mc := zero_lt_one.trans_le (le_max_left 1 Mc)
    positivity
  obtain ⟨KHat, hKHat_ge, hdel_lb⟩ :=
    trustRegion_lower_bound_feasibility hRun hSmooth hBdd hNoise hgam_pos K0 hgrad_k
  set P' := shiftObjective P (-fMin)
  have hRun' := isByrdOmojokunRun_shiftObjective (-fMin) hRun
  have hBdd' : HasBoundedIterates P' it MA MW Mc 0 := by
    simpa using hasBoundedIterates_shiftObjective hBdd (-fMin)
  have hf'_nn : ∀ k, 0 ≤ P'.fTilde (it.x k) := hBdd'.f_bddBelow
  set drop := feasChi C Lf MW Lc MA Mc (it.nu 0) * mu ^ 2 +
    mu * Real.sqrt (feasChi C Lf MW Lc MA Mc (it.nu 0) ^ 2 *
      feasErrorLevel C Mc (it.nu k') ^ 2 +
      8 * feasChi C Lf MW Lc MA Mc (it.nu 0) * noiseErrorSum C (it.nu k'))
  have hchi_pos := feasChi_pos C hMc_pos hM_pos
  have hdrop_pos : 0 < drop := by dsimp only [drop]; positivity
  have hacc_drop : ∀ k ≥ KHat,
      C.pi0 < relaxedRatio C P (it.W k) (it.x k) (it.p k) (it.nu k) →
      noisyRescaledMeritPhi P' (it.x (k + 1)) (it.nu (k + 1)) ≤
        noisyRescaledMeritPhi P' (it.x k) (it.nu k) - drop := fun k hk hacc ↦ by
    have hacc' : C.pi0 < relaxedRatio C P' (it.W k) (it.x k) (it.p k) (it.nu k) := by
      rwa [shiftObjective_relaxedRatio]
    have hred := noisy_merit_reduction_feasibility hRun' hBdd' hmu
      ((le_max_right K k').trans (hKHat_ge.trans hk))
      (by rw [shiftObjective_ATilde, shiftObjective_cTilde]
          exact hgt k ((le_max_left K k').trans (hKHat_ge.trans hk)))
      (hdel_lb k hk).le hacc'
    have hmono := noisyRescaledMeritPhi_antitone_of_nonneg P' (hf'_nn (k + 1))
      (hRun'.nu_pos k) (hRun'.nu_le_succ k)
    linarith only [hmono, hred]
  have hstep_dec : ∀ k ≥ KHat, noisyRescaledMeritPhi P' (it.x (k + 1)) (it.nu (k + 1)) ≤
      noisyRescaledMeritPhi P' (it.x k) (it.nu k) := fun k hk ↦ by
    rcases hRun'.step_update k with ⟨hacc, _, _⟩ | ⟨_, hx, _⟩
    · rw [shiftObjective_relaxedRatio] at hacc
      linarith only [hacc_drop k hk hacc, hdrop_pos]
    · rw [hx]
      exact noisyRescaledMeritPhi_antitone_of_nonneg P' (hf'_nn k) (hRun'.nu_pos k)
        (hRun'.nu_le_succ k)
  have hle_of_le : ∀ {a b : ℕ}, KHat ≤ a → a ≤ b →
      noisyRescaledMeritPhi P' (it.x b) (it.nu b) ≤
        noisyRescaledMeritPhi P' (it.x a) (it.nu a) := fun {a b} ha hab ↦ by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (hstep_dec m (ha.trans hm)).trans ih
  have hiter : ∀ n : ℕ, ∃ M ≥ KHat, noisyRescaledMeritPhi P' (it.x M) (it.nu M) ≤
      noisyRescaledMeritPhi P' (it.x KHat) (it.nu KHat) - (n : ℝ) * drop := fun n ↦ by
    induction n with
    | zero => exact ⟨KHat, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨M, hM_ge, hM_le⟩ := ih
      obtain ⟨k, hk_ge, hacc⟩ := not_all_rejected_of_delta_lower_bound hRun
        (div_pos hdbar_pos C.tau_pos) (fun j hj ↦ (hdel_lb j hj).le) M hM_ge
      refine ⟨k + 1, hM_ge.trans (hk_ge.trans (Nat.le_succ k)), ?_⟩
      push_cast
      linarith only [hacc_drop k (hM_ge.trans hk_ge) hacc, hle_of_le hM_ge hk_ge, hM_le]
  obtain ⟨n, hn⟩ := exists_nat_gt (noisyRescaledMeritPhi P' (it.x KHat) (it.nu KHat) / drop)
  obtain ⟨M, _, hM_le⟩ := hiter n
  have hM_nn : 0 ≤ noisyRescaledMeritPhi P' (it.x M) (it.nu M) := by
    rw [noisyRescaledMeritPhi_apply]
    exact add_nonneg (mul_nonneg (div_nonneg zero_le_one (hRun'.nu_pos M).le) (hf'_nn M))
      (norm_nonneg _)
  linarith only [(div_lt_iff₀ hdrop_pos).mp hn, hM_le, hM_nn]

/-- Infinitely-often formulation of `exists_ge_noisyAc_le`. -/
theorem frequently_noisyAc_le {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} {Lf Lc MA MW Mc fMin mu : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin) (hNoise : HasBoundedNoise C P)
    (hmu : 0 < mu) (k' : ℕ) :
    Filter.Frequently (fun k ↦ ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ ≤
      feasErrorLevel C Mc (it.nu k') + feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
      Filter.atTop :=
  frequently_atTop.mpr (exists_ge_noisyAc_le hRun hSmooth hBdd hNoise hmu k')

/-- **Proposition 1 (`\label{prop1}`, Finite-Time Entry)**:
Under Assumptions 1–3, for every `k'` and `K : ℕ`, there exists `k ≥ K` with
`x_k ∈ C_{Ac}^I(k')`. -/
theorem exists_ge_mem_criticalRegionAcI {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {Lf Lc MA MW Mc fMin mu : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin) (hNoise : HasBoundedNoise C P)
    (hmu : 0 < mu) (k' K : ℕ) :
    ∃ k ≥ K, it.x k ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu := by
  obtain ⟨k, hk, hnoisy⟩ := exists_ge_noisyAc_le hRun hSmooth hBdd hNoise hmu k' K
  refine ⟨k, hk, ?_⟩
  by_contra hnot
  linarith only [hnoisy, feasErrorLevel_add_feasGamma_lt_noisyAc hBdd hNoise hnot]

/-- **Proposition 1 (`\label{prop1}`, Infinitely-Often Entry)**:
Under Assumptions 1–3, for every `k' : ℕ`, the iterates `{x_k}` visit `C_{Ac}^I(k')`
infinitely often. -/
theorem frequently_mem_criticalRegionAcI {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {Lf Lc MA MW Mc fMin mu : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin) (hNoise : HasBoundedNoise C P)
    (hmu : 0 < mu) (k' : ℕ) :
    Filter.Frequently
      (fun k ↦ it.x k ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
      Filter.atTop :=
  frequently_atTop.mpr (exists_ge_mem_criticalRegionAcI hRun hSmooth hBdd hNoise hmu k')

end Proposition1

/-! ### 3. Lemma 5: Displacement Bound Outside Critical Region I -/

section Lemma5

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Lemma 5 (`\label{disp_v}`, Displacement Bound Outside `C_{Ac}^I(k')`)**:
Under Assumptions 1–3, if `k' ≤ k₁`, `x_{k₁} ∈ C_{Ac}^I(k')`, `x_{k₁+1} ∉ C_{Ac}^I(k')`, and
`Δ_{k₁} < Δ̄_{k'}`, then there exists a minimal finite iterate `k₂ ≥ k₁ + 1` with
`Δ_{k₂} ≥ Δ̄_{k'}` or `x_{k₂} ∈ C_{Ac}^I(k')`, and for all `k` with `k₁ ≤ k ≤ k₂`,
`‖x_k - x_{k₁}‖ ≤ (τ / (τ - 1)) * Δ̄_{k'}`. -/
theorem displacement_bound_feasibility {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {Lf Lc MA MW Mc fMin mu : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin) (hNoise : HasBoundedNoise C P)
    (hmu : 0 < mu) {k' k1 : ℕ} (hk1 : k' ≤ k1)
    (hx1 : it.x k1 ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
    (hx1_succ : it.x (k1 + 1) ∉ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
    (hdel1 : it.delta k1 < feasDeltaBar C Lf MW Lc MA Mc (it.nu 0)
      (feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)) :
    ∃ k2 ≥ k1 + 1,
      (feasDeltaBar C Lf MW Lc MA Mc (it.nu 0)
          (feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) ≤ it.delta k2 ∨
        it.x k2 ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) ∧
      (∀ j, k1 + 1 ≤ j → j < k2 →
        it.delta j < feasDeltaBar C Lf MW Lc MA Mc (it.nu 0)
          (feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) ∧
        it.x j ∉ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) ∧
      ∀ k, k1 ≤ k → k ≤ k2 →
        ‖it.x k - it.x k1‖ ≤ (C.tau / (C.tau - 1)) *
          feasDeltaBar C Lf MW Lc MA Mc (it.nu 0)
            (feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) := by
  classical
  set gam := feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu
  set dbar := feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gam
  set C1 := criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu
  have hgam_pos : 0 < gam := feasGamma_pos C hBdd.Mc_nonneg (hRun.nu_pos k') hmu
  have hgrad_of : ∀ j ≥ k', it.x j ∉ C1 → feasErrorLevel C Mc (it.nu j) + gam <
      ‖(P.ATilde (it.x j)).adjoint (P.cTilde (it.x j))‖ := fun j hj hnot ↦ by
    have h1 := feasErrorLevel_add_feasGamma_lt_noisyAc hBdd hNoise hnot
    have h2 := feasErrorLevel_antitone C hBdd.Mc_nonneg (hRun.nu_pos k') (hRun.nu_mono hj)
    linarith only [h1, h2]
  have hex : ∃ m : ℕ, dbar ≤ it.delta (k1 + 1 + m) ∨ it.x (k1 + 1 + m) ∈ C1 := by
    by_contra! hnot
    have hpow : ∀ m : ℕ, it.delta (k1 + 1 + m) = C.tau ^ m * it.delta (k1 + 1) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hinc := (trustRegion_increase_feasibility hRun hSmooth hBdd hNoise hgam_pos
          (k1 + 1 + m) (hgrad_of _ (hk1.trans (by omega)) (hnot m).2) (hnot m).1.le).2.2
        rw [← add_assoc, hinc, ih, pow_succ]; ring
    obtain ⟨m, hm⟩ := (tendsto_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt C.tau_gt_one).atTop_mul_const
        (hRun.delta_pos (k1 + 1))) dbar).exists
    linarith only [hm, hpow m ▸ (hnot m).1]
  set k2 := k1 + 1 + Nat.find hex
  have hk2_spec : dbar ≤ it.delta k2 ∨ it.x k2 ∈ C1 := Nat.find_spec hex
  have hk2_min : ∀ j, k1 + 1 ≤ j → j < k2 → it.delta j < dbar ∧ it.x j ∉ C1 := fun j hj1 hj2 ↦ by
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
      exact (trustRegion_increase_feasibility hRun hSmooth hBdd hNoise hgam_pos j
        (hgrad_of j (hk1.trans hj1) hnot_j) hdel_j.le).2.2
  set N := k2 - k1
  have hpow_k1 : ∀ i, i ≤ N - 1 → it.delta (k1 + i) = C.tau ^ i * it.delta k1 := fun i hi ↦ by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← add_assoc, hstep_delta (k1 + i) (Nat.le_add_right k1 i) (by omega),
        ih (Nat.le_of_succ_le hi), pow_succ]; ring
  have hdel_pred : it.delta (k2 - 1) ≤ dbar := by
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

end Lemma5

/-! ### 4. Proposition 2: Remaining in Critical Region II of Feasibility -/

section Proposition2

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private lemma abs_noisyRescaledMeritPhi_sub_rescaledMeritPhi_le {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    (hRun : IsByrdOmojokunRun C P it) (hNoise : HasBoundedNoise C P)
    {k' j : ℕ} (hj : k' ≤ j) :
    |noisyRescaledMeritPhi P (it.x j) (it.nu j) - rescaledMeritPhi P (it.x j) (it.nu j)| ≤
      noiseErrorSum C (it.nu k') := by
  have hnu_pos : 0 < it.nu j := hRun.nu_pos j
  rw [noisyRescaledMeritPhi_apply, rescaledMeritPhi_apply]
  have hsplit :
      ((1 / it.nu j) * P.fTilde (it.x j) + ‖P.cTilde (it.x j)‖) -
          ((1 / it.nu j) * P.f (it.x j) + ‖P.c (it.x j)‖) =
        (1 / it.nu j) * P.deltaF (it.x j) + (‖P.cTilde (it.x j)‖ - ‖P.c (it.x j)‖) := by
    rw [P.deltaF_apply]; ring
  have hf_term : |(1 / it.nu j) * P.deltaF (it.x j)| ≤ C.epsF / it.nu j := by
    rw [abs_mul, abs_of_pos (div_pos one_pos hnu_pos), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (hNoise.deltaF_bound (it.x j)) hnu_pos.le
  have hc_term : |‖P.cTilde (it.x j)‖ - ‖P.c (it.x j)‖| ≤ C.epsC :=
    (abs_norm_sub_norm_le _ _).trans (by rw [← P.deltaC_apply]; exact hNoise.deltaC_bound (it.x j))
  rw [hsplit]
  have hsum : |(1 / it.nu j) * P.deltaF (it.x j) + (‖P.cTilde (it.x j)‖ - ‖P.c (it.x j)‖)| ≤
      noiseErrorSum C (it.nu j) := by
    rw [noiseErrorSum_def]; exact (abs_add_le _ _).trans (add_le_add hf_term hc_term)
  exact hsum.trans (noiseErrorSum_antitone C (hRun.nu_pos k') (hRun.nu_mono hj))

private lemma noisyRescaledMeritPhi_succ_le_of_accepted {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    (hRun : IsByrdOmojokunRun C P it) {k' j : ℕ} (hj : k' ≤ j)
    (hacc : C.pi0 < relaxedRatio C P (it.W j) (it.x j) (it.p j) (it.nu j)) :
    noisyRescaledMeritPhi P (it.x (j + 1)) (it.nu j) ≤
      noisyRescaledMeritPhi P (it.x j) (it.nu j) + 2 * noiseErrorSum C (it.nu k') := by
  set nuj := it.nu j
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
  have hdiv := div_lt_div_of_pos_right hared_gt hnu_pos
  have hlhs : (-2 * (C.epsF + nuj * C.epsC)) / nuj = -2 * noiseErrorSum C nuj := by
    rw [noiseErrorSum_def]; field_simp [hnu_pos.ne']
  have hrhs : ared P (it.x j) (it.p j) nuj / nuj =
      noisyRescaledMeritPhi P (it.x j) nuj - noisyRescaledMeritPhi P (it.x (j + 1)) nuj := by
    rw [hx_next, ared_apply, noisyMeritPhi_apply, noisyMeritPhi_apply,
      noisyRescaledMeritPhi_apply, noisyRescaledMeritPhi_apply]
    field_simp [hnu_pos.ne']
  rw [hlhs, hrhs] at hdiv
  linarith only [hdiv, noiseErrorSum_antitone C (hRun.nu_pos k') (hRun.nu_mono hj)]

private lemma noisyRescaledMeritPhi_le_of_tail {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {Lf Lc MA MW Mc fMin mu : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin) (hNoise : HasBoundedNoise C P)
    (hmu : 0 < mu) {k' a b : ℕ} (ha : k' ≤ a) (hab : a ≤ b)
    (hfTilde_nn : ∀ k ≥ k', 0 ≤ P.fTilde (it.x k))
    (hdel_a : feasDeltaBar C Lf MW Lc MA Mc (it.nu 0)
        (feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) / C.tau ≤ it.delta a)
    (hout : ∀ j, a ≤ j → j < b →
      it.x j ∉ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) :
    noisyRescaledMeritPhi P (it.x b) (it.nu b) ≤
      noisyRescaledMeritPhi P (it.x a) (it.nu a) := by
  set gam := feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu
  set dbar := feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gam
  have hgam_pos : 0 < gam := feasGamma_pos C hBdd.Mc_nonneg (hRun.nu_pos k') hmu
  have hgrad_of : ∀ j, a ≤ j → j < b → feasErrorLevel C Mc (it.nu k') + gam <
      ‖(P.ATilde (it.x j)).adjoint (P.cTilde (it.x j))‖ :=
    fun j hj1 hj2 ↦ feasErrorLevel_add_feasGamma_lt_noisyAc hBdd hNoise (hout j hj1 hj2)
  have hgrad_nu : ∀ j, a ≤ j → j < b → feasErrorLevel C Mc (it.nu j) + gam <
      ‖(P.ATilde (it.x j)).adjoint (P.cTilde (it.x j))‖ := fun j hj1 hj2 ↦ by
    have h2 := feasErrorLevel_antitone C hBdd.Mc_nonneg (hRun.nu_pos k')
      (hRun.nu_mono (ha.trans hj1))
    linarith only [hgrad_of j hj1 hj2, h2]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hdel_ind : ∀ i ≤ m, dbar / C.tau ≤ it.delta (a + i) := fun i hi ↦ by
    induction i with
    | zero => simpa using hdel_a
    | succ i ih =>
      rw [← add_assoc]
      have hprev := ih (Nat.le_of_succ_le hi)
      by_cases hle : it.delta (a + i) ≤ dbar
      · rw [(trustRegion_increase_feasibility hRun hSmooth hBdd hNoise hgam_pos (a + i)
          (hgrad_nu (a + i) (Nat.le_add_right a i) (by omega)) hle).2.2]
        exact hprev.trans (le_mul_of_one_le_left (hRun.delta_pos (a + i)).le C.tau_gt_one.le)
      · rcases hRun.step_update (a + i) with ⟨_, _, hδ⟩ | ⟨_, _, hδ⟩
        · rw [hδ]
          exact hprev.trans (le_mul_of_one_le_left (hRun.delta_pos (a + i)).le C.tau_gt_one.le)
        · rw [hδ]; exact (div_lt_div_of_pos_right (lt_of_not_ge hle) C.tau_pos).le
  have hphi_ind : ∀ i ≤ m, noisyRescaledMeritPhi P (it.x (a + i)) (it.nu (a + i)) ≤
      noisyRescaledMeritPhi P (it.x a) (it.nu a) := fun i hi ↦ by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← add_assoc]
      have hmono := noisyRescaledMeritPhi_antitone_of_nonneg P (hfTilde_nn (a + i + 1) (by omega))
        (hRun.nu_pos (a + i)) (hRun.nu_le_succ (a + i))
      have hstep : noisyRescaledMeritPhi P (it.x (a + i + 1)) (it.nu (a + i)) ≤
          noisyRescaledMeritPhi P (it.x (a + i)) (it.nu (a + i)) := by
        rcases hRun.step_update (a + i) with ⟨hacc, _, _⟩ | ⟨_, hx, _⟩
        · have hred := noisy_merit_reduction_feasibility hRun hBdd hmu
            (ha.trans (Nat.le_add_right a i)) (hgrad_of (a + i) (Nat.le_add_right a i) (by omega))
            (hdel_ind i (Nat.le_of_succ_le hi)) hacc
          have h1 : 0 ≤ feasChi C Lf MW Lc MA Mc (it.nu 0) * mu ^ 2 :=
            mul_nonneg (feasChi_nonneg C hBdd.Mc_nonneg) (sq_nonneg mu)
          linarith only [hred, h1, mul_nonneg hmu.le (Real.sqrt_nonneg
            (feasChi C Lf MW Lc MA Mc (it.nu 0) ^ 2 * feasErrorLevel C Mc (it.nu k') ^ 2 +
              8 * feasChi C Lf MW Lc MA Mc (it.nu 0) * noiseErrorSum C (it.nu k')))]
        · rw [hx]
      exact hmono.trans (hstep.trans (ih (Nat.le_of_succ_le hi)))
  exact hphi_ind m le_rfl

private lemma rescaledMeritPhi_sub_le_excursion {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {Lf Lc MA MW Mc fMin mu : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin) (hNoise : HasBoundedNoise C P)
    (hmu : 0 < mu) {k' k1 m : ℕ} (hk1 : k' ≤ k1) (hm : k1 ≤ m)
    (hf_nn : 0 ≤ P.f (it.x m))
    (hx1 : it.x k1 ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
    (hbdd_grad : BddAbove ((fun x ↦ ‖gradient P.f x‖) ''
      criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu))
    (hdisp : ‖it.x m - it.x k1‖ ≤ (C.tau / (C.tau - 1)) *
      feasDeltaBar C Lf MW Lc MA Mc (it.nu 0)
        (feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)) :
    rescaledMeritPhi P (it.x m) (it.nu m) ≤
      rescaledMeritPhi P (it.x k1) (it.nu k1) +
        excursionAcII C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu
          (gradBarAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) := by
  set d := it.x m - it.x k1
  set step := (C.tau / (C.tau - 1)) *
    feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) (feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
  set gBar := gradBarAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu
  have hstep_nn : 0 ≤ step := mul_nonneg (div_nonneg C.tau_pos.le C.tau_sub_one_pos.le)
    (feasDeltaBar_nonneg C (feasGamma_pos C hBdd.Mc_nonneg (hRun.nu_pos k') hmu).le)
  have hg_le : ‖gradient P.f (it.x k1)‖ ≤ gBar := by
    dsimp only [gBar]; rw [gradBarAcI_def]; exact le_csSup hbdd_grad ⟨it.x k1, hx1, rfl⟩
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
  have hnu_k1 := hRun.nu_pos k1
  have hnu_k' := hRun.nu_pos k'
  have hphi_sub : rescaledMeritPhi P (it.x m) (it.nu m) - rescaledMeritPhi P (it.x k1) (it.nu k1) ≤
      (1 / it.nu k1) * (P.f (it.x m) - P.f (it.x k1)) + (‖P.c (it.x m)‖ - ‖P.c (it.x k1)‖) := by
    rw [rescaledMeritPhi_apply, rescaledMeritPhi_apply]
    linarith only [mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left zero_le_one hnu_k1 (hRun.nu_mono hm)) hf_nn]
  have hrhs_nn : 0 ≤ gBar * step + Lf * step ^ 2 :=
    add_nonneg (mul_nonneg ((norm_nonneg _).trans hg_le) hstep_nn)
      (mul_nonneg hSmooth.Lf_nonneg (sq_nonneg step))
  have hf_term : (1 / it.nu k1) * (P.f (it.x m) - P.f (it.x k1)) ≤
      (1 / it.nu k') * (gBar * step + Lf * step ^ 2) :=
    (mul_le_mul_of_nonneg_left hf_diff_le (div_pos one_pos hnu_k1).le).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_one hnu_k' (hRun.nu_mono hk1)) hrhs_nn)
  have hex_eq : (1 / it.nu k') * (gBar * step + Lf * step ^ 2) +
      ((MA + C.epsA) * step + Lc * step ^ 2) =
      excursionAcII C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu gBar := by
    rw [excursionAcII_def]; ring
  linarith only [hphi_sub, hf_term, hc_diff_le, hex_eq]

/-- **Proposition 2 (`\label{prop2}`, Rescaled Merit Upper Bound)**:
Under Assumptions 1–3, if `k' ≤ k₀`, `x_{k₀} ∈ C_{Ac}^I(k')`, `f(x_k) ≥ 0` and `f̃(x_k) ≥ 0` for
all `k ≥ k'`, and both `Φ̄_{Ac}^I(k')` and `Ḡ_{Ac}^I(k')` are bounded above, then for all
`k ≥ k₀`, `Φ(x_k, ν_k) ≤ E_{Ac}^{II}(k')`. -/
theorem rescaledMeritPhi_le_feasRegionIIBound_of_nonneg {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {Lf Lc MA MW Mc fMin mu : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin) (hNoise : HasBoundedNoise C P)
    (hmu : 0 < mu) {k' k0 : ℕ} (hk0 : k' ≤ k0)
    (hx0 : it.x k0 ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
    (hf_nn : ∀ k ≥ k', 0 ≤ P.f (it.x k))
    (hfTilde_nn : ∀ k ≥ k', 0 ≤ P.fTilde (it.x k))
    (hbdd_phi : BddAbove {r | ∃ x ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu,
      ∃ nu ≥ it.nu k', r = rescaledMeritPhi P x nu})
    (hbdd_grad : BddAbove ((fun x ↦ ‖gradient P.f x‖) ''
      criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)) :
    ∀ k ≥ k0, rescaledMeritPhi P (it.x k) (it.nu k) ≤
      feasRegionIIBound C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu := by
  classical
  intro k hk
  set C1 := criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu
  set phiBar := phiBarAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu
  set gBar := gradBarAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu
  set exc := excursionAcII C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu gBar
  set ek' := noiseErrorSum C (it.nu k')
  set gam := feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu
  set dbar := feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gam
  have hek_nn : 0 ≤ ek' := noiseErrorSum_nonneg C (hRun.nu_pos k')
  have hdbar_nn : 0 ≤ dbar :=
    feasDeltaBar_nonneg C (feasGamma_pos C hBdd.Mc_nonneg (hRun.nu_pos k') hmu).le
  have hphi_mem : ∀ {j}, k' ≤ j → it.x j ∈ C1 →
      rescaledMeritPhi P (it.x j) (it.nu j) ≤ phiBar := fun {j} hj hmem ↦ by
    dsimp only [phiBar]; rw [phiBarAcI_def]
    exact le_csSup hbdd_phi ⟨it.x j, hmem, it.nu j, hRun.nu_mono hj, rfl⟩
  have hE2_eq := feasRegionIIBound_def C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu
  by_cases hxk : it.x k ∈ C1
  · linarith only [hphi_mem (hk0.trans hk) hxk, le_max_right exc (2 * ek'), hek_nn, hE2_eq]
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
    have hk1' : k' ≤ k1 := hk0.trans hk1_lo
    have hdk := (abs_le.mp (abs_noisyRescaledMeritPhi_sub_rescaledMeritPhi_le hRun hNoise
      (hk0.trans hk))).1
    by_cases hdel_k1 : dbar ≤ it.delta k1
    · have hk1_acc : C.pi0 < relaxedRatio C P (it.W k1) (it.x k1) (it.p k1) (it.nu k1) := by
        rcases hRun.step_update k1 with ⟨hacc, _, _⟩ | ⟨_, hx, _⟩
        · exact hacc
        · exfalso; exact hx1_succ (hx ▸ hx1)
      have hdel_k1_succ : dbar / C.tau ≤ it.delta (k1 + 1) := by
        rcases hRun.step_update k1 with ⟨_, _, hδ⟩ | ⟨hle, _, _⟩
        · rw [hδ]
          exact (div_le_self hdbar_nn C.tau_gt_one.le).trans
            ((le_mul_of_one_le_left hdbar_nn C.tau_gt_one.le).trans
              (mul_le_mul_of_nonneg_left hdel_k1 C.tau_pos.le))
        · exact absurd hk1_acc hle.not_gt
      have htail := noisyRescaledMeritPhi_le_of_tail hRun hSmooth hBdd hNoise hmu (a := k1 + 1)
        (b := k) (by omega) hk1_lt hfTilde_nn hdel_k1_succ
        (fun j hj1 hj2 ↦ hout j (by omega) hj2.le)
      have hmono := noisyRescaledMeritPhi_antitone_of_nonneg P (hfTilde_nn (k1 + 1) (by omega))
        (hRun.nu_pos k1) (hRun.nu_le_succ k1)
      have hdk1 := (abs_le.mp (abs_noisyRescaledMeritPhi_sub_rescaledMeritPhi_le hRun hNoise
        hk1')).2
      linarith only [hdk, htail, hmono, noisyRescaledMeritPhi_succ_le_of_accepted hRun hk1' hk1_acc,
        hdk1, hphi_mem hk1' hx1, le_max_right exc (2 * ek'), hE2_eq]
    · obtain ⟨k2, hk2_ge, hk2_spec, _, hdisp⟩ := displacement_bound_feasibility hRun hSmooth
        hBdd hNoise hmu hk1' hx1 hx1_succ (lt_of_not_ge hdel_k1)
      by_cases hk_le : k ≤ k2
      · have hexc := rescaledMeritPhi_sub_le_excursion hRun hSmooth hBdd hNoise hmu hk1'
          hk1_lt.le (hf_nn k (hk0.trans hk)) hx1 hbdd_grad (hdisp k hk1_lt.le hk_le)
        linarith only [hexc, hphi_mem hk1' hx1, le_max_left exc (2 * ek'), hek_nn, hE2_eq]
      · have hk2_lt : k2 < k := lt_of_not_ge hk_le
        have hdel_k2 := hk2_spec.resolve_right (hout k2 (by omega) hk2_lt.le)
        have htail := noisyRescaledMeritPhi_le_of_tail hRun hSmooth hBdd hNoise hmu (a := k2)
          (b := k) (by omega) hk2_lt.le hfTilde_nn
          ((div_le_self hdbar_nn C.tau_gt_one.le).trans hdel_k2)
          (fun j hj1 hj2 ↦ hout j (by omega) hj2.le)
        have hdk2 := (abs_le.mp (abs_noisyRescaledMeritPhi_sub_rescaledMeritPhi_le hRun hNoise
          (k' := k') (hk1'.trans (Nat.le_of_succ_le hk2_ge)))).2
        have hexc2 := rescaledMeritPhi_sub_le_excursion hRun hSmooth hBdd hNoise hmu hk1'
          (Nat.le_of_succ_le hk2_ge) (hf_nn k2 (hk1'.trans (Nat.le_of_succ_le hk2_ge)))
          hx1 hbdd_grad (hdisp k2 (Nat.le_of_succ_le hk2_ge) le_rfl)
        linarith only [hdk, htail, hdk2, hexc2, hphi_mem hk1' hx1,
          le_max_left exc (2 * ek'), hE2_eq]

/-- **Proposition 2 (`\label{prop2}`, Remaining in `C_{Ac}^{II}(k')`)**:
Under the hypotheses of `rescaledMeritPhi_le_feasRegionIIBound_of_nonneg`, once an iterate at
`k₀ ≥ k'` enters `C_{Ac}^I(k')`, every subsequent iterate remains in `C_{Ac}^{II}(k')`. -/
theorem remaining_criticalRegionAcII {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {Lf Lc MA MW Mc fMin mu : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin) (hNoise : HasBoundedNoise C P)
    (hmu : 0 < mu) {k' k0 : ℕ} (hk0 : k' ≤ k0)
    (hx0 : it.x k0 ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)
    (hf_nn : ∀ k ≥ k', 0 ≤ P.f (it.x k))
    (hfTilde_nn : ∀ k ≥ k', 0 ≤ P.fTilde (it.x k))
    (hbdd_phi : BddAbove {r | ∃ x ∈ criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu,
      ∃ nu ≥ it.nu k', r = rescaledMeritPhi P x nu})
    (hbdd_grad : BddAbove ((fun x ↦ ‖gradient P.f x‖) ''
      criticalRegionAcI C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu)) :
    ∀ k ≥ k0, it.x k ∈ criticalRegionAcII C P Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu := by
  intro k hk
  rw [mem_criticalRegionAcII_iff]
  exact ⟨it.nu k, hRun.nu_mono (hk0.trans hk),
    rescaledMeritPhi_le_feasRegionIIBound_of_nonneg hRun hSmooth hBdd hNoise hmu hk0 hx0 hf_nn
      hfTilde_nn hbdd_phi hbdd_grad k hk⟩

/-- **Proposition 2 (Shifted Objective Form)**: for any problem satisfying Assumptions 1–3,
shifting by `c₀ := ε_f - f_min` ensures both `(shiftObjective P c₀).f (x_k) ≥ 0` and
`(shiftObjective P c₀).fTilde (x_k) ≥ 0` for all `k`, so all iterates after `k₀ ≥ k'` remain in
`C_{Ac}^{II}(k')` for `shiftObjective P (C.epsF - fMin)` assuming `BddAbove` on its shifted
critical region. -/
theorem remaining_criticalRegionAcII_shiftObjective {C : ByrdOmojokunConstants}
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
      it.x k ∈ criticalRegionAcII C (shiftObjective P (C.epsF - fMin))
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
    rwa [criticalRegionAcI_shiftObjective]
  exact remaining_criticalRegionAcII (isByrdOmojokunRun_shiftObjective c0 hRun)
    (hasSmoothProblem_shiftObjective hSmooth c0) hBdd' hNoise' hmu hk0 hx0' hf_nn hfTilde_nn
    hbdd_phi hbdd_grad

end Proposition2

/-! ### 5. Corollary 2: Constraint Violation Bounds under Full Rank -/

section Corollary2

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private lemma sigmaMin_mul_norm_le_norm_adjoint (A : E →L[ℝ] F) {sigmaMin : ℝ}
    (hsv : ∀ i : ℕ, i < finrank ℝ F → sigmaMin ≤ (A : E →ₗ[ℝ] F).singularValues i) (c : F) :
    sigmaMin * ‖c‖ ≤ ‖A.adjoint c‖ := by
  by_cases hdim : finrank ℝ F = 0
  · have := Module.finrank_zero_iff.mp hdim
    simp [Subsingleton.elim c 0]
  · set n := finrank ℝ F - 1
    have hn_lt : n < finrank ℝ F := Nat.sub_lt (Nat.pos_of_ne_zero hdim) zero_lt_one
    set B : F →ₗ[ℝ] E := LinearMap.adjoint (A : E →ₗ[ℝ] F)
    have hc_mem : c ∈ B.rightSingularBasis.spanIndices {i | (i : ℕ) ≤ n} := by
      rw [OrthonormalBasis.mem_spanIndices_iff]
      exact fun i hi ↦ False.elim (hi (Nat.le_pred_of_lt i.isLt))
    have hmul := LinearMap.singularValues_mul_norm_le_norm_apply B hc_mem
    have hsv_eq : B.singularValues n = (A : E →ₗ[ℝ] F).singularValues n :=
      LinearMap.singularValues_adjoint (A : E →ₗ[ℝ] F) ▸ rfl
    have hB_eq : B c = A.adjoint c := by
      dsimp only [B]; rw [ContinuousLinearMap.adjoint_toLinearMap]; rfl
    rw [hB_eq] at hmul
    exact (mul_le_mul_of_nonneg_right (hsv_eq ▸ hsv n hn_lt) (norm_nonneg c)).trans hmul

private lemma norm_c_le_of_norm_adjoint_le {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {sigmaMin sigmaMax B : ℝ} (hNoise : HasBoundedNoise C P)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax) {k : ℕ}
    (hnoisy : ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ ≤ B) :
    ‖P.c (it.x k)‖ ≤ B / sigmaMin + C.epsC := by
  have hsv := sigmaMin_mul_norm_le_norm_adjoint (P.ATilde (it.x k))
    (hFull.singularValues_ge k) (P.cTilde (it.x k))
  have hcT_le : ‖P.cTilde (it.x k)‖ ≤ B / sigmaMin :=
    (le_div_iff₀' hFull.sigmaMin_pos).mpr (hsv.trans hnoisy)
  have hc_eq : P.c (it.x k) = P.cTilde (it.x k) - P.deltaC (it.x k) := by
    rw [P.deltaC_apply]; abel
  calc ‖P.c (it.x k)‖ = ‖P.cTilde (it.x k) - P.deltaC (it.x k)‖ := by rw [hc_eq]
    _ ≤ ‖P.cTilde (it.x k)‖ + ‖P.deltaC (it.x k)‖ := norm_sub_le _ _
    _ ≤ B / sigmaMin + C.epsC := add_le_add hcT_le (hNoise.deltaC_bound (it.x k))

/-- **Corollary 2 (Repaired Pointwise Bound on `C_{Ac}^I(k')`)**:
Under Assumptions 2–4, every iterate `x_k ∈ C_{Ac}^I(k')` satisfies
`‖c(x_k)‖ ≤ (E_{Ac}^I(k') + ε_A M_c + ε_c M_A + ε_A ε_c) / σ_min + ε_c`. -/
theorem norm_c_le_of_mem_criticalRegionAcI {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {Lf Lc MA MW Mc fMin mu sigmaMin sigmaMax : ℝ}
    (hBdd : HasBoundedIterates P it MA MW Mc fMin) (hNoise : HasBoundedNoise C P)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    {nu0 nuAnchor : ℝ} {k : ℕ}
    (hx : it.x k ∈ criticalRegionAcI C P Lf MW Lc MA Mc nu0 nuAnchor mu) :
    ‖P.c (it.x k)‖ ≤
      (feasRegionIBound C Lf MW Lc MA Mc nu0 nuAnchor mu +
        C.epsA * Mc + C.epsC * MA + C.epsA * C.epsC) / sigmaMin + C.epsC := by
  rw [mem_criticalRegionAcI_iff] at hx
  have hdiff := (abs_le.mp (abs_norm_noisyAc_sub_norm_exactAc_le hBdd hNoise k)).2
  exact norm_c_le_of_norm_adjoint_le hNoise hFull (by linarith only [hx, hdiff])

/-- **Corollary 2 (Repaired Infinitely-Often Bound)**:
Under Assumptions 1–4, infinitely many iterates satisfy
`‖c(x_k)‖ ≤ (E_{Ac}^I(k') + ε_A M_c + ε_c M_A + ε_A ε_c) / σ_min + ε_c`. -/
theorem frequently_norm_c_le_repaired {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {Lf Lc MA MW Mc fMin mu sigmaMin sigmaMax : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin) (hNoise : HasBoundedNoise C P)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax) (hmu : 0 < mu) (k' : ℕ) :
    Filter.Frequently (fun k ↦ ‖P.c (it.x k)‖ ≤
      (feasRegionIBound C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu +
        C.epsA * Mc + C.epsC * MA + C.epsA * C.epsC) / sigmaMin + C.epsC) Filter.atTop :=
  (frequently_mem_criticalRegionAcI hRun hSmooth hBdd hNoise hmu k').mono
    fun _ hx ↦ norm_c_le_of_mem_criticalRegionAcI hBdd hNoise hFull hx

/-- **Corollary 2 (`\label{cor2}`, Tight Pointwise Bound under Noisy Residual Threshold)**:
Under Assumptions 3–4, whenever `‖Ã_k^* c̃_k‖ ≤ E_v(k') + γ_{k'}`,
`‖c(x_k)‖ ≤ (E_v(k') + γ_{k'}) / σ_min + ε_c`. -/
theorem norm_c_le_of_noisyAc_le {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {Lf Lc MA MW Mc mu sigmaMin sigmaMax : ℝ}
    (hNoise : HasBoundedNoise C P) (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    {nu0 nuAnchor : ℝ} {k : ℕ}
    (hnoisy : ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ ≤
      feasErrorLevel C Mc nuAnchor + feasGamma C Lf MW Lc MA Mc nu0 nuAnchor mu) :
    ‖P.c (it.x k)‖ ≤
      (feasErrorLevel C Mc nuAnchor + feasGamma C Lf MW Lc MA Mc nu0 nuAnchor mu) / sigmaMin +
        C.epsC :=
  norm_c_le_of_norm_adjoint_le hNoise hFull hnoisy

/-- **Corollary 2 (`\label{cor2}`, Tight Infinitely-Often Bound)**:
Under Assumptions 1–4, for every `k' : ℕ`, infinitely many iterates satisfy
`‖c(x_k)‖ ≤ (E_v(k') + γ_{k'}) / σ_min + ε_c`. -/
theorem frequently_norm_c_le_of_noisyAc {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {Lf Lc MA MW Mc fMin mu sigmaMin sigmaMax : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin) (hNoise : HasBoundedNoise C P)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax) (hmu : 0 < mu) (k' : ℕ) :
    Filter.Frequently (fun k ↦ ‖P.c (it.x k)‖ ≤
      (feasErrorLevel C Mc (it.nu k') + feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) /
        sigmaMin + C.epsC) Filter.atTop :=
  (frequently_noisyAc_le hRun hSmooth hBdd hNoise hmu k').mono
    fun _ hnoisy ↦ norm_c_le_of_noisyAc_le hNoise hFull hnoisy

end Corollary2

end Papers.arxiv_2411_02665
