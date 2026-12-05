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

import PaperLib.Optimization.TrustRegion.CauchyReduction
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Optimality-Phase Bounds for the Noisy Byrd–Omojokun Algorithm

Formalization of `arXiv:2411.02665v1` (`Noisy_BO.tex`, Section 3.3): tangential Cauchy decrease
(Lemma 6), normal-step bound via singular values (Lemma 7), penalty boundedness, settling
iterate, and predicted-reduction comparison
(Lemma 8), tangential trust-region increase and lower bound (Lemma 9; Corollary 3), and
tangential merit reduction (Lemma 10).

## Formalization Notes
- Lemma 8: `it.nu k ≤ nuBar` holds unconditionally as
  `it.nu k ≤ max C.nuInit nuBar` and reduces to `nu_le_nuBar` under `C.nuInit ≤ nuBar`;
  Section 3.3 relies on `HasBoundedGradIterates` (`‖g̃_k‖ ≤ M_g`, omitted from Assumption 2).
- Lemma 9 / Corollary 3 / Lemma 10: `trustRegion_increase_tangential`,
  `trustRegion_lower_bound_tangential`, and Lemma 10 require `0 < MW` (so `0 < feasModelLip`,
  `0 < tangDeltaHat`, and `0 < tangTheta`), `HasNoisyNullSpaceBasis`, and `C.nuInit ≤ nuBar`
  (with `nuSettled ≤ nuBar` in Lemma 10); `min_tangDeltaHat_eq` adds `it.W k ≠ 0` as a Lean
  division-by-zero guard.
-/

public section

open Filter InnerProductSpace Module

namespace Papers.arxiv_2411_02665

lemma normalStepBound_pos {sigmaMin sigmaMax : ℝ} (hmin : 0 < sigmaMin)
    (hmax : sigmaMin ≤ sigmaMax) : 0 < normalStepBound sigmaMin sigmaMax := by
  rw [normalStepBound_def]
  have hm : 0 < min (1 : ℝ) ((sigmaMax / sigmaMin) ^ (-2 : ℝ) / 2) :=
    lt_min one_pos (div_pos (Real.rpow_pos_of_pos (div_pos (hmin.trans_le hmax) hmin) _) two_pos)
  exact div_pos two_pos (mul_pos hmin hm)

lemma nuBar_nonneg (C : ByrdOmojokunConstants) {MW Mc Mg sigmaMin sigmaMax : ℝ} (hMW : 0 ≤ MW)
    (hMc : 0 ≤ Mc) (hMg : 0 ≤ Mg) (hmin : 0 < sigmaMin) (hmax : sigmaMin ≤ sigmaMax) :
    0 ≤ nuBar C MW Mc Mg sigmaMin sigmaMax := by
  rw [nuBar_def]; have := normalStepBound_pos hmin hmax; have := C.tau_pos
  have := C.one_sub_pi1_pos; positivity

lemma predHredScale_pos (C : ByrdOmojokunConstants) {MW Mc Mg nu0 sigmaMin sigmaMax : ℝ}
    (hMW : 0 ≤ MW) (hMc : 0 ≤ Mc) (hMg : 0 ≤ Mg) (hnu0 : 0 < nu0) (hmin : 0 < sigmaMin)
    (hmax : sigmaMin ≤ sigmaMax) : 0 < predHredScale C MW Mc Mg nu0 sigmaMin sigmaMax := by
  rw [predHredScale_def]; have := normalStepBound_pos hmin hmax; have := C.pi1_pos; positivity

lemma predHredScale_le_one (C : ByrdOmojokunConstants) {MW Mc Mg nu0 sigmaMin sigmaMax : ℝ}
    (hMW : 0 ≤ MW) (hMc : 0 ≤ Mc) (hMg : 0 ≤ Mg) (hnu0 : 0 < nu0) (hmin : 0 < sigmaMin)
    (hmax : sigmaMin ≤ sigmaMax) : predHredScale C MW Mc Mg nu0 sigmaMin sigmaMax ≤ 1 := by
  rw [predHredScale_def]; have := normalStepBound_pos hmin hmax; have := C.pi1_pos
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

lemma feasModelLip_pos_of_pos {Lf MW Lc nu : ℝ} (hLf : 0 ≤ Lf) (hMW : 0 < MW) :
    0 < feasModelLip Lf MW Lc nu := by
  rw [feasModelLip_def]; exact (add_pos_of_nonneg_of_pos hLf hMW).trans_le (le_max_left _ _)

lemma feasModelLip_mono_right {Lf MW Lc : ℝ} (hLc : 0 ≤ Lc) {nu1 nu2 : ℝ} (hle : nu1 ≤ nu2) :
    feasModelLip Lf MW Lc nu1 ≤ feasModelLip Lf MW Lc nu2 := by
  rw [feasModelLip_def, feasModelLip_def]
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_right hle hLc)

lemma tangErrorLevel_nonneg (C : ByrdOmojokunConstants) {MW Mc Mg nu0 sigmaMin sigmaMax : ℝ}
    (hMW : 0 ≤ MW) (hMc : 0 ≤ Mc) (hMg : 0 ≤ Mg) (hnu0 : 0 < nu0) (hmin : 0 < sigmaMin)
    (hmax : sigmaMin ≤ sigmaMax) : 0 ≤ tangErrorLevel C MW Mc Mg nu0 sigmaMin sigmaMax := by
  rw [tangErrorLevel_def]; have := predHredScale_pos C hMW hMc hMg hnu0 hmin hmax
  have := nuBar_nonneg C hMW hMc hMg hmin hmax; have := C.xi_pos
  have := C.one_sub_zeta_pos; have := C.epsG_nonneg; have := C.epsA_nonneg; positivity

lemma tangTheta_pos (C : ByrdOmojokunConstants) {Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax : ℝ}
    (hLf : 0 ≤ Lf) (hMW : 0 < MW) (hMc : 0 ≤ Mc) (hMg : 0 ≤ Mg) (hnu0 : 0 < nu0)
    (hmin : 0 < sigmaMin) (hmax : sigmaMin ≤ sigmaMax) :
    0 < tangTheta C Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax := by
  rw [tangTheta_def]; have := C.pi0_pos; have := C.one_sub_zeta_pos; have := C.tau_pos
  have := C.xi_pos; have := predHredScale_pos C hMW.le hMc hMg hnu0 hmin hmax
  have := feasModelLip_pos_of_pos hLf hMW (Lc := Lc) (nu := nuBar C MW Mc Mg sigmaMin sigmaMax)
  positivity

lemma tangDeltaHat_pos (C : ByrdOmojokunConstants)
    {Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax gammaHat : ℝ} (hLf : 0 ≤ Lf) (hMW : 0 < MW)
    (hMc : 0 ≤ Mc) (hMg : 0 ≤ Mg) (hnu0 : 0 < nu0) (hmin : 0 < sigmaMin)
    (hmax : sigmaMin ≤ sigmaMax) (hgamma : 0 < gammaHat) :
    0 < tangDeltaHat C Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax gammaHat := by
  rw [tangDeltaHat_def]; have := C.one_sub_zeta_pos; have := C.xi_pos
  have := predHredScale_pos C hMW.le hMc hMg hnu0 hmin hmax
  have := feasModelLip_pos_of_pos hLf hMW (Lc := Lc) (nu := nuBar C MW Mc Mg sigmaMin sigmaMax)
  positivity

lemma tangGammaBar_pos (C : ByrdOmojokunConstants) {Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax mu : ℝ}
    (hLf : 0 ≤ Lf) (hMW : 0 < MW) (hMc : 0 ≤ Mc) (hMg : 0 ≤ Mg) (hnu0 : 0 < nu0)
    (hmin : 0 < sigmaMin) (hmax : sigmaMin ≤ sigmaMax) (hmu : 0 < mu) :
    0 < tangGammaBar C Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax mu := by
  rw [tangGammaBar_def]; have heh := tangErrorLevel_nonneg C hMW.le hMc hMg hnu0 hmin hmax
  have := tangTheta_pos C (Lf := Lf) (Lc := Lc) hLf hMW hMc hMg hnu0 hmin hmax
  have := nuBar_nonneg C hMW.le hMc hMg hmin hmax; have := C.epsF_nonneg; have := C.epsC_nonneg
  have hsq : tangErrorLevel C MW Mc Mg nu0 sigmaMin sigmaMax ≤
      Real.sqrt (tangErrorLevel C MW Mc Mg nu0 sigmaMin sigmaMax ^ 2 + 8 * (C.epsF +
        nuBar C MW Mc Mg sigmaMin sigmaMax * C.epsC) /
          tangTheta C Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax) :=
    (Real.sqrt_sq heh).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))
  linarith only [hsq, hmu]

section MainResults

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### 1. Singular-Value Bridges -/

/-- Under Assumption 4 (`HasFullRankJacobian`), `σ_min * ‖y‖ ≤ ‖Ã_k^* y‖` for all `y : F`. -/
theorem sigmaMin_mul_norm_le_norm_adjoint {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} {sigmaMin sigmaMax : ℝ}
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax) (k : ℕ) (y : F) :
    sigmaMin * ‖y‖ ≤ ‖(P.ATilde (it.x k)).adjoint y‖ := by
  by_cases hdim : Module.finrank ℝ F = 0
  · have : Subsingleton F := Module.finrank_zero_iff.mp hdim
    rw [Subsingleton.elim y 0, norm_zero, mul_zero, map_zero, norm_zero]
  · set n := Module.finrank ℝ F - 1; set Aₗ := (P.ATilde (it.x k)).toLinearMap
    have hn : n < Module.finrank ℝ F := Nat.sub_lt (Nat.pos_of_ne_zero hdim) Nat.one_pos
    have hy_mem :
        y ∈ (LinearMap.adjoint Aₗ).rightSingularBasis.spanIndices {i | (i : ℕ) ≤ n} := by
      rw [OrthonormalBasis.mem_spanIndices_iff]
      intro i hi; exfalso; exact hi (by change (i : ℕ) ≤ n; have := i.isLt; omega)
    have hmul := (LinearMap.adjoint Aₗ).singularValues_mul_norm_le_norm_apply hy_mem
    have hle : sigmaMin * ‖y‖ ≤ (LinearMap.adjoint Aₗ).singularValues n * ‖y‖ := by
      rw [LinearMap.singularValues_adjoint]
      exact mul_le_mul_of_nonneg_right (hFull.singularValues_ge k n hn) (norm_nonneg y)
    have heq : LinearMap.adjoint Aₗ y = (P.ATilde (it.x k)).adjoint y := by
      change (P.ATilde (it.x k)).toLinearMap.adjoint y = _
      rw [ContinuousLinearMap.adjoint_toLinearMap]; rfl
    exact hle.trans (heq ▸ hmul)

/-- Under Assumption 4 (`HasFullRankJacobian`), `σ_min * ‖v‖ ≤ ‖Ã_k v‖` for `v ∈ range(Ã_k^*)`. -/
theorem sigmaMin_mul_norm_le_norm_of_mem_range_adjoint {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} {sigmaMin sigmaMax : ℝ}
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax) (k : ℕ) {v : E}
    (hv : v ∈ LinearMap.range ((P.ATilde (it.x k)).adjoint : F →ₗ[ℝ] E)) :
    sigmaMin * ‖v‖ ≤ ‖P.ATilde (it.x k) v‖ := by
  by_cases hdim : Module.finrank ℝ F = 0
  · have : Subsingleton F := Module.finrank_zero_iff.mp hdim; obtain ⟨y, rfl⟩ := hv
    rw [Subsingleton.elim y 0, map_zero, norm_zero, mul_zero, map_zero, norm_zero]
  · set n := Module.finrank ℝ F - 1; set A := P.ATilde (it.x k); set Aₗ := A.toLinearMap
    have hn : n < Module.finrank ℝ F := Nat.sub_lt (Nat.pos_of_ne_zero hdim) Nat.one_pos
    obtain ⟨y, rfl⟩ := hv
    have hv_mem : (A.adjoint : F →ₗ[ℝ] E) y ∈
        Aₗ.rightSingularBasis.spanIndices {i | (i : ℕ) ≤ n} := by
      rw [OrthonormalBasis.mem_spanIndices_iff]; intro j hj
      have hj_ge : Module.finrank ℝ F ≤ (j : ℕ) := by change ¬ ((j : ℕ) ≤ n) at hj; omega
      have hAj0 : A (Aₗ.rightSingularBasis j) = 0 :=
        Aₗ.apply_rightSingularBasis_eq_zero_iff.mpr (Aₗ.singularValues_of_finrank_le_right hj_ge)
      rw [OrthonormalBasis.repr_apply_apply]; change ⟪Aₗ.rightSingularBasis j, A.adjoint y⟫_ℝ = 0
      rw [ContinuousLinearMap.adjoint_inner_right, hAj0, inner_zero_left]
    exact (mul_le_mul_of_nonneg_right (hFull.singularValues_ge k n hn) (norm_nonneg _)).trans
      (Aₗ.singularValues_mul_norm_le_norm_apply hv_mem)

/-- Under Assumption 4 (`HasFullRankJacobian`), `‖Ã_k^* Ã_k‖ ≤ σ_max ^ 2`. -/
theorem norm_adjoint_comp_self_le_sq_sigmaMax {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} {sigmaMin sigmaMax : ℝ}
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax) (k : ℕ) :
    ‖(P.ATilde (it.x k)).adjoint.comp (P.ATilde (it.x k))‖ ≤ sigmaMax ^ 2 := by
  have hmax_nn := hFull.sigmaMin_pos.le.trans hFull.sigmaMin_le_sigmaMax
  rw [ContinuousLinearMap.norm_adjoint_comp_self, ← sq]
  exact sq_le_sq' (by linarith only [norm_nonneg (P.ATilde (it.x k)), hmax_nn]) (hFull.norm_le k)

/-! ### 2. Lemma 6: Tangential Cauchy Decrease -/

private lemma hpred_ZTilde_le_hpred {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {ZTilde : E → (K →L[ℝ] E)} (hRun : IsByrdOmojokunRun C P it)
    (hZT : HasNoisyNullSpaceBasis P ZTilde) (k : ℕ) {d : K}
    (hd : ‖d‖ ≤ (1 - C.zeta) * it.delta k) :
    hpred P (it.W k) (it.x k) (it.v k) (ZTilde (it.x k) d) ≤
      hpred P (it.W k) (it.x k) (it.v k) (it.p k - it.v k) := by
  set A := P.ATilde (it.x k); set W := it.W k; set vk := it.v k; set h := ZTilde (it.x k) d
  have hAh : A h = 0 := by
    change h ∈ LinearMap.ker (A : E →ₗ[ℝ] F)
    rw [← hZT.ZTilde_range (it.x k)]; exact LinearMap.mem_range_self _ d
  have horth : inner ℝ vk h = 0 := by
    obtain ⟨y, hy⟩ := hRun.v_mem_range_adjoint k; dsimp only [vk]; rw [← hy]
    change inner ℝ (A.adjoint y) h = 0
    rw [ContinuousLinearMap.adjoint_inner_left, hAh, inner_zero_right]
  have hp_norm : ‖vk + h‖ ≤ it.delta k := by
    have h1 : ‖vk + h‖ ^ 2 = ‖vk‖ ^ 2 + ‖d‖ ^ 2 := by
      rw [norm_add_sq_real, horth, mul_zero, add_zero, hZT.ZTilde_isometry]
    have h2 : C.zeta ^ 2 + (1 - C.zeta) ^ 2 ≤ 1 := by nlinarith [C.zeta_pos, C.one_sub_zeta_pos]
    exact (sq_le_sq₀ (norm_nonneg _) (hRun.delta_pos k).le).mp (by
      rw [h1]; nlinarith [hRun.v_norm k, hd, norm_nonneg vk, norm_nonneg d,
        C.zeta_pos, C.one_sub_zeta_pos, h2])
  have hp_opt := hRun.p_opt k (vk + h) (by rw [map_add, hAh, add_zero]) hp_norm
  have hid (u : E) : inner ℝ (P.gTilde (it.x k) + W vk) u + (1 / 2 : ℝ) * inner ℝ u (W u) =
      (inner ℝ (vk + u) (P.gTilde (it.x k)) + (1 / 2 : ℝ) * inner ℝ (vk + u) (W (vk + u))) -
      (inner ℝ vk (P.gTilde (it.x k)) + (1 / 2 : ℝ) * inner ℝ vk (W vk)) := by
    have hsym : inner ℝ vk (W u) = inner ℝ (W vk) u := (hRun.W_symm k vk u).symm
    simp only [inner_add_left, inner_add_right, map_add]
    rw [hsym, real_inner_comm (P.gTilde (it.x k)) u, real_inner_comm (W vk) u]; ring
  rw [hpred_apply, hpred_apply]
  have hid2 := hid (it.p k - vk); rw [show vk + (it.p k - vk) = it.p k by abel] at hid2
  linarith only [hp_opt, hid h, hid2]

/-- **Lemma 6 (`\label{hpred_cauchy}`, Tangential Problem Cauchy Decrease Condition)**:
The step `p_k` satisfies `(1 / 2) ‖Z̃_k^* (g̃_k + W̃_k v_k)‖ * min ((1 - ζ) Δ_k)`
`(‖Z̃_k^* (g̃_k + W̃_k v_k)‖ / ‖W̃_k‖) ≤ hpred_k(v_k, p_k - v_k)`. -/
theorem hpred_cauchy_decrease {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} {ZTilde : E → (K →L[ℝ] E)}
    (hRun : IsByrdOmojokunRun C P it) (hZT : HasNoisyNullSpaceBasis P ZTilde) (k : ℕ) :
    (1 / 2 : ℝ) * ‖(ZTilde (it.x k)).adjoint (P.gTilde (it.x k) + it.W k (it.v k))‖ *
        min ((1 - C.zeta) * it.delta k)
          (‖(ZTilde (it.x k)).adjoint (P.gTilde (it.x k) + it.W k (it.v k))‖ / ‖it.W k‖) ≤
      hpred P (it.W k) (it.x k) (it.v k) (it.p k - it.v k) := by
  set Zk := ZTilde (it.x k); set W := it.W k; set r := (1 - C.zeta) * it.delta k
  set gK := Zk.adjoint (P.gTilde (it.x k) + W (it.v k))
  have hr_nn := mul_nonneg C.one_sub_zeta_pos.le (hRun.delta_pos k).le
  by_cases hg : gK = 0
  · rw [hg, norm_zero, mul_zero, zero_mul]; exact hRun.hpred_nonneg k
  by_cases hW : W = 0
  · rw [show ‖gK‖ / ‖W‖ = 0 by simp [hW], min_eq_right hr_nn, mul_zero]; exact hRun.hpred_nonneg k
  have hg_pos := norm_pos_iff.mpr hg; have hW_pos := norm_pos_iff.mpr hW
  set WK := Zk.adjoint.comp (W.comp Zk); set d := Optimization.cauchyPoint WK gK r
  set t := min (r / ‖gK‖) (1 / ‖W‖)
  have ht_pos := lt_min (div_pos (mul_pos C.one_sub_zeta_pos (hRun.delta_pos k)) hg_pos)
    (div_pos one_pos hW_pos)
  have htg_norm : ‖(-t) • gK‖ ≤ r := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg ht_pos.le]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hg_pos.le).trans_eq
      (div_mul_cancel₀ _ hg_pos.ne')
  have hWK_norm : ‖WK‖ ≤ ‖W‖ := by
    have hZ1 := hZT.ZTilde_norm_le_one (it.x k)
    have h1 := (ContinuousLinearMap.opNorm_comp_le Zk.adjoint (W.comp Zk)).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le W Zk) (norm_nonneg _))
    rw [LinearIsometryEquiv.norm_map] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg W) hZ1)
      (norm_nonneg Zk)).trans (mul_le_of_le_one_left (norm_nonneg W) hZ1))
  have hcurv : inner ℝ gK (WK gK) ≤ ‖W‖ * ‖gK‖ ^ 2 := by
    have h1 := ((le_abs_self _).trans (abs_real_inner_le_norm gK (WK gK))).trans
      (mul_le_mul_of_nonneg_left ((WK.le_opNorm gK).trans
        (mul_le_mul_of_nonneg_right hWK_norm hg_pos.le)) hg_pos.le)
    linarith only [h1, show ‖gK‖ * (‖W‖ * ‖gK‖) = ‖W‖ * ‖gK‖ ^ 2 by ring]
  have htW : t * ‖W‖ ≤ 1 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hW_pos.le).trans
    (div_mul_cancel₀ 1 hW_pos.ne').le
  have hray_val :
      Optimization.quadraticModel 0 gK WK 0 ((-t) • gK) ≤ -(1 / 2 : ℝ) * t * ‖gK‖ ^ 2 := by
    rw [Optimization.quadraticModel_def, sub_zero, zero_add, map_smul, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h1 := mul_le_mul_of_nonneg_left hcurv (by positivity : 0 ≤ (1 / 2 : ℝ) * t ^ 2)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htW (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (mul_nonneg ht_pos.le (sq_nonneg ‖gK‖))
    linarith only [h1, h2, show (1 / 2 : ℝ) * ((-t) * ((-t) * inner ℝ gK (WK gK))) =
        (1 / 2 : ℝ) * t ^ 2 * inner ℝ gK (WK gK) by ring,
      show (1 / 2 : ℝ) * t ^ 2 * (‖W‖ * ‖gK‖ ^ 2) = (1 / 2 : ℝ) * (t * ‖W‖) * (t * ‖gK‖ ^ 2)
        by ring, show (1 / 2 : ℝ) * (1 : ℝ) * (t * ‖gK‖ ^ 2) = (1 / 2 : ℝ) * t * ‖gK‖ ^ 2 by ring]
  have h1 := ((Optimization.isCauchyDecrease_cauchyPoint WK gK hr_nn).le_ray
    ht_pos.le htg_norm).trans hray_val
  rw [show Optimization.quadraticModel 0 gK WK 0 d = -hpred P W (it.x k) (it.v k) (Zk d) by
    rw [Optimization.quadraticModel_def, hpred_apply, sub_zero, zero_add,
      ContinuousLinearMap.adjoint_inner_left _ _ _, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]; ring] at h1
  have hmin_eq : t * ‖gK‖ = min r (‖gK‖ / ‖W‖) := by
    dsimp only [t]; rw [min_mul_of_nonneg _ _ hg_pos.le, div_mul_cancel₀ _ hg_pos.ne',
      one_div_mul_eq_div]
  exact (by rw [← hmin_eq]; linarith only [h1] :
      (1 / 2 : ℝ) * ‖gK‖ * min r (‖gK‖ / ‖W‖) ≤ hpred P W (it.x k) (it.v k) (Zk d)).trans
    (hpred_ZTilde_le_hpred hRun hZT k (Optimization.norm_cauchyPoint_le WK gK hr_nn))

/-! ### 3. Lemma 7: Normal-Step Bound via Singular Values -/

/-- **Lemma 7 (`\label{vk_vs_vpred}`, `Noisy_BO.tex` L1397–1405)**:
Under Assumption 4 (`HasFullRankJacobian`), for every iterate `k`, `‖v_k‖ ≤ Γ₁ * vpred_k(p_k)`. -/
theorem norm_v_le_normalStepBound_mul_vpred {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E} {sigmaMin sigmaMax : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (k : ℕ) :
    ‖it.v k‖ ≤ normalStepBound sigmaMin sigmaMax * vpred P (it.x k) (it.p k) := by
  set A := P.ATilde (it.x k); set c := P.cTilde (it.x k); set vk := it.v k
  have hsig_pos := hFull.sigmaMin_pos
  have hmax_pos := hsig_pos.trans_le hFull.sigmaMin_le_sigmaMax
  have hG1_pos := normalStepBound_pos hsig_pos hFull.sigmaMin_le_sigmaMax
  have hv_opt0 := hRun.v_opt k 0
    (by rw [norm_zero]; exact mul_nonneg C.zeta_pos.le (hRun.delta_pos k).le)
  rw [map_zero, zero_add] at hv_opt0
  by_cases hc : c = 0
  · have hAv0 : A vk = 0 := norm_le_zero_iff.mp (by simpa [c, hc] using hv_opt0)
    have hmul := sigmaMin_mul_norm_le_norm_of_mem_range_adjoint hFull k
      (hRun.v_mem_range_adjoint k)
    rw [hAv0, norm_zero] at hmul
    rw [le_antisymm (nonpos_of_mul_nonpos_right hmul hsig_pos) (norm_nonneg _)]
    exact mul_nonneg hG1_pos.le (hRun.vpred_nonneg k)
  have hc_pos := norm_pos_iff.mpr hc
  have hadj_lb : sigmaMin * ‖c‖ ≤ ‖A.adjoint c‖ := sigmaMin_mul_norm_le_norm_adjoint hFull k c
  have hadj_pos := (mul_pos hsig_pos hc_pos).trans_le hadj_lb
  have hG_pos : 0 < ‖A.adjoint.comp A‖ := by
    have hA_ne : A ≠ 0 := fun h0 ↦ hadj_pos.ne' (by simp [h0])
    rw [ContinuousLinearMap.norm_adjoint_comp_self]; positivity
  have hvpred_lb : (sigmaMin / 2) * min (C.zeta * it.delta k) (sigmaMin * ‖c‖ / sigmaMax ^ 2) ≤
      vpred P (it.x k) (it.p k) := by
    have h1 : sigmaMin / 2 ≤ ‖A.adjoint c‖ / (2 * ‖c‖) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hadj_lb]
    have h2 := (div_le_div_of_nonneg_left (mul_pos hsig_pos hc_pos).le hG_pos
      (norm_adjoint_comp_self_le_sq_sigmaMax hFull k)).trans
      (div_le_div_of_nonneg_right hadj_lb hG_pos.le)
    exact (mul_le_mul h1 (min_le_min le_rfl h2)
      (le_min (mul_nonneg C.zeta_pos.le (hRun.delta_pos k).le) (by positivity))
      (by positivity)).trans (vpred_cauchy_decrease hRun k)
  have hkappa_sq : (sigmaMax / sigmaMin) ^ (-2 : ℝ) = sigmaMin ^ 2 / sigmaMax ^ 2 := by
    rw [Real.rpow_neg (div_pos hmax_pos hsig_pos).le, Real.rpow_two, div_pow, inv_div]
  have hmin_v : (sigmaMin / 2) * min 1 ((sigmaMax / sigmaMin) ^ (-2 : ℝ) / 2) * ‖vk‖ ≤
      vpred P (it.x k) (it.p k) := by
    rw [hkappa_sq]
    have hmin_nn : (0 : ℝ) ≤ min 1 (sigmaMin ^ 2 / sigmaMax ^ 2 / 2) :=
      le_min zero_le_one (by positivity)
    rcases le_or_gt ((C.zeta / 2) * sigmaMin * it.delta k) ‖c‖ with hcase | hcase
    · have h2 : (C.zeta * it.delta k) * (sigmaMin ^ 2 / sigmaMax ^ 2 / 2) ≤
          sigmaMin * ‖c‖ / sigmaMax ^ 2 := by
        rw [show (C.zeta * it.delta k) * (sigmaMin ^ 2 / sigmaMax ^ 2 / 2) =
          sigmaMin * ((C.zeta / 2) * sigmaMin * it.delta k) / sigmaMax ^ 2 by ring]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcase hsig_pos.le) (by positivity)
      have hmin_eq : min 1 (sigmaMin ^ 2 / sigmaMax ^ 2 / 2) * (C.zeta * it.delta k) =
          min (C.zeta * it.delta k)
            (C.zeta * it.delta k * (sigmaMin ^ 2 / sigmaMax ^ 2 / 2)) := by
        rw [mul_comm _ (C.zeta * it.delta k),
          mul_min_of_nonneg _ _ (mul_nonneg C.zeta_pos.le (hRun.delta_pos k).le), mul_one]
      have hstep : (sigmaMin / 2) * min 1 (sigmaMin ^ 2 / sigmaMax ^ 2 / 2) * ‖vk‖ ≤
          (sigmaMin / 2) * min (C.zeta * it.delta k)
            (C.zeta * it.delta k * (sigmaMin ^ 2 / sigmaMax ^ 2 / 2)) := by
        rw [← hmin_eq, mul_assoc (sigmaMin / 2)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hRun.v_norm k) hmin_nn)
          (by positivity)
      exact hstep.trans ((mul_le_mul_of_nonneg_left (min_le_min le_rfl h2)
        (by positivity)).trans hvpred_lb)
    · have hAv_le : ‖A vk‖ ≤ 2 * ‖c‖ := by
        have := (norm_sub_le (A vk + c) c).trans (add_le_add hv_opt0 le_rfl)
        rw [add_sub_cancel_right] at this; linarith only [this]
      have hv_c : (sigmaMin / 2) * ‖vk‖ ≤ ‖c‖ := by
        linarith only [sigmaMin_mul_norm_le_norm_of_mem_range_adjoint hFull k
          (hRun.v_mem_range_adjoint k), hAv_le]
      have hlt_del : 2 / sigmaMin * ‖c‖ < C.zeta * it.delta k := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hsig_pos]; linarith only [hcase]
      have heq_min :
          (sigmaMin / 2) * min (2 / sigmaMin * ‖c‖) (sigmaMin * ‖c‖ / sigmaMax ^ 2) =
            ‖c‖ * min 1 (sigmaMin ^ 2 / sigmaMax ^ 2 / 2) := by
        rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ sigmaMin / 2),
          mul_min_of_nonneg _ _ hc_pos.le, mul_one]; congr 1 <;> field_simp [hsig_pos.ne']
      have h1 : (sigmaMin / 2) * min 1 (sigmaMin ^ 2 / sigmaMax ^ 2 / 2) * ‖vk‖ ≤
          ‖c‖ * min 1 (sigmaMin ^ 2 / sigmaMax ^ 2 / 2) := by
        rw [show (sigmaMin / 2) * min 1 (sigmaMin ^ 2 / sigmaMax ^ 2 / 2) * ‖vk‖ =
          ((sigmaMin / 2) * ‖vk‖) * min 1 (sigmaMin ^ 2 / sigmaMax ^ 2 / 2) by ring]
        exact mul_le_mul_of_nonneg_right hv_c hmin_nn
      exact h1.trans (by rw [← heq_min]; exact (mul_le_mul_of_nonneg_left
        (min_le_min hlt_del.le le_rfl) (by positivity)).trans hvpred_lb)
  have hcoef_pos : 0 < (sigmaMin / 2) * min 1 ((sigmaMax / sigmaMin) ^ (-2 : ℝ) / 2) := by
    have := lt_min (one_pos : (0 : ℝ) < 1)
      (div_pos (Real.rpow_pos_of_pos (div_pos hmax_pos hsig_pos) (-2 : ℝ)) two_pos); positivity
  rw [show normalStepBound sigmaMin sigmaMax =
      ((sigmaMin / 2) * min 1 ((sigmaMax / sigmaMin) ^ (-2 : ℝ) / 2))⁻¹ by
    rw [normalStepBound_def]; field_simp, inv_mul_eq_div]
  exact (le_div_iff₀' hcoef_pos).mpr hmin_v

/-! ### 4. Lemma 8: Penalty Boundability, Settling Iterate, and Predicted-Reduction Comparison -/

private lemma predRed_ge_nu_mul_vpred_add_hpred_sub {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {MA MW Mc Mg fMin sigmaMin sigmaMax : ℝ} (hRun : IsByrdOmojokunRun C P it)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax) (k : ℕ) (nu : ℝ) :
    nu * vpred P (it.x k) (it.p k) + hpred P (it.W k) (it.x k) (it.v k) (it.p k - it.v k) -
        (Mg + MW * Mc * normalStepBound sigmaMin sigmaMax / 2) *
          normalStepBound sigmaMin sigmaMax * vpred P (it.x k) (it.p k) ≤
      predRed P (it.W k) (it.x k) (it.p k) nu := by
  set vk := it.v k; set pk := it.p k; set g1 := normalStepBound sigmaMin sigmaMax
  set vp := vpred P (it.x k) pk
  have hg1_pos := normalStepBound_pos hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax
  have hv_le := norm_v_le_normalStepBound_mul_vpred hRun hFull k
  have hvp_le_Mc : vp ≤ Mc := by
    have h1 : vp ≤ ‖P.cTilde (it.x k)‖ := by
      dsimp only [vp]; rw [vpred_apply]
      linarith only [norm_nonneg (P.ATilde (it.x k) pk + P.cTilde (it.x k))]
    exact h1.trans (hBdd.c_bound k)
  have hg_bd : inner ℝ vk (P.gTilde (it.x k)) ≤ Mg * (g1 * vp) := by
    have h1 := (le_abs_self _).trans (abs_real_inner_le_norm vk (P.gTilde (it.x k)))
    have h2 := mul_le_mul hv_le (hGrad.g_bound k) (norm_nonneg _)
      (mul_nonneg hg1_pos.le (hRun.vpred_nonneg k))
    linarith only [h1, h2]
  have hW_bd : (1 / 2 : ℝ) * inner ℝ vk (it.W k vk) ≤ (MW * Mc * g1 / 2) * (g1 * vp) := by
    have h1 := ((le_abs_self _).trans (abs_real_inner_le_norm vk (it.W k vk))).trans
      (mul_le_mul_of_nonneg_left (((it.W k).le_opNorm vk).trans
        (mul_le_mul_of_nonneg_right (hBdd.W_bound k) (norm_nonneg _))) (norm_nonneg _))
    have hv_sq : ‖vk‖ ^ 2 ≤ (g1 * Mc) * (g1 * vp) := by
      rw [sq]; exact mul_le_mul (hv_le.trans (mul_le_mul_of_nonneg_left hvp_le_Mc hg1_pos.le))
        hv_le (norm_nonneg _) (mul_nonneg hg1_pos.le hBdd.Mc_nonneg)
    have h2 : ‖vk‖ * (MW * ‖vk‖) ≤ MW * ((g1 * Mc) * (g1 * vp)) := by
      rw [show ‖vk‖ * (MW * ‖vk‖) = MW * ‖vk‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left hv_sq hBdd.MW_nonneg
    linarith only [mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hid := predRed_eq_vpred_add_hpred P (hRun.W_symm k) (it.x k) vk (pk - vk) nu
  rw [show vk + (pk - vk) = pk by abel] at hid; rw [hid]; linarith only [hg_bd, hW_bd]

/-- **Lemma 8 (`\label{pred_hred}`, `Noisy_BO.tex`
L1471, L1486–1488)**: Under Assumptions 2 and 4 plus `HasBoundedGradIterates`, for all `k : ℕ`,
`pred_k(p_k, ν_k) ≥ Γ₂ * hpred_k(v_k, p_k - v_k)`. -/
theorem predRed_ge_predHredScale_mul_hpred {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {MA MW Mc Mg fMin sigmaMin sigmaMax : ℝ} (hRun : IsByrdOmojokunRun C P it)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax) (k : ℕ) :
    predHredScale C MW Mc Mg (it.nu 0) sigmaMin sigmaMax *
        hpred P (it.W k) (it.x k) (it.v k) (it.p k - it.v k) ≤
      predRed P (it.W k) (it.x k) (it.p k) (it.nu k) := by
  set g1 := normalStepBound sigmaMin sigmaMax
  set g2 := predHredScale C MW Mc Mg (it.nu 0) sigmaMin sigmaMax
  set vp := vpred P (it.x k) (it.p k); set pr := predRed P (it.W k) (it.x k) (it.p k) (it.nu k)
  have hg1_pos := normalStepBound_pos hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax
  have hMg := hGrad.Mg_nonneg; have hMW := hBdd.MW_nonneg; have hMc := hBdd.Mc_nonneg
  have hp1 := C.pi1_pos; have hnu0 := hRun.nu_pos 0
  have hvp_le_pr : vp ≤ pr / (C.pi1 * it.nu 0) :=
    ((le_div_iff₀ (mul_pos hp1 (hRun.nu_pos k))).mpr
      (by simpa only [mul_comm vp _] using hRun.pred_ge_pi1_nu_vpred k)).trans
      (div_le_div_of_nonneg_left (hRun.pred_nonneg k) (mul_pos hp1 hnu0)
        (mul_le_mul_of_nonneg_left (hRun.nu_zero_le k) hp1.le))
  have hrearr : hpred P (it.W k) (it.x k) (it.v k) (it.p k - it.v k) ≤
      (1 + (Mg + MW * Mc * g1 / 2) * (g1 / (C.pi1 * it.nu 0))) * pr := by
    have hsub := mul_le_mul_of_nonneg_left hvp_le_pr
      (by positivity : 0 ≤ (Mg + MW * Mc * g1 / 2) * g1)
    linarith only [predRed_ge_nu_mul_vpred_add_hpred_sub hRun hBdd hGrad hFull k (it.nu k),
      mul_nonneg (hRun.nu_pos k).le (hRun.vpred_nonneg k), hsub,
      show (Mg + MW * Mc * g1 / 2) * g1 * (pr / (C.pi1 * it.nu 0)) =
        (Mg + MW * Mc * g1 / 2) * (g1 / (C.pi1 * it.nu 0)) * pr by ring]
  have hg2_pos := predHredScale_pos C hMW hMc hMg hnu0
    hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax
  have hmul_eq : g2 * (1 + (Mg + MW * Mc * g1 / 2) * (g1 / (C.pi1 * it.nu 0))) = 1 := by
    dsimp only [g2]; rw [predHredScale_def]; exact inv_mul_cancel₀ (by positivity)
  have := mul_le_mul_of_nonneg_left hrearr hg2_pos.le
  rwa [← mul_assoc, hmul_eq, one_mul] at this

/-- **Lemma 8 (`\label{pred_hred}`, `Noisy_BO.tex` L1471, L1483, general
`nuInit`)**: Under Assumptions 2 and 4 plus `HasBoundedGradIterates`,
`it.nu k ≤ max C.nuInit (nuBar C MW Mc Mg sigmaMin sigmaMax)` for all `k : ℕ`. -/
theorem nu_le_max_nuInit_nuBar {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {MA MW Mc Mg fMin sigmaMin sigmaMax : ℝ} (hRun : IsByrdOmojokunRun C P it)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax) (k : ℕ) :
    it.nu k ≤ max C.nuInit (nuBar C MW Mc Mg sigmaMin sigmaMax) := by
  set nb := nuBar C MW Mc Mg sigmaMin sigmaMax; set g1 := normalStepBound sigmaMin sigmaMax
  have hstep : ∀ j : ℕ, prevNu C it.nu j ≤ max C.nuInit nb → it.nu j ≤ max C.nuInit nb := by
    intro j hprev; obtain ⟨m, hm, _, hmin⟩ := hRun.nu_update j
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rwa [hm, pow_zero, one_mul]
    · set nuPrev := C.tau ^ (m - 1) * prevNu C it.nu j
      have hlt_vp : (1 - C.pi1) * nuPrev * vpred P (it.x j) (it.p j) <
          (Mg + MW * Mc * g1 / 2) * g1 * vpred P (it.x j) (it.p j) := by
        linarith only [hmin (m - 1) (Nat.sub_lt hm_pos Nat.one_pos),
          predRed_ge_nu_mul_vpred_add_hpred_sub hRun hBdd hGrad hFull j nuPrev, hRun.hpred_nonneg j]
      have hvp_pos : 0 < vpred P (it.x j) (it.p j) :=
        lt_of_le_of_ne (hRun.vpred_nonneg j) fun h0 ↦ by
          rw [← h0, mul_zero, mul_zero] at hlt_vp; exact lt_irrefl 0 hlt_vp
      have hnuPrev_lt : nuPrev < (Mg + MW * Mc * g1 / 2) * g1 / (1 - C.pi1) :=
        (lt_div_iff₀ C.one_sub_pi1_pos).mpr
          (by linarith only [lt_of_mul_lt_mul_right hlt_vp hvp_pos.le])
      have hnu_eq : it.nu j = C.tau * nuPrev := by
        rw [hm]; dsimp only [nuPrev]; conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
        ring
      have hlt_nb : it.nu j < nb := by
        rw [hnu_eq]; dsimp only [nb]; rw [nuBar_def]
        linarith only [mul_lt_mul_of_pos_left hnuPrev_lt C.tau_pos,
          show C.tau * ((Mg + MW * Mc * g1 / 2) * g1 / (1 - C.pi1)) =
            (C.tau * g1 / (1 - C.pi1)) * (Mg + MW * Mc * g1 / 2) by ring]
      exact hlt_nb.le.trans (le_max_right _ _)
  induction k with
  | zero => exact hstep 0 (by rw [prevNu_zero]; exact le_max_left _ _)
  | succ k ih => exact hstep (k + 1) (by rw [prevNu_succ]; exact ih)

/-- **Lemma 8 (`\label{pred_hred}`, `Noisy_BO.tex` L1471, L1483)**:
When `C.nuInit ≤ nuBar ...`, `it.nu k ≤ nuBar C MW Mc Mg sigmaMin sigmaMax` for all `k : ℕ`. -/
theorem nu_le_nuBar {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {MA MW Mc Mg fMin sigmaMin sigmaMax : ℝ} (hRun : IsByrdOmojokunRun C P it)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (hInit : C.nuInit ≤ nuBar C MW Mc Mg sigmaMin sigmaMax) (k : ℕ) :
    it.nu k ≤ nuBar C MW Mc Mg sigmaMin sigmaMax :=
  (nu_le_max_nuInit_nuBar hRun hBdd hGrad hFull k).trans (max_le hInit le_rfl)

/-- **Lemma 8 (`\label{pred_hred}`, Settling Iterate)**: Under Assumptions 2 and 4 plus
`HasBoundedGradIterates`, there exists `k'' : ℕ` with `it.nu k = it.nu k''` for all `k ≥ k''`. -/
theorem exists_settling_iterate {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {MA MW Mc Mg fMin sigmaMin sigmaMax : ℝ} (hRun : IsByrdOmojokunRun C P it)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax) :
    ∃ k'' : ℕ, ∀ k ≥ k'', it.nu k = it.nu k'' := by
  have hexp : ∀ k : ℕ, ∃ M : ℕ, it.nu k = C.tau ^ M * C.nuInit := by
    intro k; induction k with
    | zero => obtain ⟨m, hm, _⟩ := hRun.nu_update 0; rw [prevNu_zero] at hm; exact ⟨m, hm⟩
    | succ k ih =>
      obtain ⟨M, hM⟩ := ih; obtain ⟨m, hm, _⟩ := hRun.nu_update (k + 1)
      rw [prevNu_succ, hM] at hm; exact ⟨m + M, by rw [hm, pow_add, mul_assoc]⟩
  set B := max C.nuInit (nuBar C MW Mc Mg sigmaMin sigmaMax) / C.nuInit
  let S : Set ℕ := {M : ℕ | ∃ k : ℕ, it.nu k = C.tau ^ M * C.nuInit}
  have hS_ne : S.Nonempty := let ⟨M0, hM0⟩ := hexp 0; ⟨M0, 0, hM0⟩
  have hS_bdd : BddAbove S := by
    refine ⟨Nat.ceil (B / (C.tau - 1)), fun M ⟨k, hk⟩ ↦ ?_⟩
    have hpow := (le_div_iff₀ C.nuInit_pos).mpr
      (hk ▸ nu_le_max_nuInit_nuBar hRun hBdd hGrad hFull k)
    have hbern :=
      one_add_mul_le_pow (by linarith only [C.tau_sub_one_pos] : (-2 : ℝ) ≤ C.tau - 1) M
    rw [show (1 : ℝ) + (C.tau - 1) = C.tau by ring] at hbern
    exact Nat.cast_le.mp (((le_div_iff₀ C.tau_sub_one_pos).mpr
      (by linarith only [hbern, hpow])).trans (Nat.le_ceil _))
  obtain ⟨k'', hk''⟩ := Nat.sSup_mem hS_ne hS_bdd
  refine ⟨k'', fun k hk ↦ le_antisymm ?_ (hRun.nu_mono hk)⟩
  obtain ⟨M, hM⟩ := hexp k; rw [hM, hk'']
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ C.tau_gt_one.le (le_csSup hS_bdd ⟨k, hM⟩))
    C.nuInit_pos.le

/-! ### 5. Lemma 9 & Corollary 3: Tangential Trust-Region Increase and Lower Bound -/

/-- **Lemma 9 (`\label{tr-lb-hprob}`, `Noisy_BO.tex` L1580, L1592)**:
When `0 < gammaHat` and `‖Z̃_k^* (g̃_k + W̃_k v_k)‖ > E_h + gammaHat`, then
`min (Δ̂(gammaHat)) (‖Z̃_k^* (g̃_k + W̃_k v_k)‖ / ‖W̃_k‖) = Δ̂(gammaHat)`, where `it.W k ≠ 0`
serves solely as a Lean division-by-zero guard for totalized real division. -/
theorem min_tangDeltaHat_eq {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} {ZTilde : E → (K →L[ℝ] E)}
    {Lf Lc MA MW Mc Mg fMin sigmaMin sigmaMax gammaHat : ℝ} (hRun : IsByrdOmojokunRun C P it)
    (hSmooth : HasSmoothProblem P Lf Lc) (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax) (k : ℕ) (hW_ne : it.W k ≠ 0)
    (hgamma : 0 < gammaHat) (hgrad : tangErrorLevel C MW Mc Mg (it.nu 0) sigmaMin sigmaMax +
      gammaHat < ‖(ZTilde (it.x k)).adjoint (P.gTilde (it.x k) + it.W k (it.v k))‖) :
    min (tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax gammaHat)
        (‖(ZTilde (it.x k)).adjoint (P.gTilde (it.x k) + it.W k (it.v k))‖ / ‖it.W k‖) =
      tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax gammaHat := by
  refine min_eq_left (le_of_lt ?_)
  have hW_pos := norm_pos_iff.mpr hW_ne; have hMW_pos : 0 < MW := hW_pos.trans_le (hBdd.W_bound k)
  have hg2_le := predHredScale_le_one C hMW_pos.le hBdd.Mc_nonneg hGrad.Mg_nonneg
    (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax
  have heh_nn := tangErrorLevel_nonneg C hMW_pos.le hBdd.Mc_nonneg hGrad.Mg_nonneg
    (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax
  have hML_pos := feasModelLip_pos_of_pos hSmooth.Lf_nonneg hMW_pos
    (Lc := Lc) (nu := nuBar C MW Mc Mg sigmaMin sigmaMax)
  have hMW_le_ML : MW ≤ feasModelLip Lf MW Lc (nuBar C MW Mc Mg sigmaMin sigmaMax) := by
    rw [feasModelLip_def]; exact (le_add_of_nonneg_left hSmooth.Lf_nonneg).trans (le_max_left _ _)
  have hconst_le :
      predHredScale C MW Mc Mg (it.nu 0) sigmaMin sigmaMax * (1 - C.zeta) / C.xi ≤ 1 := by
    have hxi_gt : 2 < C.xi := by
      rw [C.xi_def]; exact (lt_div_iff₀ (sub_pos.mpr C.pi0_lt_one)).mpr (by linarith [C.pi0_pos])
    have hnum_le : predHredScale C MW Mc Mg (it.nu 0) sigmaMin sigmaMax * (1 - C.zeta) ≤ 1 := by
      linarith only [mul_le_mul_of_nonneg_right hg2_le C.one_sub_zeta_pos.le, C.zeta_pos]
    exact (div_le_one C.xi_pos).mpr (hnum_le.trans (by linarith only [hxi_gt]))
  have hdel_le :
      tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax gammaHat ≤ gammaHat / MW := by
    rw [tangDeltaHat_def, show predHredScale C MW Mc Mg (it.nu 0) sigmaMin sigmaMax *
        (1 - C.zeta) / (C.xi * feasModelLip Lf MW Lc (nuBar C MW Mc Mg sigmaMin sigmaMax)) *
        gammaHat = (predHredScale C MW Mc Mg (it.nu 0) sigmaMin sigmaMax * (1 - C.zeta) / C.xi) *
        (gammaHat / feasModelLip Lf MW Lc (nuBar C MW Mc Mg sigmaMin sigmaMax)) by ring]
    exact (mul_le_of_le_one_left (div_nonneg hgamma.le hML_pos.le) hconst_le).trans
      (div_le_div_of_nonneg_left hgamma.le hMW_pos hMW_le_ML)
  have hgK_gt := lt_of_le_of_lt (le_add_of_nonneg_left heh_nn) hgrad
  exact hdel_le.trans_lt ((div_le_div_of_nonneg_left hgamma.le hW_pos (hBdd.W_bound k)).trans_lt
    (div_lt_div_of_pos_right hgK_gt hW_pos))

/-- Unified tangential Cauchy-decrease lower bound valid for BOTH `it.W k = 0` and `it.W k ≠ 0`
for any radius `0 ≤ r ≤ min ((1 - ζ) Δ_k) (Δ̂(gammaHat))`. -/
lemma hpred_ge_half_norm_mul_of_le {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} {ZTilde : E → (K →L[ℝ] E)}
    {Lf Lc MA MW Mc Mg fMin sigmaMin sigmaMax gammaHat r : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (hZT : HasNoisyNullSpaceBasis P ZTilde) (hgamma : 0 < gammaHat) (k : ℕ)
    (hgrad : tangErrorLevel C MW Mc Mg (it.nu 0) sigmaMin sigmaMax + gammaHat <
      ‖(ZTilde (it.x k)).adjoint (P.gTilde (it.x k) + it.W k (it.v k))‖)
    (hr_nn : 0 ≤ r) (hr_del : r ≤ (1 - C.zeta) * it.delta k)
    (hr_hat : r ≤ tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax gammaHat) :
    (1 / 2 : ℝ) * ‖(ZTilde (it.x k)).adjoint (P.gTilde (it.x k) + it.W k (it.v k))‖ * r ≤
      hpred P (it.W k) (it.x k) (it.v k) (it.p k - it.v k) := by
  set gK := (ZTilde (it.x k)).adjoint (P.gTilde (it.x k) + it.W k (it.v k))
  have heh_nn := tangErrorLevel_nonneg C hBdd.MW_nonneg hBdd.Mc_nonneg hGrad.Mg_nonneg
    (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax
  have hgK_pos : 0 < ‖gK‖ := hgamma.trans (lt_of_le_of_lt (le_add_of_nonneg_left heh_nn) hgrad)
  by_cases hW0 : it.W k = 0
  · set d : K := (-(r / ‖gK‖)) • gK
    have hd_norm : ‖d‖ ≤ (1 - C.zeta) * it.delta k := by
      have : ‖d‖ = r := by
        dsimp only [d]; rw [norm_smul, norm_neg, Real.norm_of_nonneg
          (div_nonneg hr_nn hgK_pos.le), div_mul_cancel₀ _ hgK_pos.ne']
      exact this ▸ hr_del
    have hgK_eq : gK = (ZTilde (it.x k)).adjoint (P.gTilde (it.x k)) := by simp [gK, hW0]
    have hval : hpred P (it.W k) (it.x k) (it.v k) (ZTilde (it.x k) d) = ‖gK‖ * r := by
      rw [hpred_apply, hW0]
      simp only [zero_apply, add_zero, inner_zero_right, mul_zero, sub_zero]
      rw [← ContinuousLinearMap.adjoint_inner_left (ZTilde (it.x k)), ← hgK_eq]
      dsimp only [d]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hgK_pos.ne']
    exact (by linarith only [mul_nonneg hgK_pos.le hr_nn] :
        (1 / 2 : ℝ) * ‖gK‖ * r ≤ ‖gK‖ * r).trans (hval ▸ hpred_ZTilde_le_hpred hRun hZT k hd_norm)
  · have hmin_eq := min_tangDeltaHat_eq (Lf := Lf) (Lc := Lc) hRun hSmooth hBdd hGrad hFull k hW0
      hgamma hgrad
    have hr_div : r ≤ ‖gK‖ / ‖it.W k‖ := hr_hat.trans (by rw [← hmin_eq]; exact min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left (le_min hr_del hr_div)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hgK_pos.le)
    rw [mul_assoc] at hmul ⊢; exact hmul.trans (hpred_cauchy_decrease hRun hZT k)

/-- **Lemma 9 (`\label{tr-lb-hprob}`, Part 2, `Noisy_BO.tex` L1593–1594)**:
Under Assumptions 1–4, `HasBoundedGradIterates`, and a noisy orthonormal null-space basis `Z̃_k`
(`0 < MW`), if `ν_k ≤ ν̄`, `‖Z̃_k^* (g̃_k + W̃_k v_k)‖ > E_h + gammaHat`, and `Δ_k ≤ Δ̂(gammaHat)`,
then `π₀ < ρ_k`, `x_{k+1} = x_k + p_k`, and `Δ_{k+1} = τ Δ_k`. -/
theorem trustRegion_increase_tangential {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E} {ZTilde : E → (K →L[ℝ] E)}
    {Lf Lc MA MW Mc Mg fMin sigmaMin sigmaMax gammaHat : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg) (hNoise : HasBoundedNoise C P)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (hZT : HasNoisyNullSpaceBasis P ZTilde) (hMW_pos : 0 < MW) (k : ℕ)
    (hnu_le : it.nu k ≤ nuBar C MW Mc Mg sigmaMin sigmaMax) (hgamma : 0 < gammaHat)
    (hgrad : tangErrorLevel C MW Mc Mg (it.nu 0) sigmaMin sigmaMax + gammaHat <
      ‖(ZTilde (it.x k)).adjoint (P.gTilde (it.x k) + it.W k (it.v k))‖)
    (hdel : it.delta k ≤ tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax gammaHat) :
    C.pi0 < relaxedRatio C P (it.W k) (it.x k) (it.p k) (it.nu k) ∧
      it.x (k + 1) = it.x k + it.p k ∧
      it.delta (k + 1) = C.tau * it.delta k := by
  set g2 := predHredScale C MW Mc Mg (it.nu 0) sigmaMin sigmaMax
  set nb := nuBar C MW Mc Mg sigmaMin sigmaMax
  set eh := tangErrorLevel C MW Mc Mg (it.nu 0) sigmaMin sigmaMax
  set dhat := tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax gammaHat
  set nuk := it.nu k; set delk := it.delta k; set S := g2 * (1 - C.zeta) * (eh + gammaHat)
  have hdel_pos := hRun.delta_pos k; have hzeta := C.one_sub_zeta_pos; have hxi := C.xi_pos
  have hg2_pos := predHredScale_pos C hMW_pos.le hBdd.Mc_nonneg hGrad.Mg_nonneg
    (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax
  have heh_nn := tangErrorLevel_nonneg C hMW_pos.le hBdd.Mc_nonneg hGrad.Mg_nonneg
    (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax
  have hML_pos := feasModelLip_pos_of_pos hSmooth.Lf_nonneg hMW_pos (Lc := Lc) (nu := nb)
  have hS_pos : 0 < S := mul_pos (mul_pos hg2_pos hzeta) (add_pos_of_nonneg_of_pos heh_nn hgamma)
  have hr_hat : (1 - C.zeta) * delk ≤ dhat :=
    (mul_le_of_le_one_left hdel_pos.le (by linarith only [C.zeta_pos])).trans hdel
  have hhpred := hpred_ge_half_norm_mul_of_le hRun hSmooth hBdd hGrad hFull hZT hgamma k hgrad
    (mul_nonneg hzeta.le hdel_pos.le) le_rfl hr_hat
  have hpred_lb : (1 / 2 : ℝ) * S * delk < predRed P (it.W k) (it.x k) (it.p k) nuk := by
    have hcoef : 0 < (1 / 2 : ℝ) * g2 * (1 - C.zeta) * delk := by positivity
    have h2 := (mul_le_mul_of_nonneg_left hhpred hg2_pos.le).trans
      (predRed_ge_predHredScale_mul_hpred hRun hBdd hGrad hFull k)
    dsimp only [S]; linarith only [mul_lt_mul_of_pos_left hgrad hcoef, h2]
  have hMdel_bound :
      feasModelLip Lf MW Lc nb * delk + (C.epsG + nb * C.epsA) ≤ (1 / C.xi) * S := by
    dsimp only [nb] at hML_pos
    have hdhat_eq : feasModelLip Lf MW Lc nb * dhat = g2 * (1 - C.zeta) / C.xi * gammaHat := by
      dsimp only [dhat, g2, nb]; rw [tangDeltaHat_def]; field_simp [hML_pos.ne']
    have heh_eq : C.epsG + nb * C.epsA = g2 * (1 - C.zeta) / C.xi * eh := by
      dsimp only [eh, g2, nb]; rw [tangErrorLevel_def]
      field_simp [hg2_pos.ne', hzeta.ne', hxi.ne']
    have h1 := mul_le_mul_of_nonneg_left hdel hML_pos.le
    dsimp only [S]; linarith only [h1, hdhat_eq, heh_eq,
      show (1 / C.xi) * (g2 * (1 - C.zeta) * (eh + gammaHat)) =
        g2 * (1 - C.zeta) / C.xi * eh + g2 * (1 - C.zeta) / C.xi * gammaHat by ring]
  have hnum_le :
      |ared P (it.x k) (it.p k) nuk - predRed P (it.W k) (it.x k) (it.p k) nuk| ≤
        (1 / C.xi) * S * delk + 2 * (C.epsF + nuk * C.epsC) := by
    have h1 : feasModelLip Lf MW Lc nuk * delk + (C.epsG + nuk * C.epsA) ≤
        feasModelLip Lf MW Lc nb * delk + (C.epsG + nb * C.epsA) := add_le_add
      (mul_le_mul_of_nonneg_right (feasModelLip_mono_right hSmooth.Lc_nonneg hnu_le) hdel_pos.le)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hnu_le C.epsA_nonneg))
    have h2 := mul_le_mul_of_nonneg_right (h1.trans hMdel_bound) hdel_pos.le
    linarith only [abs_ared_sub_pred_le hRun hSmooth hBdd hNoise k, h2,
      show (feasModelLip Lf MW Lc nuk * delk + (C.epsG + nuk * C.epsA)) * delk =
        feasModelLip Lf MW Lc nuk * delk ^ 2 + (C.epsG + nuk * C.epsA) * delk by ring]
  set den := predRed P (it.W k) (it.x k) (it.p k) nuk + C.xi * (C.epsF + nuk * C.epsC)
  have hden_gt : (1 / 2 : ℝ) * S * delk + C.xi * (C.epsF + nuk * C.epsC) < den := by
    dsimp only [den]; linarith only [hpred_lb]
  have hden_pos : 0 < den := by
    have hnn := mul_nonneg hxi.le
      (add_nonneg C.epsF_nonneg (mul_nonneg (hRun.nu_pos k).le C.epsC_nonneg))
    linarith only [show 0 < (1 / 2 : ℝ) * S * delk by positivity, hnn, hden_gt]
  have hratio_rel : (1 / C.xi) * S * delk + 2 * (C.epsF + nuk * C.epsC) =
      (2 / C.xi) * ((1 / 2 : ℝ) * S * delk + C.xi * (C.epsF + nuk * C.epsC)) := by
    field_simp [hxi.ne']
  have habs_lt : |relaxedRatio C P (it.W k) (it.x k) (it.p k) nuk - 1| < 1 - C.pi0 := by
    rw [relaxedRatio_apply]
    have heq : (ared P (it.x k) (it.p k) nuk + C.xi * (C.epsF + nuk * C.epsC)) / den - 1 =
        (ared P (it.x k) (it.p k) nuk - predRed P (it.W k) (it.x k) (it.p k) nuk) / den := by
      field_simp [hden_pos.ne']; dsimp only [den]; ring
    rw [heq, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos, ← C.two_div_xi]
    exact (hnum_le.trans_eq hratio_rel).trans_lt
      (mul_lt_mul_of_pos_left hden_gt (div_pos two_pos hxi))
  have hpi0 : C.pi0 < relaxedRatio C P (it.W k) (it.x k) (it.p k) nuk := by
    linarith only [(abs_lt.mp habs_lt).1]
  rcases hRun.step_update k with ⟨_, hx, hδ⟩ | ⟨hle, _, _⟩
  · exact ⟨hpi0, hx, hδ⟩
  · exact absurd hpi0 hle.not_gt

/-- **Corollary 3 (`\label{tr_lb_h}`, Lower Bound of Trust Region Radius)**:
Under Assumptions 1–4, `HasBoundedGradIterates`, a noisy orthonormal null-space basis `Z̃_k`
(`0 < MW`), and `C.nuInit ≤ ν̄`, if `‖Z̃_k^* (g̃_k + W̃_k v_k)‖ > E_h + gammaHat` (`gammaHat > 0`)
for all `k ≥ K`, then there exists `K̂ ≥ K` with `Δ_k > Δ̂(gammaHat) / τ` for all `k ≥ K̂`. -/
theorem trustRegion_lower_bound_tangential {K_dom : Type*} [NormedAddCommGroup K_dom]
    [InnerProductSpace ℝ K_dom] [CompleteSpace K_dom] {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E} {ZTilde : E → (K_dom →L[ℝ] E)}
    {Lf Lc MA MW Mc Mg fMin sigmaMin sigmaMax gammaHat : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg) (hNoise : HasBoundedNoise C P)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (hZT : HasNoisyNullSpaceBasis P ZTilde) (hMW_pos : 0 < MW)
    (hInit : C.nuInit ≤ nuBar C MW Mc Mg sigmaMin sigmaMax) (hgamma : 0 < gammaHat) (K : ℕ)
    (hgrad : ∀ k ≥ K, tangErrorLevel C MW Mc Mg (it.nu 0) sigmaMin sigmaMax + gammaHat <
      ‖(ZTilde (it.x k)).adjoint (P.gTilde (it.x k) + it.W k (it.v k))‖) :
    ∃ KHat ≥ K, ∀ k ≥ KHat,
      tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax gammaHat / C.tau <
        it.delta k := by
  set dhat := tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax gammaHat
  have hd_pos := tangDeltaHat_pos C (Lc := Lc) hSmooth.Lf_nonneg hMW_pos hBdd.Mc_nonneg
    hGrad.Mg_nonneg (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax hgamma
  have hex_above : ∃ KHat ≥ K, dhat < it.delta KHat := by
    by_contra! hle
    have hpow : ∀ m : ℕ, it.delta (K + m) = C.tau ^ m * it.delta K := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have hstep := (trustRegion_increase_tangential hRun hSmooth hBdd hGrad hNoise hFull hZT
          hMW_pos (K + m) (nu_le_nuBar hRun hBdd hGrad hFull hInit (K + m)) hgamma
          (hgrad (K + m) (Nat.le_add_right K m)) (hle (K + m) (Nat.le_add_right K m))).2.2
        rw [← add_assoc, hstep, ih, pow_succ]; ring
    have htend := (tendsto_pow_atTop_atTop_of_one_lt C.tau_gt_one).atTop_mul_const
      (hRun.delta_pos K)
    obtain ⟨m, hm⟩ := (tendsto_atTop.mp htend (dhat + 1)).exists
    have hle_m := hle (K + m) (Nat.le_add_right K m); rw [hpow m] at hle_m
    linarith only [hm, hle_m]
  obtain ⟨KHat, hKHat_ge, hKHat_gt⟩ := hex_above
  refine ⟨KHat, hKHat_ge, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction m with
  | zero => simpa only [add_zero] using (div_lt_self hd_pos C.tau_gt_one).trans hKHat_gt
  | succ m ih =>
    rw [← add_assoc]
    by_cases hle : it.delta (KHat + m) ≤ dhat
    · have hinc := (trustRegion_increase_tangential hRun hSmooth hBdd hGrad hNoise hFull hZT
        hMW_pos (KHat + m) (nu_le_nuBar hRun hBdd hGrad hFull hInit (KHat + m)) hgamma
        (hgrad (KHat + m) (hKHat_ge.trans (Nat.le_add_right KHat m))) hle).2.2
      have hmul := mul_lt_mul_of_pos_left ih C.tau_pos
      rw [mul_div_cancel₀ _ C.tau_pos.ne'] at hmul
      rw [hinc]; exact (div_le_self hd_pos.le C.tau_gt_one.le).trans_lt hmul
    · rcases hRun.step_update (KHat + m) with ⟨_, _, hδ⟩ | ⟨_, _, hδ⟩
      · rw [hδ]; exact ih.trans_le (le_mul_of_one_le_left (hRun.delta_pos _).le C.tau_gt_one.le)
      · rw [hδ]; exact div_lt_div_of_pos_right (lt_of_not_ge hle) C.tau_pos

/-! ### 6. Lemma 10: Merit-Function Reduction in Tangential Problem -/

/-- **Lemma 10 (`\label{noisyfuncred_h}`, Part 1, `Noisy_BO.tex` L1672,
L1686–1689)**: Under Assumptions 1–4, `HasBoundedGradIterates`, and a noisy orthonormal null-space
basis (`0 < MW`), if `μ > 0`, `‖Z̃_k^* (g̃_k + W̃_k v_k)‖ > E_h + γ̄`, and `Δ_k ≥ Δ̂(γ̄) / τ`, then
`hpred_k(p_k) ≥ (Θ / (π₀ Γ₂)) * (E_h + γ̄) * γ̄`. -/
theorem hpred_ge_of_tang_margin {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} {ZTilde : E → (K →L[ℝ] E)}
    {Lf Lc MA MW Mc Mg fMin sigmaMin sigmaMax mu : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (hZT : HasNoisyNullSpaceBasis P ZTilde) (hMW_pos : 0 < MW) (hmu : 0 < mu) (k : ℕ)
    (hgrad : tangErrorLevel C MW Mc Mg (it.nu 0) sigmaMin sigmaMax +
      tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu <
      ‖(ZTilde (it.x k)).adjoint (P.gTilde (it.x k) + it.W k (it.v k))‖)
    (hdel : tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax
      (tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu) / C.tau ≤ it.delta k) :
    (tangTheta C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax /
      (C.pi0 * predHredScale C MW Mc Mg (it.nu 0) sigmaMin sigmaMax)) *
      (tangErrorLevel C MW Mc Mg (it.nu 0) sigmaMin sigmaMax +
        tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu) *
      tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu ≤
      hpred P (it.W k) (it.x k) (it.v k) (it.p k - it.v k) := by
  set gbar := tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
  set eh := tangErrorLevel C MW Mc Mg (it.nu 0) sigmaMin sigmaMax
  set dhat := tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax gbar
  set g2 := predHredScale C MW Mc Mg (it.nu 0) sigmaMin sigmaMax
  set r := (1 - C.zeta) / C.tau * dhat
  have hg_pos := tangGammaBar_pos C (Lc := Lc) hSmooth.Lf_nonneg hMW_pos hBdd.Mc_nonneg
    hGrad.Mg_nonneg (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax hmu
  have hd_pos := tangDeltaHat_pos C (Lc := Lc) hSmooth.Lf_nonneg hMW_pos hBdd.Mc_nonneg
    hGrad.Mg_nonneg (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax hg_pos
  have hg2_pos := predHredScale_pos C hMW_pos.le hBdd.Mc_nonneg hGrad.Mg_nonneg
    (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax
  have hML_pos := feasModelLip_pos_of_pos hSmooth.Lf_nonneg hMW_pos
    (Lc := Lc) (nu := nuBar C MW Mc Mg sigmaMin sigmaMax)
  have hzeta := C.one_sub_zeta_pos; have htau := C.tau_pos; have hr_nn : 0 ≤ r := by positivity
  have hr_del : r ≤ (1 - C.zeta) * it.delta k := by
    dsimp only [r]; rw [show (1 - C.zeta) / C.tau * dhat = (1 - C.zeta) * (dhat / C.tau) by ring]
    exact mul_le_mul_of_nonneg_left hdel hzeta.le
  have hr_hat : r ≤ dhat := mul_le_of_le_one_left hd_pos.le
    ((div_le_one htau).mpr (by linarith only [C.zeta_pos, C.tau_gt_one]))
  have hhalf := hpred_ge_half_norm_mul_of_le hRun hSmooth hBdd hGrad hFull hZT hg_pos k hgrad hr_nn
    hr_del hr_hat
  have hcomb := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrad.le (by norm_num))
    hr_nn).trans hhalf
  have hid : (tangTheta C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax / (C.pi0 * g2)) *
      (eh + gbar) * gbar = (1 / 2 : ℝ) * (eh + gbar) * r := by
    dsimp only [r, dhat, g2]; rw [tangTheta_def, tangDeltaHat_def]
    field_simp [C.pi0_pos.ne', C.xi_pos.ne', htau.ne', hg2_pos.ne', hML_pos.ne']
  exact hid.symm ▸ hcomb

/-- **Lemma 10 (`\label{noisyfuncred_h}`, Part 2, `Noisy_BO.tex` L1672, L1691–1693)**:
Under Assumptions 1–4, `HasBoundedGradIterates`, a noisy orthonormal null-space basis (`0 < MW`),
`C.nuInit ≤ ν̄`, and `k ≥ k''` after penalty settling, if step `k` is accepted (`π₀ < ρ_k`) under
the tangential margin and trust-region conditions, then
`φ̃(x_k, ν_k) - φ̃(x_{k+1}, ν_k) > Θ μ² + μ √(Θ² E_h² + 8 Θ (ε_f + ν_{k''} ε_c))`. -/
theorem noisy_merit_reduction_tangential {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E} {ZTilde : E → (K →L[ℝ] E)}
    {Lf Lc MA MW Mc Mg fMin sigmaMin sigmaMax mu : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hGrad : HasBoundedGradIterates P it Mg)
    (hFull : HasFullRankJacobian P it sigmaMin sigmaMax)
    (hZT : HasNoisyNullSpaceBasis P ZTilde) (hMW_pos : 0 < MW) (hmu : 0 < mu)
    (hInit : C.nuInit ≤ nuBar C MW Mc Mg sigmaMin sigmaMax) {k'' k : ℕ} (hk'' : k'' ≤ k)
    (hsettle : ∀ j ≥ k'', it.nu j = it.nu k'')
    (hgrad : tangErrorLevel C MW Mc Mg (it.nu 0) sigmaMin sigmaMax +
      tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu <
      ‖(ZTilde (it.x k)).adjoint (P.gTilde (it.x k) + it.W k (it.v k))‖)
    (hdel : tangDeltaHat C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax
      (tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu) / C.tau ≤ it.delta k)
    (hacc : C.pi0 < relaxedRatio C P (it.W k) (it.x k) (it.p k) (it.nu k)) :
    tangTheta C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax * mu ^ 2 +
      mu * Real.sqrt (tangTheta C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax ^ 2 *
        tangErrorLevel C MW Mc Mg (it.nu 0) sigmaMin sigmaMax ^ 2 +
        8 * tangTheta C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax *
          (C.epsF + it.nu k'' * C.epsC)) <
      noisyMeritPhi P (it.x k) (it.nu k) - noisyMeritPhi P (it.x (k + 1)) (it.nu k) := by
  set nuk := it.nu k; set th := tangTheta C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax
  set eh := tangErrorLevel C MW Mc Mg (it.nu 0) sigmaMin sigmaMax
  set nb := nuBar C MW Mc Mg sigmaMin sigmaMax
  set g2 := predHredScale C MW Mc Mg (it.nu 0) sigmaMin sigmaMax
  set gbar := tangGammaBar C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu
  have hnu_pos := hRun.nu_pos k; have hnu_eq : nuk = it.nu k'' := hsettle k hk''
  have hnu_le := nu_le_nuBar hRun hBdd hGrad hFull hInit k''
  have hth_pos := tangTheta_pos C (Lf := Lf) (Lc := Lc) hSmooth.Lf_nonneg hMW_pos hBdd.Mc_nonneg
    hGrad.Mg_nonneg (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax
  have hth_ne : th ≠ 0 := hth_pos.ne'
  have heh_nn := tangErrorLevel_nonneg C hMW_pos.le hBdd.Mc_nonneg hGrad.Mg_nonneg
    (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax
  have hg2_pos := predHredScale_pos C hMW_pos.le hBdd.Mc_nonneg hGrad.Mg_nonneg
    (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax
  have hgb_pos := tangGammaBar_pos C (Lc := Lc) hSmooth.Lf_nonneg hMW_pos hBdd.Mc_nonneg
    hGrad.Mg_nonneg (hRun.nu_pos 0) hFull.sigmaMin_pos hFull.sigmaMin_le_sigmaMax hmu
  have hx_next : it.x (k + 1) = it.x k + it.p k := by
    rcases hRun.step_update k with ⟨_, hx, _⟩ | ⟨hle, _, _⟩
    · exact hx
    · exact absurd hacc hle.not_gt
  have hhp_ge := hpred_ge_of_tang_margin hRun hSmooth hBdd hGrad hFull hZT hMW_pos hmu k hgrad hdel
  have hpred_ge := predRed_ge_predHredScale_mul_hpred hRun hBdd hGrad hFull k
  have hpred_pos : 0 < predRed P (it.W k) (it.x k) (it.p k) nuk := by
    have hp0 := C.pi0_pos
    exact (mul_pos hg2_pos ((by positivity :
      0 < (th / (C.pi0 * g2)) * (eh + gbar) * gbar).trans_le hhp_ge)).trans_le hpred_ge
  have hden_pos :
      0 < predRed P (it.W k) (it.x k) (it.p k) nuk + C.xi * (C.epsF + nuk * C.epsC) := by
    have hnn := mul_nonneg C.xi_pos.le
      (add_nonneg C.epsF_nonneg (mul_nonneg hnu_pos.le C.epsC_nonneg))
    linarith only [hpred_pos, hnn]
  have hared_gt : C.pi0 * predRed P (it.W k) (it.x k) (it.p k) nuk - 2 * (C.epsF + nuk * C.epsC) <
      ared P (it.x k) (it.p k) nuk := by
    rw [relaxedRatio_apply, lt_div_iff₀ hden_pos] at hacc
    have hxi_eq : C.xi * (1 - C.pi0) = 2 := by
      rw [C.xi_def]; exact div_mul_cancel₀ 2 (sub_pos.mpr C.pi0_lt_one).ne'
    have hmul : C.pi0 * (predRed P (it.W k) (it.x k) (it.p k) nuk +
          C.xi * (C.epsF + nuk * C.epsC)) - C.xi * (C.epsF + nuk * C.epsC) =
        C.pi0 * predRed P (it.W k) (it.x k) (it.p k) nuk - 2 * (C.epsF + nuk * C.epsC) := by
      rw [← hxi_eq]; ring
    linarith only [hacc, hmul]
  have hphi_gt : th * (eh + gbar) * gbar - 2 * (C.epsF + it.nu k'' * C.epsC) <
      noisyMeritPhi P (it.x k) nuk - noisyMeritPhi P (it.x (k + 1)) nuk := by
    have h1 := mul_le_mul_of_nonneg_left hhp_ge (mul_nonneg C.pi0_pos.le hg2_pos.le)
    have h2 := mul_le_mul_of_nonneg_left hpred_ge C.pi0_pos.le; rw [← mul_assoc] at h2
    have hmid : C.pi0 * g2 * ((th / (C.pi0 * g2)) * (eh + gbar) * gbar) =
        th * (eh + gbar) * gbar := by
      dsimp only [g2]; field_simp [C.pi0_pos.ne', hg2_pos.ne']
    rw [← show ared P (it.x k) (it.p k) nuk = noisyMeritPhi P (it.x k) nuk -
      noisyMeritPhi P (it.x (k + 1)) nuk by rw [hx_next, ared_apply], ← hnu_eq]
    linarith only [h1.trans h2, hmid, hared_gt]
  set ebar := C.epsF + nb * C.epsC
  have he_le : C.epsF + it.nu k'' * C.epsC ≤ ebar :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hnu_le C.epsC_nonneg)
  have hebar_nn : 0 ≤ ebar := add_nonneg C.epsF_nonneg (mul_nonneg
    (nuBar_nonneg C hMW_pos.le hBdd.Mc_nonneg hGrad.Mg_nonneg hFull.sigmaMin_pos
      hFull.sigmaMin_le_sigmaMax) C.epsC_nonneg)
  have hsqrt_sq : Real.sqrt (eh ^ 2 + 8 * ebar / th) ^ 2 = eh ^ 2 + 8 * ebar / th :=
    Real.sq_sqrt (by positivity)
  have hsqrt_mul :
      th * Real.sqrt (eh ^ 2 + 8 * ebar / th) = Real.sqrt (th ^ 2 * eh ^ 2 + 8 * th * ebar) := by
    have hth_sq : th = Real.sqrt (th ^ 2) := (Real.sqrt_sq hth_pos.le).symm
    calc th * Real.sqrt (eh ^ 2 + 8 * ebar / th)
        = Real.sqrt (th ^ 2) * Real.sqrt (eh ^ 2 + 8 * ebar / th) := by rw [← hth_sq]
      _ = Real.sqrt (th ^ 2 * (eh ^ 2 + 8 * ebar / th)) := (Real.sqrt_mul (sq_nonneg th) _).symm
      _ = Real.sqrt (th ^ 2 * eh ^ 2 + 8 * th * ebar) := by congr 1; field_simp [hth_ne]
  have hth_eq : th * (eh + gbar) * gbar - 2 * ebar =
      th * mu ^ 2 + mu * Real.sqrt (th ^ 2 * eh ^ 2 + 8 * th * ebar) := calc
    th * (eh + gbar) * gbar - 2 * ebar
        = (th / 4) * ((Real.sqrt (eh ^ 2 + 8 * ebar / th) + 2 * mu) ^ 2 - eh ^ 2) - 2 * ebar := by
          rw [show gbar = (1 / 2 : ℝ) * (-eh + Real.sqrt (eh ^ 2 + 8 * ebar / th)) + mu from
            tangGammaBar_def C Lf MW Lc Mc Mg (it.nu 0) sigmaMin sigmaMax mu]
          ring
    _ = (th / 4) * (8 * ebar / th + 4 * mu ^ 2 + 4 * mu * Real.sqrt (eh ^ 2 + 8 * ebar / th)) -
          2 * ebar := by rw [add_sq, hsqrt_sq]; ring
    _ = th * mu ^ 2 + mu * (th * Real.sqrt (eh ^ 2 + 8 * ebar / th)) := by
          field_simp [hth_ne]; ring
    _ = th * mu ^ 2 + mu * Real.sqrt (th ^ 2 * eh ^ 2 + 8 * th * ebar) := by rw [hsqrt_mul]
  have hsqrt_le : Real.sqrt (th ^ 2 * eh ^ 2 + 8 * th * (C.epsF + it.nu k'' * C.epsC)) ≤
      Real.sqrt (th ^ 2 * eh ^ 2 + 8 * th * ebar) :=
    Real.sqrt_le_sqrt (add_le_add le_rfl (mul_le_mul_of_nonneg_left he_le (by positivity)))
  have h1 := mul_le_mul_of_nonneg_left hsqrt_le hmu.le
  exact (by linarith only [h1, hth_eq, he_le] : th * mu ^ 2 +
      mu * Real.sqrt (th ^ 2 * eh ^ 2 + 8 * th * (C.epsF + it.nu k'' * C.epsC)) ≤
      th * (eh + gbar) * gbar - 2 * (C.epsF + it.nu k'' * C.epsC)).trans_lt hphi_gt

end MainResults

end Papers.arxiv_2411_02665
