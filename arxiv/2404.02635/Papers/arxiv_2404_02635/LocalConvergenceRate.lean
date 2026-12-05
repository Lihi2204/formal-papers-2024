module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon vom Dahl, Christian Kanzow, "An
   Inexact Regularized Proximal Newton Method without Line Search", arXiv:2404.02635,
   https://arxiv.org/abs/2404.02635. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02635.LocalConvergence

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Local Superlinear Convergence Rate of Algorithm 1

Full-sequence local superlinear convergence theorem and strongly-stationary distance rate
corollary for the inexact regularized proximal Newton method without line search (IRPNM),
following vom Dahl–Kanzow (`arXiv:2404.02635`).

## Main declarations

- `AlgorithmRun.Follows.tendsto_xStar_and_superlinear_proxRes`: full-sequence convergence
  `x^k → x*`, residual convergence `‖r(x^k)‖ → 0`, and eventual superlinear decay at rate
  `min {1 + τ, δ + q} > 1` under `Assumption 2`.
- `AlgorithmRun.Follows.tendsto_infDist_superlinear_of_inv_add_delta_lt`: convergence of
  `dist(x^k, X*) → 0` at superlinear rate `(1 + δ) q > 1` when `q > 1 / (1 + δ)`.

## Source correspondence

Compiled source `RegProxNewton_PP.tex` (`arXiv:2404.02635`):
- `Theorem 17`:
  `AlgorithmRun.Follows.tendsto_xStar_and_superlinear_proxRes`.
- Section 5 Corollary (following `Theorem 17`, `q > 1 / (1 + δ)`):
  `AlgorithmRun.Follows.tendsto_infDist_superlinear_of_inv_add_delta_lt`.

## Formalization Notes

None for these two statements: both `Theorem 17` and the Section 5 corollary hold
unconditionally under `Assumption 2` regardless of whether a stationary iterate (`r(x^k) = 0`)
is reached along the trajectory.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02635

section LocalConvergenceRate

variable {m n : ℕ} {P : CompositeProblem m n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {p : AlgorithmParams} {run : AlgorithmRun m n} {xStar : EuclideanSpace ℝ (Fin n)}
  {eps lPsi beta q : ℝ}

private lemma l2_opNorm_transpose_mul_self' {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖Aᵀ * A‖ = ‖A‖ ^ 2 := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, sq] using
    Matrix.l2_opNorm_conjTranspose_mul_self A

private lemma rpow_inv_rpow_of_pos {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    (a ^ (1 / b)) ^ b = a := by
  rw [← Real.rpow_mul ha.le, one_div_mul_cancel hb, Real.rpow_one]

private lemma infDist_eq_zero_imp_mem_stronglyStationary (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q)
    {x : EuclideanSpace ℝ (Fin n)}
    (h0 : Metric.infDist x P.stronglyStationarySet = 0) :
    x ∈ P.stronglyStationarySet := by
  obtain ⟨y, hy⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed ⟨xStar, hLoc.xStar_mem⟩
    (P.isClosed_stronglyStationarySet hAss) x
  have hdist := VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.mp hy
  rw [h0] at hdist
  have heq : x = y := dist_eq_zero.mp hdist.2
  exact heq ▸ hy.1

private lemma regLambda_eq_zero_of_isStronglyStationary
    {x : EuclideanSpace ℝ (Fin n)} (hx : P.IsStronglyStationary x) :
    P.regLambda p.a x = 0 := by
  by_cases hm : m = 0
  · subst hm
    rw [CompositeProblem.regLambda_def, Matrix.minEigenvalue_def]
    have he : IsEmpty {v : Fin 0 → ℝ // v ⬝ᵥ v = 1} := ⟨fun ⟨v, hv⟩ ↦ by simp at hv⟩
    have hr : Set.range (fun v : {v : Fin 0 → ℝ // v ⬝ᵥ v = 1} ↦
        v.1 ⬝ᵥ (P.hessPsiMat (P.affineMap x) *ᵥ v.1)) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨v, _⟩ ↦ he.false v
    rw [hr, Real.sInf_empty]
    simp
  · have : NeZero m := ⟨hm⟩
    have heig : 0 ≤ Matrix.minEigenvalue (P.hessPsiMat (P.affineMap x)) :=
      (Matrix.minEigenvalue_nonneg_iff_posSemidef
        (Matrix.isHermitian_iff_isSymm.mp hx.2.1)).mpr hx.2
    rw [P.regLambda_def, max_eq_left (neg_nonpos.mpr heig), mul_zero]

private lemma mapClusterPt_kSet_exists_ge (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q)
    (N : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ k ≥ N, k ∈ KSet P p run ∧ run.x k ∈ Metric.closedBall xStar r := by
  by_contra hnot
  push Not at hnot
  have hev_G : (run.x ⁻¹' (Metric.closedBall xStar r)ᶜ) ∈
      atTop ⊓ Filter.principal (KSet P p run) := by
    rw [Filter.mem_inf_principal]
    exact Filter.eventually_atTop.mpr ⟨N, fun k hk hkK ↦ hnot k hk hkK⟩
  have hmap : (Metric.closedBall xStar r)ᶜ ∈
      Filter.map run.x (atTop ⊓ Filter.principal (KSet P p run)) := hev_G
  have hnhds : Metric.closedBall xStar r ∈ 𝓝 xStar := Metric.closedBall_mem_nhds xStar hr
  have hbot : (∅ : Set (EuclideanSpace ℝ (Fin n))) ∈
      𝓝 xStar ⊓ Filter.map run.x (atTop ⊓ Filter.principal (KSet P p run)) := by
    rw [← Set.inter_compl_self (Metric.closedBall xStar r)]
    exact Filter.inter_mem_inf hnhds hmap
  have hne : (𝓝 xStar ⊓ Filter.map run.x (atTop ⊓ Filter.principal (KSet P p run))).NeBot :=
    hLoc.clusterPt_xStar.neBot
  exact hne.ne (Filter.empty_mem_iff_bot.mp hbot)

namespace AlgorithmRun.Follows

private lemma eventually_const_of_exists_proxRes_eq_zero (hAss : AssumptionGeneral P Ω)
    (hpar : p.Admissible) (hrun : run.Follows P p)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q)
    {j₀ : ℕ} (hj₀ : P.proxRes (run.x j₀) = 0) :
    ∀ᶠ k in atTop, run.x k = xStar := by
  have hrBar_zero : ∀ k, j₀ ≤ k → run.rBar k = 0 := fun k hk ↦ le_antisymm
    ((hrun.rBar_antitone hpar hk).trans_eq (hrun.rBar_eq_zero_of_proxRes_eq_zero hpar hj₀))
    (hrun.rBar_nonneg k)
  have hmu_zero : ∀ k, j₀ ≤ k → run.mu k = 0 := fun k hk ↦ by
    rw [hrun.mu_eq, hrBar_zero k hk, Real.zero_rpow hpar.delta_pos.ne', mul_zero]
  obtain ⟨k₀, hk₀_ge, hk₀_K, hk₀_ball⟩ :=
    mapClusterPt_kSet_exists_ge hLoc (j₀ + 1) hLoc.eps_pos
  have hk₀_pos : 0 < k₀ := by omega
  have hr_k₀ : P.proxRes (run.x k₀) = 0 := by
    have hmem := (hrun.mem_KSet_props hpar hk₀_K hk₀_pos).1
    rw [hrBar_zero (k₀ - 1) (by omega), mul_zero] at hmem
    exact norm_eq_zero.mp (le_antisymm hmem (norm_nonneg _))
  have hk₀_strong : run.x k₀ ∈ P.stronglyStationarySet := by
    have hEB := hLoc.error_bound (run.x k₀) ⟨hk₀_ball, hrun.x_mem_domPhi hAss k₀⟩
    rw [hr_k₀, norm_zero, Real.zero_rpow (AssumptionLocal.q_pos hpar hLoc).ne'] at hEB
    have hinf0 : Metric.infDist (run.x k₀) P.stronglyStationarySet = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hEB hLoc.beta_pos) Metric.infDist_nonneg
    exact infDist_eq_zero_imp_mem_stronglyStationary hAss hLoc hinf0
  have hx_eq : ∀ k, k₀ ≤ k → run.x k = run.x k₀ := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simp
    | succ d ih =>
      have hk_ge : k₀ ≤ k₀ + d := Nat.le_add_right _ _
      have ih_d : run.x (k₀ + d) = run.x k₀ := ih hk_ge
      have hk_uns : IsUnsuccessful P p run (k₀ + d) := by
        set m := k₀ + d
        have hm_strong : run.x m ∈ P.stronglyStationarySet := ih_d ▸ hk₀_strong
        have hm_r : P.proxRes (run.x m) = 0 := ih_d ▸ hr_k₀
        have hm_mu : run.mu m = 0 := hmu_zero m (by omega)
        have hm_lam : P.regLambda p.a (run.x m) = 0 :=
          regLambda_eq_zero_of_isStronglyStationary hm_strong
        have hm_dom : run.x m ∈ P.domPhi := hrun.x_mem_domPhi hAss m
        have hm_omega : run.x m ∈ Ω := hAss.domPhi_subset_omega hm_dom
        have hxHat_dom : run.xHat m ∈ P.domPhi := hrun.xHat_mem_domPhi hAss m
        have hG_eq : P.regG p.a (run.mu m) (run.x m) = P.hessFMat (run.x m) := by
          rw [P.regG_def, P.regH_def, hm_lam, hm_mu, zero_smul, zero_smul, add_zero, add_zero]
        have hmin : IsMinOn (P.regSubproblemObj p.a (run.mu m) (run.x m)) Set.univ (run.x m) := by
          refine (P.mem_subdifferential_iff_isMinOn_regSubproblemObj hAss hpar.one_le_a
            (hrun.mu_nonneg hpar m) hm_omega (run.x m)).mp ?_
          simpa [sub_self, map_zero, sub_zero] using hm_strong.1.2
        have hobj_le : P.obj (run.x m) ≤ P.quadSubproblemObj (run.x m) (run.xHat m) := by
          have hq_eq : P.quadSubproblemObj (run.x m) (run.xHat m) =
              P.regSubproblemObj p.a (run.mu m) (run.x m) (run.xHat m) := by
            rw [P.quadSubproblemObj_def, P.regSubproblemObj_def, hG_eq]
          rw [hq_eq, ← P.regSubproblemObj_self p.a (run.mu m) (run.x m)]
          exact hmin (Set.mem_univ (run.xHat m))
        have hpred_nonpos : P.pred (run.x m) (run.xHat m) ≤ 0 := by
          have hnt_o : P.obj (run.x m) ≠ ⊤ := (P.obj_ne_top_iff_mem_domPhi hAss).mpr hm_dom
          have hnb_o : P.obj (run.x m) ≠ ⊥ := P.obj_ne_bot hAss (run.x m)
          have hnt_q : P.quadSubproblemObj (run.x m) (run.xHat m) ≠ ⊤ :=
            (P.quadSubproblemObj_ne_top_iff hAss hm_omega).mpr hxHat_dom
          have hnb_q : P.quadSubproblemObj (run.x m) (run.xHat m) ≠ ⊥ :=
            P.quadSubproblemObj_ne_bot hAss hm_omega _
          rw [← EReal.coe_toReal hnt_o hnb_o, ← EReal.coe_toReal hnt_q hnb_q,
            EReal.coe_le_coe_iff] at hobj_le
          rw [P.pred_def, ← EReal.coe_toReal hnt_o hnb_o, ← EReal.coe_toReal hnt_q hnb_q,
            ← EReal.coe_sub, EReal.toReal_coe]
          linarith
        rw [isUnsuccessful_iff]
        left
        rwa [hm_r, norm_zero, Real.zero_rpow
          (lt_trans (by linarith [hpar.delta_pos]) hpar.one_add_delta_lt_kappa).ne',
          min_self, mul_zero]
      rw [← add_assoc, hrun.x_succ_of_unsuccessful _ hk_uns, ih_d]
  have hx_tend_k₀ : Tendsto run.x atTop (𝓝 (run.x k₀)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k₀, fun k hk ↦ (hx_eq k hk).symm⟩)
  have hne : (𝓝 xStar ⊓ Filter.map run.x (atTop ⊓ Filter.principal (KSet P p run))).NeBot :=
    hLoc.clusterPt_xStar.neBot
  have ht1 : Tendsto id (𝓝 xStar ⊓ Filter.map run.x (atTop ⊓ Filter.principal (KSet P p run)))
      (𝓝 xStar) := continuousAt_id.tendsto.mono_left inf_le_left
  have ht2 : Tendsto id (𝓝 xStar ⊓ Filter.map run.x (atTop ⊓ Filter.principal (KSet P p run)))
      (𝓝 (run.x k₀)) :=
    (Filter.tendsto_map' (f := id) (g := run.x) (hx_tend_k₀.mono_left inf_le_left)).mono_left
      inf_le_right
  have hxStar_eq : xStar = run.x k₀ := tendsto_nhds_unique ht1 ht2
  exact eventually_atTop.mpr ⟨k₀, fun k hk ↦ (hx_eq k hk).trans hxStar_eq.symm⟩

private noncomputable def trapExpRate (p : AlgorithmParams) (q : ℝ) : ℝ :=
  min (1 + p.tau) (p.delta + q)

private noncomputable def trapC3 (p : AlgorithmParams) : ℝ :=
  (1 + p.c1) / 2

private noncomputable def trapEps3 (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) : ℝ :=
  (1 / (2 + localGradLip hAss hLoc)) *
    (p.eta / lemma16HatC hAss hLoc) ^ (1 / (trapExpRate p q - 1))

private noncomputable def trapBase4 (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) : ℝ :=
  ((1 - trapC3 p) * p.nuMin * beta) /
    (max 1 (lemma15Const hAss hLoc * localHessLipConst P lPsi) *
      (2 + localGradLip hAss hLoc) ^ (q - p.delta))

private noncomputable def trapEps4 (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) : ℝ :=
  (trapBase4 hAss hLoc) ^ (1 / (q - p.delta))

private noncomputable def trapBase5 (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) : ℝ :=
  p.nuMin / (1 + localGradLip hAss hLoc + ‖P.A‖ ^ 2 + p.nuBar)

private noncomputable def trapEps5 (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) : ℝ :=
  (1 / (2 + localGradLip hAss hLoc)) *
    (trapBase5 hAss hLoc) ^ (1 / (p.kappa - 1 - p.delta))

private noncomputable def trapEps6 (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) : ℝ :=
  min (localEps2 hAss hLoc)
    (min (trapEps3 hAss hLoc) (min (trapEps4 hAss hLoc) (trapEps5 hAss hLoc)))

private noncomputable def trapM (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) : ℝ :=
  (lemma15Const hAss hLoc * (2 + localGradLip hAss hLoc) ^ q) / (beta * (1 - p.eta ^ q))

private lemma trapExpRate_gt_one (hpar : p.Admissible)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    1 < trapExpRate p q :=
  lt_min (by linarith [hpar.delta_pos, hpar.delta_le_tau]) (by linarith [hLoc.one_sub_delta_lt_q])

private lemma trapEps3_pos (hAss : AssumptionGeneral P Ω) (hpar : p.Admissible)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    0 < trapEps3 hAss hLoc := by
  have h2lg : 0 < 2 + localGradLip hAss hLoc := by linarith [localGradLip_pos hAss hLoc]
  have hdiv : 0 < p.eta / lemma16HatC hAss hLoc :=
    div_pos hpar.eta_pos (lemma16HatC_pos hpar hAss hLoc)
  exact mul_pos (one_div_pos.mpr h2lg) (Real.rpow_pos_of_pos hdiv _)

private lemma trapBase4_pos (hAss : AssumptionGeneral P Ω) (hpar : p.Admissible)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    0 < trapBase4 hAss hLoc := by
  have h2lg : 0 < 2 + localGradLip hAss hLoc := by linarith [localGradLip_pos hAss hLoc]
  have h1c3 : 0 < 1 - trapC3 p := by rw [trapC3]; linarith [hpar.c1_lt_one]
  have hmax : 0 < max 1 (lemma15Const hAss hLoc * localHessLipConst P lPsi) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact div_pos (mul_pos (mul_pos h1c3 hpar.nuMin_pos) hLoc.beta_pos)
    (mul_pos hmax (Real.rpow_pos_of_pos h2lg _))

private lemma trapEps4_pos (hAss : AssumptionGeneral P Ω) (hpar : p.Admissible)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    0 < trapEps4 hAss hLoc :=
  Real.rpow_pos_of_pos (trapBase4_pos hAss hpar hLoc) _

private lemma trapBase5_pos (hAss : AssumptionGeneral P Ω) (hpar : p.Admissible)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    0 < trapBase5 hAss hLoc := by
  have hlg := localGradLip_pos hAss hLoc
  have hnuBar : 0 < p.nuBar :=
    hpar.nuMin_pos.trans_le (hpar.nuMin_le_nu0.trans hpar.nu0_le_nuBar)
  have hden : 0 < 1 + localGradLip hAss hLoc + ‖P.A‖ ^ 2 + p.nuBar := by positivity
  exact div_pos hpar.nuMin_pos hden

private lemma trapEps5_pos (hAss : AssumptionGeneral P Ω) (hpar : p.Admissible)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    0 < trapEps5 hAss hLoc := by
  have h2lg : 0 < 2 + localGradLip hAss hLoc := by linarith [localGradLip_pos hAss hLoc]
  exact mul_pos (one_div_pos.mpr h2lg) (Real.rpow_pos_of_pos (trapBase5_pos hAss hpar hLoc) _)

private lemma trapEps6_pos (hAss : AssumptionGeneral P Ω) (hpar : p.Admissible)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    0 < trapEps6 hAss hLoc :=
  lt_min (localEps2_pos hpar hAss hLoc)
    (lt_min (trapEps3_pos hAss hpar hLoc)
      (lt_min (trapEps4_pos hAss hpar hLoc) (trapEps5_pos hAss hpar hLoc)))

private lemma trapM_pos (hAss : AssumptionGeneral P Ω) (hpar : p.Admissible)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    0 < trapM hAss hLoc := by
  have h2lg : 0 < 2 + localGradLip hAss hLoc := by linarith [localGradLip_pos hAss hLoc]
  have heta_q_lt : p.eta ^ q < 1 :=
    Real.rpow_lt_one hpar.eta_pos.le hpar.eta_lt_one (AssumptionLocal.q_pos hpar hLoc)
  exact div_pos (mul_pos (lemma15Const_pos hpar hAss hLoc) (Real.rpow_pos_of_pos h2lg _))
    (mul_pos hLoc.beta_pos (sub_pos.mpr heta_q_lt))

private lemma kSet_rBar_and_mu (hpar : p.Admissible) (hrun : run.Follows P p)
    {k : ℕ} (hk_K : k ∈ KSet P p run) :
    run.rBar k = ‖P.proxRes (run.x k)‖ ∧
      run.mu k = run.nu k * ‖P.proxRes (run.x k)‖ ^ p.delta ∧
      run.mu k ≤ p.nuBar * ‖P.proxRes (run.x k)‖ ^ p.delta := by
  have hrBar : run.rBar k = ‖P.proxRes (run.x k)‖ := by
    cases k with
    | zero => exact hrun.rBar0_eq
    | succ m => exact (hrun.mem_KSet_props hpar hk_K (Nat.succ_pos m)).2.1
  have hmu_eq : run.mu k = run.nu k * ‖P.proxRes (run.x k)‖ ^ p.delta := by
    rw [hrun.mu_eq, hrBar]
  have hmu_le : run.mu k ≤ p.nuBar * ‖P.proxRes (run.x k)‖ ^ p.delta := by
    cases k with
    | zero =>
      rw [hmu_eq, hrun.nu0_eq]
      exact mul_le_mul_of_nonneg_right hpar.nu0_le_nuBar (Real.rpow_nonneg (norm_nonneg _) _)
    | succ m => exact (hrun.mem_KSet_props hpar hk_K (Nat.succ_pos m)).2.2.1
  exact ⟨hrBar, hmu_eq, hmu_le⟩

private lemma xHat_mem_closedBall_localEps0 (hAss : AssumptionGeneral P Ω)
    (hpar : p.Admissible) (hrun : run.Follows P p)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q)
    {k : ℕ} (hk_K : k ∈ KSet P p run) (hr_ne : P.proxRes (run.x k) ≠ 0)
    (hx_eps2 : run.x k ∈ Metric.closedBall xStar (localEps2 hAss hLoc)) :
    run.xHat k ∈ Metric.closedBall xStar (localEps0 hAss hLoc) := by
  set c : ℝ := lemma15Const hAss hLoc
  have hc_pos : 0 < c := lemma15Const_pos hpar hAss hLoc
  have hx_eps1 : run.x k ∈ Metric.closedBall xStar (localEps1 hAss hLoc) :=
    Metric.closedBall_subset_closedBall (localEps2_le_localEps1 hpar hAss hLoc) hx_eps2
  have hd_le_c : ‖run.d k‖ ≤ c * Metric.infDist (run.x k) P.stronglyStationarySet :=
    hrun.norm_d_le_lemma15Const hAss hpar hLoc hk_K hr_ne hx_eps1
  have hx_dist : ‖run.x k - xStar‖ ≤ localEps0 hAss hLoc / (1 + c) := by
    rw [← dist_eq_norm]
    exact (Metric.mem_closedBall.mp hx_eps2).trans
      (by rw [localEps2_def]; exact (min_le_right _ _).trans (min_le_right _ _))
  have hd_norm : Metric.infDist (run.x k) P.stronglyStationarySet ≤ ‖run.x k - xStar‖ := by
    rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hLoc.xStar_mem
  rw [Metric.mem_closedBall, dist_eq_norm]
  calc ‖run.xHat k - xStar‖
      = ‖(run.x k - xStar) + run.d k‖ := by rw [AlgorithmRun.d_def]; congr 1; abel
    _ ≤ ‖run.x k - xStar‖ + ‖run.d k‖ := norm_add_le _ _
    _ ≤ ‖run.x k - xStar‖ + c * Metric.infDist (run.x k) P.stronglyStationarySet :=
        add_le_add le_rfl hd_le_c
    _ ≤ ‖run.x k - xStar‖ + c * ‖run.x k - xStar‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hd_norm hc_pos.le)
    _ = (1 + c) * ‖run.x k - xStar‖ := by ring
    _ ≤ (1 + c) * (localEps0 hAss hLoc / (1 + c)) :=
        mul_le_mul_of_nonneg_left hx_dist (by linarith)
    _ = localEps0 hAss hLoc := mul_div_cancel₀ _ (by linarith)

private lemma c1_lt_rho_of_mem_trapEps4 (hAss : AssumptionGeneral P Ω)
    (hpar : p.Admissible) (hrun : run.Follows P p)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q)
    (hnonstat : ∀ k : ℕ, P.proxRes (run.x k) ≠ 0) {k : ℕ} (hk_K : k ∈ KSet P p run)
    (hx_eps2 : run.x k ∈ Metric.closedBall xStar (localEps2 hAss hLoc))
    (hx_eps4 : run.x k ∈ Metric.closedBall xStar (trapEps4 hAss hLoc)) :
    p.c1 < P.rho (run.x k) (run.xHat k) := by
  set lg : ℝ := localGradLip hAss hLoc
  set l : ℝ := localHessLipConst P lPsi
  set c : ℝ := lemma15Const hAss hLoc
  set c3 : ℝ := trapC3 p
  set d : ℝ := Metric.infDist (run.x k) P.stronglyStationarySet
  have h2lg_pos : 0 < 2 + lg := by linarith [localGradLip_pos hAss hLoc]
  have hc3_gt : p.c1 < c3 := by dsimp only [c3, trapC3]; linarith [hpar.c1_lt_one]
  have hc3_lt : c3 < 1 := by dsimp only [c3, trapC3]; linarith [hpar.c1_lt_one]
  have hqd_pos : 0 < q - p.delta := sub_pos.mpr hLoc.delta_lt_q
  have hmax_pos : 0 < max 1 (c * l) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbase4_pos : 0 < trapBase4 hAss hLoc := trapBase4_pos hAss hpar hLoc
  have hr_ne := hnonstat k
  have hr_pos : 0 < ‖P.proxRes (run.x k)‖ := norm_pos_iff.mpr hr_ne
  have hmu_eq_k := (kSet_rBar_and_mu hpar hrun hk_K).2.1
  have hmu_pos : 0 < run.mu k := hrun.mu_pos_of_forall_ne_zero hpar k fun j _ ↦ hnonstat j
  have hx_eps1 : run.x k ∈ Metric.closedBall xStar (localEps1 hAss hLoc) :=
    Metric.closedBall_subset_closedBall (localEps2_le_localEps1 hpar hAss hLoc) hx_eps2
  have hx_half : run.x k ∈ Metric.closedBall xStar (localEps0 hAss hLoc / 2) :=
    Metric.closedBall_subset_closedBall (localEps1_le_half_eps0 hAss hLoc) hx_eps1
  have hx_eps0 : run.x k ∈ Metric.closedBall xStar (localEps0 hAss hLoc) :=
    Metric.closedBall_subset_closedBall (by linarith [localEps0_pos hAss hLoc]) hx_half
  have hx_eps : run.x k ∈ Metric.closedBall xStar eps ∩ P.domPhi :=
    ⟨Metric.closedBall_subset_closedBall (localEps0_le_eps hAss hLoc) hx_eps0,
      hrun.x_mem_domPhi hAss k⟩
  have hd_dist : d ≤ dist (run.x k) xStar := Metric.infDist_le_dist_of_mem hLoc.xStar_mem
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  have hr_le_d : ‖P.proxRes (run.x k)‖ ≤ (2 + lg) * d :=
    norm_proxRes_le_localGradLip hAss hLoc hx_half
  have hd_le_c : ‖run.d k‖ ≤ c * d :=
    hrun.norm_d_le_lemma15Const hAss hpar hLoc hk_K hr_ne hx_eps1
  have hxHat_eps0 := xHat_mem_closedBall_localEps0 hAss hpar hrun hLoc hk_K hr_ne hx_eps2
  obtain ⟨ξ, hξ_seg, hξ_dom, hared_pred⟩ :=
    hrun.exists_segment_ared_sub_mul_pred hAss hpar hc3_lt.le k
  have hξ_eps0 : ξ ∈ Metric.closedBall xStar (localEps0 hAss hLoc) :=
    (convex_closedBall xStar (localEps0 hAss hLoc)).segment_subset hx_eps0 hxHat_eps0 hξ_seg
  have hξ_dx : ‖ξ - run.x k‖ ≤ ‖run.d k‖ := by
    rcases hξ_seg with ⟨a, b, ha, hb, hab, rfl⟩
    rw [show (a • run.x k + b • run.xHat k) - run.x k = b • run.d k by
      rw [AlgorithmRun.d_def]
      calc (a • run.x k + b • run.xHat k) - run.x k
          = (a • run.x k + b • run.xHat k) - (a + b) • run.x k := by rw [hab, one_smul]
        _ = b • (run.xHat k - run.x k) := by module,
      norm_smul, Real.norm_of_nonneg hb]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have hhess_bd : ‖P.hessFMat ξ - P.hessFMat (run.x k)‖ ≤ max 1 (c * l) * d := by
    have hl_nn : 0 ≤ l := localHessLipConst_nonneg P hLoc.lPsi_pos.le
    have hL := norm_hessFMat_sub_le_of_mem_closedBall hAss hLoc ⟨hξ_eps0, hξ_dom⟩
      ⟨hx_eps0, hrun.x_mem_domPhi hAss k⟩
    calc ‖P.hessFMat ξ - P.hessFMat (run.x k)‖
        ≤ l * ‖ξ - run.x k‖ := hL
      _ ≤ l * ‖run.d k‖ := mul_le_mul_of_nonneg_left hξ_dx hl_nn
      _ ≤ l * (c * d) := mul_le_mul_of_nonneg_left hd_le_c hl_nn
      _ = (c * l) * d := by ring
      _ ≤ max 1 (c * l) * d := mul_le_mul_of_nonneg_right (le_max_right _ _) hd_nn
  have hr_pow_qd : ‖P.proxRes (run.x k)‖ ^ (q - p.delta) ≤
      ((1 - c3) * p.nuMin * beta) / max 1 (c * l) := by
    have hr_bd4 : ‖P.proxRes (run.x k)‖ ≤ (2 + lg) * trapEps4 hAss hLoc :=
      hr_le_d.trans (mul_le_mul_of_nonneg_left
        (hd_dist.trans (Metric.mem_closedBall.mp hx_eps4)) h2lg_pos.le)
    calc ‖P.proxRes (run.x k)‖ ^ (q - p.delta)
        ≤ ((2 + lg) * trapEps4 hAss hLoc) ^ (q - p.delta) :=
            Real.rpow_le_rpow (norm_nonneg _) hr_bd4 hqd_pos.le
      _ = (2 + lg) ^ (q - p.delta) * (trapEps4 hAss hLoc) ^ (q - p.delta) :=
            Real.mul_rpow h2lg_pos.le (trapEps4_pos hAss hpar hLoc).le
      _ = (2 + lg) ^ (q - p.delta) * trapBase4 hAss hLoc := by
            rw [trapEps4, rpow_inv_rpow_of_pos hbase4_pos hqd_pos.ne']
      _ = ((1 - c3) * p.nuMin * beta) / max 1 (c * l) := by
            rw [trapBase4]
            dsimp only [lg, l, c, c3] at h2lg_pos hmax_pos ⊢
            field_simp [hmax_pos.ne', (Real.rpow_pos_of_pos h2lg_pos _).ne']
  have hmax_d_le : max 1 (c * l) * d ≤ (1 - c3) * run.mu k := by
    have hEB := hLoc.error_bound (run.x k) hx_eps
    have hbeta_nn : 0 ≤ beta := hLoc.beta_pos.le
    have hr_split : ‖P.proxRes (run.x k)‖ ^ q =
        ‖P.proxRes (run.x k)‖ ^ (q - p.delta) * ‖P.proxRes (run.x k)‖ ^ p.delta := by
      rw [← Real.rpow_add hr_pos, sub_add_cancel]
    have hmu_lb : p.nuMin * ‖P.proxRes (run.x k)‖ ^ p.delta ≤ run.mu k := by
      rw [hmu_eq_k]
      exact mul_le_mul_of_nonneg_right (hrun.nuMin_le_nu hpar k)
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hprod : beta * (max 1 (c * l) * d) ≤ beta * ((1 - c3) * run.mu k) := by
      calc beta * (max 1 (c * l) * d)
          = max 1 (c * l) * (beta * d) := by ring
        _ ≤ max 1 (c * l) * ‖P.proxRes (run.x k)‖ ^ q :=
            mul_le_mul_of_nonneg_left hEB hmax_pos.le
        _ = max 1 (c * l) *
              (‖P.proxRes (run.x k)‖ ^ (q - p.delta) * ‖P.proxRes (run.x k)‖ ^ p.delta) := by
            rw [hr_split]
        _ ≤ max 1 (c * l) *
              ((((1 - c3) * p.nuMin * beta) / max 1 (c * l)) *
                ‖P.proxRes (run.x k)‖ ^ p.delta) := by gcongr
        _ = beta * ((1 - c3) * (p.nuMin * ‖P.proxRes (run.x k)‖ ^ p.delta)) := by
            field_simp [hmax_pos.ne']
        _ ≤ beta * ((1 - c3) * run.mu k) := by gcongr
    exact le_of_mul_le_mul_left hprod hLoc.beta_pos
  have hared_ge_c3 : c3 * P.pred (run.x k) (run.xHat k) ≤ P.ared (run.x k) (run.xHat k) := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ((1 - c3) * run.mu k -
        ‖P.hessFMat ξ - P.hessFMat (run.x k)‖) * ‖run.d k‖ ^ 2 := by
      have hsub_nn : 0 ≤ (1 - c3) * run.mu k - ‖P.hessFMat ξ - P.hessFMat (run.x k)‖ := by
        linarith [hhess_bd, hmax_d_le]
      positivity
    linarith [hnn, hared_pred]
  have hpred_pos : 0 < P.pred (run.x k) (run.xHat k) :=
    P.pred_pos_of_not_isStationary hAss hpar.theta_lt_one hpar.one_le_a hpar.alpha_pos.le
      hmu_pos (hrun.x_mem_domPhi hAss k) (hrun.inexact_step k)
      ((P.isStationary_iff_proxRes_eq_zero hAss).not.mpr hr_ne)
  rw [P.rho_def, lt_div_iff₀ hpred_pos]
  have hc3_lt_ared : p.c1 * P.pred (run.x k) (run.xHat k) <
      c3 * P.pred (run.x k) (run.xHat k) := mul_lt_mul_of_pos_right hc3_gt hpred_pos
  linarith

private lemma safeguard_lt_pred_of_mem_trapEps5 (hAss : AssumptionGeneral P Ω)
    (hpar : p.Admissible) (hrun : run.Follows P p)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q)
    (hnonstat : ∀ k : ℕ, P.proxRes (run.x k) ≠ 0) {k : ℕ} (hk_K : k ∈ KSet P p run)
    (hx_eps2 : run.x k ∈ Metric.closedBall xStar (localEps2 hAss hLoc))
    (hx_eps5 : run.x k ∈ Metric.closedBall xStar (trapEps5 hAss hLoc)) :
    p.pMin * (1 - p.theta) * ‖run.d k‖ *
        min ‖P.proxRes (run.x k)‖ (‖P.proxRes (run.x k)‖ ^ p.kappa) <
      P.pred (run.x k) (run.xHat k) := by
  set lg : ℝ := localGradLip hAss hLoc
  have hlg_pos : 0 < lg := localGradLip_pos hAss hLoc
  have h2lg_pos : 0 < 2 + lg := by linarith
  have hkd_pos : 0 < p.kappa - 1 - p.delta := by linarith [hpar.one_add_delta_lt_kappa]
  have hnuBar_pos : 0 < p.nuBar :=
    hpar.nuMin_pos.trans_le (hpar.nuMin_le_nu0.trans hpar.nu0_le_nuBar)
  have hden5_pos : 0 < 1 + lg + ‖P.A‖ ^ 2 + p.nuBar := by positivity
  have hbase5_pos : 0 < trapBase5 hAss hLoc := trapBase5_pos hAss hpar hLoc
  have hr_ne := hnonstat k
  have hr_pos : 0 < ‖P.proxRes (run.x k)‖ := norm_pos_iff.mpr hr_ne
  obtain ⟨_, hmu_eq_k, hmu_le⟩ := kSet_rBar_and_mu hpar hrun hk_K
  have hmu_pos : 0 < run.mu k := hrun.mu_pos_of_forall_ne_zero hpar k fun j _ ↦ hnonstat j
  have hx_eps1 : run.x k ∈ Metric.closedBall xStar (localEps1 hAss hLoc) :=
    Metric.closedBall_subset_closedBall (localEps2_le_localEps1 hpar hAss hLoc) hx_eps2
  have hx_half : run.x k ∈ Metric.closedBall xStar (localEps0 hAss hLoc / 2) :=
    Metric.closedBall_subset_closedBall (localEps1_le_half_eps0 hAss hLoc) hx_eps1
  have hx_eps0 : run.x k ∈ Metric.closedBall xStar (localEps0 hAss hLoc) :=
    Metric.closedBall_subset_closedBall (by linarith [localEps0_pos hAss hLoc]) hx_half
  have hd_dist : Metric.infDist (run.x k) P.stronglyStationarySet ≤ dist (run.x k) xStar :=
    Metric.infDist_le_dist_of_mem hLoc.xStar_mem
  have hd_nn : 0 ≤ Metric.infDist (run.x k) P.stronglyStationarySet := Metric.infDist_nonneg
  have hr_le_d : ‖P.proxRes (run.x k)‖ ≤
      (2 + lg) * Metric.infDist (run.x k) P.stronglyStationarySet :=
    norm_proxRes_le_localGradLip hAss hLoc hx_half
  have hr_le_1 : ‖P.proxRes (run.x k)‖ ≤ 1 := by
    have hd_inv : Metric.infDist (run.x k) P.stronglyStationarySet ≤ 1 / (2 + lg) :=
      hd_dist.trans ((Metric.mem_closedBall.mp hx_eps1).trans (localEps1_le_inv hAss hLoc))
    calc ‖P.proxRes (run.x k)‖
        ≤ (2 + lg) * Metric.infDist (run.x k) P.stronglyStationarySet := hr_le_d
      _ ≤ (2 + lg) * (1 / (2 + lg)) := mul_le_mul_of_nonneg_left hd_inv h2lg_pos.le
      _ = 1 := mul_one_div_cancel h2lg_pos.ne'
  have hG_bd : 1 + ‖P.regG p.a (run.mu k) (run.x k)‖ ≤ 1 + lg + ‖P.A‖ ^ 2 + p.nuBar := by
    have hG_le := P.norm_regG_le p.a hmu_pos.le (run.x k)
    have hH_le : ‖P.regH p.a (run.x k)‖ ≤
        ‖P.hessFMat (run.x k)‖ + P.regLambda p.a (run.x k) * ‖P.Aᵀ * P.A‖ := by
      rw [P.regH_def]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_of_nonneg (P.regLambda_nonneg
        (zero_le_one.trans hpar.one_le_a) (run.x k))]
    have hhess_le : ‖P.hessFMat (run.x k)‖ ≤ lg :=
      norm_hessFMat_le_localGradLip hAss hLoc hx_eps0
    have hlam_le_1 : P.regLambda p.a (run.x k) ≤ 1 := by
      have hlam_d := hrun.regLambda_le_of_mem_closedBall hAss hpar hLoc hx_half
      have hd_max : Metric.infDist (run.x k) P.stronglyStationarySet ≤
          1 / max 1 (p.a * lPsi * ‖P.A‖) :=
        hd_dist.trans ((Metric.mem_closedBall.mp hx_eps2).trans
          (by rw [localEps2_def]; exact (min_le_right _ _).trans (min_le_left _ _)))
      have hmax1 : 0 < max 1 (p.a * lPsi * ‖P.A‖) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      calc P.regLambda p.a (run.x k)
          ≤ p.a * lPsi * ‖P.A‖ * Metric.infDist (run.x k) P.stronglyStationarySet := hlam_d
        _ ≤ max 1 (p.a * lPsi * ‖P.A‖) * Metric.infDist (run.x k) P.stronglyStationarySet :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hd_nn
        _ ≤ max 1 (p.a * lPsi * ‖P.A‖) * (1 / max 1 (p.a * lPsi * ‖P.A‖)) :=
            mul_le_mul_of_nonneg_left hd_max hmax1.le
        _ = 1 := mul_one_div_cancel hmax1.ne'
    have hlam_A : P.regLambda p.a (run.x k) * ‖P.Aᵀ * P.A‖ ≤ ‖P.A‖ ^ 2 := by
      rw [l2_opNorm_transpose_mul_self']
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hlam_le_1 (sq_nonneg ‖P.A‖)
    have hmu_bd : run.mu k ≤ p.nuBar := by
      have hr_pow1 : ‖P.proxRes (run.x k)‖ ^ p.delta ≤ 1 :=
        Real.rpow_le_one (norm_nonneg _) hr_le_1 hpar.delta_pos.le
      calc run.mu k ≤ p.nuBar * ‖P.proxRes (run.x k)‖ ^ p.delta := hmu_le
        _ ≤ p.nuBar * 1 := mul_le_mul_of_nonneg_left hr_pow1 hnuBar_pos.le
        _ = p.nuBar := mul_one _
    linarith [hG_le, hH_le, hhess_le, hlam_A, hmu_bd]
  have hr_pow_kd : ‖P.proxRes (run.x k)‖ ^ (p.kappa - 1 - p.delta) ≤ trapBase5 hAss hLoc := by
    have hr_bd5 : ‖P.proxRes (run.x k)‖ ≤ (2 + lg) * trapEps5 hAss hLoc :=
      hr_le_d.trans (mul_le_mul_of_nonneg_left
        (hd_dist.trans (Metric.mem_closedBall.mp hx_eps5)) h2lg_pos.le)
    calc ‖P.proxRes (run.x k)‖ ^ (p.kappa - 1 - p.delta)
        ≤ ((2 + lg) * trapEps5 hAss hLoc) ^ (p.kappa - 1 - p.delta) :=
            Real.rpow_le_rpow (norm_nonneg _) hr_bd5 hkd_pos.le
      _ = trapBase5 hAss hLoc := by
            have heq5 : (2 + lg) * trapEps5 hAss hLoc =
                (trapBase5 hAss hLoc) ^ (1 / (p.kappa - 1 - p.delta)) := by
              rw [trapEps5]; dsimp only [lg] at h2lg_pos ⊢; field_simp [h2lg_pos.ne']
            rw [heq5, rpow_inv_rpow_of_pos hbase5_pos hkd_pos.ne']
  have hG_pow_mu : (1 + ‖P.regG p.a (run.mu k) (run.x k)‖) *
      ‖P.proxRes (run.x k)‖ ^ (p.kappa - 1) ≤ run.mu k := by
    have hr_split : ‖P.proxRes (run.x k)‖ ^ (p.kappa - 1) =
        ‖P.proxRes (run.x k)‖ ^ (p.kappa - 1 - p.delta) * ‖P.proxRes (run.x k)‖ ^ p.delta := by
      rw [← Real.rpow_add hr_pos, sub_add_cancel]
    have hmu_lb : p.nuMin * ‖P.proxRes (run.x k)‖ ^ p.delta ≤ run.mu k := by
      rw [hmu_eq_k]
      exact mul_le_mul_of_nonneg_right (hrun.nuMin_le_nu hpar k)
        (Real.rpow_nonneg (norm_nonneg _) _)
    calc (1 + ‖P.regG p.a (run.mu k) (run.x k)‖) * ‖P.proxRes (run.x k)‖ ^ (p.kappa - 1)
        ≤ (1 + lg + ‖P.A‖ ^ 2 + p.nuBar) *
            (‖P.proxRes (run.x k)‖ ^ (p.kappa - 1 - p.delta) *
              ‖P.proxRes (run.x k)‖ ^ p.delta) := by
            rw [hr_split]
            exact mul_le_mul_of_nonneg_right hG_bd (by positivity)
      _ ≤ (1 + lg + ‖P.A‖ ^ 2 + p.nuBar) *
            (trapBase5 hAss hLoc * ‖P.proxRes (run.x k)‖ ^ p.delta) := by gcongr
      _ = p.nuMin * ‖P.proxRes (run.x k)‖ ^ p.delta := by
            rw [trapBase5]; dsimp only [lg] at hden5_pos ⊢; field_simp [hden5_pos.ne']
      _ ≤ run.mu k := hmu_lb
  have hup := (hrun.norm_proxRes_bounds hAss hpar k).2
  have h1θ : 0 < 1 - p.theta := sub_pos.mpr hpar.theta_lt_one
  rw [div_mul_eq_mul_div, le_div_iff₀ h1θ] at hup
  have hrk_mu : (1 - p.theta) * ‖P.proxRes (run.x k)‖ ^ p.kappa ≤ run.mu k * ‖run.d k‖ := by
    have hr_k1 : ‖P.proxRes (run.x k)‖ ^ p.kappa =
        ‖P.proxRes (run.x k)‖ * ‖P.proxRes (run.x k)‖ ^ (p.kappa - 1) := by
      calc ‖P.proxRes (run.x k)‖ ^ p.kappa
          = ‖P.proxRes (run.x k)‖ ^ (1 + (p.kappa - 1)) := by ring_nf
        _ = ‖P.proxRes (run.x k)‖ ^ (1 : ℝ) * ‖P.proxRes (run.x k)‖ ^ (p.kappa - 1) :=
            Real.rpow_add hr_pos 1 (p.kappa - 1)
        _ = ‖P.proxRes (run.x k)‖ * ‖P.proxRes (run.x k)‖ ^ (p.kappa - 1) := by rw [Real.rpow_one]
    calc (1 - p.theta) * ‖P.proxRes (run.x k)‖ ^ p.kappa
        = (‖P.proxRes (run.x k)‖ * (1 - p.theta)) * ‖P.proxRes (run.x k)‖ ^ (p.kappa - 1) := by
            rw [hr_k1]; ring
      _ ≤ ((1 + ‖P.regG p.a (run.mu k) (run.x k)‖) * ‖run.d k‖) *
            ‖P.proxRes (run.x k)‖ ^ (p.kappa - 1) :=
            mul_le_mul_of_nonneg_right hup (Real.rpow_nonneg (norm_nonneg _) _)
      _ = ‖run.d k‖ * ((1 + ‖P.regG p.a (run.mu k) (run.x k)‖) *
            ‖P.proxRes (run.x k)‖ ^ (p.kappa - 1)) := by ring
      _ ≤ ‖run.d k‖ * run.mu k := mul_le_mul_of_nonneg_left hG_pow_mu (norm_nonneg _)
      _ = run.mu k * ‖run.d k‖ := by ring
  have hd_pos : 0 < ‖run.d k‖ := by
    by_contra h0
    have hd0 : ‖run.d k‖ = 0 := le_antisymm (le_of_not_gt h0) (norm_nonneg _)
    rw [hd0, mul_zero] at hup
    exact hr_pos.not_ge (nonpos_of_mul_nonpos_left hup h1θ)
  have hrk_pos : 0 < ‖P.proxRes (run.x k)‖ ^ p.kappa := Real.rpow_pos_of_pos hr_pos _
  have hmin_le : min ‖P.proxRes (run.x k)‖ (‖P.proxRes (run.x k)‖ ^ p.kappa) ≤
      ‖P.proxRes (run.x k)‖ ^ p.kappa := min_le_right _ _
  have hpred_lb : (run.mu k / 2) * ‖run.d k‖ ^ 2 ≤ P.pred (run.x k) (run.xHat k) :=
    P.le_pred_of_inexact hAss hpar.one_le_a hpar.alpha_pos.le hmu_pos.le
      (hrun.x_mem_domPhi hAss k) (hrun.inexact_step k)
  calc p.pMin * (1 - p.theta) * ‖run.d k‖ *
        min ‖P.proxRes (run.x k)‖ (‖P.proxRes (run.x k)‖ ^ p.kappa)
      ≤ p.pMin * (1 - p.theta) * ‖run.d k‖ * ‖P.proxRes (run.x k)‖ ^ p.kappa :=
          mul_le_mul_of_nonneg_left hmin_le
            (mul_nonneg (mul_nonneg hpar.pMin_pos.le h1θ.le) (norm_nonneg _))
    _ < (1 / 2 : ℝ) * (1 - p.theta) * ‖run.d k‖ * ‖P.proxRes (run.x k)‖ ^ p.kappa := by
          have hp := hpar.pMin_lt_half
          have : 0 < (1 - p.theta) * ‖run.d k‖ * ‖P.proxRes (run.x k)‖ ^ p.kappa := by positivity
          nlinarith
    _ = (1 / 2 : ℝ) * ‖run.d k‖ * ((1 - p.theta) * ‖P.proxRes (run.x k)‖ ^ p.kappa) := by ring
    _ ≤ (1 / 2 : ℝ) * ‖run.d k‖ * (run.mu k * ‖run.d k‖) :=
          mul_le_mul_of_nonneg_left hrk_mu (by positivity)
    _ = (run.mu k / 2) * ‖run.d k‖ ^ 2 := by ring
    _ ≤ P.pred (run.x k) (run.xHat k) := hpred_lb

private lemma step_trapping_of_mem_trapEps6 (hAss : AssumptionGeneral P Ω)
    (hpar : p.Admissible) (hrun : run.Follows P p)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q)
    (hnonstat : ∀ k : ℕ, P.proxRes (run.x k) ≠ 0) {k : ℕ} (hk_K : k ∈ KSet P p run)
    (hx_eps6 : run.x k ∈ Metric.closedBall xStar (trapEps6 hAss hLoc)) :
    ¬ IsUnsuccessful P p run k ∧ k + 1 ∈ KSet P p run ∧
      ‖P.proxRes (run.x (k + 1))‖ ≤ p.eta * ‖P.proxRes (run.x k)‖ := by
  have hx_eps2 : run.x k ∈ Metric.closedBall xStar (localEps2 hAss hLoc) :=
    Metric.closedBall_subset_closedBall (min_le_left _ _) hx_eps6
  have hx_eps3 : run.x k ∈ Metric.closedBall xStar (trapEps3 hAss hLoc) :=
    Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)) hx_eps6
  have hx_eps4 : run.x k ∈ Metric.closedBall xStar (trapEps4 hAss hLoc) :=
    Metric.closedBall_subset_closedBall
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hx_eps6
  have hx_eps5 : run.x k ∈ Metric.closedBall xStar (trapEps5 hAss hLoc) :=
    Metric.closedBall_subset_closedBall
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hx_eps6
  have hrho_gt := c1_lt_rho_of_mem_trapEps4 hAss hpar hrun hLoc hnonstat hk_K hx_eps2 hx_eps4
  have hpred_gt :=
    safeguard_lt_pred_of_mem_trapEps5 hAss hpar hrun hLoc hnonstat hk_K hx_eps2 hx_eps5
  have hnot_uns : ¬ IsUnsuccessful P p run k := by
    rw [isUnsuccessful_iff, not_or]
    exact ⟨not_le.mpr hpred_gt, not_le.mpr hrho_gt⟩
  have hx_succ : run.x (k + 1) = run.xHat k := (hrun.not_unsuccessful_step_prop hpar hnot_uns).1
  have hr_ne := hnonstat k
  have hr_pos : 0 < ‖P.proxRes (run.x k)‖ := norm_pos_iff.mpr hr_ne
  have h2lg_pos : 0 < 2 + localGradLip hAss hLoc := by linarith [localGradLip_pos hAss hLoc]
  have hcHat_pos : 0 < lemma16HatC hAss hLoc := lemma16HatC_pos hpar hAss hLoc
  have hexp_sub : 0 < trapExpRate p q - 1 := sub_pos.mpr (trapExpRate_gt_one hpar hLoc)
  have hx_half : run.x k ∈ Metric.closedBall xStar (localEps0 hAss hLoc / 2) :=
    Metric.closedBall_subset_closedBall
      ((localEps2_le_localEps1 hpar hAss hLoc).trans (localEps1_le_half_eps0 hAss hLoc)) hx_eps2
  have hd_dist : Metric.infDist (run.x k) P.stronglyStationarySet ≤ dist (run.x k) xStar :=
    Metric.infDist_le_dist_of_mem hLoc.xStar_mem
  have hr_bd3 : ‖P.proxRes (run.x k)‖ ≤ (2 + localGradLip hAss hLoc) * trapEps3 hAss hLoc :=
    (norm_proxRes_le_localGradLip hAss hLoc hx_half).trans
      (mul_le_mul_of_nonneg_left (hd_dist.trans (Metric.mem_closedBall.mp hx_eps3)) h2lg_pos.le)
  have hr_pow_exp : lemma16HatC hAss hLoc * ‖P.proxRes (run.x k)‖ ^ (trapExpRate p q - 1) ≤
      p.eta := by
    have hbase3 : (2 + localGradLip hAss hLoc) * trapEps3 hAss hLoc =
        (p.eta / lemma16HatC hAss hLoc) ^ (1 / (trapExpRate p q - 1)) := by
      rw [trapEps3]; field_simp [h2lg_pos.ne']
    calc lemma16HatC hAss hLoc * ‖P.proxRes (run.x k)‖ ^ (trapExpRate p q - 1)
        ≤ lemma16HatC hAss hLoc *
            ((2 + localGradLip hAss hLoc) * trapEps3 hAss hLoc) ^ (trapExpRate p q - 1) := by
          gcongr
      _ = lemma16HatC hAss hLoc *
            (((p.eta / lemma16HatC hAss hLoc) ^ (1 / (trapExpRate p q - 1))) ^
              (trapExpRate p q - 1)) := by rw [hbase3]
      _ = lemma16HatC hAss hLoc * (p.eta / lemma16HatC hAss hLoc) := by
            rw [rpow_inv_rpow_of_pos (div_pos hpar.eta_pos hcHat_pos) hexp_sub.ne']
      _ = p.eta := mul_div_cancel₀ _ hcHat_pos.ne'
  have hdec : ‖P.proxRes (run.x (k + 1))‖ ≤ p.eta * ‖P.proxRes (run.x k)‖ := by
    rw [hx_succ]
    have hr_split : ‖P.proxRes (run.x k)‖ ^ trapExpRate p q =
        ‖P.proxRes (run.x k)‖ ^ (trapExpRate p q - 1) * ‖P.proxRes (run.x k)‖ := by
      calc ‖P.proxRes (run.x k)‖ ^ trapExpRate p q
          = ‖P.proxRes (run.x k)‖ ^ ((trapExpRate p q - 1) + 1) := by ring_nf
        _ = ‖P.proxRes (run.x k)‖ ^ (trapExpRate p q - 1) * ‖P.proxRes (run.x k)‖ ^ (1 : ℝ) :=
            Real.rpow_add hr_pos (trapExpRate p q - 1) 1
        _ = ‖P.proxRes (run.x k)‖ ^ (trapExpRate p q - 1) * ‖P.proxRes (run.x k)‖ := by
            rw [Real.rpow_one]
    have hsup' : ‖P.proxRes (run.xHat k)‖ ≤
        lemma16HatC hAss hLoc * ‖P.proxRes (run.x k)‖ ^ trapExpRate p q := by
      rw [trapExpRate, min_comm]
      exact (hrun.superlinear_one_step hAss hpar hLoc hk_K hr_ne hx_eps2).1
    calc ‖P.proxRes (run.xHat k)‖
        ≤ lemma16HatC hAss hLoc * ‖P.proxRes (run.x k)‖ ^ trapExpRate p q := hsup'
      _ = (lemma16HatC hAss hLoc * ‖P.proxRes (run.x k)‖ ^ (trapExpRate p q - 1)) *
            ‖P.proxRes (run.x k)‖ := by rw [hr_split]; ring
      _ ≤ p.eta * ‖P.proxRes (run.x k)‖ := mul_le_mul_of_nonneg_right hr_pow_exp (norm_nonneg _)
  have hk_succ_K : k + 1 ∈ KSet P p run := by
    rw [succ_mem_KSet_iff, (kSet_rBar_and_mu hpar hrun hk_K).1]
    exact hdec
  exact ⟨hnot_uns, hk_succ_K, hdec⟩

private lemma step_sum_dist_le_trapM (hAss : AssumptionGeneral P Ω) (hpar : p.Admissible)
    (hrun : run.Follows P p) (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q)
    (hnonstat : ∀ k : ℕ, P.proxRes (run.x k) ≠ 0) {R eps7 : ℝ}
    (hR_le : R ≤ trapEps6 hAss hLoc) (heps7_le_R : eps7 ≤ R)
    {k₀ t : ℕ} (hk₀_ball : run.x k₀ ∈ Metric.closedBall xStar eps7)
    (ih_prop : ∀ j ≤ t, k₀ + j ∈ KSet P p run ∧ run.x (k₀ + j) ∈ Metric.closedBall xStar R ∧
      ¬ IsUnsuccessful P p run (k₀ + j))
    (ih_res : ∀ j ≤ t, ‖P.proxRes (run.x (k₀ + j))‖ ≤ p.eta ^ j * ‖P.proxRes (run.x k₀)‖) :
    ‖run.x (k₀ + (t + 1)) - run.x k₀‖ ≤ trapM hAss hLoc * eps7 ^ q := by
  have hq_pos : 0 < q := AssumptionLocal.q_pos hpar hLoc
  have h2lg_pos : 0 < 2 + localGradLip hAss hLoc := by linarith [localGradLip_pos hAss hLoc]
  have hc_pos : 0 < lemma15Const hAss hLoc := lemma15Const_pos hpar hAss hLoc
  have heta_q_pos : 0 < p.eta ^ q := Real.rpow_pos_of_pos hpar.eta_pos q
  have heta_q_lt : p.eta ^ q < 1 := Real.rpow_lt_one hpar.eta_pos.le hpar.eta_lt_one hq_pos
  have h1etaq_pos : 0 < 1 - p.eta ^ q := sub_pos.mpr heta_q_lt
  have hsum_dx : ‖run.x (k₀ + (t + 1)) - run.x k₀‖ ≤
      ∑ j ∈ Finset.range (t + 1), ‖run.d (k₀ + j)‖ := by
    have htel : run.x (k₀ + (t + 1)) - run.x k₀ = ∑ j ∈ Finset.range (t + 1), run.d (k₀ + j) := by
      have hs := Finset.sum_range_sub (fun j ↦ run.x (k₀ + j)) (t + 1)
      rw [add_zero] at hs
      rw [← hs]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hnot_j := (ih_prop j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2.2
      rw [← add_assoc, (hrun.not_unsuccessful_step_prop hpar hnot_j).1, AlgorithmRun.d_def]
    rw [htel]
    exact norm_sum_le _ _
  have hsum_dist : ∑ j ∈ Finset.range (t + 1), ‖run.d (k₀ + j)‖ ≤
      (lemma15Const hAss hLoc / beta) * ‖P.proxRes (run.x k₀)‖ ^ q *
        ∑ j ∈ Finset.range (t + 1), (p.eta ^ q) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj_prop := ih_prop j hj_le
    have hj_eps1 : run.x (k₀ + j) ∈ Metric.closedBall xStar (localEps1 hAss hLoc) :=
      Metric.closedBall_subset_closedBall
        (hR_le.trans ((min_le_left _ _).trans (localEps2_le_localEps1 hpar hAss hLoc)))
        hj_prop.2.1
    have hj_eps0 : run.x (k₀ + j) ∈ Metric.closedBall xStar (localEps0 hAss hLoc) :=
      Metric.closedBall_subset_closedBall
        ((localEps1_le_half_eps0 hAss hLoc).trans (by linarith [localEps0_pos hAss hLoc])) hj_eps1
    have hj_eps : run.x (k₀ + j) ∈ Metric.closedBall xStar eps ∩ P.domPhi :=
      ⟨Metric.closedBall_subset_closedBall (localEps0_le_eps hAss hLoc) hj_eps0,
        hrun.x_mem_domPhi hAss (k₀ + j)⟩
    have hd_j := hrun.norm_d_le_lemma15Const hAss hpar hLoc hj_prop.1 (hnonstat (k₀ + j)) hj_eps1
    have hEB_j := hLoc.error_bound (run.x (k₀ + j)) hj_eps
    have hres_j := ih_res j hj_le
    have hpow_j : ‖P.proxRes (run.x (k₀ + j))‖ ^ q ≤
        (p.eta ^ q) ^ j * ‖P.proxRes (run.x k₀)‖ ^ q := by
      calc ‖P.proxRes (run.x (k₀ + j))‖ ^ q
          ≤ (p.eta ^ j * ‖P.proxRes (run.x k₀)‖) ^ q :=
              Real.rpow_le_rpow (norm_nonneg _) hres_j hq_pos.le
        _ = (p.eta ^ j) ^ q * ‖P.proxRes (run.x k₀)‖ ^ q :=
              Real.mul_rpow (pow_nonneg hpar.eta_pos.le j) (norm_nonneg _)
        _ = (p.eta ^ q) ^ j * ‖P.proxRes (run.x k₀)‖ ^ q := by
              rw [← Real.rpow_natCast p.eta j, ← Real.rpow_mul hpar.eta_pos.le,
                mul_comm (j : ℝ) q, Real.rpow_mul hpar.eta_pos.le, Real.rpow_natCast]
    calc ‖run.d (k₀ + j)‖
        ≤ lemma15Const hAss hLoc * Metric.infDist (run.x (k₀ + j)) P.stronglyStationarySet := hd_j
      _ ≤ lemma15Const hAss hLoc * (‖P.proxRes (run.x (k₀ + j))‖ ^ q / beta) := by
          gcongr; exact (le_div_iff₀ hLoc.beta_pos).mpr (by linarith)
      _ = (lemma15Const hAss hLoc / beta) * ‖P.proxRes (run.x (k₀ + j))‖ ^ q := by ring
      _ ≤ (lemma15Const hAss hLoc / beta) * ((p.eta ^ q) ^ j * ‖P.proxRes (run.x k₀)‖ ^ q) :=
          mul_le_mul_of_nonneg_left hpow_j (div_pos hc_pos hLoc.beta_pos).le
      _ = (lemma15Const hAss hLoc / beta) * ‖P.proxRes (run.x k₀)‖ ^ q * (p.eta ^ q) ^ j := by ring
  have hgeom : ∑ j ∈ Finset.range (t + 1), (p.eta ^ q) ^ j ≤ 1 / (1 - p.eta ^ q) := by
    have hmul : (∑ j ∈ Finset.range (t + 1), (p.eta ^ q) ^ j) * (1 - p.eta ^ q) ≤ 1 := by
      rw [geom_sum_mul_neg]
      linarith [pow_nonneg heta_q_pos.le (t + 1)]
    exact (le_div_iff₀ h1etaq_pos).mpr hmul
  have hr0_bd : ‖P.proxRes (run.x k₀)‖ ≤ (2 + localGradLip hAss hLoc) * ‖run.x k₀ - xStar‖ := by
    have hx0_half : run.x k₀ ∈ Metric.closedBall xStar (localEps0 hAss hLoc / 2) :=
      Metric.closedBall_subset_closedBall (heps7_le_R.trans (hR_le.trans
        ((min_le_left _ _).trans ((localEps2_le_localEps1 hpar hAss hLoc).trans
          (localEps1_le_half_eps0 hAss hLoc))))) hk₀_ball
    have hd0 : Metric.infDist (run.x k₀) P.stronglyStationarySet ≤ ‖run.x k₀ - xStar‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hLoc.xStar_mem
    exact (norm_proxRes_le_localGradLip hAss hLoc hx0_half).trans
      (mul_le_mul_of_nonneg_left hd0 h2lg_pos.le)
  have hr0_pow : ‖P.proxRes (run.x k₀)‖ ^ q ≤ (2 + localGradLip hAss hLoc) ^ q * eps7 ^ q := by
    have hdx0_norm : ‖run.x k₀ - xStar‖ ≤ eps7 := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp hk₀_ball
    calc ‖P.proxRes (run.x k₀)‖ ^ q
        ≤ ((2 + localGradLip hAss hLoc) * ‖run.x k₀ - xStar‖) ^ q :=
            Real.rpow_le_rpow (norm_nonneg _) hr0_bd hq_pos.le
      _ = (2 + localGradLip hAss hLoc) ^ q * ‖run.x k₀ - xStar‖ ^ q :=
            Real.mul_rpow h2lg_pos.le (norm_nonneg _)
      _ ≤ (2 + localGradLip hAss hLoc) ^ q * eps7 ^ q := by gcongr
  have hc_beta : 0 ≤ lemma15Const hAss hLoc / beta := (div_pos hc_pos hLoc.beta_pos).le
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (t + 1), (p.eta ^ q) ^ j :=
    Finset.sum_nonneg fun j _ ↦ pow_nonneg heta_q_pos.le j
  calc ‖run.x (k₀ + (t + 1)) - run.x k₀‖
      ≤ (lemma15Const hAss hLoc / beta) * ‖P.proxRes (run.x k₀)‖ ^ q *
          ∑ j ∈ Finset.range (t + 1), (p.eta ^ q) ^ j := hsum_dx.trans hsum_dist
    _ ≤ (lemma15Const hAss hLoc / beta) * ((2 + localGradLip hAss hLoc) ^ q * eps7 ^ q) *
          (1 / (1 - p.eta ^ q)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr0_pow hc_beta) hgeom hsum_nn
          (mul_nonneg hc_beta (mul_nonneg (Real.rpow_nonneg h2lg_pos.le _)
            (Real.rpow_nonneg (norm_nonneg (run.x k₀ - xStar) |>.trans
              (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hk₀_ball)) _)))
    _ = trapM hAss hLoc * eps7 ^ q := by
        rw [trapM]; field_simp [hLoc.beta_pos.ne', h1etaq_pos.ne']

private lemma local_trapping_prefix_induction (hAss : AssumptionGeneral P Ω)
    (hpar : p.Admissible) (hrun : run.Follows P p)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q)
    (hnonstat : ∀ k : ℕ, P.proxRes (run.x k) ≠ 0) {R : ℝ}
    (hR_pos : 0 < R) (hR_le : R ≤ trapEps6 hAss hLoc) :
    ∃ eps7 : ℝ, 0 < eps7 ∧
      ∀ k₀ : ℕ, k₀ ∈ KSet P p run → run.x k₀ ∈ Metric.closedBall xStar eps7 →
        ∀ t : ℕ,
          (∀ j ≤ t, k₀ + j ∈ KSet P p run ∧ run.x (k₀ + j) ∈ Metric.closedBall xStar R ∧
            ¬ IsUnsuccessful P p run (k₀ + j)) ∧
          (∀ j ≤ t, ‖P.proxRes (run.x (k₀ + j))‖ ≤ p.eta ^ j * ‖P.proxRes (run.x k₀)‖) := by
  have hM_pos : 0 < trapM hAss hLoc := trapM_pos hAss hpar hLoc
  have hq_pos : 0 < q := AssumptionLocal.q_pos hpar hLoc
  set mq : ℝ := min 1 q
  have hmq_pos : 0 < mq := lt_min zero_lt_one hq_pos
  set eps7 : ℝ := (R / (1 + trapM hAss hLoc)) ^ (1 / mq)
  have heps7_pos : 0 < eps7 := Real.rpow_pos_of_pos (div_pos hR_pos (by linarith)) _
  have hfrac_lt_1 : R / (1 + trapM hAss hLoc) < 1 := by
    have hR_lt_1 : R < 1 := hR_le.trans_lt
      ((min_le_left _ _).trans_lt ((localEps2_le_localEps1 hpar hAss hLoc).trans_lt
        (localEps1_lt_one hAss hLoc)))
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have heps7_lt_1 : eps7 < 1 :=
    Real.rpow_lt_one (div_pos hR_pos (by linarith)).le hfrac_lt_1 (one_div_pos.mpr hmq_pos)
  have heps7_pow_mq : eps7 ^ mq = R / (1 + trapM hAss hLoc) :=
    rpow_inv_rpow_of_pos (div_pos hR_pos (by linarith)) hmq_pos.ne'
  have heps7_le_R : eps7 ≤ R := by
    have h1 : eps7 ≤ eps7 ^ mq :=
      (Real.rpow_one eps7).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge heps7_pos heps7_lt_1.le (min_le_left (1 : ℝ) q))
    have h3 : R / (1 + trapM hAss hLoc) ≤ R := div_le_self hR_pos.le (by linarith)
    linarith
  refine ⟨eps7, heps7_pos, fun k₀ hk₀_K hk₀_ball t ↦ ?_⟩
  induction t with
  | zero =>
    have hx_R0 : run.x k₀ ∈ Metric.closedBall xStar R :=
      Metric.closedBall_subset_closedBall heps7_le_R hk₀_ball
    have hok0 := step_trapping_of_mem_trapEps6 hAss hpar hrun hLoc hnonstat hk₀_K
      (Metric.closedBall_subset_closedBall hR_le hx_R0)
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · obtain rfl := Nat.le_zero.mp hj; exact ⟨hk₀_K, hx_R0, hok0.1⟩
    · obtain rfl := Nat.le_zero.mp hj; simp
  | succ t ih =>
    have ih_prop := ih.1 t le_rfl
    have ih_res := ih.2 t le_rfl
    have hok_t := step_trapping_of_mem_trapEps6 hAss hpar hrun hLoc hnonstat ih_prop.1
      (Metric.closedBall_subset_closedBall hR_le ih_prop.2.1)
    have hr_succ : ‖P.proxRes (run.x (k₀ + (t + 1)))‖ ≤
        p.eta ^ (t + 1) * ‖P.proxRes (run.x k₀)‖ := by
      rw [← add_assoc]
      calc ‖P.proxRes (run.x (k₀ + t + 1))‖
          ≤ p.eta * ‖P.proxRes (run.x (k₀ + t))‖ := hok_t.2.2
        _ ≤ p.eta * (p.eta ^ t * ‖P.proxRes (run.x k₀)‖) :=
            mul_le_mul_of_nonneg_left ih_res hpar.eta_pos.le
        _ = p.eta ^ (t + 1) * ‖P.proxRes (run.x k₀)‖ := by rw [pow_succ']; ring
    have h_res_all : ∀ j ≤ t + 1,
        ‖P.proxRes (run.x (k₀ + j))‖ ≤ p.eta ^ j * ‖P.proxRes (run.x k₀)‖ := fun j hj ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with hj_lt | rfl
      · exact ih.2 j (Nat.lt_succ_iff.mp hj_lt)
      · exact hr_succ
    have hx_succ_R : run.x (k₀ + (t + 1)) ∈ Metric.closedBall xStar R := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsum_le_M := step_sum_dist_le_trapM hAss hpar hrun hLoc hnonstat hR_le heps7_le_R
        hk₀_ball ih.1 ih.2
      have hdx0_norm : ‖run.x k₀ - xStar‖ ≤ eps7 := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hk₀_ball
      have hpow_q : eps7 ^ q ≤ eps7 ^ mq :=
        Real.rpow_le_rpow_of_exponent_ge heps7_pos heps7_lt_1.le (min_le_right _ _)
      have hpow_1 : eps7 ≤ eps7 ^ mq :=
        (Real.rpow_one eps7).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_ge heps7_pos heps7_lt_1.le (min_le_left (1 : ℝ) q))
      have hpow_eq_R : (1 + trapM hAss hLoc) * eps7 ^ mq = R := by
        rw [heps7_pow_mq]; field_simp [(by linarith : 1 + trapM hAss hLoc ≠ 0)]
      calc ‖run.x (k₀ + (t + 1)) - xStar‖
          ≤ ‖run.x (k₀ + (t + 1)) - run.x k₀‖ + ‖run.x k₀ - xStar‖ := by
              rw [show run.x (k₀ + (t + 1)) - xStar =
                (run.x (k₀ + (t + 1)) - run.x k₀) + (run.x k₀ - xStar) by abel]
              exact norm_add_le _ _
        _ ≤ trapM hAss hLoc * eps7 ^ q + eps7 := add_le_add hsum_le_M hdx0_norm
        _ ≤ trapM hAss hLoc * eps7 ^ mq + eps7 ^ mq := by gcongr
        _ = (1 + trapM hAss hLoc) * eps7 ^ mq := by ring
        _ = R := hpow_eq_R
    have hok_succ := step_trapping_of_mem_trapEps6 hAss hpar hrun hLoc hnonstat
      (by rw [← add_assoc]; exact hok_t.2.1)
      (Metric.closedBall_subset_closedBall hR_le hx_succ_R)
    refine ⟨fun j hj ↦ ?_, h_res_all⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with hj_lt | rfl
    · exact ih.1 j (Nat.lt_succ_iff.mp hj_lt)
    · exact ⟨by rw [← add_assoc]; exact hok_t.2.1, hx_succ_R, hok_succ.1⟩

private lemma local_trapping_radius_exists (hAss : AssumptionGeneral P Ω)
    (hpar : p.Admissible) (hrun : run.Follows P p)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q)
    (hnonstat : ∀ k : ℕ, P.proxRes (run.x k) ≠ 0) :
    ∃ eps6 : ℝ, 0 < eps6 ∧ eps6 ≤ localEps2 hAss hLoc ∧
      ∀ R : ℝ, 0 < R → R ≤ eps6 → ∃ eps7 : ℝ, 0 < eps7 ∧
        ∀ k₀ : ℕ, k₀ ∈ KSet P p run → run.x k₀ ∈ Metric.closedBall xStar eps7 →
          ∀ k : ℕ, k₀ ≤ k → k ∈ KSet P p run ∧ run.x k ∈ Metric.closedBall xStar R ∧
            ¬ IsUnsuccessful P p run k := by
  refine ⟨trapEps6 hAss hLoc, trapEps6_pos hAss hpar hLoc, min_le_left _ _,
    fun R hR_pos hR_le ↦ ?_⟩
  obtain ⟨eps7, heps7_pos, hprefix⟩ :=
    local_trapping_prefix_induction hAss hpar hrun hLoc hnonstat hR_pos hR_le
  refine ⟨eps7, heps7_pos, fun k₀ hk₀_K hk₀_ball k hk ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact (hprefix k₀ hk₀_K hk₀_ball t).1 t le_rfl

/-- Under the standing composite and local error-bound assumptions, `{x^k}` converges to `x*`,
`{‖r(x^k)‖}` converges to `0`, and eventually `‖r(x^{k+1})‖ ≤ \hat c ‖r(x^k)‖^ρ` at superlinear
rate `ρ = min {1 + τ, δ + q} > 1`. -/
theorem tendsto_xStar_and_superlinear_proxRes
    (hAss : AssumptionGeneral P Ω) (hpar : p.Admissible) (hrun : run.Follows P p)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    1 < min (1 + p.tau) (p.delta + q) ∧
      Tendsto run.x atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ ‖P.proxRes (run.x k)‖) atTop (𝓝 0) ∧
      ∀ᶠ k in atTop,
        ‖P.proxRes (run.x (k + 1))‖ ≤
          lemma16HatC hAss hLoc * ‖P.proxRes (run.x k)‖ ^ min (1 + p.tau) (p.delta + q) := by
  have hrho_gt : 1 < min (1 + p.tau) (p.delta + q) :=
    lt_min (by linarith [hpar.delta_pos, hpar.delta_le_tau]) (by linarith [hLoc.one_sub_delta_lt_q])
  refine ⟨hrho_gt, ?_⟩
  by_cases hnonstat : ∀ k : ℕ, P.proxRes (run.x k) ≠ 0
  · obtain ⟨eps6, heps6_pos, heps6_le, htrap⟩ :=
      local_trapping_radius_exists hAss hpar hrun hLoc hnonstat
    have hx_tend : Tendsto run.x atTop (𝓝 xStar) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      set R : ℝ := min (δ / 2) eps6
      have hR_pos : 0 < R := lt_min (half_pos hδ) heps6_pos
      have hR_le : R ≤ eps6 := min_le_right _ _
      obtain ⟨eps7, heps7_pos, htrapR⟩ := htrap R hR_pos hR_le
      obtain ⟨k₀, _, hk₀_K, hk₀_ball⟩ := mapClusterPt_kSet_exists_ge hLoc 0 heps7_pos
      refine ⟨k₀, fun k hk ↦ ?_⟩
      exact (Metric.mem_closedBall.mp (htrapR k₀ hk₀_K hk₀_ball k hk).2.1).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hδ))
    have hr_tend : Tendsto (fun k ↦ ‖P.proxRes (run.x k)‖) atTop (𝓝 0) := by
      have hxStar_omega : xStar ∈ Ω := hAss.domPhi_subset_omega hLoc.xStar_mem.1.1
      have hr_cont : ContinuousAt (fun z ↦ ‖P.proxRes z‖) xStar :=
        (P.continuousAt_proxRes_of_mem_omega hAss hxStar_omega).norm
      have hr0 : ‖P.proxRes xStar‖ = 0 := by
        rw [(P.isStationary_iff_proxRes_eq_zero hAss).mp hLoc.xStar_mem.1, norm_zero]
      have hcomp : Tendsto (fun k ↦ ‖P.proxRes (run.x k)‖) atTop (𝓝 ‖P.proxRes xStar‖) :=
        hr_cont.tendsto.comp hx_tend
      rwa [hr0] at hcomp
    obtain ⟨eps7, heps7_pos, htrap6⟩ := htrap eps6 heps6_pos le_rfl
    obtain ⟨k₀, _, hk₀_K, hk₀_ball⟩ := mapClusterPt_kSet_exists_ge hLoc 0 heps7_pos
    have hev_sup : ∀ᶠ k in atTop,
        ‖P.proxRes (run.x (k + 1))‖ ≤
          lemma16HatC hAss hLoc * ‖P.proxRes (run.x k)‖ ^ min (1 + p.tau) (p.delta + q) := by
      refine eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩
      obtain ⟨hk_K, hx_eps6, hk_uns⟩ := htrap6 k₀ hk₀_K hk₀_ball k hk
      have hx_eps2 : run.x k ∈ Metric.closedBall xStar (localEps2 hAss hLoc) :=
        Metric.closedBall_subset_closedBall heps6_le hx_eps6
      rw [(hrun.not_unsuccessful_step_prop hpar hk_uns).1]
      simpa only [min_comm] using
        (hrun.superlinear_one_step hAss hpar hLoc hk_K (hnonstat k) hx_eps2).1
    exact ⟨hx_tend, hr_tend, hev_sup⟩
  · push Not at hnonstat
    obtain ⟨j₀, hj₀⟩ := hnonstat
    have hev_eq := eventually_const_of_exists_proxRes_eq_zero hAss hpar hrun hLoc hj₀
    have hx_tend : Tendsto run.x atTop (𝓝 xStar) :=
      tendsto_const_nhds.congr' (hev_eq.mono fun _ h ↦ h.symm)
    have hr_xStar : P.proxRes xStar = 0 :=
      (P.isStationary_iff_proxRes_eq_zero hAss).mp hLoc.xStar_mem.1
    have hr_tend : Tendsto (fun k ↦ ‖P.proxRes (run.x k)‖) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' (hev_eq.mono fun k hk ↦ ?_)
      dsimp only
      rw [hk, hr_xStar, norm_zero]
    have hev_sup : ∀ᶠ k in atTop,
        ‖P.proxRes (run.x (k + 1))‖ ≤
          lemma16HatC hAss hLoc * ‖P.proxRes (run.x k)‖ ^ min (1 + p.tau) (p.delta + q) := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev_eq
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      rw [hN (k + 1) (hk.trans (Nat.le_succ k)), hN k hk, hr_xStar, norm_zero,
        Real.zero_rpow (zero_lt_one.trans hrho_gt).ne', mul_zero]
    exact ⟨hx_tend, hr_tend, hev_sup⟩

/-- Under the standing composite and local error-bound assumptions with `1 / (1 + δ) < q`,
`{x^k}` converges to `x*`, `{‖r(x^k)‖}` converges to `0` at superlinear rate
`min {1 + τ, δ + q} > 1`, and `{dist(x^k, X*)}` converges to `0` at superlinear rate
`(1 + δ) q > 1`. -/
theorem tendsto_infDist_superlinear_of_inv_add_delta_lt
    (hAss : AssumptionGeneral P Ω) (hpar : p.Admissible) (hrun : run.Follows P p)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q)
    (hq : 1 / (1 + p.delta) < q) :
    1 < (1 + p.delta) * q ∧
      Tendsto run.x atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ ‖P.proxRes (run.x k)‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ Metric.infDist (run.x k) P.stronglyStationarySet) atTop (𝓝 0) ∧
      (∀ᶠ k in atTop,
        ‖P.proxRes (run.x (k + 1))‖ ≤
          lemma16HatC hAss hLoc * ‖P.proxRes (run.x k)‖ ^ min (1 + p.tau) (p.delta + q)) ∧
      (∀ᶠ k in atTop,
        Metric.infDist (run.x (k + 1)) P.stronglyStationarySet ≤
          lemma16TildeC hAss hLoc *
            Metric.infDist (run.x k) P.stronglyStationarySet ^ ((1 + p.delta) * q)) := by
  have h1d_pos : 0 < 1 + p.delta := by linarith [hpar.delta_pos]
  have hrate : 1 < (1 + p.delta) * q := by rwa [div_lt_iff₀' h1d_pos] at hq
  obtain ⟨_, hx_tend, hr_tend, hev_r⟩ :=
    hrun.tendsto_xStar_and_superlinear_proxRes hAss hpar hLoc
  have hinf_tend :
      Tendsto (fun k ↦ Metric.infDist (run.x k) P.stronglyStationarySet) atTop (𝓝 0) := by
    have hd_tend : Tendsto (fun k ↦ dist (run.x k) xStar) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hx_tend
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd_tend
      (fun _ ↦ Metric.infDist_nonneg) (fun _ ↦ Metric.infDist_le_dist_of_mem hLoc.xStar_mem)
  have hev_d : ∀ᶠ k in atTop,
      Metric.infDist (run.x (k + 1)) P.stronglyStationarySet ≤
        lemma16TildeC hAss hLoc *
          Metric.infDist (run.x k) P.stronglyStationarySet ^ ((1 + p.delta) * q) := by
    by_cases hnonstat : ∀ k : ℕ, P.proxRes (run.x k) ≠ 0
    · obtain ⟨eps6, heps6_pos, heps6_le, htrap⟩ :=
        local_trapping_radius_exists hAss hpar hrun hLoc hnonstat
      obtain ⟨eps7, heps7_pos, htrap6⟩ := htrap eps6 heps6_pos le_rfl
      obtain ⟨k₀, _, hk₀_K, hk₀_ball⟩ := mapClusterPt_kSet_exists_ge hLoc 0 heps7_pos
      refine eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩
      obtain ⟨hk_K, hx_eps6, hk_uns⟩ := htrap6 k₀ hk₀_K hk₀_ball k hk
      have hx_eps2 : run.x k ∈ Metric.closedBall xStar (localEps2 hAss hLoc) :=
        Metric.closedBall_subset_closedBall heps6_le hx_eps6
      rw [(hrun.not_unsuccessful_step_prop hpar hk_uns).1]
      exact (hrun.superlinear_one_step hAss hpar hLoc hk_K (hnonstat k) hx_eps2).2
    · push Not at hnonstat
      obtain ⟨j₀, hj₀⟩ := hnonstat
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (eventually_const_of_exists_proxRes_eq_zero hAss hpar hrun hLoc hj₀)
      have hinf_xStar : Metric.infDist xStar P.stronglyStationarySet = 0 :=
        Metric.infDist_zero_of_mem hLoc.xStar_mem
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      rw [hN (k + 1) (hk.trans (Nat.le_succ k)), hN k hk, hinf_xStar,
        Real.zero_rpow (zero_lt_one.trans hrate).ne', mul_zero]
  exact ⟨hrate, hx_tend, hr_tend, hinf_tend, hev_r, hev_d⟩

end AlgorithmRun.Follows

end LocalConvergenceRate

end Papers.arxiv_2404_02635

end
