module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teddy Meissner, Karl Glasner, "Simultaneous
   model discovery and state estimation under high data corruption", arXiv:2406.06707,
   https://arxiv.org/abs/2406.06707, DOI: https://doi.org/10.1137/24m1681008. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06707.HybridRegression
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Topology.Order.Basic

/-!
# Asymptotic Interpolation of Hybrid Regression

Lean 4 formalization of the small-$\lambda$ ($\lambda \to 0^+$) nonlinear least-squares limit,
large-$\lambda$ ($\lambda \to +\infty$) SINDy residual-minimization limit, and concrete nonlinear
2D witness from Section 2 (*Problem formulation*) of Teddy Meissner and Karl Glasner,
*Simultaneous model discovery and state estimation under high data corruption* (`arXiv:2406.06707`,
`Manuscript.tex`).

## Main declarations

* `Papers.arxiv_2406_06707.tendsto_hybridLoss_div_lam_of_differentiableAt`,
  `Papers.arxiv_2406_06707.tendsto_of_hybridLoss_le_uStar_nhdsWithin_zero`,
  `Papers.arxiv_2406_06707.tendsto_profileHybridObj_div_lam_nhdsWithin_zero`,
  `Papers.arxiv_2406_06707.tendsto_sInf_image_hybridLoss_div_lam_nhdsWithin_zero`: small-$\lambda$
  ($\lambda \to 0^+$) interpolation to classical nonlinear least squares.
* `Papers.arxiv_2406_06707.decoupledLargeLamObj`,
  `Papers.arxiv_2406_06707.isMinOn_decoupledLargeLamObj_iff`,
  `Papers.arxiv_2406_06707.iInf_decoupledLargeLamObj`,
  `Papers.arxiv_2406_06707.norm_sub_le_div_sqrt_of_hybridLoss_univ_le`,
  `Papers.arxiv_2406_06707.tendsto_profileHybridObj_univ_atTop`: large-$\lambda$
  ($\lambda \to +\infty$) decoupling and unconditional full-observation convergence to residual
  minimization.
* `Papers.arxiv_2406_06707.nonlinearShearResidual`,
  `Papers.arxiv_2406_06707.nonlinearShearSol`,
  `Papers.arxiv_2406_06707.exists_fin_two_nonlinear_hybrid_regression_witness`: concrete nonlinear
  discretized system on `EuclideanSpace ℝ (Fin 2)` jointly instantiating all main equivalences and
  asymptotic limits.

## Source correspondence

*  ($\lambda \to 0^+$, lines 372–380): `isMinOn_univ_hybridLoss_zero_of_eq_zero`,
  `isMinOn_univ_hybridLoss_zero_iff_eq_zero`, `unique_isMinOn_univ_hybridLoss_zero_iff`,
  `profileHybridObj_div_lam_le`, `tendsto_sInf_image_hybridLoss_div_lam_nhdsWithin_zero`,
  `tendsto_hybridLoss_div_lam_of_differentiableAt`,
  `tendsto_of_hybridLoss_le_uStar_nhdsWithin_zero`,
  `tendsto_profileHybridObj_div_lam_nhdsWithin_zero`.
*  and residual limit ($\lambda \to +\infty$, lines 381–395): `decoupledLargeLamObj`,
  `isMinOn_decoupledLargeLamObj_iff`, `iInf_decoupledLargeLamObj`,
  `norm_sub_le_div_sqrt_of_hybridLoss_univ_le`, `tendsto_profileHybridObj_univ_atTop`.
* Joint intended-domain witness: `nonlinearShearResidual`, `nonlinearShearSol`,
  `nonlinearShearResidual_not_affine`, `bijective_nonlinearShearResidual`,
  `exists_fin_two_nonlinear_hybrid_regression_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06707

open Filter Set
open scoped Topology

noncomputable section

/-! ### 1. Small-$\lambda$ limit: interpolation to nonlinear least squares ($\lambda \to 0^+$) -/

private lemma tendsto_mul_const_nhdsWithin_zero (c : ℝ) :
    Tendsto (fun lam : ℝ ↦ lam * c) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
  ((by fun_prop : Continuous fun lam : ℝ ↦ lam * c).tendsto' 0 0 (zero_mul c)).mono_left
    nhdsWithin_le_nhds

private lemma tendsto_const_mul_nhdsWithin_zero (c : ℝ) :
    Tendsto (fun lam : ℝ ↦ c * lam) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
  ((by fun_prop : Continuous fun lam : ℝ ↦ c * lam).tendsto' 0 0 (mul_zero c)).mono_left
    nhdsWithin_le_nhds

section SmallLambdaDegenerate

variable {ι κ P : Type*} [Fintype κ]
  (N : EuclideanSpace ℝ ι → P → EuclideanSpace ℝ κ) (D : Finset ι) (uhat : EuclideanSpace ℝ D)

/-- At $\lambda = 0$, every root $N(u_0; \theta) = 0$ globally minimizes
$\mathcal{L}_0(\theta, \cdot)$. -/
theorem isMinOn_univ_hybridLoss_zero_of_eq_zero (θ : P) {u₀ : EuclideanSpace ℝ ι}
    (hroot : N u₀ θ = 0) :
    IsMinOn (hybridLoss N D uhat 0 θ) univ u₀ := by
  rw [isMinOn_iff]; intro u _
  simp only [hybridLoss_zero_lam, hroot, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sq_nonneg]

/-- When a root $N(u^*(\theta); \theta) = 0$ exists, global minimizers of
$\mathcal{L}_0(\theta, \cdot)$ are precisely the roots of $N(\cdot; \theta) = 0$. -/
theorem isMinOn_univ_hybridLoss_zero_iff_eq_zero {uStar : P → EuclideanSpace ℝ ι} {θ : P}
    (hroot : N (uStar θ) θ = 0) (u : EuclideanSpace ℝ ι) :
    IsMinOn (hybridLoss N D uhat 0 θ) univ u ↔ N u θ = 0 := by
  refine ⟨fun hmin ↦ ?_, isMinOn_univ_hybridLoss_zero_of_eq_zero N D uhat θ⟩
  rw [isMinOn_iff] at hmin
  have hle := hmin (uStar θ) (mem_univ (uStar θ))
  simp only [hybridLoss_zero_lam, hroot, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at hle
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

/-- When $N(u^*(\theta); \theta) = 0$, $u^*(\theta)$ is the unique global minimizer of
$\mathcal{L}_0(\theta, \cdot)$ iff $u^*(\theta)$ is the unique root of $N(\cdot; \theta) = 0$. -/
theorem unique_isMinOn_univ_hybridLoss_zero_iff {uStar : P → EuclideanSpace ℝ ι} {θ : P}
    (hroot : N (uStar θ) θ = 0) :
    (∀ u, IsMinOn (hybridLoss N D uhat 0 θ) univ u ↔ u = uStar θ) ↔
      (∀ u, N u θ = 0 ↔ u = uStar θ) :=
  forall_congr' fun u ↦ by rw [isMinOn_univ_hybridLoss_zero_iff_eq_zero N D uhat hroot u]

/-- Universal small-$\lambda$ upper bound: for $\lambda > 0$ and $N(u^*(\theta); \theta) = 0$,
$F(\theta) / \lambda \le \|\hat{u} - u^*(\theta)|_D\|_2^2$. -/
theorem profileHybridObj_div_lam_le {lam : ℝ} (hlam : 0 < lam) {uStar : P → EuclideanSpace ℝ ι}
    {θ : P} (hroot : N (uStar θ) θ = 0) :
    profileHybridObj N D uhat lam θ / lam ≤ ‖uhat - obsRestrict D (uStar θ)‖ ^ 2 := by
  rw [div_le_iff₀' hlam]
  refine (profileHybridObj_le N D uhat hlam.le θ (uStar θ)).trans ?_
  simp only [hybridLoss_def, hroot, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, le_refl]

private lemma tendsto_ciInf_subtype_hybridLoss_div_lam_nhdsWithin_zero
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {uStar : P → EuclideanSpace ℝ ι} {θ : P}
    (huK : uStar θ ∈ K) (hcont : ContinuousOn (fun u ↦ N u θ) K) (hroot : N (uStar θ) θ = 0)
    (huniq : ∀ u ∈ K, N u θ = 0 → u = uStar θ) :
    Tendsto (fun lam ↦ (⨅ u : K, hybridLoss N D uhat lam θ u.1) / lam)
      (nhdsWithin 0 (Ioi 0)) (nhds (‖uhat - obsRestrict D (uStar θ)‖ ^ 2)) := by
  have : Nonempty K := ⟨⟨uStar θ, huK⟩⟩
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨a', haa', ha'L⟩ := exists_between ha
    have hmis : Continuous fun v : EuclideanSpace ℝ ι ↦ ‖uhat - obsRestrict D v‖ ^ 2 :=
      continuous_misfitSq D uhat
    let U : Set (EuclideanSpace ℝ ι) := {v | a' < ‖uhat - obsRestrict D v‖ ^ 2}
    have hη_ex : ∃ η : ℝ, 0 < η ∧ ∀ v ∈ K \ U, η ≤ ‖N v θ‖ ^ 2 := by
      rcases (K \ U).eq_empty_or_nonempty with hempty | hne
      · exact ⟨1, zero_lt_one, fun v hv ↦ False.elim (hempty.subset hv)⟩
      · obtain ⟨v₀, hv₀, hv₀_min⟩ := (hK.diff (isOpen_lt continuous_const hmis)).exists_isMinOn
          hne (((hcont.mono sdiff_subset).norm).pow 2)
        refine ⟨‖N v₀ θ‖ ^ 2, lt_of_le_of_ne (sq_nonneg _) (Ne.symm fun hzero ↦ ?_),
          fun v hv ↦ hv₀_min hv⟩
        exact hv₀.2 (huniq v₀ hv₀.1 (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)) ▸ ha'L)
    obtain ⟨η, hη, hη_bound⟩ := hη_ex
    have hpos_lam : ∀ᶠ lam : ℝ in nhdsWithin 0 (Ioi 0), 0 < lam := self_mem_nhdsWithin
    refine (hpos_lam.and (((tendsto_mul_const_nhdsWithin_zero a').eventually
      (gt_mem_nhds hη)).mono fun _ h ↦ h.le)).mono fun lam ⟨hlam, hlam_a'⟩ ↦ haa'.trans_le ?_
    rw [le_div_iff₀' hlam]; refine le_ciInf fun u ↦ ?_
    by_cases hu : u.1 ∈ U
    · exact (mul_le_mul_of_nonneg_left (le_of_lt hu) hlam.le).trans
        (lam_mul_misfit_sq_le_hybridLoss N D uhat lam θ u.1)
    · exact hlam_a'.trans ((hη_bound u.1 ⟨u.2, hu⟩).trans
        (norm_residual_sq_le_hybridLoss N D uhat hlam.le θ u.1))
  · refine eventually_nhdsWithin_of_forall fun lam (hlam : 0 < lam) ↦ ?_
    have hbdd : BddBelow (range fun u : K ↦ hybridLoss N D uhat lam θ u.1) :=
      ⟨0, by rintro _ ⟨u, rfl⟩; exact hybridLoss_nonneg N D uhat hlam.le θ u.1⟩
    have hle : (⨅ u : K, hybridLoss N D uhat lam θ u.1) / lam ≤
        ‖uhat - obsRestrict D (uStar θ)‖ ^ 2 := by
      rw [div_le_iff₀' hlam]; refine (ciInf_le hbdd ⟨uStar θ, huK⟩).trans ?_
      simp only [hybridLoss_def, hroot, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add, le_refl]
    exact hle.trans_lt hb

/-- Compact-constraint small-$\lambda$ convergence without coercivity at infinity: on any compact
$K$ containing the unique root $u^*(\theta)$ of $N(\cdot; \theta)$ in $K$,
$\inf (\mathcal{L}_\lambda(\theta, \cdot) '' K) / \lambda \to \|\hat{u} - u^*(\theta)|_D\|_2^2$. -/
theorem tendsto_sInf_image_hybridLoss_div_lam_nhdsWithin_zero
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {uStar : P → EuclideanSpace ℝ ι} {θ : P}
    (huK : uStar θ ∈ K) (hcont : ContinuousOn (fun u ↦ N u θ) K) (hroot : N (uStar θ) θ = 0)
    (huniq : ∀ u ∈ K, N u θ = 0 → u = uStar θ) :
    Tendsto (fun lam ↦ sInf (hybridLoss N D uhat lam θ '' K) / lam)
      (nhdsWithin 0 (Ioi 0)) (nhds (‖uhat - obsRestrict D (uStar θ)‖ ^ 2)) := by
  simp_rw [sInf_image']
  exact tendsto_ciInf_subtype_hybridLoss_div_lam_nhdsWithin_zero
    N D uhat hK huK hcont hroot huniq

end SmallLambdaDegenerate

section SmallLambdaAsymptotics

variable {ι κ P : Type*} [Fintype ι] [Fintype κ]
  (N : EuclideanSpace ℝ ι → P → EuclideanSpace ℝ κ) (D : Finset ι) (uhat : EuclideanSpace ℝ D)

private lemma tendsto_hybridLoss_div_lam_of_hasFDerivAt {uStar : P → EuclideanSpace ℝ ι} {θ : P}
    {J : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ}
    (hroot : N (uStar θ) θ = 0) (hfderiv : HasFDerivAt (fun u ↦ N u θ) J (uStar θ))
    {u : ℝ → EuclideanSpace ℝ ι} {C : ℝ}
    (hu : ∀ᶠ lam in nhdsWithin 0 (Ioi 0), ‖u lam - uStar θ‖ ≤ C * lam) :
    Tendsto (fun lam ↦ hybridLoss N D uhat lam θ (u lam) / lam)
      (nhdsWithin 0 (Ioi 0)) (nhds (‖uhat - obsRestrict D (uStar θ)‖ ^ 2)) := by
  let M : ℝ := max C 0
  have hpos_lam : ∀ᶠ lam : ℝ in nhdsWithin 0 (Ioi 0), 0 < lam := self_mem_nhdsWithin
  have huM : ∀ᶠ lam in nhdsWithin 0 (Ioi 0), ‖u lam - uStar θ‖ ≤ M * lam :=
    (hpos_lam.and hu).mono fun lam ⟨hlam, hbound⟩ ↦
      hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hlam.le)
  have hu_tendsto : Tendsto u (nhdsWithin 0 (Ioi 0)) (nhds (uStar θ)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) huM (tendsto_const_mul_nhdsWithin_zero M)
  have hN_lip : ∀ᶠ v in nhds (uStar θ), ‖N v θ‖ ≤ (‖J‖ + 1) * ‖v - uStar θ‖ := by
    refine (hfderiv.isLittleO.bound zero_lt_one).mono fun v hv ↦ ?_
    have hv' : ‖N v θ - J (v - uStar θ)‖ ≤ 1 * ‖v - uStar θ‖ := by
      simpa only [hroot, sub_zero] using hv
    calc ‖N v θ‖ = ‖(N v θ - J (v - uStar θ)) + J (v - uStar θ)‖ := by rw [sub_add_cancel]
      _ ≤ 1 * ‖v - uStar θ‖ + ‖J‖ * ‖v - uStar θ‖ :=
        (norm_add_le _ _).trans (add_le_add hv' (J.le_opNorm _))
      _ = (‖J‖ + 1) * ‖v - uStar θ‖ := by ring
  let K : ℝ := (‖J‖ + 1) * M
  have hK_nn : 0 ≤ K := mul_nonneg (by positivity) (le_max_right C 0)
  have hres : Tendsto (fun lam ↦ ‖N (u lam) θ‖ ^ 2 / lam) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine squeeze_zero' (hpos_lam.mono fun _ hlam ↦ div_nonneg (sq_nonneg _) hlam.le)
      ((hpos_lam.and (huM.and (hu_tendsto.eventually hN_lip))).mono
        fun lam ⟨hlam, hdist, hlip⟩ ↦ ?_) (tendsto_const_mul_nhdsWithin_zero (K ^ 2))
    have hN_le : ‖N (u lam) θ‖ ≤ K * lam :=
      hlip.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq (by ring))
    have h1 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK_nn hlam.le)).mpr hN_le
    rw [div_le_iff₀ hlam]; nlinarith
  have hmis : Tendsto (fun lam ↦ ‖uhat - obsRestrict D (u lam)‖ ^ 2) (nhdsWithin 0 (Ioi 0))
      (nhds (‖uhat - obsRestrict D (uStar θ)‖ ^ 2)) :=
    (continuous_misfitSq D uhat).continuousAt.tendsto.comp hu_tendsto
  have hsum := hres.add hmis; rw [zero_add] at hsum
  refine hsum.congr' (eventually_nhdsWithin_of_forall fun lam (hlam : 0 < lam) ↦ ?_)
  dsimp only; rw [hybridLoss_def, add_div, mul_div_cancel_left₀ _ hlam.ne']

/-- Perturbative $O(\lambda)$ curve expansion: if $N(u^*(\theta); \theta) = 0$,
$u \mapsto N(u; \theta)$ is differentiable at $u^*(\theta)$, and
$\|u(\lambda) - u^*(\theta)\|_2 \le C \lambda$ for small $\lambda > 0$, then
$\mathcal{L}_\lambda(\theta, u(\lambda)) / \lambda \to \|\hat{u} - u^*(\theta)|_D\|_2^2$. -/
theorem tendsto_hybridLoss_div_lam_of_differentiableAt {uStar : P → EuclideanSpace ℝ ι} {θ : P}
    (hroot : N (uStar θ) θ = 0) (hdiff : DifferentiableAt ℝ (fun u ↦ N u θ) (uStar θ))
    {u : ℝ → EuclideanSpace ℝ ι} {C : ℝ}
    (hu : ∀ᶠ lam in nhdsWithin 0 (Ioi 0), ‖u lam - uStar θ‖ ≤ C * lam) :
    Tendsto (fun lam ↦ hybridLoss N D uhat lam θ (u lam) / lam)
      (nhdsWithin 0 (Ioi 0)) (nhds (‖uhat - obsRestrict D (uStar θ)‖ ^ 2)) :=
  tendsto_hybridLoss_div_lam_of_hasFDerivAt N D uhat hroot hdiff.hasFDerivAt hu

private lemma exists_pos_le_norm_of_coercive
    {N : EuclideanSpace ℝ ι → P → EuclideanSpace ℝ κ} {uStar : P → EuclideanSpace ℝ ι} {θ : P}
    (hcont : Continuous (fun u ↦ N u θ)) (huniq : ∀ u, N u θ = 0 → u = uStar θ)
    (hcoerc : ∃ R δ, 0 < δ ∧ ∀ u, R ≤ ‖u‖ → δ ≤ ‖N u θ‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ v, ε ≤ ‖v - uStar θ‖ → η ≤ ‖N v θ‖ := by
  obtain ⟨R, δ, hδ, hR⟩ := hcoerc
  let R' : ℝ := max R (‖uStar θ‖ + ε)
  let K : Set (EuclideanSpace ℝ ι) := Metric.closedBall 0 R' ∩ (Metric.ball (uStar θ) ε)ᶜ
  have hK : IsCompact K := (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R').inter_right
    Metric.isOpen_ball.isClosed_compl
  rcases K.eq_empty_or_nonempty with hempty | hne
  · refine ⟨δ, hδ, fun v hv ↦ hR v ?_⟩
    by_contra! hvR
    have hvR' : ‖v‖ ≤ R' := hvR.le.trans (le_max_left _ _)
    exact hempty.subset ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hvR',
      by simpa only [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] using hv⟩
  · obtain ⟨v₀, hv₀, hv₀_min⟩ := hK.exists_isMinOn hne hcont.norm.continuousOn
    have hv₀_pos : 0 < ‖N v₀ θ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun hzero ↦
      hv₀.2 (by simp only [Metric.mem_ball, huniq v₀ (norm_eq_zero.mp hzero), dist_self, hε]))
    refine ⟨min δ ‖N v₀ θ‖, lt_min hδ hv₀_pos, fun v hv ↦ ?_⟩
    by_cases hvR' : ‖v‖ ≤ R'
    · exact (min_le_right δ ‖N v₀ θ‖).trans (hv₀_min
        ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hvR',
          by simpa only [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] using hv⟩)
    · push Not at hvR'
      exact (min_le_left δ ‖N v₀ θ‖).trans (hR v ((le_max_left _ _).trans hvR'.le))

/-- State convergence in the small-$\lambda$ limit: every near-optimal state selection $u(\lambda)$
with $\mathcal{L}_\lambda(\theta, u(\lambda)) \le \mathcal{L}_\lambda(\theta, u^*(\theta))$
converges to $u^*(\theta)$ as $\lambda \to 0^+$. -/
theorem tendsto_of_hybridLoss_le_uStar_nhdsWithin_zero {uStar : P → EuclideanSpace ℝ ι} {θ : P}
    (hcont : Continuous (fun u ↦ N u θ)) (hroot : N (uStar θ) θ = 0)
    (huniq : ∀ u, N u θ = 0 → u = uStar θ)
    (hcoerc : ∃ R δ, 0 < δ ∧ ∀ u, R ≤ ‖u‖ → δ ≤ ‖N u θ‖) {u : ℝ → EuclideanSpace ℝ ι}
    (hu : ∀ᶠ lam in nhdsWithin 0 (Ioi 0),
      hybridLoss N D uhat lam θ (u lam) ≤ hybridLoss N D uhat lam θ (uStar θ)) :
    Tendsto u (nhdsWithin 0 (Ioi 0)) (nhds (uStar θ)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η, hη, hη_bound⟩ := exists_pos_le_norm_of_coercive hcont huniq hcoerc hε
  have hpos_lam : ∀ᶠ lam : ℝ in nhdsWithin 0 (Ioi 0), 0 < lam := self_mem_nhdsWithin
  have hev_small := (tendsto_mul_const_nhdsWithin_zero
    (‖uhat - obsRestrict D (uStar θ)‖ ^ 2)).eventually (gt_mem_nhds (sq_pos_of_pos hη))
  refine (hpos_lam.and (hu.and hev_small)).mono fun lam ⟨hlam, hloss, hsmall⟩ ↦ ?_
  rw [dist_eq_norm]; by_contra! hdist
  have hge := (sq_le_sq₀ hη.le (norm_nonneg _)).mpr (hη_bound (u lam) hdist)
  have hle : ‖N (u lam) θ‖ ^ 2 ≤ lam * ‖uhat - obsRestrict D (uStar θ)‖ ^ 2 := by
    refine (norm_residual_sq_le_hybridLoss N D uhat hlam.le θ (u lam)).trans (hloss.trans ?_)
    simp only [hybridLoss_def, hroot, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, le_refl]
  linarith

/-- Exact small-$\lambda$ profile convergence: under continuity, root uniqueness, and coercivity
away from roots, $F(\theta) / \lambda \to \|\hat{u} - u^*(\theta)|_D\|_2^2$ as $\lambda \to 0^+$. -/
theorem tendsto_profileHybridObj_div_lam_nhdsWithin_zero {uStar : P → EuclideanSpace ℝ ι} {θ : P}
    (hcont : Continuous (fun u ↦ N u θ)) (hroot : N (uStar θ) θ = 0)
    (huniq : ∀ u, N u θ = 0 → u = uStar θ)
    (hcoerc : ∃ R δ, 0 < δ ∧ ∀ u, R ≤ ‖u‖ → δ ≤ ‖N u θ‖) :
    Tendsto (fun lam ↦ profileHybridObj N D uhat lam θ / lam)
      (nhdsWithin 0 (Ioi 0)) (nhds (‖uhat - obsRestrict D (uStar θ)‖ ^ 2)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦
    eventually_nhdsWithin_of_forall fun lam (hlam : 0 < lam) ↦
      (profileHybridObj_div_lam_le N D uhat hlam hroot).trans_lt hb⟩
  obtain ⟨a', haa', ha'L⟩ := exists_between ha
  have hmis_cont : Continuous fun v : EuclideanSpace ℝ ι ↦ ‖uhat - obsRestrict D v‖ ^ 2 :=
    continuous_misfitSq D uhat
  obtain ⟨ε, hε, hε_ball⟩ := Metric.eventually_nhds_iff.mp
    ((hmis_cont.continuousAt (x := uStar θ)).eventually (Ioi_mem_nhds ha'L))
  obtain ⟨η, hη, hη_bound⟩ := exists_pos_le_norm_of_coercive hcont huniq hcoerc hε
  have hpos_lam : ∀ᶠ lam : ℝ in nhdsWithin 0 (Ioi 0), 0 < lam := self_mem_nhdsWithin
  refine (hpos_lam.and ((tendsto_mul_const_nhdsWithin_zero a').eventually
    (gt_mem_nhds (sq_pos_of_pos hη)))).mono fun lam ⟨hlam, hsmall⟩ ↦ haa'.trans_le ?_
  rw [le_div_iff₀' hlam, le_profileHybridObj_iff N D uhat hlam.le]; intro v
  by_cases hv : ‖v - uStar θ‖ < ε
  · exact (mul_le_mul_of_nonneg_left (hε_ball (by simpa only [dist_eq_norm] using hv)).le
      hlam.le).trans (lam_mul_misfit_sq_le_hybridLoss N D uhat lam θ v)
  · push Not at hv
    exact hsmall.le.trans (((sq_le_sq₀ hη.le (norm_nonneg _)).mpr (hη_bound v hv)).trans
      (norm_residual_sq_le_hybridLoss N D uhat hlam.le θ v))

end SmallLambdaAsymptotics

/-! ### 2. Large-$\lambda$ limit: interpolation to residual-only SINDy regression -/

section LargeLambda

variable {ι κ P : Type*} [Fintype ι] [Fintype κ]
  (N : EuclideanSpace ℝ ι → P → EuclideanSpace ℝ κ) (uhatFull : EuclideanSpace ℝ ι)

/-- Decoupled large-$\lambda$ correction objective
$\|N(\hat{u}; \theta)\|_2^2 + \|\hat{u} - u_1\|_2^2$. -/
def decoupledLargeLamObj (θ : P) (u₁ : EuclideanSpace ℝ ι) : ℝ :=
  ‖N uhatFull θ‖ ^ 2 + ‖uhatFull - u₁‖ ^ 2

theorem decoupledLargeLamObj_def (θ : P) (u₁ : EuclideanSpace ℝ ι) :
    decoupledLargeLamObj N uhatFull θ u₁ = ‖N uhatFull θ‖ ^ 2 + ‖uhatFull - u₁‖ ^ 2 := by rfl

/-- Exact decoupling of the large-$\lambda$ correction problem on $S \times \mathbb{R}^\iota$ at
$(\theta_0, u_1)$ with $\theta_0 \in S$. -/
theorem isMinOn_decoupledLargeLamObj_iff {S : Set P} {θ₀ : P} (hθ₀ : θ₀ ∈ S)
    (u₁ : EuclideanSpace ℝ ι) :
    IsMinOn (fun p : P × EuclideanSpace ℝ ι ↦ decoupledLargeLamObj N uhatFull p.1 p.2)
      (S ×ˢ univ) (θ₀, u₁) ↔
      u₁ = uhatFull ∧ IsMinOn (fun θ ↦ ‖N uhatFull θ‖ ^ 2) S θ₀ := by
  simp only [isMinOn_iff, mem_prod, mem_univ, and_true, Prod.forall, decoupledLargeLamObj_def]
  constructor
  · intro hmin
    have hself := hmin θ₀ uhatFull hθ₀
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at hself
    have hsq : ‖uhatFull - u₁‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have hu₁ : u₁ = uhatFull := (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm
    refine ⟨hu₁, fun θ hθ ↦ ?_⟩
    simpa only [hu₁, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] using hmin θ uhatFull hθ
  · rintro ⟨rfl, hθmin⟩ θ u hθ
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    exact (hθmin θ hθ).trans (le_add_of_nonneg_right (sq_nonneg _))

/-- The joint infimum of the decoupled large-$\lambda$ objective equals
$\inf_\theta \|N(\hat{u}; \theta)\|_2^2$. -/
theorem iInf_decoupledLargeLamObj :
    (⨅ p : P × EuclideanSpace ℝ ι, decoupledLargeLamObj N uhatFull p.1 p.2) =
      ⨅ θ : P, ‖N uhatFull θ‖ ^ 2 := by
  rcases isEmpty_or_nonempty P with hEmpty | hNonempty
  · have : IsEmpty (P × EuclideanSpace ℝ ι) := ⟨fun p ↦ hEmpty.false p.1⟩
    simp only [iInf, range_eq_empty]
  · have hbdd_joint :
        BddBelow (range fun p : P × EuclideanSpace ℝ ι ↦ decoupledLargeLamObj N uhatFull p.1 p.2) :=
      ⟨0, by rintro _ ⟨p, rfl⟩; exact add_nonneg (sq_nonneg _) (sq_nonneg _)⟩
    have hbdd_res : BddBelow (range fun θ : P ↦ ‖N uhatFull θ‖ ^ 2) :=
      ⟨0, by rintro _ ⟨θ, rfl⟩; exact sq_nonneg _⟩
    refine le_antisymm (le_ciInf fun θ ↦ (ciInf_le hbdd_joint (θ, uhatFull)).trans ?_)
      (le_ciInf fun p ↦ (ciInf_le hbdd_res p.1).trans (le_add_of_nonneg_right (sq_nonneg _)))
    simp only [decoupledLargeLamObj_def, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, le_refl]

/-- Quantitative full-observation state-concentration bound: for $\lambda > 0$, any state $u$ with
$\mathcal{L}_\lambda(\theta, u) \le \mathcal{L}_\lambda(\theta, \hat{u})$ satisfies
$\|u - \hat{u}\|_2 \le \|N(\hat{u}; \theta)\|_2 / \sqrt{\lambda}$. -/
theorem norm_sub_le_div_sqrt_of_hybridLoss_univ_le {lam : ℝ} (hlam : 0 < lam) (θ : P)
    {u : EuclideanSpace ℝ ι}
    (hu : hybridLoss N Finset.univ (obsRestrict Finset.univ uhatFull) lam θ u ≤
      hybridLoss N Finset.univ (obsRestrict Finset.univ uhatFull) lam θ uhatFull) :
    ‖u - uhatFull‖ ≤ ‖N uhatFull θ‖ / Real.sqrt lam := by
  have h1 := lam_mul_misfit_sq_le_hybridLoss N Finset.univ
    (obsRestrict Finset.univ uhatFull) lam θ u
  rw [norm_sub_obsRestrict_univ, norm_sub_rev] at h1
  have hu' : hybridLoss N Finset.univ (obsRestrict Finset.univ uhatFull) lam θ u ≤
      ‖N uhatFull θ‖ ^ 2 :=
    hu.trans_eq (hybridLoss_of_obsRestrict_eq N Finset.univ _ lam θ rfl)
  have hsq : ‖u - uhatFull‖ ^ 2 ≤ (‖N uhatFull θ‖ / Real.sqrt lam) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hlam.le, le_div_iff₀' hlam]; exact h1.trans hu'
  exact (sq_le_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp hsq

/-- Unconditional large-$\lambda$ full-observation profile convergence: for any continuous
$u \mapsto N(u; \theta)$, $F(\theta) \to \|N(\hat{u}; \theta)\|_2^2$ as $\lambda \to +\infty$. -/
theorem tendsto_profileHybridObj_univ_atTop (θ : P) (hcont : Continuous (fun u ↦ N u θ)) :
    Tendsto
      (fun lam ↦ profileHybridObj N Finset.univ (obsRestrict Finset.univ uhatFull) lam θ)
      atTop (nhds (‖N uhatFull θ‖ ^ 2)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨a', haa', ha'L⟩ := exists_between ha
    have hN_cont : Continuous fun u : EuclideanSpace ℝ ι ↦ ‖N u θ‖ ^ 2 := hcont.norm.pow 2
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
      ((hN_cont.continuousAt (x := uhatFull)).eventually (Ioi_mem_nhds ha'L))
    refine (eventually_gt_atTop (max 0 (max a' 0 / δ ^ 2))).mono
      fun lam hlam_gt ↦ haa'.trans_le ?_
    have hlam_nn : 0 ≤ lam := (le_max_left _ _).trans hlam_gt.le
    have hlam_δ : a' ≤ lam * δ ^ 2 := (le_max_left a' 0).trans
      ((div_lt_iff₀ (sq_pos_of_pos hδ)).mp (lt_of_le_of_lt (le_max_right _ _) hlam_gt)).le
    rw [le_profileHybridObj_iff N Finset.univ (obsRestrict Finset.univ uhatFull) hlam_nn]; intro u
    by_cases hu : ‖u - uhatFull‖ < δ
    · exact ((hδ_ball (by simpa only [dist_eq_norm] using hu)).le).trans
        (norm_residual_sq_le_hybridLoss N Finset.univ
          (obsRestrict Finset.univ uhatFull) hlam_nn θ u)
    · push Not at hu
      have hu_mis :
          δ ^ 2 ≤ ‖obsRestrict Finset.univ uhatFull - obsRestrict Finset.univ u‖ ^ 2 := by
        rw [norm_sub_obsRestrict_univ, norm_sub_rev]
        exact (sq_le_sq₀ hδ.le (norm_nonneg _)).mpr hu
      exact hlam_δ.trans ((mul_le_mul_of_nonneg_left hu_mis hlam_nn).trans
        (lam_mul_misfit_sq_le_hybridLoss N Finset.univ
          (obsRestrict Finset.univ uhatFull) lam θ u))
  · refine (eventually_ge_atTop (0 : ℝ)).mono fun lam hlam ↦
      (profileHybridObj_le N Finset.univ (obsRestrict Finset.univ uhatFull)
        hlam θ uhatFull).trans_lt ?_
    simpa only [hybridLoss_of_obsRestrict_eq N Finset.univ _ lam θ rfl] using hb

end LargeLambda

/-! ### 3. Intended-domain nonlinear discretized non-vacuity witness -/

section NonlinearWitness

/-- Concrete nonlinear discretized operator
$N(u; \theta) = (u_0 - \theta_0, u_1 + u_0^2 - \theta_1)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def nonlinearShearResidual (u θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u 0 - θ 0, u 1 + (u 0) ^ 2 - θ 1]

/-- Exact closed-form solution map $u^*(\theta) = (\theta_0, \theta_1 - \theta_0^2)$ of
`nonlinearShearResidual u θ = 0`. -/
def nonlinearShearSol (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![θ 0, θ 1 - (θ 0) ^ 2]

private lemma nonlinearShearResidual_apply_zero (u θ : EuclideanSpace ℝ (Fin 2)) :
    nonlinearShearResidual u θ 0 = u 0 - θ 0 := by rfl

private lemma nonlinearShearResidual_apply_one (u θ : EuclideanSpace ℝ (Fin 2)) :
    nonlinearShearResidual u θ 1 = u 1 + (u 0) ^ 2 - θ 1 := by rfl

/-- `nonlinearShearResidual` is genuinely nonlinear (non-affine) in $u$ for every $\theta$. -/
theorem nonlinearShearResidual_not_affine (θ : EuclideanSpace ℝ (Fin 2)) :
    ¬∃ L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ u, nonlinearShearResidual u θ = L u + nonlinearShearResidual 0 θ := by
  rintro ⟨L, hL⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hL e₀)
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hL ((2 : ℝ) • e₀))
  simp only [PiLp.add_apply, LinearMap.map_smul, PiLp.smul_apply, smul_eq_mul,
    nonlinearShearResidual_apply_one, PiLp.zero_apply] at h1 h2
  have he₀ : e₀ 0 = 1 ∧ e₀ 1 = 0 := ⟨rfl, rfl⟩
  rw [he₀.1, he₀.2] at h1 h2; linarith

/-- For every $\theta$, `u ↦ nonlinearShearResidual u θ` is a global bijection on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem bijective_nonlinearShearResidual (θ : EuclideanSpace ℝ (Fin 2)) :
    Function.Bijective (fun u ↦ nonlinearShearResidual u θ) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun w ↦ WithLp.toLp 2 ![w 0 + θ 0, w 1 + θ 1 - (w 0 + θ 0) ^ 2], fun u ↦ ?_, fun w ↦ ?_⟩
  · ext i; fin_cases i
    · change (u 0 - θ 0) + θ 0 = u 0; ring
    · change (u 1 + (u 0) ^ 2 - θ 1) + θ 1 - ((u 0 - θ 0) + θ 0) ^ 2 = u 1; ring
  · ext i; fin_cases i
    · change (w 0 + θ 0) - θ 0 = w 0; ring
    · change (w 1 + θ 1 - (w 0 + θ 0) ^ 2) + (w 0 + θ 0) ^ 2 - θ 1 = w 1; ring

private lemma nonlinearShearResidual_eq_zero_iff (u θ : EuclideanSpace ℝ (Fin 2)) :
    nonlinearShearResidual u θ = 0 ↔ u = nonlinearShearSol θ := by
  have hsol : nonlinearShearResidual (nonlinearShearSol θ) θ = 0 := by
    ext i; fin_cases i
    · change θ 0 - θ 0 = 0; ring
    · change (θ 1 - (θ 0) ^ 2) + (θ 0) ^ 2 - θ 1 = 0; ring
  exact ⟨fun hu ↦ (bijective_nonlinearShearResidual θ).1 (hu.trans hsol.symm), fun hu ↦ hu ▸ hsol⟩

private lemma differentiable_nonlinearShearResidual (θ : EuclideanSpace ℝ (Fin 2)) :
    Differentiable ℝ (fun u ↦ nonlinearShearResidual u θ) := by
  rw [differentiable_piLp 2]; intro i; fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiable.sub_const (θ 0)
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) 1).differentiable.add
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).differentiable.pow 2)).sub_const (θ 1)

private lemma coercive_nonlinearShearResidual (θ : EuclideanSpace ℝ (Fin 2)) :
    ∃ R δ, 0 < δ ∧ ∀ u, R ≤ ‖u‖ → δ ≤ ‖nonlinearShearResidual u θ‖ := by
  set B₀ : ℝ := 2 * (θ 0) ^ 2 + 2 with hB₀_def
  set B₁ : ℝ := 2 + 2 * (B₀ + |θ 1|) ^ 2 with hB₁_def
  refine ⟨B₀ + B₁ + 1, 1, zero_lt_one, fun u hu ↦ ?_⟩
  by_contra! hlt
  have hsq : ‖nonlinearShearResidual u θ‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg (nonlinearShearResidual u θ)]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, nonlinearShearResidual_apply_zero,
    nonlinearShearResidual_apply_one] at hsq
  have hu0_sq : (u 0) ^ 2 ≤ B₀ := by
    nlinarith [sq_nonneg (u 0 - 2 * θ 0), sq_nonneg (u 1 + (u 0) ^ 2 - θ 1)]
  have hmid : (θ 1 - (u 0) ^ 2) ^ 2 ≤ (B₀ + |θ 1|) ^ 2 := by
    nlinarith [sq_nonneg (u 0), neg_abs_le (θ 1), le_abs_self (θ 1), abs_nonneg (θ 1)]
  have hu1_sq : (u 1) ^ 2 ≤ B₁ := by
    nlinarith [sq_nonneg (u 0 - θ 0), sq_nonneg (u 1 - 2 * (θ 1 - (u 0) ^ 2))]
  have hu_ge := (sq_le_sq₀ (by positivity) (norm_nonneg u)).mpr hu
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hu_ge
  have hB0 : 0 ≤ B₀ := by positivity
  have hB1 : 0 ≤ B₁ := by positivity
  nlinarith

/-- Non-degenerate nonlinear discretized witness on `EuclideanSpace ℝ (Fin 2)` simultaneously
instantiating the Gaussian MLE equivalence, the approximate log-likelihood equivalence on a
two-dimensional parameter ball, the $\lambda \to 0^+$ nonlinear least-squares limit, and the
$\lambda \to +\infty$ SINDy residual limit with strictly positive limits in both regimes. -/
theorem exists_fin_two_nonlinear_hybrid_regression_witness :
    ∃ (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (uStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (D : Finset (Fin 2)) (uhat : EuclideanSpace ℝ D)
      (uhatFull θ₀ : EuclideanSpace ℝ (Fin 2)) (S : Set (EuclideanSpace ℝ (Fin 2))) (σ : ℝ),
      0 < σ ∧ D.card = 1 ∧ θ₀ ∈ S ∧ Function.Bijective (fun u ↦ N u θ₀) ∧
      (¬∃ L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
        ∀ u, N u θ₀ = L u + N 0 θ₀) ∧
      0 < ‖uhat - obsRestrict D (uStar θ₀)‖ ∧ 0 < ‖N uhatFull θ₀‖ ∧
      (∀ θ ∈ S, 0 < profileHybridObj N D uhat 1 θ) ∧
      (IsMaxOn (gaussianDataLikelihood σ D uhat uStar) S θ₀ ↔
        IsMinOn (fun θ ↦ ‖uhat - obsRestrict D (uStar θ)‖ ^ 2) S θ₀) ∧
      (∀ u₀, IsMinOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          hybridLoss N D uhat 1 p.1 p.2) (S ×ˢ univ) (θ₀, u₀) ↔
        IsMaxOn (fun θ ↦ approxLogLikelihood D.card (profileHybridObj N D uhat 1 θ)) S θ₀ ∧
          IsMinOn (hybridLoss N D uhat 1 θ₀) univ u₀) ∧
      Tendsto (fun lam ↦ profileHybridObj N D uhat lam θ₀ / lam)
        (nhdsWithin 0 (Ioi 0)) (nhds (‖uhat - obsRestrict D (uStar θ₀)‖ ^ 2)) ∧
      Tendsto (fun lam ↦ profileHybridObj N Finset.univ (obsRestrict Finset.univ uhatFull) lam θ₀)
        atTop (nhds (‖N uhatFull θ₀‖ ^ 2)) := by
  let D : Finset (Fin 2) := {0}
  let uhat : EuclideanSpace ℝ D := WithLp.toLp 2 fun _ ↦ (3 : ℝ)
  let uhatFull : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 2]
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall θ₀ 1
  have hD_card : D.card = 1 := rfl
  have hθ₀S : θ₀ ∈ S := Metric.mem_closedBall_self zero_le_one
  have hmis_pos : 0 < ‖uhat - obsRestrict D (nonlinearShearSol θ₀)‖ := by
    have hsq : ‖uhat - obsRestrict D (nonlinearShearSol θ₀)‖ ^ 2 = 4 := by
      rw [norm_sub_obsRestrict_sq, Finset.univ_eq_attach]
      have h0 : D.attach = {⟨0, Finset.mem_singleton_self 0⟩} := by
        ext ⟨j, hj⟩; simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]; exact Finset.mem_singleton.mp hj
      rw [h0, Finset.sum_singleton]
      have hsol0 : nonlinearShearSol θ₀ 0 = 1 := by rfl
      have huhat0 : uhat ⟨0, Finset.mem_singleton_self 0⟩ = 3 := by rfl
      rw [huhat0, hsol0]; norm_num
    nlinarith [norm_nonneg (uhat - obsRestrict D (nonlinearShearSol θ₀))]
  have hres_pos : 0 < ‖nonlinearShearResidual uhatFull θ₀‖ := by
    have hsq : ‖nonlinearShearResidual uhatFull θ₀‖ ^ 2 = 85 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, nonlinearShearResidual_apply_zero,
        nonlinearShearResidual_apply_one]
      have huhatF0 : uhatFull 0 = 3 := by rfl
      have huhatF1 : uhatFull 1 = 2 := by rfl
      have hθ₀0 : θ₀ 0 = 1 := by rfl
      have hθ₀1 : θ₀ 1 = 2 := by rfl
      rw [huhatF0, huhatF1, hθ₀0, hθ₀1]; norm_num
    nlinarith [norm_nonneg (nonlinearShearResidual uhatFull θ₀)]
  have hprof_pos : ∀ θ ∈ S, 0 < profileHybridObj nonlinearShearResidual D uhat 1 θ := by
    intro θ hθ
    have hθ0_le : θ 0 ≤ 2 := by
      have hdist : ‖θ - θ₀‖ ≤ 1 := by
        simpa only [S, Metric.mem_closedBall, dist_eq_norm] using hθ
      have h1 : ‖θ - θ₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (θ - θ₀)]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1
      simp only [PiLp.sub_apply] at h1
      have hθ₀0 : θ₀ 0 = 1 := by rfl
      rw [hθ₀0] at h1; nlinarith [sq_nonneg (θ 1 - θ₀ 1), sq_nonneg (θ 0 - 2)]
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ?_
    rw [le_profileHybridObj_iff nonlinearShearResidual D uhat zero_le_one]; intro u
    rw [hybridLoss_def, one_mul, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      nonlinearShearResidual_apply_zero, norm_sub_obsRestrict_sq]
    have huhat0 : uhat ⟨0, Finset.mem_singleton_self 0⟩ = 3 := by rfl
    have hmis_ge : (3 - u 0) ^ 2 ≤ ∑ i : D, (uhat i - u i.1) ^ 2 := by
      simpa only [huhat0] using
        Finset.single_le_sum (fun (i : D) _ ↦ sq_nonneg (uhat i - u i.1))
          (Finset.mem_univ (⟨0, Finset.mem_singleton_self 0⟩ : D))
    nlinarith [sq_nonneg (nonlinearShearResidual u θ 1), sq_nonneg (u 0 - (θ 0 + 3) / 2),
      sq_nonneg (2 - θ 0)]
  refine ⟨nonlinearShearResidual, nonlinearShearSol, D, uhat, uhatFull, θ₀, S, 1,
    zero_lt_one, hD_card, hθ₀S, bijective_nonlinearShearResidual θ₀,
    nonlinearShearResidual_not_affine θ₀, hmis_pos, hres_pos, hprof_pos,
    isMaxOn_gaussianDataLikelihood_iff zero_lt_one D uhat nonlinearShearSol S θ₀,
    fun u₀ ↦ isMinOn_prod_univ_hybridLoss_iff_isMaxOn_approxLogLikelihood
      nonlinearShearResidual D uhat zero_le_one (by simp only [hD_card, zero_lt_one])
      hprof_pos hθ₀S u₀,
    tendsto_profileHybridObj_div_lam_nhdsWithin_zero nonlinearShearResidual D uhat
      (differentiable_nonlinearShearResidual θ₀).continuous
      ((nonlinearShearResidual_eq_zero_iff (nonlinearShearSol θ₀) θ₀).mpr rfl)
      (fun u hu ↦ (nonlinearShearResidual_eq_zero_iff u θ₀).mp hu)
      (coercive_nonlinearShearResidual θ₀),
    tendsto_profileHybridObj_univ_atTop nonlinearShearResidual uhatFull θ₀
      (differentiable_nonlinearShearResidual θ₀).continuous⟩

end NonlinearWitness

end

end Papers.arxiv_2406_06707
