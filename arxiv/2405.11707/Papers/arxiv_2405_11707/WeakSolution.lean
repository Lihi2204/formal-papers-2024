module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-kun Shao, Nan-jing Huang, Donal
   O'Regan, "Blowup time and blowup rate for a pseudo-parabolic equation with singular
   potential", arXiv:2405.11707, https://arxiv.org/abs/2405.11707. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2405_11707.HardySobolev

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Weak Solutions and Energy Identities

This module formalizes the weak solution concept for the initial-boundary value problem
$$|x|^{-s} u_t - \Delta u - \Delta u_t = |u|^{p-2}u \quad \text{in } \Omega \times (0, T)$$
with homogeneous Dirichlet boundary condition $u|_{\partial\Omega} = 0$ and initial datum
$u(\cdot, 0) = u_0 \in H_0^1(\Omega)$, and proves the two fundamental energy identities on $[0, T)$:
1. $J(u(t)) + \int_0^t \|\nabla u_\tau\|_2^2\,d\tau +
   \int_0^t \int_\Omega |x|^{-s} u_\tau^2\,dx\,d\tau = J(u_0)$,
2. $\frac{1}{2}\frac{d}{dt}\left(\int_\Omega |x|^{-s} u^2\,dx + \|\nabla u\|_2^2\right) = -I(u)$.

## Main declarations

* `Papers.«arxiv-2405.11707».gradPairing`, `Papers.«arxiv-2405.11707».weightedL2Pairing`,
  `Papers.«arxiv-2405.11707».nonlinearPairing`: weak-form pairings on $H_0^1(\Omega)$.
* `Papers.«arxiv-2405.11707».IsWeakSolution`: weak solution predicate over $[0, T)$.
* `Papers.«arxiv-2405.11707».IsMaximalWeakSolution`: weak solution on its maximal existence
  interval $[0, T)$ characterized by the blowup alternative.
* `Papers.«arxiv-2405.11707».IsWeakSolution.energy_identity`: energy dissipation identity
  (Lemma 2.1, first identity).
* `Papers.«arxiv-2405.11707».IsWeakSolution.hasDerivAt_halfEnergyNorm`: differential virial
  identity $\frac{d}{dt}\mathcal{H}(t) = -I(u(t))$ (Lemma 2.1, second identity).

## Source correspondence

* `main.tex`: Definition 2.1 (`\label{weaksolution}`),
  Lemma 2.1 (`\label{le1}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_11707

open MeasureTheory Set TopologicalSpace Filter intervalIntegral
open scoped Distributions ENNReal NNReal InnerProductSpace Topology

section Pairings

variable {n : ℕ} {Ω : Opens (Space n)}

/-- Local normed-group instance on $H_0^1(\Omega)$. -/
local instance instNormedAddCommGroupH10' : NormedAddCommGroup (H10 Ω) := inferInstance

/-- Local Hilbert-space instance on $H_0^1(\Omega)$. -/
local instance instInnerProductSpaceH10' : InnerProductSpace ℝ (H10 Ω) := inferInstance

/-- The Dirichlet gradient inner product $(\nabla \varphi, \nabla \psi) =
\int_\Omega \langle \nabla\varphi, \nabla\psi \rangle\,dx$ on $H_0^1(\Omega)$. -/
def gradPairing (φ ψ : H10 Ω) : ℝ :=
  ⟪TauCeti.W1p.gradient (φ : TauCeti.W1p volume Ω 2),
    TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2)⟫_ℝ

/-- The singular-weight pairing $(|x|^{-s} \varphi, \psi) =
\int_\Omega \|x\|^{-s} \varphi(x) \psi(x)\,dx$ on $H_0^1(\Omega)$. -/
def weightedL2Pairing (s : ℝ) (φ ψ : H10 Ω) : ℝ :=
  ∫ x in Ω, (‖x‖ ^ s)⁻¹ *
    TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x *
    TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x

/-- The semilinear source pairing $(|\varphi|^{p-2}\varphi, \psi) =
\int_\Omega |\varphi(x)|^{p-2}\varphi(x)\psi(x)\,dx$ on $H_0^1(\Omega)$. -/
def nonlinearPairing (p : ℝ) (φ ψ : H10 Ω) : ℝ :=
  ∫ x in Ω, |TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ (p - 2) *
    TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x *
    TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x

@[simp]
theorem gradPairing_self (φ : H10 Ω) : gradPairing φ φ = gradNorm φ ^ 2 := by
  rw [gradPairing, real_inner_self_eq_norm_sq, gradNorm]

theorem gradPairing_symm (φ ψ : H10 Ω) : gradPairing φ ψ = gradPairing ψ φ :=
  real_inner_comm _ _

@[simp]
theorem weightedL2Pairing_self (s : ℝ) (φ : H10 Ω) :
    weightedL2Pairing s φ φ = weightedL2Integral s φ := by
  rw [weightedL2Pairing, weightedL2Integral]
  refine setIntegral_congr_ae Ω.isOpen.measurableSet (Eventually.of_forall fun x _ ↦ ?_)
  ring

theorem weightedL2Pairing_symm (s : ℝ) (φ ψ : H10 Ω) :
    weightedL2Pairing s φ ψ = weightedL2Pairing s ψ φ := by
  rw [weightedL2Pairing, weightedL2Pairing]
  refine setIntegral_congr_ae Ω.isOpen.measurableSet (Eventually.of_forall fun x _ ↦ ?_)
  ring

@[simp]
theorem nonlinearPairing_self {p : ℝ} (hp : 2 < p) (φ : H10 Ω) :
    nonlinearPairing p φ φ = lpNorm p φ ^ p := by
  have hp0 : 0 < p := by linarith
  have hpt : ∀ x : Space n,
      |TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ (p - 2) *
        TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x *
        TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x =
        |TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ p := by
    intro x
    set y := TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x
    rcases eq_or_ne y 0 with hy0 | hy_ne
    · simp [hy0, Real.zero_rpow hp0.ne']
    · have hy_abs : 0 < |y| := abs_pos.2 hy_ne
      calc |y| ^ (p - 2) * y * y
          = |y| ^ (p - 2) * (y * y) := by ring
        _ = |y| ^ (p - 2) * |y| ^ (2 : ℝ) := by
            rw [← sq, ← sq_abs, Real.rpow_two]
        _ = |y| ^ (p - 2 + 2) := (Real.rpow_add hy_abs _ _).symm
        _ = |y| ^ p := by ring_nf
  rw [nonlinearPairing, lpNorm]
  have heq : (∫ x in Ω, |TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ (p - 2) *
      TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x *
      TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x) =
      ∫ x in Ω, |TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ p :=
    setIntegral_congr_ae Ω.isOpen.measurableSet (Eventually.of_forall fun x _ ↦ hpt x)
  rw [heq]
  have haes : AEStronglyMeasurable
      (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) : Space n → ℝ) (volume.restrict Ω) :=
    Lp.aestronglyMeasurable _
  have hlint : ∫⁻ x in Ω, ENNReal.ofReal (|TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ p) =
      (eLpNorm (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) : Space n → ℝ)
        (ENNReal.ofReal p) (volume.restrict Ω)) ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top haes, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  by_cases htop : eLpNorm (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) : Space n → ℝ)
      (ENNReal.ofReal p) (volume.restrict Ω) = ∞
  · rw [htop, ENNReal.toReal_top, Real.zero_rpow hp0.ne']
    rw [htop, ENNReal.top_rpow_of_pos hp0] at hlint
    refine integral_undef ?_
    intro hint
    have hfin : ∫⁻ x in Ω, ‖|TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ p‖ₑ < ∞ := hint.2
    have heq2 : ∀ x, ‖|TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ p‖ₑ =
        ENNReal.ofReal (|TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ p) := fun x ↦
      Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)
    simp_rw [heq2] at hfin
    rw [hlint] at hfin
    exact lt_irrefl ∞ hfin
  · have hint : IntegrableOn (fun x ↦ |TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ p)
        Ω volume := by
      refine ⟨(haes.aemeasurable.norm.pow_const p).aestronglyMeasurable, ?_⟩
      change ∫⁻ x in Ω, ‖|TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ p‖ₑ < ∞
      have heq2 : ∀ x, ‖|TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ p‖ₑ =
          ENNReal.ofReal (|TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ p) := fun x ↦
        Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)
      simp_rw [heq2]
      rw [hlint]
      exact ENNReal.rpow_lt_top_of_nonneg hp0.le htop
    have htoReal : (eLpNorm (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) : Space n → ℝ)
        (ENNReal.ofReal p) (volume.restrict Ω)).toReal ^ p =
        ((eLpNorm (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) : Space n → ℝ)
          (ENNReal.ofReal p) (volume.restrict Ω)) ^ p).toReal := by
      simp [ENNReal.toReal_rpow]
    rw [htoReal, ← hlint,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.toReal_ofReal (setIntegral_nonneg Ω.isOpen.measurableSet
        fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]

end Pairings

section WeakSolutionDef

variable {n : ℕ} {Ω : Opens (Space n)}

/-- Weak solution of the pseudo-parabolic initial-boundary value problem
$|x|^{-s} u_t - \Delta u - \Delta u_t = |u|^{p-2}u$ over $\Omega \times [0, T)$ with initial
datum $u_0 \in H_0^1(\Omega)$ (`\label{weaksolution}`). -/
def IsWeakSolution (s p T : ℝ) (u₀ : H10 Ω) (u u_t : ℝ → H10 Ω) : Prop :=
  0 < T ∧
  u 0 = u₀ ∧
  (∀ b ∈ Ioo 0 T, MemLp u_t 2 (volume.restrict (Ioo 0 b))) ∧
  (∀ t ∈ Ico 0 T, u t = u₀ + ∫ τ in (0 : ℝ)..t, u_t τ) ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ φ : H10 Ω,
    weightedL2Pairing s (u_t t) φ + gradPairing (u t) φ + gradPairing (u_t t) φ =
      nonlinearPairing p (u t) φ)

/-- A weak solution on its maximal existence interval $[0, T)$: if $T$ is finite, the
energy norm $\int_\Omega |x|^{-s} u(t)^2\,dx + \|\nabla u(t)\|_2^2$ cannot remain bounded on
$[0, T)$. -/
def IsMaximalWeakSolution (s p T : ℝ) (u₀ : H10 Ω) (u u_t : ℝ → H10 Ω) : Prop :=
  IsWeakSolution s p T u₀ u u_t ∧
  ¬ BddAbove ((fun t ↦ weightedL2Integral s (u t) + gradNorm (u t) ^ 2) '' Ico 0 T)

/-- Combined energy functional
$\mathcal{H}(t) = \frac{1}{2}\left(\int_\Omega \frac{u(t)^2}{\|x\|^s}\,dx +
\|\nabla u(t)\|_2^2\right)$ (`\label{H}`). -/
def halfEnergyNorm (s : ℝ) (φ : H10 Ω) : ℝ :=
  (1 / 2 : ℝ) * (weightedL2Integral s φ + gradNorm φ ^ 2)

@[simp]
theorem halfEnergyNorm_nonneg (s : ℝ) (φ : H10 Ω) : 0 ≤ halfEnergyNorm s φ := by
  dsimp [halfEnergyNorm]
  have h1 := weightedL2Integral_nonneg s φ
  have h2 := sq_nonneg (gradNorm φ)
  positivity

end WeakSolutionDef

section BanachChainRule

/-- A Bochner primitive $u(\tau) = u_0 + \int_0^\tau v(\sigma)\,d\sigma$ of an interval-integrable
curve $v$ is absolutely continuous on $[0, t]$. -/
theorem absolutelyContinuousOnInterval_primitive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u₀ : E} {u v : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hvt : IntervalIntegrable v volume 0 t)
    (hu_prim : ∀ τ ∈ Icc 0 t, u τ = u₀ + ∫ σ in (0 : ℝ)..τ, v σ) :
    AbsolutelyContinuousOnInterval u 0 t := by
  let w : ℝ → ℝ := fun τ ↦ ∫ σ in (0 : ℝ)..τ, ‖v σ‖
  have hw_ac : AbsolutelyContinuousOnInterval w 0 t :=
    hvt.norm.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp [ht])
  unfold AbsolutelyContinuousOnInterval at hw_ac ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    ?_ hw_ac
  rw [eventually_inf_principal]
  filter_upwards with E' hE'
  refine Finset.sum_le_sum fun i hi ↦ ?_
  obtain ⟨h1, h2⟩ := hE'.1 i hi
  rw [uIcc_of_le ht] at h1 h2
  have hv1 : IntervalIntegrable v volume 0 (E'.2 i).1 :=
    hvt.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le ht]; exact h1))
  have hv2 : IntervalIntegrable v volume 0 (E'.2 i).2 :=
    hvt.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le ht]; exact h2))
  rw [hu_prim _ h1, hu_prim _ h2, dist_add_left, dist_eq_norm,
    intervalIntegral.integral_interval_sub_left hv1 hv2, Real.dist_eq]
  dsimp [w]
  rw [intervalIntegral.integral_interval_sub_left hv1.norm hv2.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- Chain rule along a Bochner primitive in a Banach space:
$\int_0^t DF(u(\tau))(v(\tau))\,d\tau = F(u(t)) - F(u_0)$. -/
theorem integral_fderiv_comp_primitive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u₀ : E} {u v : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hvt : IntervalIntegrable v volume 0 t)
    (hu_prim : ∀ τ ∈ Icc 0 t, u τ = u₀ + ∫ σ in (0 : ℝ)..τ, v σ)
    {F : E → ℝ} {DF : E → E →L[ℝ] ℝ}
    (hDF : ∀ x : E, HasFDerivAt F (DF x) x)
    (hDF_bound : ∀ R : ℝ≥0, ∃ M : ℝ≥0, ∀ x ∈ Metric.closedBall (0 : E) R, ‖DF x‖₊ ≤ M) :
    ∫ τ in (0 : ℝ)..t, DF (u τ) (v τ) = F (u t) - F u₀ := by
  have hu_ac : AbsolutelyContinuousOnInterval u 0 t :=
    absolutelyContinuousOnInterval_primitive ht hvt hu_prim
  have hcomp_ac : AbsolutelyContinuousOnInterval (F ∘ u) 0 t := by
    have hcomp_img : IsCompact (u '' uIcc 0 t) :=
      isCompact_uIcc.image_of_continuousOn hu_ac.continuousOn
    obtain ⟨R₀, hR₀⟩ := hcomp_img.isBounded.subset_closedBall (0 : E)
    let R : ℝ≥0 := ⟨max R₀ 1, le_trans zero_le_one (le_max_right _ _)⟩
    have hsubR : u '' uIcc 0 t ⊆ Metric.closedBall (0 : E) R :=
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    obtain ⟨M, hM⟩ := hDF_bound R
    have hlip : LipschitzOnWith M F (Metric.closedBall (0 : E) R) :=
      (convex_closedBall (0 : E) R).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun x _ ↦ (hDF x).hasFDerivWithinAt) hM
    exact hlip.comp_absolutelyContinuousOnInterval
      (fun τ hτ ↦ hsubR (mem_image_of_mem u hτ)) hu_ac
  have hu0 : u 0 = u₀ := by
    simpa using hu_prim 0 ⟨le_rfl, ht⟩
  have hae_deriv : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 t → DF (u τ) (v τ) = deriv (F ∘ u) τ := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · have hioo_ae : Ioo 0 t =ᵐ[volume] uIoc 0 t := by
        rw [uIoc_of_le ht]
        exact Ioo_ae_eq_Ioc
      have hae_mem : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 t → τ ∈ Ioo 0 t := by
        filter_upwards [hioo_ae] with τ hτ hmem
        exact hτ.mpr hmem
      filter_upwards [hvt.ae_hasDerivAt_integral, hae_mem] with τ hprim hmem_ioo hmem
      obtain ⟨hτ0, hτt⟩ := hmem_ioo hmem
      have hτ_uIcc : τ ∈ uIcc 0 t := by
        rw [uIcc_of_le ht]
        exact ⟨hτ0.le, hτt.le⟩
      have hprim' : HasDerivAt (fun s ↦ u₀ + ∫ σ in (0 : ℝ)..s, v σ) (v τ) τ := by
        simpa using (hprim hτ_uIcc 0 left_mem_uIcc).const_add u₀
      have hev : u =ᶠ[𝓝 τ] fun s ↦ u₀ + ∫ σ in (0 : ℝ)..s, v σ := by
        filter_upwards [Icc_mem_nhds hτ0 hτt] with s hs
        exact hu_prim s hs
      have hu_deriv : HasDerivAt u (v τ) τ := hprim'.congr_of_eventuallyEq hev
      exact ((hDF (u τ)).comp_hasDerivAt τ hu_deriv).deriv.symm
  rw [intervalIntegral.integral_congr_ae hae_deriv, hcomp_ac.integral_deriv_eq_sub,
    Function.comp_apply, Function.comp_apply, hu0]

/-- Fréchet derivative of a symmetric quadratic form $F(y) = \frac{1}{2} DF(y)(y)$
is $DF(x)$. -/
theorem hasFDerivAt_symm_bilinear_half
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (DF : E → E →L[ℝ] ℝ)
    (hF : ∀ x : E, F x = (1 / 2 : ℝ) * DF x x)
    (hDF_add : ∀ x y : E, DF (x + y) = DF x + DF y)
    (hDF_symm : ∀ x y : E, DF x y = DF y x)
    (C : ℝ) (hDF_bound : ∀ x : E, ‖DF x‖ ≤ C * ‖x‖)
    (x : E) :
    HasFDerivAt F (DF x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlim : Tendsto (fun h : E ↦ (1 / 2 : ℝ) * C * ‖h‖) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ) * C)).mul tendsto_norm_zero
  filter_upwards [hlim.eventually (gt_mem_nhds hc)] with h hh
  have hexp : F (x + h) - F x - DF x h = (1 / 2 : ℝ) * DF h h := by
    rw [hF (x + h), hF x, hDF_add x h, add_apply, map_add, map_add, hDF_symm h x]
    ring
  rw [hexp, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * |DF h h|
      ≤ (1 / 2 : ℝ) * (‖DF h‖ * ‖h‖) := by
          gcongr
          exact (DF h).le_opNorm h
    _ ≤ (1 / 2 : ℝ) * ((C * ‖h‖) * ‖h‖) := by
          gcongr
          exact hDF_bound h
    _ = ((1 / 2 : ℝ) * C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

private lemma scalar_pow_deriv {p : ℝ} (hp : 2 < p) (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (1 / p) * |z| ^ p) (|y| ^ (p - 2) * y) y ∧
    HasDerivAt (fun z : ℝ ↦ |z| ^ (p - 2) * z) ((p - 1) * |y| ^ (p - 2)) y := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hf_eq : (fun z : ℝ ↦ (1 / p) * |z| ^ p) = fun z : ℝ ↦ (1 / p) * (z ^ 2) ^ (p / 2) := by
    ext z
    rw [← sq_abs, ← Real.rpow_natCast |z| 2, ← Real.rpow_mul (abs_nonneg z)]
    ring_nf
  have hg_eq : (fun z : ℝ ↦ |z| ^ (p - 2) * z) = fun z : ℝ ↦ (z ^ 2) ^ ((p - 2) / 2) * z := by
    ext z
    rw [← sq_abs, ← Real.rpow_natCast |z| 2, ← Real.rpow_mul (abs_nonneg z)]
    ring_nf
  rw [hf_eq, hg_eq]
  rcases eq_or_ne y 0 with rfl | hy_ne
  · simp only [abs_zero, Real.zero_rpow hp2.ne', mul_zero]
    refine ⟨?_, ?_⟩
    · have hsq0 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * (0 : ℝ)) 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      have hdf := (HasDerivAt.rpow_const hsq0 (p := p / 2) (Or.inr (by linarith))).const_mul (1 / p)
      simpa using hdf
    · rw [hasDerivAt_iff_isLittleO_nhds_zero]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have ht_lim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 2)) (𝓝 0) (𝓝 0) := by
        have h0 := (continuous_abs.rpow_const fun _ ↦ Or.inr hp2.le).tendsto (0 : ℝ)
        simpa [Real.zero_rpow hp2.ne'] using h0
      filter_upwards [ht_lim.eventually (gt_mem_nhds hc)] with t ht
      simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, smul_zero, sub_zero]
      rw [← sq_abs, ← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t),
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
      have hexp : ((2 : ℕ) : ℝ) * ((p - 2) / 2) = p - 2 := by norm_num; ring
      rw [hexp]
      exact mul_le_mul_of_nonneg_right ht.le (abs_nonneg t)
  · have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy_ne
    have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    have hdf := (HasDerivAt.rpow_const hsq (p := p / 2) (Or.inl hy2)).const_mul (1 / p)
    have hdg := (HasDerivAt.rpow_const hsq (p := (p - 2) / 2) (Or.inl hy2)).mul (hasDerivAt_id y)
    refine ⟨hdf.congr_deriv ?_, hdg.congr_deriv ?_⟩
    · rw [← sq_abs, ← Real.rpow_natCast |y| 2, ← Real.rpow_mul (abs_nonneg y)]
      have hexp : ((2 : ℕ) : ℝ) * (p / 2 - 1) = p - 2 := by norm_num; ring
      rw [hexp]
      field_simp [hp0.ne']
    · rw [← sq_abs, ← Real.rpow_natCast |y| 2, ← Real.rpow_mul (abs_nonneg y),
        ← Real.rpow_mul (abs_nonneg y)]
      have hexp1 : ((2 : ℕ) : ℝ) * ((p - 2) / 2 - 1) = p - 4 := by norm_num; ring
      have hexp2 : ((2 : ℕ) : ℝ) * ((p - 2) / 2) = p - 2 := by norm_num; ring
      rw [hexp1, hexp2]
      have hy_abs : 0 < |y| := abs_pos.2 hy_ne
      have hsplit : |y| ^ (p - 2) = |y| ^ (p - 4) * |y| ^ (2 : ℝ) := by
        rw [← Real.rpow_add hy_abs]
        ring_nf
      have hy_sq : y * y = |y| ^ (2 : ℝ) := by
        rw [← sq, ← sq_abs, Real.rpow_two]
      calc 2 * y * ((p - 2) / 2) * |y| ^ (p - 4) * y + |y| ^ (p - 2) * 1
          = (p - 2) * (|y| ^ (p - 4) * (y * y)) + |y| ^ (p - 2) := by ring
        _ = (p - 2) * (|y| ^ (p - 4) * |y| ^ (2 : ℝ)) + |y| ^ (p - 2) := by rw [hy_sq]
        _ = (p - 2) * |y| ^ (p - 2) + |y| ^ (p - 2) := by rw [← hsplit]
        _ = (p - 1) * |y| ^ (p - 2) := by ring

/-- Mean-value and quadratic Taylor remainder bounds for $z \mapsto |z|^{p-2}z$ and
$z \mapsto \frac{1}{p}|z|^p$ ($p > 2$). -/
theorem scalar_pow_mvt_bounds {p : ℝ} (hp : 2 < p) (y h : ℝ) :
    |(|y + h| ^ (p - 2) * (y + h) - |y| ^ (p - 2) * y)| ≤
      (p - 1) * (|y| + |h|) ^ (p - 2) * |h| ∧
    |(1 / p) * |y + h| ^ p - (1 / p) * |y| ^ p - (|y| ^ (p - 2) * y) * h| ≤
      (p - 1) * (|y| + |h|) ^ (p - 2) * h ^ 2 := by
  have hp1 : 0 ≤ p - 1 := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  let g : ℝ → ℝ := fun z ↦ |z| ^ (p - 2) * z
  let C : ℝ := (p - 1) * (|y| + |h|) ^ (p - 2)
  have hC_nonneg : 0 ≤ C := by positivity
  have hg_bound : ∀ t ∈ segment ℝ 0 h, ‖g (y + t) - g y‖ ≤ C * |t| := by
    intro t ht
    have hseg_sub : ∀ s ∈ segment ℝ y (y + t), ‖(p - 1) * |s| ^ (p - 2)‖ ≤ C := by
      intro s hs
      rw [Real.norm_of_nonneg (by positivity)]
      have hs_le : |s| ≤ |y| + |h| := by
        rw [segment_eq_image] at ht hs
        obtain ⟨a, ha, rfl⟩ := hs
        obtain ⟨b, hb, rfl⟩ := ht
        have ha0 : 0 ≤ a := ha.1
        have ha1 : a ≤ 1 := ha.2
        have hb0 : 0 ≤ b := hb.1
        have hb1 : b ≤ 1 := hb.2
        have hab1 : a * b ≤ 1 := by
          calc a * b ≤ 1 * 1 := mul_le_mul ha1 hb1 hb0 zero_le_one
            _ = 1 := mul_one 1
        calc |(1 - a) • y + a • (y + ((1 - b) • 0 + b • h))|
            = |y + (a * b) * h| := by simp [smul_eq_mul]; ring_nf
          _ ≤ |y| + |(a * b) * h| := abs_add_le _ _
          _ = |y| + (a * b) * |h| := by rw [abs_mul, abs_of_nonneg (mul_nonneg ha0 hb0)]
          _ ≤ |y| + 1 * |h| := by gcongr
          _ = |y| + |h| := by ring
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg s) hs_le hp2) hp1
    have hmvt := (convex_segment y (y + t)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (scalar_pow_deriv hp s).2.hasDerivWithinAt) hseg_sub
      (left_mem_segment ℝ y (y + t)) (right_mem_segment ℝ y (y + t))
    simpa [g, Real.norm_eq_abs, add_sub_cancel_left] using hmvt
  have h1 : |g (y + h) - g y| ≤ C * |h| := by
    simpa [Real.norm_eq_abs] using hg_bound h (right_mem_segment ℝ 0 h)
  let φ : ℝ → ℝ := fun t ↦ (1 / p) * |y + t| ^ p - g y * t
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (g (y + t) - g y) t := by
    intro t
    have h1' : HasDerivAt (fun s : ℝ ↦ (1 / p) * |y + s| ^ p) (g (y + t)) t := by
      simpa [Function.comp_def] using
        (scalar_pow_deriv hp (y + t)).1.comp t ((hasDerivAt_id t).const_add y)
    have h2' : HasDerivAt (fun s : ℝ ↦ g y * s) (g y) t := by
      simpa using (hasDerivAt_id t).const_mul (g y)
    exact h1'.sub h2'
  have hφ_bound : ∀ t ∈ segment ℝ 0 h, ‖g (y + t) - g y‖ ≤ C * |h| := by
    intro t ht
    have ht_le : |t| ≤ |h| := by
      rw [segment_eq_image] at ht
      obtain ⟨b, hb, rfl⟩ := ht
      simp only [smul_eq_mul, mul_zero, zero_add, abs_mul, abs_of_nonneg hb.1]
      nlinarith [abs_nonneg h, hb.2]
    exact (hg_bound t ht).trans (mul_le_mul_of_nonneg_left ht_le hC_nonneg)
  have h2 := (convex_segment (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt) hφ_bound
    (left_mem_segment ℝ (0 : ℝ) h) (right_mem_segment ℝ (0 : ℝ) h)
  have h2' : |(1 / p) * |y + h| ^ p - (1 / p) * |y| ^ p - g y * h| ≤ C * h ^ 2 := by
    have hsub : φ h - φ 0 = (1 / p) * |y + h| ^ p - (1 / p) * |y| ^ p - g y * h := by
      dsimp [φ]; ring_nf
    rw [Real.norm_eq_abs, hsub, Real.norm_eq_abs, sub_zero] at h2
    calc |(1 / p) * |y + h| ^ p - (1 / p) * |y| ^ p - g y * h|
        ≤ C * |h| * |h| := h2
      _ = C * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  exact ⟨h1, h2'⟩

end BanachChainRule


end Papers.arxiv_2405_11707
