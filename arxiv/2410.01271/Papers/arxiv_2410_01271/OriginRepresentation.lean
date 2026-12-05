module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, B. Purtić,
   "Green function for $T_\alpha$-Laplacian in higher dimensions", arXiv:2410.01271,
   https://arxiv.org/abs/2410.01271. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2410_01271.HypergeometricGreen
public import Papers.arxiv_2410_01271.OperatorsAndGreenIdentity

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Subball and Origin Representation Formulas for $T_\alpha$

This module formalizes under standard Lean axioms the subball representation formula on
$r\mathbb{B}^n$, weighted integrability of $T_\alpha u \cdot G_\alpha$ on $\mathbb{B}^n$, the
origin representation formula for $u(0)$, and counterexamples certifying normalization errata in
M. Mateljević, N. Mutavdžić, and B. Purtić, *"Green function for $T_\alpha$-Laplacian in higher
dimensions"* (`arXiv:2410.01271v1`).

## Main declarations

* `Papers.«arxiv-2410.01271».tAlpha_subball_representation`: subball representation formula on
  $r\mathbb{B}^n$ ($0 < r < 1$) for $u \in C^2(\mathbb{B}^n)$.
* `Papers.«arxiv-2410.01271».integrableOn_tAlphaFundSol_weighted_mul`: integrability of
  $T_\alpha u(x)\,G_\alpha(x)(1 - \|x\|^2)^{-\alpha-1}$ on $\mathbb{B}^n$ when
  $T_\alpha u \in L^1(\mathbb{B}^n)$.
* `Papers.«arxiv-2410.01271».tAlpha_origin_representation`: origin representation formula
  expressing $u(0)$ via the spherical integral of $u$ and the weighted volume integral of
  $T_\alpha u \cdot G_\alpha$.
* `Papers.«arxiv-2410.01271».printed_cAlpha_dirRes0_counterexample`,
  `Papers.«arxiv-2410.01271».printed_taBr_coeff_counterexample`: counterexamples certifying the
  printed normalization and boundary-coefficient errata in the source text.

## Source correspondence

* Subball representation (`\label{TaBr}`): `tAlpha_subball_representation`.
* Weighted integrability of the Green kernel pairing: `integrableOn_tAlphaFundSol_weighted_mul`.
* Origin representation (`\label{DirRes0}`): `tAlpha_origin_representation`.

## Formalization notes

* In `\label{DirRes0}`, the printed constant
  $c_\alpha = -2\,\Gamma(\alpha+1)\Gamma(n/2)/(\Gamma((\alpha+n)/2)\Gamma((\alpha+2)/2))$ has
  the wrong sign, inverted Gamma ratio, and missing spherical-area normalization, while the printed
  $d_\alpha$ drops the factor $(\alpha + 1)$ (writing $\Gamma(\alpha+1)$ instead of
  $\Gamma(\alpha+2)$) and the spherical-area factor $\omega_{n-1}^{-1}$ relative to unnormalized
  surface measure `volume.toSphere`. Counterexample: `printed_cAlpha_dirRes0_counterexample`.
* In `\label{TaBr}`, the boundary coefficient is printed as
  $d_\alpha r^n {}_2F_1(\frac{\alpha+n}{2}, \frac{\alpha+2}{2}; \alpha+1; 1 - |x|^2)$ with an
  unbound variable $|x|^2$ in place of $r^2$ and with $d_\alpha < 0$ in place of
  $-2(\alpha+1) d_\alpha = c_{\alpha,n} > 0$. Counterexample: `printed_taBr_coeff_counterexample`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2410_01271

/-! ### 1. Weighted Integrability, Subball Formula, and Origin Representation -/

section Representation

variable {n : ℕ}

private lemma toSphere_real_univ_eq_roundSphereVolume (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ =
      TauCeti.roundSphereVolume (n - 1) := by
  rw [Measure.real, TauCeti.toSphere_volume_apply_univ,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, finrank_euclideanSpace_fin,
    Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
  exact ENNReal.toReal_ofReal <| div_nonneg
    (mul_nonneg two_pos.le (Real.rpow_nonneg Real.pi_pos.le _))
    (Real.Gamma_pos_of_pos (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith)).le

private lemma continuousOn_one_sub_norm_sq_rpow {r : ℝ} (hr1 : r < 1) (p : ℝ) :
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 - ‖x‖ ^ 2) ^ p) (closedBall 0 r) := by
  have hbase : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖x‖ ^ 2) (closedBall 0 r) :=
    (continuous_const.sub (continuous_norm.pow 2)).continuousOn
  exact hbase.rpow_const fun x hx ↦
    Or.inl (by nlinarith [mem_closedBall_zero_iff.mp hx, norm_nonneg x])

private lemma continuousAt_one_sub_sq_ordinaryHypergeometric (a b c : ℝ) {s : ℝ}
    (h1s : 1 - s ^ 2 ∈ ball (0 : ℝ) 1) :
    ContinuousAt (fun t : ℝ ↦ ordinaryHypergeometric a b c (1 - t ^ 2)) s := by
  have h1 : ContinuousAt (ordinaryHypergeometric a b c : ℝ → ℝ) (1 - s ^ 2) :=
    (Hypergeometric.contDiffOn_ordinaryHypergeometric (𝕂 := ℝ) (n := 0) a b
      c).continuousOn.continuousAt (isOpen_ball.mem_nhds h1s)
  exact ContinuousAt.comp (f := fun t : ℝ ↦ 1 - t ^ 2) h1
    (continuous_const.sub (continuous_pow 2)).continuousAt

private lemma tendsto_one_sub_sq_at_one :
    Tendsto (fun r : ℝ ↦ 1 - r ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hc : Continuous (fun r : ℝ ↦ 1 - r ^ 2) := continuous_const.sub (continuous_pow 2)
  simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_ordinaryHypergeometric_one_sub_sq_at_one (a b c : ℝ) :
    Tendsto (fun r : ℝ ↦ ordinaryHypergeometric a b c (1 - r ^ 2)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hcont : ContinuousAt (ordinaryHypergeometric a b c : ℝ → ℝ) (0 : ℝ) :=
    (Hypergeometric.contDiffOn_ordinaryHypergeometric (𝕂 := ℝ) (n := 0) a b
      c).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  simpa [Function.comp_def, ordinaryHypergeometric_zero] using
    hcont.tendsto.comp tendsto_one_sub_sq_at_one

private lemma integrableOn_tAlphaFundSol_weighted_ball_of_lt_one (hn : 3 ≤ n) {α : ℝ}
    (hα : -1 < α) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin n) ↦ tAlphaFundSol n α x * (1 - ‖x‖ ^ 2) ^ (-α - 1))
      (ball (0 : EuclideanSpace ℝ (Fin n)) r) volume := by
  let X := EuclideanSpace ℝ (Fin n)
  have : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [X]; omega)
  let h_rad : ℝ → ℝ := fun s ↦
    tAlphaGreenConst n α *
      ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2) (1 - s ^ 2)
  have hcongr : EqOn
      (fun x : X ↦ tAlphaFundSol n α x * (1 - ‖x‖ ^ 2) ^ (-α - 1))
      (fun x : X ↦ h_rad ‖x - (0 : X)‖) (ball (0 : X) r) := fun x hx ↦ by
    dsimp only; rw [sub_zero]; exact tAlphaFundSol_mul_weight n α (ball_subset_ball hr1.le hx)
  rw [integrableOn_congr_fun hcongr measurableSet_ball,
    TauCeti.integrableOn_fun_norm_sub_addHaar, finrank_euclideanSpace_fin]
  let g : ℝ → ℝ := fun s ↦ if s = 0 then 0 else s ^ (n - 1) * h_rad s
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) r) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      have hlim_g : Tendsto (fun t : ℝ ↦ t ^ (n - 1) * h_rad t) (𝓝[>] 0) (𝓝 0) := by
        have hmul := (((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds).mul (tendsto_kAlpha_at_zero hn hα)).const_mul (tAlphaGreenConst n α)
        simp only [id_eq, zero_mul, mul_zero] at hmul
        refine hmul.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have hpow : t ^ (n - 1) = t * t ^ (n - 2) := by
          rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
        dsimp only [h_rad]; rw [hpow]; ring
      have hIcc : Icc (0 : ℝ) r = {0} ∪ Ioc 0 r := by
        ext t; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
        constructor
        · intro h; rcases eq_or_lt_of_le h.1 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hlt, h.2⟩
        · rintro (rfl | h)
          · exact ⟨le_rfl, hr0.le⟩
          · exact ⟨h.1.le, h.2⟩
      rw [ContinuousWithinAt, hIcc, nhdsWithin_union, tendsto_sup]
      refine ⟨continuousWithinAt_singleton, ?_⟩
      rw [show g 0 = 0 by simp [g]]
      exact (hlim_g.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simp [g, ht.ne'])).mono_left
        (nhdsWithin_mono 0 Ioc_subset_Ioi_self)
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have h1s : 1 - s ^ 2 ∈ ball (0 : ℝ) 1 := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (by nlinarith [hs.2, hr1])]
        nlinarith [hs_pos]
      have hcont_at : ContinuousAt (fun t : ℝ ↦ t ^ (n - 1) * h_rad t) s :=
        ((continuous_pow (n - 1)).continuousAt).mul
          (continuousAt_const.mul (continuousAt_one_sub_sq_ordinaryHypergeometric _ _ _ h1s))
      have hev : g =ᶠ[𝓝 s] fun t : ℝ ↦ t ^ (n - 1) * h_rad t := by
        filter_upwards [Ioi_mem_nhds hs_pos] with t (ht : 0 < t); simp [g, ht.ne']
      exact (hcont_at.congr hev.symm).continuousWithinAt
  exact (hg_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun s hs ↦ by simp [g, hs.1.ne', smul_eq_mul]) measurableSet_Ioo

/-- **Subball Representation Formula for $T_\alpha$**: for $n \ge 3$, $\alpha > -1$,
$u \in C^2(\mathbb{B}^n)$, and $0 < r < 1$,
$$u(0) = c_{\alpha,n} r^n {}_2F_1\bigl(\tfrac{\alpha+n}{2}, \tfrac{\alpha+2}{2}; \alpha+1;
1 - r^2\bigr) \int_{\mathbb{S}^{n-1}} u(r\zeta)\,d\sigma(\zeta)
+ \int_{r\mathbb{B}^n} T_\alpha u(x) \bigl(G_\alpha(x) - G_\alpha(r)\bigr)
  (1 - \|x\|^2)^{-\alpha - 1}\,dx
+ (n - 2 - \alpha)\alpha\, G_\alpha(r)
  \int_{r\mathbb{B}^n} u(x)(1 - \|x\|^2)^{-\alpha - 1}\,dx.$$ -/
theorem tAlpha_subball_representation (hn : 3 ≤ n) {α : ℝ} (hα : -1 < α)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u (ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    u 0 =
      tAlphaPoissonConst n α * r ^ n *
          ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 1) (1 - r ^ 2) *
          (∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u (r • ζ.1)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) +
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r,
          tAlphaOp α u x * (tAlphaFundSol n α x - tAlphaFundProfile n α (r ^ 2)) *
            (1 - ‖x‖ ^ 2) ^ (-α - 1)) +
        ((n : ℝ) - 2 - α) * α * tAlphaFundProfile n α (r ^ 2) *
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, u x * (1 - ‖x‖ ^ 2) ^ (-α - 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  let μS := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  let cG : ℝ := tAlphaFundProfile n α (r ^ 2)
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ tAlphaFundSol n α x - cG
  have hv_cd : ContDiffOn ℝ 2 v (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0}) :=
    (contDiffOn_tAlphaFundSol n α).sub contDiffOn_const
  have hω : μS.real univ = TauCeti.roundSphereVolume (n - 1) :=
    toSphere_real_univ_eq_roundSphereVolume (by omega)
  have hω_ne : TauCeti.roundSphereVolume (n - 1) ≠ 0 := (TauCeti.roundSphereVolume_pos _).ne'
  have hw_cont := continuousOn_one_sub_norm_sq_rpow (n := n) hr1 (-α - 1)
  have hu_cb : ContinuousOn u (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
    hu.continuousOn.mono (closedBall_subset_ball hr1)
  have hTu_cb : ContinuousOn (tAlphaOp α u) (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
    (continuousOn_tAlphaOp α hu isOpen_ball).mono (closedBall_subset_ball hr1)
  have hRu_cb : ContinuousOn (radialDeriv u) (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
    (continuousOn_radialDeriv (hu.of_le (by norm_num)) isOpen_ball).mono
      (closedBall_subset_ball hr1)
  have hint_F1 : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin n) ↦ u x * (1 - ‖x‖ ^ 2) ^ (-α - 1))
      (ball (0 : EuclideanSpace ℝ (Fin n)) r) volume :=
    ((hu_cb.mul hw_cont).integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  have hint_F2 : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        tAlphaOp α u x * (tAlphaFundSol n α x - cG) * (1 - ‖x‖ ^ 2) ^ (-α - 1))
      (ball (0 : EuclideanSpace ℝ (Fin n)) r) volume := by
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r).exists_bound_of_continuousOn hTu_cb
    have h1 : IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          tAlphaOp α u x * (tAlphaFundSol n α x * (1 - ‖x‖ ^ 2) ^ (-α - 1)))
        (ball (0 : EuclideanSpace ℝ (Fin n)) r) volume := by
      refine (integrableOn_tAlphaFundSol_weighted_ball_of_lt_one hn hα hr0 hr1).bdd_mul (c := M)
        ((hTu_cb.aestronglyMeasurable isClosed_closedBall.measurableSet).mono_set
          ball_subset_closedBall) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hM x (ball_subset_closedBall hx)
    have h2 : IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin n) ↦ tAlphaOp α u x * (cG * (1 - ‖x‖ ^ 2) ^ (-α - 1)))
        (ball (0 : EuclideanSpace ℝ (Fin n)) r) volume :=
      ((hTu_cb.mul (continuousOn_const.mul hw_cont)).integrableOn_compact
        (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
    exact (h1.sub h2).congr_fun (fun x _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_ball
  let Outer : ℝ :=
    tAlphaPoissonConst n α * r ^ n *
      ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 1) (1 - r ^ 2) *
      ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u (r • ζ.1) ∂μS
  let I₁ : ℝ := ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, u x * (1 - ‖x‖ ^ 2) ^ (-α - 1)
  let I₂ : ℝ := ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r,
    tAlphaOp α u x * (tAlphaFundSol n α x - cG) * (1 - ‖x‖ ^ 2) ^ (-α - 1)
  let innerBdry : ℝ → ℝ := fun ε ↦
    ε ^ (n - 2) * (1 - ε ^ 2) ^ (-α) *
      ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (u (ε • ζ.1) * radialDeriv v (ε • ζ.1) - v (ε • ζ.1) * radialDeriv u (ε • ζ.1)) ∂μS
  let volAnn : ℝ → ℝ := fun ε ↦
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r \ ball (0 : EuclideanSpace ℝ (Fin n)) ε,
      (u x * tAlphaOp α v x - v x * tAlphaOp α u x) * (1 - ‖x‖ ^ 2) ^ (-α - 1)
  have hRv_eq : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0},
      radialDeriv v x = radialDeriv (tAlphaFundSol n α) x :=
    fun x hx ↦ by
      have hdG := (contDiffAt_tAlphaFundSol n α hx).differentiableAt (by simp)
      change radialDeriv (tAlphaFundSol n α - fun _ ↦ cG) x = _
      rw [radialDeriv_sub hdG (differentiableAt_const cG), radialDeriv_const, sub_zero]
  have hgreen_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Outer - innerBdry ε = volAnn ε := by
    filter_upwards [Ioo_mem_nhdsGT hr0] with ε hε
    have hid := weighted_green_annulus_identity (by omega : 2 ≤ n) α hu hv_cd hε.1 hε.2 hr1
    have houter : r ^ (n - 2) * (1 - r ^ 2) ^ (-α) *
          ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (u (r • ζ.1) * radialDeriv v (r • ζ.1) - v (r • ζ.1) * radialDeriv u (r • ζ.1)) ∂μS =
        Outer := by
      have hpt : ∀ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          u (r • ζ.1) * radialDeriv v (r • ζ.1) - v (r • ζ.1) * radialDeriv u (r • ζ.1) =
            (tAlphaPoissonConst n α * r ^ 2 * (1 - r ^ 2) ^ α *
              ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 1) (1 - r ^ 2)) *
              u (r • ζ.1) := fun ζ ↦ by
        have hnorm : ‖r • ζ.1‖ = r := by
          rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_of_nonneg hr0.le]
        have hx_punc : r • ζ.1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0} :=
          ⟨mem_ball_zero_iff.mpr (hnorm.trans_lt hr1), norm_pos_iff.mp (hnorm.symm ▸ hr0)⟩
        have hv0 : v (r • ζ.1) = 0 := by simp [v, cG, hnorm]
        rw [hv0, zero_mul, sub_zero, hRv_eq _ hx_punc,
          radialDeriv_tAlphaFundSol_eq_poissonConst hα hx_punc, hnorm]
        ring
      simp_rw [hpt]; rw [integral_const_mul]
      have hrp : (1 - r ^ 2) ^ (-α) * (1 - r ^ 2) ^ α = 1 := by
        rw [← Real.rpow_add (by nlinarith : 0 < 1 - r ^ 2), neg_add_cancel, Real.rpow_zero]
      have hpow : r ^ (n - 2) * r ^ 2 = r ^ n := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      dsimp only [Outer]
      calc r ^ (n - 2) * (1 - r ^ 2) ^ (-α) *
              (tAlphaPoissonConst n α * r ^ 2 * (1 - r ^ 2) ^ α *
                ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 1) (1 - r ^ 2) *
                ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u (r • ζ.1) ∂μS)
          = tAlphaPoissonConst n α * (r ^ (n - 2) * r ^ 2) *
              ((1 - r ^ 2) ^ (-α) * (1 - r ^ 2) ^ α) *
              ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 1) (1 - r ^ 2) *
              ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u (r • ζ.1) ∂μS := by ring
        _ = _ := by rw [hpow, hrp, mul_one]
    rw [← houter]; exact hid
  have hinner_lim : Tendsto innerBdry (𝓝[>] 0) (𝓝 (u 0)) := by
    let e0 : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨EuclideanSpace.basisFun (Fin n) ℝ ⟨0, by omega⟩, by
        rw [mem_sphere_zero_iff_norm]
        exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 _⟩
    have hsmul_lim : Tendsto (fun ε : ℝ ↦ ε • e0.1) (𝓝[>] 0)
        (𝓝[≠] (0 : EuclideanSpace ℝ (Fin n))) := by
      rw [tendsto_nhdsWithin_iff]
      have hcont : Continuous (fun ε : ℝ ↦ ε • e0.1) := continuous_id.smul continuous_const
      refine ⟨?_, ?_⟩
      · simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        change ε • e0.1 ≠ 0
        rw [← norm_pos_iff, norm_smul, norm_eq_of_mem_sphere e0, mul_one, Real.norm_of_nonneg hε.le]
        exact hε
    have hflux_lim : Tendsto
        (fun ε : ℝ ↦ ε ^ (n - 2) * (1 - ε ^ 2) ^ (-α) * radialDeriv (tAlphaFundSol n α) (ε • e0.1))
        (𝓝[>] 0) (𝓝 (TauCeti.roundSphereVolume (n - 1))⁻¹) := by
      refine ((tendsto_radialDeriv_tAlphaFundSol_mul_norm_pow (by omega) hα).comp hsmul_lim).congr'
        ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      dsimp only [Function.comp_apply]
      rw [show ‖ε • e0.1‖ = ε by
        rw [norm_smul, norm_eq_of_mem_sphere e0, mul_one, Real.norm_of_nonneg hε.le]]
    have hG_lim : Tendsto (fun ε : ℝ ↦ ε ^ (n - 2) * tAlphaFundProfile n α (ε ^ 2))
        (𝓝[>] 0) (𝓝 (-(((n : ℝ) - 2) * TauCeti.roundSphereVolume (n - 1))⁻¹)) := by
      refine ((tendsto_tAlphaFundSol_mul_norm_pow hn hα).comp hsmul_lim).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      dsimp only [Function.comp_apply]
      rw [tAlphaFundSol_eq_profile, show ‖ε • e0.1‖ = ε by
        rw [norm_smul, norm_eq_of_mem_sphere e0, mul_one, Real.norm_of_nonneg hε.le]]
    have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) r] 0 :=
      nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hr0) Ioo_subset_Icc_self)
    have hMu_lim : Tendsto
        (fun ε : ℝ ↦ ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u (ε • ζ.1) ∂μS)
        (𝓝[>] 0) (𝓝 (TauCeti.roundSphereVolume (n - 1) * u 0)) := by
      simpa [zero_smul, integral_const, smul_eq_mul, hω, μS] using
        ((hu_cb.integral_toSphere_smul (μ := volume)) 0 ⟨le_rfl, hr0.le⟩).tendsto.mono_left hle_nhds
    have hMRu_lim : Tendsto
        (fun ε : ℝ ↦ ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, radialDeriv u (ε • ζ.1) ∂μS)
        (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_smul, μS] using
        ((hRu_cb.integral_toSphere_smul (μ := volume)) 0 ⟨le_rfl, hr0.le⟩).tendsto.mono_left
          hle_nhds
    have hw_lim : Tendsto (fun ε : ℝ ↦ (1 - ε ^ 2) ^ (-α)) (𝓝[>] 0) (𝓝 1) := by
      have hcont : ContinuousAt (fun ε : ℝ ↦ (1 - ε ^ 2) ^ (-α)) (0 : ℝ) :=
        ((continuous_const.sub (continuous_pow 2)).continuousAt).rpow_const (Or.inl (by norm_num))
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hpow_lim : Tendsto (fun ε : ℝ ↦ ε ^ (n - 2) * cG) (𝓝[>] 0) (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (n - 2) = 0 := zero_pow (by omega)
      simpa [h0] using (((continuous_pow (n - 2)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds).mul_const cG
    have hdiff : Tendsto (fun ε : ℝ ↦
        (ε ^ (n - 2) * (1 - ε ^ 2) ^ (-α) * radialDeriv (tAlphaFundSol n α) (ε • e0.1)) *
            ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u (ε • ζ.1) ∂μS -
          (1 - ε ^ 2) ^ (-α) * (ε ^ (n - 2) * tAlphaFundProfile n α (ε ^ 2) - ε ^ (n - 2) * cG) *
            ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, radialDeriv u (ε • ζ.1) ∂μS)
        (𝓝[>] 0) (𝓝 (u 0)) := by
      simpa [inv_mul_cancel_left₀ hω_ne] using
        (hflux_lim.mul hMu_lim).sub ((hw_lim.mul (hG_lim.sub hpow_lim)).mul hMRu_lim)
    refine hdiff.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr0] with ε hε
    have hε1 : ε < 1 := hε.2.trans hr1
    have hconst_R : ∀ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        radialDeriv v (ε • ζ.1) = radialDeriv (tAlphaFundSol n α) (ε • e0.1) := fun ζ ↦ by
      have hnrm : ‖ε • ζ.1‖ = ε := by
        rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_of_nonneg hε.1.le]
      have hnrm0 : ‖ε • e0.1‖ = ε := by
        rw [norm_smul, norm_eq_of_mem_sphere e0, mul_one, Real.norm_of_nonneg hε.1.le]
      have hx_p : ε • ζ.1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0} :=
        ⟨mem_ball_zero_iff.mpr (hnrm.trans_lt hε1), norm_pos_iff.mp (hnrm.symm ▸ hε.1)⟩
      have hx0_p : ε • e0.1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0} :=
        ⟨mem_ball_zero_iff.mpr (hnrm0.trans_lt hε1), norm_pos_iff.mp (hnrm0.symm ▸ hε.1)⟩
      rw [hRv_eq _ hx_p, radialDeriv_tAlphaFundSol_eq_poissonConst hα hx_p,
        radialDeriv_tAlphaFundSol_eq_poissonConst hα hx0_p, hnrm, hnrm0]
    have hconst_v : ∀ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        v (ε • ζ.1) = tAlphaFundProfile n α (ε ^ 2) - cG := fun ζ ↦ by
      have hnrm : ‖ε • ζ.1‖ = ε := by
        rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_of_nonneg hε.1.le]
      simp [v, hnrm]
    have hsm : Continuous (fun ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ε • ζ.1) :=
      (continuous_const_smul ε).comp continuous_subtype_val
    have hmaps : ∀ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ε • ζ.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r := fun ζ ↦ by
      rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere ζ, mul_one,
        Real.norm_of_nonneg hε.1.le]; exact hε.2.le
    have hu_int : Integrable (fun ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ u (ε • ζ.1)) μS :=
      (hu_cb.comp_continuous hsm hmaps).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hRu_int : Integrable
        (fun ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ radialDeriv u (ε • ζ.1)) μS :=
      (hRu_cb.comp_continuous hsm hmaps).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    dsimp only [innerBdry]
    simp_rw [hconst_R, hconst_v]
    rw [integral_sub (hu_int.mul_const _) (hRu_int.const_mul _),
      integral_mul_const, integral_const_mul]
    ring
  have hvol_lim : Tendsto volAnn (𝓝[>] 0) (𝓝 (-(((n : ℝ) - 2 - α) * α * cG * I₁ + I₂))) := by
    let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      -(((n : ℝ) - 2 - α) * α * cG * (u x * (1 - ‖x‖ ^ 2) ^ (-α - 1)) +
        tAlphaOp α u x * (tAlphaFundSol n α x - cG) * (1 - ‖x‖ ^ 2) ^ (-α - 1))
    have hF_int : IntegrableOn F (ball (0 : EuclideanSpace ℝ (Fin n)) r) volume :=
      ((hint_F1.const_mul _).add hint_F2).neg
    have hF_eval : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, F x =
        -(((n : ℝ) - 2 - α) * α * cG * I₁ + I₂) := by
      dsimp only [F, I₁, I₂]
      rw [integral_neg, integral_add (hint_F1.const_mul _) hint_F2, integral_const_mul]
    have hdom : Tendsto (fun ε : ℝ ↦
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r,
          (ball (0 : EuclideanSpace ℝ (Fin n)) r \ ball (0 : EuclideanSpace ℝ (Fin n)) ε).indicator
            F x)
        (𝓝[>] 0) (𝓝 (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, F x)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖F x‖) ?_ ?_ hF_int.norm ?_
      · exact Filter.Eventually.of_forall fun ε ↦
          hF_int.aestronglyMeasurable.indicator (measurableSet_ball.diff measurableSet_ball)
      · exact Filter.Eventually.of_forall fun ε ↦ ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r \
              ball (0 : EuclideanSpace ℝ (Fin n)) ε
          · simp [indicator_of_mem hx]
          · simp [indicator_of_notMem hx]
      · have hzero_null : (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r))
            {(0 : EuclideanSpace ℝ (Fin n))} = 0 := by
          rw [Measure.restrict_apply (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin n)))]
          exact measure_mono_null inter_subset_left (measure_singleton 0)
        filter_upwards [ae_restrict_mem measurableSet_ball,
          compl_mem_ae_iff.mpr hzero_null] with x hx_ball hx_ne
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr hx_ne)] with ε hε
        have hx_in : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r \
            ball (0 : EuclideanSpace ℝ (Fin n)) ε :=
          ⟨hx_ball, fun hlt ↦ (mem_ball_zero_iff.mp hlt).not_ge hε.2.le⟩
        exact (indicator_of_mem hx_in F).symm
    rw [hF_eval] at hdom
    refine hdom.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr0] with ε hε
    rw [setIntegral_indicator (measurableSet_ball.diff measurableSet_ball),
      inter_eq_right.mpr sdiff_subset]
    refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ ?_
    have hx_punc : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0} :=
      ⟨ball_subset_ball hr1.le hx.1,
        fun hx0 ↦ hx.2 (by simpa [mem_singleton_iff.mp hx0] using hε.1)⟩
    have hTv : tAlphaOp α v x = -(((n : ℝ) - 2 - α) * α * cG) := by
      have hdG : ContDiffAt ℝ 2 (tAlphaFundSol n α) x :=
        (contDiffAt_tAlphaFundSol n α hx_punc).of_le (by simp)
      change tAlphaOp α (tAlphaFundSol n α - fun _ ↦ cG) x = _
      rw [tAlphaOp_sub α hdG (contDiffAt_const (c := cG)),
        tAlphaOp_tAlphaFundSol_eq_zero hα hx_punc, tAlphaOp_const, zero_sub]
    dsimp only [F]; rw [hTv]; dsimp only [v]; ring
  have heq := tendsto_nhds_unique ((tendsto_const_nhds.sub hinner_lim).congr' hgreen_ev) hvol_lim
  dsimp only [Outer, I₁, I₂, cG, μS] at heq
  linarith

/-- Weighted integrability on the full unit ball $\mathbb{B}^n$ for $n \ge 3$, $\alpha > -1$,
and $u \in C^2(\mathbb{B}^n)$ with $T_\alpha u \in L^1(\mathbb{B}^n)$. -/
theorem integrableOn_tAlphaFundSol_weighted_mul (hn : 3 ≤ n) {α : ℝ} (hα : -1 < α)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u (ball 0 1))
    (hTu : IntegrableOn (tAlphaOp α u) (ball 0 1) volume) :
    IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        tAlphaOp α u x * tAlphaFundSol n α x * (1 - ‖x‖ ^ 2) ^ (-α - 1))
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume := by
  let X := EuclideanSpace ℝ (Fin n)
  let F : X → ℝ := fun x ↦ tAlphaOp α u x * tAlphaFundSol n α x * (1 - ‖x‖ ^ 2) ^ (-α - 1)
  have hsplit : ball (0 : X) 1 = ball (0 : X) (1 / 2) ∪ (ball (0 : X) 1 \ ball (0 : X) (1 / 2)) :=
    (Set.union_sdiff_cancel (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hint_G := integrableOn_tAlphaFundSol_weighted_ball_of_lt_one hn hα
      (r := 1 / 2) (by norm_num) (by norm_num)
    have hTu_cb : ContinuousOn (tAlphaOp α u) (closedBall (0 : X) (1 / 2)) :=
      (continuousOn_tAlphaOp α hu isOpen_ball).mono (closedBall_subset_ball (by norm_num))
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : X) (1 / 2)).exists_bound_of_continuousOn hTu_cb
    have hint_prod : IntegrableOn
        (fun x : X ↦ tAlphaOp α u x * (tAlphaFundSol n α x * (1 - ‖x‖ ^ 2) ^ (-α - 1)))
        (ball (0 : X) (1 / 2)) volume := by
      refine hint_G.bdd_mul (c := M)
        ((hTu_cb.aestronglyMeasurable isClosed_closedBall.measurableSet).mono_set
          ball_subset_closedBall) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hM x (ball_subset_closedBall hx)
    exact hint_prod.congr_fun (fun x _ ↦ by dsimp only [F]; ring) measurableSet_ball
  · let h_rad : ℝ → ℝ := fun s ↦
      tAlphaGreenConst n α *
        ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2) (1 - s ^ 2)
    have hrad_cont : ContinuousOn h_rad (Icc (1 / 2 : ℝ) 1) := fun s hs ↦ by
      have h1s : 1 - s ^ 2 ∈ ball (0 : ℝ) 1 := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hs.1, hs.2])]
        nlinarith [hs.1]
      exact (continuousAt_const.mul
        (continuousAt_one_sub_sq_ordinaryHypergeometric _ _ _ h1s)).continuousWithinAt
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hrad_cont
    have houter_meas : MeasurableSet (ball (0 : X) 1 \ ball (0 : X) (1 / 2)) :=
      measurableSet_ball.diff measurableSet_ball
    have hrad_meas : AEStronglyMeasurable (fun x : X ↦ h_rad ‖x‖)
        (volume.restrict (ball (0 : X) 1 \ ball (0 : X) (1 / 2))) :=
      (hrad_cont.comp continuous_norm.continuousOn
        (s := ball (0 : X) 1 \ ball (0 : X) (1 / 2)) fun x hx ↦
        ⟨not_lt.mp (mem_ball_zero_iff.not.mp hx.2), (mem_ball_zero_iff.mp hx.1).le⟩
        ).aestronglyMeasurable houter_meas
    have hint_prod : IntegrableOn (fun x : X ↦ h_rad ‖x‖ * tAlphaOp α u x)
        (ball (0 : X) 1 \ ball (0 : X) (1 / 2)) volume := by
      refine (hTu.mono_set sdiff_subset).bdd_mul (c := C) hrad_meas ?_
      filter_upwards [ae_restrict_mem houter_meas] with x hx
      exact hC ‖x‖ ⟨not_lt.mp (mem_ball_zero_iff.not.mp hx.2), (mem_ball_zero_iff.mp hx.1).le⟩
    refine hint_prod.congr_fun (fun x hx ↦ ?_) houter_meas
    dsimp only [F, h_rad]
    rw [← tAlphaFundSol_mul_weight n α hx.1]
    ring

private lemma tendsto_rpow_mul_setIntegral_weight_at_one (hn : 2 ≤ n) {α : ℝ}
    (hα : -1 < α) (hα0 : α ≠ 0) :
    Tendsto
      (fun r : ℝ ↦
        (1 - r ^ 2) ^ (α + 1) *
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, (1 - ‖x‖ ^ 2) ^ (-α - 1))
      (𝓝[<] 1) (𝓝 0) := by
  let X := EuclideanSpace ℝ (Fin n)
  have : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [X]; omega)
  have hω : (volume : Measure X).toSphere.real univ = TauCeti.roundSphereVolume (n - 1) :=
    toSphere_real_univ_eq_roundSphereVolume (by omega)
  have hbound_lim : Tendsto
      (fun r : ℝ ↦ TauCeti.roundSphereVolume (n - 1) *
        (((1 - r ^ 2) - (1 - r ^ 2) ^ (α + 1)) / (2 * α)))
      (𝓝[<] 1) (𝓝 0) := by
    have hrp : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1)) (𝓝[<] 1) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (by linarith : α + 1 ≠ 0)] using
        (Real.continuousAt_rpow_const (0 : ℝ) (α + 1) (Or.inr (by linarith))).tendsto.comp
          tendsto_one_sub_sq_at_one
    simpa using (((tendsto_one_sub_sq_at_one.sub hrp).div_const (2 * α)).const_mul
      (TauCeti.roundSphereVolume (n - 1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact mul_nonneg (Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) _).le <|
      setIntegral_nonneg measurableSet_ball fun x hx ↦
        Real.rpow_nonneg (by nlinarith [mem_ball_zero_iff.mp hx, hr.2, norm_nonneg x]) _
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hw_int : IntegrableOn (fun x : X ↦ (1 - ‖x‖ ^ 2) ^ (-α - 1)) (ball (0 : X) r) volume :=
      ((continuousOn_one_sub_norm_sq_rpow hr.2 (-α - 1)).integrableOn_compact
        (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hw_int, finrank_euclideanSpace_fin]
    have hsph : ∀ s ∈ Ioo (0 : ℝ) r,
        s ^ (n - 1) • ∫ θ : sphere (0 : X) 1, (1 - ‖s • (θ : X)‖ ^ 2) ^ (-α - 1)
            ∂(volume : Measure X).toSphere =
          TauCeti.roundSphereVolume (n - 1) * (s ^ (n - 1) * (1 - s ^ 2) ^ (-α - 1)) := by
      intro s hs
      have hpt : ∀ θ : sphere (0 : X) 1,
          (1 - ‖s • (θ : X)‖ ^ 2) ^ (-α - 1) = (1 - s ^ 2) ^ (-α - 1) := fun θ ↦ by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
      simp_rw [hpt]; rw [integral_const, smul_eq_mul, smul_eq_mul, hω]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hsph, integral_const_mul]
    have hw1d_base : ContinuousOn (fun s : ℝ ↦ 1 - s ^ 2) (Icc 0 r) :=
      (continuous_const.sub (continuous_pow 2)).continuousOn
    have hw1d : ContinuousOn (fun s : ℝ ↦ (1 - s ^ 2) ^ (-α - 1)) (Icc 0 r) :=
      hw1d_base.rpow_const fun s hs ↦ Or.inl (by nlinarith [hs.1, hs.2, hr.2])
    have hf1_cont : ContinuousOn (fun s : ℝ ↦ s ^ (n - 1) * (1 - s ^ 2) ^ (-α - 1)) (Icc 0 r) :=
      (continuous_pow (n - 1)).continuousOn.mul hw1d
    have hf2_cont : ContinuousOn (fun s : ℝ ↦ s * (1 - s ^ 2) ^ (-α - 1)) (Icc 0 r) :=
      continuous_id.continuousOn.mul hw1d
    have hle_int : ∫ s in Ioo (0 : ℝ) r, s ^ (n - 1) * (1 - s ^ 2) ^ (-α - 1) ≤
        ∫ s in Ioo (0 : ℝ) r, s * (1 - s ^ 2) ^ (-α - 1) := by
      refine setIntegral_mono_on (hf1_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (hf2_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo fun s hs ↦ ?_
      have hs_pow : s ^ (n - 1) ≤ s := by
        simpa using pow_le_pow_of_le_one hs.1.le (hs.2.trans hr.2).le (by omega : 1 ≤ n - 1)
      exact mul_le_mul_of_nonneg_right hs_pow
        (Real.rpow_pos_of_pos (by nlinarith [hs.1, hs.2, hr.2]) _).le
    have hftc : ∫ s in Ioo (0 : ℝ) r, s * (1 - s ^ 2) ^ (-α - 1) =
        ((1 - r ^ 2) ^ (-α) - 1) / (2 * α) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.1.le]
      have hd : ∀ s ∈ uIcc (0 : ℝ) r,
          HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ (-α) / (2 * α))
            (s * (1 - s ^ 2) ^ (-α - 1)) s := fun s hs ↦ by
        rw [uIcc_of_le hr.1.le] at hs
        have hpos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2, hr.2]
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * s)) s := by
          simpa using (hasDerivAt_pow 2 s).const_sub (1 : ℝ)
        have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ (-α))
            ((-α) * (1 - s ^ 2) ^ (-α - 1) * (-(2 * s))) s :=
          HasDerivAt.comp (h₂ := fun y : ℝ ↦ y ^ (-α)) (h := fun t : ℝ ↦ 1 - t ^ 2) s
            (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')) h1
        refine (h2.div_const (2 * α)).congr_deriv ?_; field_simp [hα0]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hf2_cont.intervalIntegrable_of_Icc hr.1.le)]
      simp only [zero_pow two_ne_zero, sub_zero, Real.one_rpow]; ring
    rw [hftc] at hle_int
    have hmul_eq : (1 - r ^ 2) ^ (α + 1) * (((1 - r ^ 2) ^ (-α) - 1) / (2 * α)) =
        ((1 - r ^ 2) - (1 - r ^ 2) ^ (α + 1)) / (2 * α) := by
      have hrp : (1 - r ^ 2) ^ (α + 1) * (1 - r ^ 2) ^ (-α) = 1 - r ^ 2 := by
        rw [← Real.rpow_add h1r, show α + 1 + -α = 1 by ring, Real.rpow_one]
      field_simp [hα0]; linarith [hrp]
    calc (1 - r ^ 2) ^ (α + 1) *
            (TauCeti.roundSphereVolume (n - 1) *
              ∫ s in Ioo (0 : ℝ) r, s ^ (n - 1) * (1 - s ^ 2) ^ (-α - 1))
        = TauCeti.roundSphereVolume (n - 1) *
            ((1 - r ^ 2) ^ (α + 1) *
              ∫ s in Ioo (0 : ℝ) r, s ^ (n - 1) * (1 - s ^ 2) ^ (-α - 1)) := by ring
      _ ≤ TauCeti.roundSphereVolume (n - 1) *
            ((1 - r ^ 2) ^ (α + 1) * (((1 - r ^ 2) ^ (-α) - 1) / (2 * α))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hle_int (Real.rpow_pos_of_pos h1r _).le)
            (TauCeti.roundSphereVolume_pos _).le
      _ = _ := by rw [hmul_eq]

/-- **Origin Representation Formula for $T_\alpha$**: for $n \ge 3$, $\alpha > -1$, and
$u \in C^2(\mathbb{B}^n) \cap C(\overline{\mathbb{B}^n})$ with $T_\alpha u \in L^1(\mathbb{B}^n)$,
$$u(0) = c_{\alpha,n} \int_{\mathbb{S}^{n-1}} u(\zeta)\,d\sigma(\zeta)
  + \int_{\mathbb{B}^n} T_\alpha u(x)\,G_\alpha(x)(1 - \|x\|^2)^{-\alpha - 1}\,dx.$$ -/
theorem tAlpha_origin_representation (hn : 3 ≤ n) {α : ℝ} (hα : -1 < α)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (ball 0 1))
    (hu_cont : ContinuousOn u (closedBall 0 1))
    (hTu_int : IntegrableOn (tAlphaOp α u) (ball 0 1) volume) :
    u 0 =
      tAlphaPoissonConst n α *
          (∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u ζ.1
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) +
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          tAlphaOp α u x * tAlphaFundSol n α x * (1 - ‖x‖ ^ 2) ^ (-α - 1)) := by
  let μS := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    tAlphaOp α u x * tAlphaFundSol n α x * (1 - ‖x‖ ^ 2) ^ (-α - 1)
  have hF_int : IntegrableOn F (ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume :=
    integrableOn_tAlphaFundSol_weighted_mul hn hα hu_cd hTu_int
  let A : ℝ → ℝ := fun r ↦
    tAlphaPoissonConst n α * r ^ n *
      ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 1) (1 - r ^ 2) *
      ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u (r • ζ.1) ∂μS
  let B₁ : ℝ → ℝ := fun r ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, F x
  let B₂ : ℝ → ℝ := fun r ↦
    tAlphaFundProfile n α (r ^ 2) *
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, tAlphaOp α u x * (1 - ‖x‖ ^ 2) ^ (-α - 1)
  let C : ℝ → ℝ := fun r ↦
    ((n : ℝ) - 2 - α) * α * tAlphaFundProfile n α (r ^ 2) *
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, u x * (1 - ‖x‖ ^ 2) ^ (-α - 1)
  have hrep_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), u 0 = A r + B₁ r - B₂ r + C r := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hsub := tAlpha_subball_representation hn hα hu_cd hr.1 hr.2
    have hTuw_int : IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin n) ↦ tAlphaOp α u x * (1 - ‖x‖ ^ 2) ^ (-α - 1))
        (ball (0 : EuclideanSpace ℝ (Fin n)) r) volume :=
      (((continuousOn_tAlphaOp α hu_cd isOpen_ball).mono (closedBall_subset_ball hr.2)).mul
        (continuousOn_one_sub_norm_sq_rpow hr.2 (-α - 1))).integrableOn_compact
        (isCompact_closedBall 0 r) |>.mono_set ball_subset_closedBall
    have hsplit_int : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r,
          tAlphaOp α u x * (tAlphaFundSol n α x - tAlphaFundProfile n α (r ^ 2)) *
            (1 - ‖x‖ ^ 2) ^ (-α - 1) = B₁ r - B₂ r := by
      have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ tAlphaOp α u x *
          (tAlphaFundSol n α x - tAlphaFundProfile n α (r ^ 2)) * (1 - ‖x‖ ^ 2) ^ (-α - 1)) =
          fun x ↦ F x - tAlphaFundProfile n α (r ^ 2) *
            (tAlphaOp α u x * (1 - ‖x‖ ^ 2) ^ (-α - 1)) := by ext x; dsimp only [F]; ring
      rw [heq, integral_sub (hF_int.mono_set (ball_subset_ball hr.2.le)) (hTuw_int.const_mul _),
        integral_const_mul]
    rw [hsplit_int] at hsub
    dsimp only [A, B₁, B₂, C, μS] at hsub ⊢
    linarith
  let X := EuclideanSpace ℝ (Fin n)
  have hF1_lim := tendsto_ordinaryHypergeometric_one_sub_sq_at_one ((α + n) / 2) ((α + 2) / 2)
    (α + 1)
  have hF2_lim := tendsto_ordinaryHypergeometric_one_sub_sq_at_one ((α + n) / 2) ((α + 2) / 2)
    (α + 2)
  have hA_lim : Tendsto A (𝓝[<] 1)
      (𝓝 (tAlphaPoissonConst n α * ∫ ζ : sphere (0 : X) 1, u ζ.1 ∂μS)) := by
    have hpow : Tendsto (fun r : ℝ ↦ r ^ n) (𝓝[<] 1) (𝓝 1) := by
      simpa using ((continuous_pow n).continuousAt (x := (1 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    have hMu : Tendsto (fun r : ℝ ↦ ∫ ζ : sphere (0 : X) 1, u (r • ζ.1) ∂μS)
        (𝓝[<] 1) (𝓝 (∫ ζ : sphere (0 : X) 1, u ζ.1 ∂μS)) := by
      have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 1 :=
        nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
      simpa [one_smul, μS] using
        ((hu_cont.integral_toSphere_smul (μ := volume)) 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left
          hle
    simpa using (((hpow.const_mul (tAlphaPoissonConst n α)).mul hF1_lim).mul hMu)
  have hB1_lim : Tendsto B₁ (𝓝[<] 1) (𝓝 (∫ x in ball (0 : X) 1, F x)) := by
    have hdom : Tendsto (fun r : ℝ ↦ ∫ x in ball (0 : X) 1, (ball (0 : X) r).indicator F x)
        (𝓝[<] 1) (𝓝 (∫ x in ball (0 : X) 1, F x)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖F x‖) ?_ ?_ hF_int.norm ?_
      · exact Filter.Eventually.of_forall fun r ↦
          hF_int.aestronglyMeasurable.indicator measurableSet_ball
      · exact Filter.Eventually.of_forall fun r ↦ ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ ball (0 : X) r
          · simp [indicator_of_mem hx]
          · simp [indicator_of_notMem hx]
      · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (mem_ball_zero_iff.mp hx)] with r hr
        exact (indicator_of_mem (mem_ball_zero_iff.mpr hr.1) F).symm
    refine hdom.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [setIntegral_indicator measurableSet_ball, inter_eq_right.mpr (ball_subset_ball hr.2.le)]
  have hB2_lim : Tendsto B₂ (𝓝[<] 1) (𝓝 0) := by
    let G : ℝ → X → ℝ := fun r x ↦
      (ball (0 : X) r).indicator
        (fun y ↦ tAlphaOp α u y * ((1 - r ^ 2) / (1 - ‖y‖ ^ 2)) ^ (α + 1)) x
    have hG_lim : Tendsto (fun r : ℝ ↦ ∫ x in ball (0 : X) 1, G r x) (𝓝[<] 1) (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ in ball (0 : X) 1, (0 : ℝ) by simp]
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖tAlphaOp α u x‖)
        ?_ ?_ hTu_int.norm ?_
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        have hden : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖y‖ ^ 2) (ball 0 1) :=
          (continuous_const.sub (continuous_norm.pow 2)).continuousOn
        have hq_cont : ContinuousOn
            (fun y : EuclideanSpace ℝ (Fin n) ↦ ((1 - r ^ 2) / (1 - ‖y‖ ^ 2)) ^ (α + 1))
            (ball 0 1) := by
          refine (continuousOn_const.div hden fun y hy ↦ ?_).rpow_const fun y hy ↦ Or.inl ?_
          · exact (by nlinarith [mem_ball_zero_iff.mp hy, norm_nonneg y] : 1 - ‖y‖ ^ 2 ≠ 0)
          · exact (div_pos (by nlinarith [hr.1, hr.2])
              (by nlinarith [mem_ball_zero_iff.mp hy, norm_nonneg y])).ne'
        exact (hTu_int.aestronglyMeasurable.mul
          (hq_cont.aestronglyMeasurable measurableSet_ball)).indicator measurableSet_ball
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        by_cases hxr : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r
        · simp only [G, indicator_of_mem hxr, norm_mul]
          have h1x_pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hx, norm_nonneg x]
          have hq_pos : 0 < (1 - r ^ 2) / (1 - ‖x‖ ^ 2) :=
            div_pos (by nlinarith [hr.1, hr.2]) h1x_pos
          have hrp_le : ((1 - r ^ 2) / (1 - ‖x‖ ^ 2)) ^ (α + 1) ≤ 1 :=
            Real.rpow_le_one hq_pos.le
              ((div_le_one h1x_pos).mpr (by nlinarith [mem_ball_zero_iff.mp hxr, norm_nonneg x]))
              (by linarith)
          rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hq_pos _).le]
          exact mul_le_of_le_one_right (norm_nonneg _) hrp_le
        · simp [G, indicator_of_notMem hxr]
      · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        have hq_lim : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) / (1 - ‖x‖ ^ 2)) (𝓝[<] 1) (𝓝 0) := by
          simpa using tendsto_one_sub_sq_at_one.div_const (1 - ‖x‖ ^ 2)
        have hrp_lim : Tendsto (fun r : ℝ ↦ ((1 - r ^ 2) / (1 - ‖x‖ ^ 2)) ^ (α + 1))
            (𝓝[<] 1) (𝓝 0) := by
          simpa [Function.comp_def, Real.zero_rpow (by linarith : α + 1 ≠ 0)] using
            (Real.continuousAt_rpow_const (0 : ℝ) (α + 1) (Or.inr (by linarith))).tendsto.comp
              hq_lim
        have hpt_lim : Tendsto
            (fun r : ℝ ↦ tAlphaOp α u x * ((1 - r ^ 2) / (1 - ‖x‖ ^ 2)) ^ (α + 1))
            (𝓝[<] 1) (𝓝 0) := by
          simpa using hrp_lim.const_mul (tAlphaOp α u x)
        refine hpt_lim.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (mem_ball_zero_iff.mp hx)] with r hr
        dsimp only [G]
        exact (indicator_of_mem (mem_ball_zero_iff.mpr hr.1)
          (fun y ↦ tAlphaOp α u y * ((1 - r ^ 2) / (1 - ‖y‖ ^ 2)) ^ (α + 1))).symm
    have hprod_lim : Tendsto (fun r : ℝ ↦
        (tAlphaGreenConst n α *
          ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2) (1 - r ^ 2)) *
          ∫ x in ball (0 : X) 1, G r x) (𝓝[<] 1) (𝓝 0) := by
      simpa using (hF2_lim.const_mul (tAlphaGreenConst n α)).mul hG_lim
    refine hprod_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    dsimp only [B₂, G]
    rw [tAlphaFundProfile_apply, setIntegral_indicator measurableSet_ball,
      inter_eq_right.mpr (ball_subset_ball hr.2.le)]
    have hint_eq : ∫ x in ball (0 : X) r,
          tAlphaOp α u x * ((1 - r ^ 2) / (1 - ‖x‖ ^ 2)) ^ (α + 1) =
        (1 - r ^ 2) ^ (α + 1) *
          ∫ x in ball (0 : X) r, tAlphaOp α u x * (1 - ‖x‖ ^ 2) ^ (-α - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      have h1x_pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hx, hr.2, norm_nonneg x]
      rw [Real.div_rpow h1r_pos.le h1x_pos.le, div_eq_mul_inv, ← Real.rpow_neg h1x_pos.le,
        show -(α + 1) = -α - 1 by ring]
      ring
    rw [hint_eq]; ring
  have hC_lim : Tendsto C (𝓝[<] 1) (𝓝 0) := by
    by_cases hα0 : α = 0
    · have hC0 : C = fun _ ↦ 0 := by ext r; simp [C, hα0]
      rw [hC0]; exact tendsto_const_nhds
    · obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : X) 1).exists_bound_of_continuousOn hu_cont
      have hM0 : 0 ≤ M := le_trans (norm_nonneg (u 0)) (hM 0 (mem_closedBall_self zero_le_one))
      have hW_lim := tendsto_rpow_mul_setIntegral_weight_at_one (by omega : 2 ≤ n) hα hα0
      have hnorm_lim : Tendsto (fun r : ℝ ↦ ‖C r‖) (𝓝[<] 1) (𝓝 0) := by
        have hdom_lim : Tendsto (fun r : ℝ ↦
            |((n : ℝ) - 2 - α) * α * tAlphaGreenConst n α| *
              |ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2) (1 - r ^ 2)| *
              M * ((1 - r ^ 2) ^ (α + 1) *
                ∫ x in ball (0 : X) r, (1 - ‖x‖ ^ 2) ^ (-α - 1))) (𝓝[<] 1) (𝓝 0) := by
          simpa using (((hF2_lim.abs.const_mul
            |((n : ℝ) - 2 - α) * α * tAlphaGreenConst n α|).mul_const M).mul hW_lim)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom_lim
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
        have hw_cont := continuousOn_one_sub_norm_sq_rpow (n := n) hr.2 (-α - 1)
        have hw_int : IntegrableOn (fun x : X ↦ (1 - ‖x‖ ^ 2) ^ (-α - 1))
            (ball (0 : X) r) volume :=
          (hw_cont.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
        have hint_le : ‖∫ x in ball (0 : X) r, u x * (1 - ‖x‖ ^ 2) ^ (-α - 1)‖ ≤
            M * ∫ x in ball (0 : X) r, (1 - ‖x‖ ^ 2) ^ (-α - 1) := by
          calc ‖∫ x in ball (0 : X) r, u x * (1 - ‖x‖ ^ 2) ^ (-α - 1)‖
              ≤ ∫ x in ball (0 : X) r, ‖u x * (1 - ‖x‖ ^ 2) ^ (-α - 1)‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ x in ball (0 : X) r, M * (1 - ‖x‖ ^ 2) ^ (-α - 1) := by
                refine setIntegral_mono_on ?_ (hw_int.const_mul M) measurableSet_ball fun x hx ↦ ?_
                · exact (((hu_cont.mono (closedBall_subset_closedBall hr.2.le)).mul
                    hw_cont).integrableOn_compact (isCompact_closedBall 0 r)).mono_set
                    ball_subset_closedBall |>.norm
                · have hpos : 0 < 1 - ‖x‖ ^ 2 := by
                    nlinarith [mem_ball_zero_iff.mp hx, hr.2, norm_nonneg x]
                  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hpos _).le]
                  exact mul_le_mul_of_nonneg_right
                    (hM x (ball_subset_closedBall (ball_subset_ball hr.2.le hx)))
                    (Real.rpow_pos_of_pos hpos _).le
            _ = M * ∫ x in ball (0 : X) r, (1 - ‖x‖ ^ 2) ^ (-α - 1) := integral_const_mul _ _
        dsimp only [C]
        rw [tAlphaFundProfile_apply, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos h1r_pos (α + 1))]
        have hrearr :
            |((n : ℝ) - 2 - α)| * |α| *
                (|tAlphaGreenConst n α| * (1 - r ^ 2) ^ (α + 1) *
                  |ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2) (1 - r ^ 2)|) *
                |∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, u x * (1 - ‖x‖ ^ 2) ^ (-α - 1)| =
              (|((n : ℝ) - 2 - α) * α * tAlphaGreenConst n α| *
                |ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2) (1 - r ^ 2)| *
                (1 - r ^ 2) ^ (α + 1)) *
                ‖∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, u x * (1 - ‖x‖ ^ 2) ^ (-α - 1)‖ := by
          rw [abs_mul, abs_mul, Real.norm_eq_abs]; ring
        rw [hrearr]
        calc _ ≤ (|((n : ℝ) - 2 - α) * α * tAlphaGreenConst n α| *
                |ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2) (1 - r ^ 2)| *
                (1 - r ^ 2) ^ (α + 1)) *
                (M * ∫ x in ball (0 : X) r, (1 - ‖x‖ ^ 2) ^ (-α - 1)) :=
              mul_le_mul_of_nonneg_left hint_le (by positivity)
          _ = _ := by ring
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim
  have hrhs_lim : Tendsto (fun r : ℝ ↦ A r + B₁ r - B₂ r + C r) (𝓝[<] 1)
      (𝓝 (tAlphaPoissonConst n α * ∫ ζ : sphere (0 : X) 1, u ζ.1 ∂μS +
        ∫ x in ball (0 : X) 1, F x)) := by
    simpa using (((hA_lim.add hB1_lim).sub hB2_lim).add hC_lim)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hrep_ev) hrhs_lim

end Representation

/-! ### 2. Counterexamples Certifying Source Discrepancies -/

section ErrataCounterexamples

/-- Counterexample refuting the printed constant
$c_\alpha^{\mathrm{printed}} = -2 \frac{\Gamma(\alpha+1)\Gamma(n/2)}{\Gamma((\alpha+n)/2)
\Gamma((\alpha+2)/2)}$ in the origin representation formula on $n = 3$, $\alpha = 0$, $u \equiv 1$
(under both unnormalized surface measure `volume.toSphere` and normalized probability surface
measure). -/
theorem printed_cAlpha_dirRes0_counterexample :
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let cPrinted : ℝ :=
      -2 * (Real.Gamma ((0 : ℝ) + 1) * Real.Gamma ((3 : ℝ) / 2) /
        (Real.Gamma (((0 : ℝ) + 3) / 2) * Real.Gamma (((0 : ℝ) + 2) / 2)))
    ContDiffOn ℝ 2 u (ball 0 1) ∧
      ContinuousOn u (closedBall 0 1) ∧
      IntegrableOn (tAlphaOp 0 u) (ball 0 1) volume ∧
      u 0 ≠ cPrinted *
          (∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u ζ.1
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) +
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          tAlphaOp 0 u x * tAlphaFundSol 3 0 x * (1 - ‖x‖ ^ 2) ^ (-(0 : ℝ) - 1)) ∧
      u 0 ≠ cPrinted * 1 +
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          tAlphaOp 0 u x * tAlphaFundSol 3 0 x * (1 - ‖x‖ ^ 2) ^ (-(0 : ℝ) - 1)) := by
  dsimp only
  let X := EuclideanSpace ℝ (Fin 3)
  let u : X → ℝ := fun _ ↦ 1
  have hTu : tAlphaOp 0 u = fun _ ↦ 0 := by ext x; simp [u]
  have hG32 : Real.Gamma ((3 : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hcP : -2 * (Real.Gamma ((0 : ℝ) + 1) * Real.Gamma ((3 : ℝ) / 2) /
      (Real.Gamma (((0 : ℝ) + 3) / 2) * Real.Gamma (((0 : ℝ) + 2) / 2))) = -2 := by
    rw [zero_add, zero_add, zero_add, show (2 : ℝ) / 2 = 1 by norm_num,
      Real.Gamma_one, mul_one, one_mul, div_self hG32, mul_one]
  have hω : (volume : Measure X).toSphere.real univ = TauCeti.roundSphereVolume 2 :=
    toSphere_real_univ_eq_roundSphereVolume (n := 3) (by decide)
  have hω_pos : 0 < TauCeti.roundSphereVolume 2 := TauCeti.roundSphereVolume_pos 2
  refine ⟨contDiffOn_const, continuousOn_const, by rw [hTu]; exact integrableOn_zero, ?_, ?_⟩
  · rw [hcP, hTu]
    simp only [zero_mul, integral_zero, add_zero, integral_const, smul_eq_mul, mul_one, hω]
    linarith
  · rw [hcP, hTu]; simp; norm_num

/-- Counterexample refuting the printed boundary coefficient
$d_\alpha r^n {}_2F_1(\frac{\alpha+n}{2}, \frac{\alpha+2}{2}; \alpha+1; 1 - r^2)$ in the subball
representation formula on $n = 3$, $\alpha = 0$, $u \equiv 1$, $r = 1/2$: the printed right-hand
side is strictly negative whereas $u(0) = 1 > 0$. -/
theorem printed_taBr_coeff_counterexample :
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let r : ℝ := 1 / 2
    ContDiffOn ℝ 2 u (ball 0 1) ∧
      u 0 ≠
        tAlphaGreenConst 3 0 * r ^ 3 *
            ordinaryHypergeometric (((0 : ℝ) + 3) / 2) (((0 : ℝ) + 2) / 2) ((0 : ℝ) + 1)
              (1 - r ^ 2) *
            (∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u (r • ζ.1)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) +
          (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) r,
            tAlphaOp 0 u x * (tAlphaFundSol 3 0 x - tAlphaFundProfile 3 0 (r ^ 2)) *
              (1 - ‖x‖ ^ 2) ^ (-(0 : ℝ) - 1)) +
          ((3 : ℝ) - 2 - 0) * 0 * tAlphaFundProfile 3 0 (r ^ 2) *
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) r, u x * (1 - ‖x‖ ^ 2) ^ (-(0 : ℝ) - 1) := by
  dsimp only
  let X := EuclideanSpace ℝ (Fin 3)
  let u : X → ℝ := fun _ ↦ 1
  have hTu : tAlphaOp 0 u = fun _ ↦ 0 := by ext x; simp [u]
  refine ⟨contDiffOn_const, ?_⟩
  rw [hTu]
  simp only [zero_mul, mul_zero, integral_zero, add_zero, integral_const, smul_eq_mul, mul_one]
  have hd : tAlphaGreenConst 3 0 < 0 := tAlphaGreenConst_neg (by decide) (by norm_num)
  have hF : 0 < ordinaryHypergeometric (((0 : ℝ) + 3) / 2) (((0 : ℝ) + 2) / 2) ((0 : ℝ) + 1)
      (1 - (1 / 2 : ℝ) ^ 2) :=
    zero_lt_one.trans_le (one_le_ordinaryHypergeometric_of_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
  have hω : 0 < (volume : Measure X).toSphere.real univ := by
    rw [toSphere_real_univ_eq_roundSphereVolume (n := 3) (by decide)]
    exact TauCeti.roundSphereVolume_pos 2
  have hneg : tAlphaGreenConst 3 0 * (1 / 2 : ℝ) ^ 3 *
      ordinaryHypergeometric (((0 : ℝ) + 3) / 2) (((0 : ℝ) + 2) / 2) ((0 : ℝ) + 1)
        (1 - (1 / 2 : ℝ) ^ 2) *
      (volume : Measure X).toSphere.real univ < 0 :=
    mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hd (by norm_num)) hF) hω
  linarith

end ErrataCounterexamples

end Papers.arxiv_2410_01271
