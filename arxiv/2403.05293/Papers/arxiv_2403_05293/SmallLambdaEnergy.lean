module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Papazov, Scott Pesme, Nicolas
   Flammarion, "Leveraging Continuous Time to Understand Momentum When Training Diagonal Linear
   Networks", arXiv:2403.05293 (v1), https://arxiv.org/abs/2403.05293v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05293.GFAndODE

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strict Kinetic Energy Comparison and $\theta_0 \neq 0$ Counterexample for DLN-MGF

This module proves:
- `isDLNMGFSolution_integral_abs_deriv_sq_sub_lt`: along any continuous-time DLN-MGF solution with
  $\lambda > 0$ and $\mathcal{L}(\theta_0) > 0$,
  $\int_0^\infty |\dot{u}_i(s)^2 - \dot{v}_i(s)^2|\,ds < \mathcal{L}(\theta_0)$ strictly.
- `not_small_lambda_of_nonzero_init`: explicit globally bounded overparametrised ($d = 2 > n = 1$)
  counterexample to Proposition 3 when $\theta_0 \neq 0$, satisfying all
  standing assumptions including Assumption 1 (global boundedness on $[0, \infty)$) and
  $\lambda = 1 \le 2 = \frac{n}{\|y\|_2^2} \min_i \Delta_{0,i}$, yet hitting $\Delta_{t,0} = 0$
  on $[0, 1 / 6]$.
-/

public section

namespace Papers.arxiv_2403_05293

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

section Helpers

private lemma differentiable_of_contDiff_two_sle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) := by
  have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) f := hf
  have hsucc := (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp h2
  exact ⟨hsucc.1, (contDiff_one_iff_deriv.mp hsucc.2.2).1⟩

private lemma deriv_ofLp_eq_sle {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Differentiable ℝ f) (i : Fin d) (t : ℝ) :
    deriv (fun s ↦ (f s).ofLp i) t = (deriv f t).ofLp i :=
  (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hf t).hasDerivAt) :
    HasDerivAt (fun s ↦ (f s).ofLp i) ((deriv f t).ofLp i) t).deriv

private lemma continuous_grad_dln_sle {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun s ↦ gradLeastSquaresLoss X y (predictor (u s) (v s))) := by
  have hg : ContDiff ℝ 1 (gradLeastSquaresLoss X y) := by
    rw [show gradLeastSquaresLoss X y =
        fun θ ↦ (1 / (n : ℝ)) • ∑ i, (⟪X i, θ⟫_ℝ - y i) • X i from
      funext fun θ ↦ gradLeastSquaresLoss_def X y θ]
    exact ContDiff.const_smul _ (ContDiff.sum fun i _ ↦
      ((innerSL ℝ (X i)).contDiff.sub contDiff_const).smul contDiff_const)
  have hp : Continuous (fun s ↦ predictor (u s) (v s)) := by
    rw [continuous_iff_continuousAt]
    intro s
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.continuousAt.comp
      (tendsto_pi_nhds.mpr fun i ↦ ?_)
    have hmul : Continuous fun r ↦ (u r).ofLp i * (v r).ofLp i :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv)
    simpa [predictor_ofLp] using (hmul.continuousAt (x := s)).tendsto
  exact hg.continuous.comp hp

private lemma isDLNMGFSolution_symm {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) : IsDLNMGFSolution X y lam v u := by
  rw [isDLNMGFSolution_iff_coord] at h ⊢
  refine ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, fun t ht i ↦ ?_⟩
  have hp : predictor (v t) (u t) = predictor (u t) (v t) := by
    ext j; rw [predictor_ofLp, predictor_ofLp, mul_comm]
  rw [hp]
  exact ⟨(h.2.2.2.2 t ht i).2, (h.2.2.2.2 t ht i).1⟩

private lemma dlngf_deriv_ne_zero_contra {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) (i : Fin d)
    (hprod : ∀ s ≥ (0 : ℝ), (deriv u s).ofLp i = 0 ∨ (deriv v s).ofLp i = 0)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hne : (deriv u t₀).ofLp i ≠ 0) : False := by
  rcases differentiable_of_contDiff_two_sle h.contDiff_u with ⟨hu1, hu2⟩
  rcases differentiable_of_contDiff_two_sle h.contDiff_v with ⟨hv1, _⟩
  have hdu0 : deriv u 0 = 0 := ((isDLNMGFSolution_def X y lam u v).mp h).2.1
  have hcoord := (isDLNMGFSolution_iff_coord X y lam u v).mp h
  let du : ℝ → ℝ := fun s ↦ (deriv u s).ofLp i
  let dv : ℝ → ℝ := fun s ↦ (deriv v s).ofLp i
  have hdu_c : Continuous du := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu2.continuous
  let S : Set ℝ := Icc 0 t₀ ∩ {s : ℝ | du s = 0}
  have hS_bdd : BddAbove S := bddAbove_Icc.mono inter_subset_left
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht₀.le⟩, by simp [du, hdu0]⟩
  have hS_cl : IsClosed S := isClosed_Icc.inter (isClosed_eq hdu_c continuous_const)
  let a : ℝ := sSup S
  have ha_mem : a ∈ S := hS_cl.csSup_mem ⟨0, hS0⟩ hS_bdd
  have ha0 : 0 ≤ a := ha_mem.1.1
  have hda : du a = 0 := ha_mem.2
  have ha_lt : a < t₀ := lt_of_le_of_ne ha_mem.1.2 fun hEq ↦ hne (hEq ▸ hda)
  have hdu_ne : ∀ s ∈ Ioo a t₀, du s ≠ 0 := fun s hs h0 ↦
    not_lt_of_ge (le_csSup hS_bdd ⟨⟨ha0.trans hs.1.le, hs.2.le⟩, h0⟩) hs.1
  have hdv_zero : ∀ s ∈ Ioo a t₀, dv s = 0 := fun s hs ↦
    (hprod s (ha0.trans hs.1.le)).resolve_left (hdu_ne s hs)
  have hg_cont : Continuous fun s ↦
      (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (continuous_grad_dln_sle h.contDiff_u.continuous h.contDiff_v.continuous)
  have hg_zero : ∀ s ∈ Ioo a t₀,
      (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i = 0 := fun s hs ↦ by
    by_contra hgne
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp
      (isOpen_Ioo.inter (hg_cont.isOpen_preimage _ isOpen_ne)) s ⟨hs, hgne⟩
    have hvan : ∀ r ∈ Metric.ball s δ, (u r).ofLp i = 0 := fun r hr ↦ by
      have hr_mem := hδ hr
      have hv_ev : (fun x ↦ (deriv v x).ofLp i) =ᶠ[𝓝 r] 0 :=
        Filter.eventually_of_mem (Ioo_mem_nhds hr_mem.1.1 hr_mem.1.2) fun x hx ↦
          hdv_zero x hx
      have hdv_eq : deriv (fun x ↦ (v x).ofLp i) = fun x ↦ (deriv v x).ofLp i :=
        funext fun x ↦ deriv_ofLp_eq_sle hv1 i x
      have hddv_r : deriv (deriv (fun x ↦ (v x).ofLp i)) r = 0 := by
        rw [hdv_eq]; simpa using hv_ev.deriv_eq
      have hode_v := (hcoord.2.2.2.2 r (ha0.trans hr_mem.1.1.le) i).2
      rw [hddv_r, hdv_eq] at hode_v
      change lam * 0 + dv r +
          (gradLeastSquaresLoss X y (predictor (u r) (v r))).ofLp i * (u r).ofLp i = 0 at hode_v
      rw [hdv_zero r hr_mem.1, mul_zero, zero_add, zero_add] at hode_v
      exact (mul_eq_zero.mp hode_v).resolve_left hr_mem.2
    let r₁ := s - δ / 2
    let r₂ := s + δ / 2
    have hr12 : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
    have hu_r1 : (u r₁).ofLp i = 0 := hvan r₁ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp [r₁]; constructor <;> linarith)
    have hu_r2 : (u r₂).ofLp i = 0 := hvan r₂ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp [r₂]; constructor <;> linarith)
    obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_zero hr12
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp h.contDiff_u.continuous).continuousOn
      (hu_r1.trans hu_r2.symm)
    have hc_ball : c ∈ Metric.ball s δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp [r₁, r₂] at hc; constructor <;> linarith [hc.1, hc.2]
    change deriv (fun x ↦ (u x).ofLp i) c = 0 at hderiv_c
    rw [deriv_ofLp_eq_sle hu1 i c] at hderiv_c
    exact hdu_ne c (hδ hc_ball).1 hderiv_c
  let q : ℝ → ℝ := fun s ↦ Real.exp (s / lam) * du s
  have hq_cont : ContinuousOn q (Icc a t₀) :=
    ((Real.continuous_exp.comp (continuous_id.div_const lam)).mul hdu_c).continuousOn
  have hq_deriv : ∀ s ∈ Ioo a t₀, HasDerivAt q 0 s := fun s hs ↦ by
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (r / lam))
        (Real.exp (s / lam) * (1 / lam)) s := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id' s).div_const lam).exp
    have hd : HasDerivAt du ((deriv (deriv u) s).ofLp i) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s (hu2 s).hasDerivAt
    have hdu_eq : deriv (fun x ↦ (u x).ofLp i) s = du s := deriv_ofLp_eq_sle hu1 i s
    have hddu_eq : deriv (deriv (fun x ↦ (u x).ofLp i)) s = (deriv (deriv u) s).ofLp i := by
      rw [show deriv (fun x ↦ (u x).ofLp i) = fun x ↦ (deriv u x).ofLp i from
        funext fun x ↦ deriv_ofLp_eq_sle hu1 i x]
      exact deriv_ofLp_eq_sle hu2 i s
    have hode_u := (hcoord.2.2.2.2 s (ha0.trans hs.1.le) i).1
    rw [hdu_eq, hddu_eq, hg_zero s hs, zero_mul, add_zero] at hode_u
    refine (he.mul hd).congr_deriv ?_
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hcalc : (Real.exp (s / lam) * (1 / lam)) * du s +
        Real.exp (s / lam) * (deriv (deriv u) s).ofLp i =
        Real.exp (s / lam) * ((lam * (deriv (deriv u) s).ofLp i + du s) / lam) := by
      field_simp [hlam_ne]; ring
    rw [hcalc, show lam * (deriv (deriv u) s).ofLp i + du s = 0 by linarith [hode_u],
      zero_div, mul_zero]
  obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope q (fun _ ↦ 0) ha_lt hq_cont hq_deriv
  have hqa0 : q a = 0 := by simp [q, hda]
  have hqt0 : q t₀ = 0 := by
    have hsub := div_eq_zero_iff.mp hslope.symm |>.resolve_right (sub_ne_zero.mpr ha_lt.ne')
    linarith
  exact hne ((mul_eq_zero.mp hqt0).resolve_left (Real.exp_ne_zero _))

end Helpers

/-- Along any `IsDLNMGFSolution` with $\lambda > 0$ and $\mathcal{L}(\theta_0) > 0$,
$\int_0^\infty |\dot{u}_i(s)^2 - \dot{v}_i(s)^2|\,ds < \mathcal{L}(\theta_0)$ strictly. -/
theorem isDLNMGFSolution_integral_abs_deriv_sq_sub_lt {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} (h : IsDLNMGFSolution X y lam u v)
    (hE₀ : 0 < leastSquaresLoss X y (predictor (u 0) (v 0))) (i : Fin d) :
    IntegrableOn (fun s ↦ |(deriv u s).ofLp i ^ 2 - (deriv v s).ofLp i ^ 2|) (Ici 0) volume ∧
      ∫ s in Ici (0 : ℝ), |(deriv u s).ofLp i ^ 2 - (deriv v s).ofLp i ^ 2| <
        leastSquaresLoss X y (predictor (u 0) (v 0)) := by
  rcases differentiable_of_contDiff_two_sle h.contDiff_u with ⟨_, hu2⟩
  rcases differentiable_of_contDiff_two_sle h.contDiff_v with ⟨_, hv2⟩
  have hdu0_eq : deriv u 0 = 0 := ((isDLNMGFSolution_def X y lam u v).mp h).2.1
  have hdv0_eq : deriv v 0 = 0 := ((isDLNMGFSolution_def X y lam u v).mp h).2.2
  let φ : ℝ → ℝ := fun s ↦ |(deriv u s).ofLp i ^ 2 - (deriv v s).ofLp i ^ 2|
  let ψ : ℝ → ℝ := fun s ↦ ‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2
  obtain ⟨hψ_int, hψ_le⟩ := isDLNMGFSolution_integrableOn_norm_deriv_sq hlam.le h
  have hφ_cont : Continuous φ :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu2.continuous).pow 2 |>.sub
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv2.continuous).pow 2)).abs
  have hψ_cont : Continuous ψ := (hu2.continuous.norm.pow 2).add (hv2.continuous.norm.pow 2)
  have hof_le : ∀ x : EuclideanSpace ℝ (Fin d), x.ofLp i ^ 2 ≤ ‖x‖ ^ 2 := fun x ↦ by
    have h1 : |x.ofLp i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hφ_le : ∀ s, φ s ≤ ψ s := fun s ↦ (abs_sub _ _).trans (by
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    exact add_le_add (hof_le _) (hof_le _))
  have hφ_int : IntegrableOn φ (Ici 0) volume :=
    hψ_int.mono' hφ_cont.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hφ_le s)
  refine ⟨hφ_int, lt_of_not_ge fun hge ↦ ?_⟩
  have hmono : ∫ s in Ici (0 : ℝ), φ s ≤ ∫ s in Ici (0 : ℝ), ψ s :=
    setIntegral_mono hφ_int hψ_int hφ_le
  have hdiff_zero_int : ∫ s in Ici (0 : ℝ), (ψ s - φ s) = 0 := by
    rw [integral_sub hψ_int hφ_int]; linarith
  have hdiff_eq : ∀ s ≥ (0 : ℝ), ψ s - φ s = 0 := fun s hs ↦ by
    by_contra hne
    have hpos : 0 < ψ s - φ s := lt_of_le_of_ne (sub_nonneg.mpr (hφ_le s)) (Ne.symm hne)
    obtain ⟨ε, hε_pos, hε⟩ := Metric.continuousAt_iff.mp (hψ_cont.sub hφ_cont).continuousAt
      ((ψ s - φ s) / 2) (by positivity)
    have hsub : Icc s (s + ε / 2) ⊆ Ici (0 : ℝ) := fun r hr ↦ hs.trans hr.1
    have hge_c : ∫ _ in Icc s (s + ε / 2), (ψ s - φ s) / 2 ≤
        ∫ r in Icc s (s + ε / 2), (ψ r - φ r) :=
      setIntegral_mono_on continuousOn_const.integrableOn_Icc
        ((hψ_int.sub hφ_int).mono_set hsub) measurableSet_Icc fun r hr ↦ by
          have hr_b : dist r s < ε := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]; linarith [hr.2]
          have h1 := (abs_lt.mp (hε hr_b)).1
          dsimp only [Pi.sub_apply] at h1
          linarith
    have hc_val : ∫ _ in Icc s (s + ε / 2), (ψ s - φ s) / 2 =
        (ε / 2) * ((ψ s - φ s) / 2) := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    have hle_tot : ∫ r in Icc s (s + ε / 2), (ψ r - φ r) ≤
        ∫ r in Ici (0 : ℝ), (ψ r - φ r) :=
      setIntegral_mono_set (hψ_int.sub hφ_int)
        (Eventually.of_forall fun r ↦ sub_nonneg.mpr (hφ_le r))
        (Eventually.of_forall fun _ hr ↦ hsub hr)
    have hc_pos : 0 < (ε / 2) * ((ψ s - φ s) / 2) := mul_pos (by positivity) (by positivity)
    linarith
  have hprod : ∀ s ≥ (0 : ℝ), (deriv u s).ofLp i = 0 ∨ (deriv v s).ofLp i = 0 := fun s hs ↦ by
    have h0 := hdiff_eq s hs
    have hsum_le : (deriv u s).ofLp i ^ 2 + (deriv v s).ofLp i ^ 2 ≤ ψ s :=
      add_le_add (hof_le _) (hof_le _)
    have hφ_le_sum : φ s ≤ (deriv u s).ofLp i ^ 2 + (deriv v s).ofLp i ^ 2 := by
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    have heq_sq : φ s ^ 2 = ((deriv u s).ofLp i ^ 2 + (deriv v s).ofLp i ^ 2) ^ 2 := by
      rw [show φ s = (deriv u s).ofLp i ^ 2 + (deriv v s).ofLp i ^ 2 by linarith]
    have hmul0 : ((deriv u s).ofLp i * (deriv v s).ofLp i) ^ 2 = 0 := by
      dsimp only [φ] at heq_sq; rw [sq_abs] at heq_sq; linarith
    exact mul_eq_zero.mp (sq_eq_zero_iff.mp hmul0)
  have hψ_nz : ∃ t₀ ≥ (0 : ℝ), ψ t₀ ≠ 0 := by
    by_contra! hzero
    have hz : ∫ s in Ici (0 : ℝ), ψ s = 0 := by
      simpa using setIntegral_congr_fun measurableSet_Ici fun s hs ↦ hzero s hs
    linarith
  obtain ⟨t₀, ht₀, hψt₀⟩ := hψ_nz
  have hφt₀ : φ t₀ ≠ 0 := fun h0 ↦ hψt₀ (by linarith [hdiff_eq t₀ ht₀])
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀ fun hEq ↦ by
    subst hEq; simp [φ, hdu0_eq, hdv0_eq] at hφt₀
  by_cases hdu0 : (deriv u t₀).ofLp i = 0
  · have hdv_ne : (deriv v t₀).ofLp i ≠ 0 := fun hdv0 ↦ by simp [φ, hdu0, hdv0] at hφt₀
    exact dlngf_deriv_ne_zero_contra hlam (isDLNMGFSolution_symm h) i
      (fun s hs ↦ (hprod s hs).symm) ht₀_pos hdv_ne
  · exact dlngf_deriv_ne_zero_contra hlam h i hprod ht₀_pos hdu0

/-! ### 2. Globally Bounded Counterexample to Proposition 3 -/

section NonzeroInitCounterexample

private lemma ofLp_sq_le_norm_sq_sle {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    x.ofLp i ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.single_le_sum (f := fun j ↦ ‖x.ofLp j‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i) |>.trans_eq' ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma hasDerivAt_exp_half_mul_sle {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (s / 2) * f s)
        (Real.exp (t / 2) * (deriv f t + (1 / 2 : ℝ) * f t)) t ∧
      HasDerivAt (deriv fun s ↦ Real.exp (s / 2) * f s)
        (Real.exp (t / 2) * (deriv (deriv f) t + deriv f t + (1 / 4 : ℝ) * f t)) t := by
  rcases differentiable_of_contDiff_two_sle hf with ⟨hf1, hf2⟩
  have h1 : ∀ s, HasDerivAt (fun r ↦ Real.exp (r / 2) * f r)
      (Real.exp (s / 2) * (deriv f s + (1 / 2 : ℝ) * f s)) s := fun s ↦ by
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (r / 2)) (Real.exp (s / 2) * (1 / 2)) s := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id' s).div_const 2).exp
    exact (he.mul (hf1 s).hasDerivAt).congr_deriv (by ring)
  refine ⟨h1 t, ?_⟩
  rw [show deriv (fun s ↦ Real.exp (s / 2) * f s) =
      fun s ↦ Real.exp (s / 2) * (deriv f s + (1 / 2 : ℝ) * f s) from
    funext fun s ↦ (h1 s).deriv]
  have he : HasDerivAt (fun r : ℝ ↦ Real.exp (r / 2)) (Real.exp (t / 2) * (1 / 2)) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' t).div_const 2).exp
  have hlin : HasDerivAt (fun s ↦ deriv f s + (1 / 2 : ℝ) * f s)
      (deriv (deriv f) t + (1 / 2 : ℝ) * deriv f t) t :=
    (hf2 t).hasDerivAt.add ((hf1 t).hasDerivAt.const_mul (1 / 2 : ℝ))
  exact (he.mul hlin).congr_deriv (by ring)

private lemma const_and_deriv_zero_of_ode {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hf'0 : deriv f 0 = 0)
    (hode : ∀ t ≥ (0 : ℝ), deriv (deriv f) t + deriv f t = 0) :
    ∀ t ≥ (0 : ℝ), f t = f 0 ∧ deriv f t = 0 := by
  rcases differentiable_of_contDiff_two_sle hf with ⟨hf1, hf2⟩
  let g : ℝ → ℝ := fun s ↦ Real.exp s * deriv f s
  have hdg : ∀ s ≥ (0 : ℝ), HasDerivAt g 0 s := fun s hs ↦
    ((Real.hasDerivAt_exp s).mul (hf2 s).hasDerivAt).congr_deriv (by
      have := hode s hs; linear_combination Real.exp s * this)
  have hdf0 : ∀ t ≥ (0 : ℝ), deriv f t = 0 := fun t ht ↦ by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hdg s (by rw [uIcc_of_le ht] at hs; exact hs.1))
      (by simp : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 t)
    simp only [intervalIntegral.integral_zero, g, Real.exp_zero, one_mul, hf'0, sub_zero] at hint
    exact (mul_eq_zero.mp hint.symm).resolve_left (Real.exp_ne_zero t)
  intro t ht
  refine ⟨?_, hdf0 t ht⟩
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ by
      rw [uIcc_of_le ht] at hs
      simpa [hdf0 s hs.1] using (hf1 s).hasDerivAt)
    (by simp : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 t)
  simp only [intervalIntegral.integral_zero] at hint
  linarith

private lemma nonzero_init_witness_bdd
    {u v : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu0 : u 0 = !₂[(801 : ℝ) / 40, 2]) (hv0 : v 0 = !₂[(799 : ℝ) / 40, 0])
    (hsol : IsDLNMGFSolution (fun _ : Fin 1 ↦ !₂[(1 : ℝ), 0]) (fun _ : Fin 1 ↦ (1 : ℝ)) 1 u v) :
    (∀ t ≥ (0 : ℝ), (u t).ofLp 1 = 2 ∧ (deriv u t).ofLp 1 = 0 ∧
      (v t).ofLp 1 = 0 ∧ (deriv v t).ofLp 1 = 0) ∧
    (∀ t ≥ (0 : ℝ), |(u t).ofLp 0 * (v t).ofLp 0 - 1| ≤ 399) ∧
    (∃ R : ℝ, ∀ t ≥ (0 : ℝ), ‖u t‖ ≤ R ∧ ‖v t‖ ≤ R) ∧
    (∀ t ∈ Icc (0 : ℝ) (1 / 6),
      53066 ≤ (1 / 2 : ℝ) * ((u t).ofLp 0 * (v t).ofLp 0 - 1) ^ 2 +
        (1 / 4 : ℝ) * deriv (fun s ↦ (wPlus (u s) (v s)).ofLp 0) t ^ 2 +
        (1 / 4 : ℝ) * deriv (fun s ↦ (wMinus (u s) (v s)).ofLp 0) t ^ 2) := by
  let X : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(1 : ℝ), 0]
  let y : Fin 1 → ℝ := fun _ ↦ 1
  let r : ℝ → ℝ := fun t ↦ (u t).ofLp 0 * (v t).ofLp 0 - 1
  have hr_inner : ∀ t, ⟪X 0, predictor (u t) (v t)⟫_ℝ - y 0 = r t := fun t ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [X, y, r, predictor_ofLp]
  have hL_eq : ∀ t, leastSquaresLoss X y (predictor (u t) (v t)) = (1 / 2 : ℝ) * r t ^ 2 :=
    fun t ↦ by
      simp only [leastSquaresLoss_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Nat.cast_one, mul_one]
      rw [← neg_sub (⟪X 0, predictor (u t) (v t)⟫_ℝ), neg_sq, hr_inner t]
  have hg_eq1 : ∀ t,
      (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp 1 = 0 := fun t ↦ by
    simp [gradLeastSquaresLoss_ofLp, X]
  have hr0 : r 0 = 638399 / 1600 := by
    simp [r, hu0, hv0]; norm_num
  have hL0_lb : (79600 : ℝ) ≤ leastSquaresLoss X y (predictor (u 0) (v 0)) := by
    rw [hL_eq 0, hr0]; norm_num
  have hL0_ub : leastSquaresLoss X y (predictor (u 0) (v 0)) ≤ 79601 := by
    rw [hL_eq 0, hr0]; norm_num
  rcases differentiable_of_contDiff_two_sle hsol.contDiff_u with ⟨hu1, hu2⟩
  rcases differentiable_of_contDiff_two_sle hsol.contDiff_v with ⟨hv1, hv2⟩
  have hcoord := (isDLNMGFSolution_iff_coord X y 1 u v).mp hsol
  have hu1_const : ∀ t ≥ (0 : ℝ), (u t).ofLp 1 = 2 ∧ (deriv u t).ofLp 1 = 0 := by
    have hode : ∀ t ≥ (0 : ℝ), deriv (deriv (fun s ↦ (u s).ofLp 1)) t +
        deriv (fun s ↦ (u s).ofLp 1) t = 0 := fun t ht ↦ by
      have h1 := (hcoord.2.2.2.2 t ht 1).1
      rw [one_mul, hg_eq1 t, zero_mul, add_zero] at h1
      exact h1
    intro t ht
    have hc := const_and_deriv_zero_of_ode ((contDiff_euclidean.mp hsol.contDiff_u) 1)
      (hcoord.2.2.1 1) hode t ht
    refine ⟨?_, ?_⟩
    · rw [hc.1, hu0]; simp
    · rw [← deriv_ofLp_eq_sle hu1 1 t]; exact hc.2
  have hv1_const : ∀ t ≥ (0 : ℝ), (v t).ofLp 1 = 0 ∧ (deriv v t).ofLp 1 = 0 := by
    have hode : ∀ t ≥ (0 : ℝ), deriv (deriv (fun s ↦ (v s).ofLp 1)) t +
        deriv (fun s ↦ (v s).ofLp 1) t = 0 := fun t ht ↦ by
      have h1 := (hcoord.2.2.2.2 t ht 1).2
      rw [one_mul, hg_eq1 t, zero_mul, add_zero] at h1
      exact h1
    intro t ht
    have hc := const_and_deriv_zero_of_ode ((contDiff_euclidean.mp hsol.contDiff_v) 1)
      (hcoord.2.2.2.1 1) hode t ht
    refine ⟨?_, ?_⟩
    · rw [hc.1, hv0]; simp
    · rw [← deriv_ofLp_eq_sle hv1 1 t]; exact hc.2
  have hen_id : ∀ t ≥ (0 : ℝ),
      (1 / 2 : ℝ) * r t ^ 2 + (1 / 2 : ℝ) * (‖deriv u t‖ ^ 2 + ‖deriv v t‖ ^ 2) +
        ∫ s in (0 : ℝ)..t, (‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2) =
        leastSquaresLoss X y (predictor (u 0) (v 0)) := fun t ht ↦ by
    have hid := isDLNMGFSolution_energy_add_integral_eq hsol ht
    rw [hL_eq] at hid
    simpa [one_div, one_mul] using hid
  have hr_bd : ∀ t ≥ (0 : ℝ), |r t| ≤ 399 := fun t ht ↦ by
    have hid := hen_id t ht
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2) :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ by positivity
    have hsq : r t ^ 2 ≤ 399 ^ 2 := by
      have hr0_le : leastSquaresLoss X y (predictor (u 0) (v 0)) ≤ (1 / 2 : ℝ) * 399 ^ 2 := by
        rw [hL_eq 0, hr0]; norm_num
      nlinarith [sq_nonneg ‖deriv u t‖, sq_nonneg ‖deriv v t‖]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))
  have hnorm_cont : Continuous (fun s ↦ ‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2) :=
    (hu2.continuous.norm.pow 2).add (hv2.continuous.norm.pow 2)
  have hbdd : ∃ R : ℝ, ∀ t ≥ (0 : ℝ), ‖u t‖ ≤ R ∧ ‖v t‖ ≤ R := by
    refine ⟨401, fun t ht ↦ ?_⟩
    have hid := isDLNMGFSolution_sq_sub_sq_eq one_pos hsol 0 ht
    have hdu0_cont : Continuous (fun s ↦
        ((deriv u s).ofLp 0 ^ 2 - (deriv v s).ofLp 0 ^ 2) *
          (1 - Real.exp (-(t - s) / 1))) := by
      have hdu := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hu2.continuous).pow 2
      have hdv := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv2.continuous).pow 2
      exact (hdu.sub hdv).mul (continuous_const.sub (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).neg).div_const 1)))
    have hint_le : |∫ s in (0 : ℝ)..t,
        ((deriv u s).ofLp 0 ^ 2 - (deriv v s).ofLp 0 ^ 2) * (1 - Real.exp (-(t - s) / 1))| ≤
        ∫ s in (0 : ℝ)..t, (‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2) := by
      refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
      refine intervalIntegral.integral_mono_on ht (hdu0_cont.abs.intervalIntegrable 0 t)
        (hnorm_cont.intervalIntegrable 0 t) fun s hs ↦ ?_
      have hexp_le : Real.exp (-(t - s) / 1) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [hs.2])
      have hker_nn : 0 ≤ 1 - Real.exp (-(t - s) / 1) := by linarith
      have hker_le : 1 - Real.exp (-(t - s) / 1) ≤ 1 := by
        linarith [Real.exp_pos (-(t - s) / 1)]
      rw [abs_mul, abs_of_nonneg hker_nn]
      have hdiff : |(deriv u s).ofLp 0 ^ 2 - (deriv v s).ofLp 0 ^ 2| ≤
          ‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2 := by
        have h1 := ofLp_sq_le_norm_sq_sle (deriv u s) 0
        have h2 := ofLp_sq_le_norm_sq_sle (deriv v s) 0
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg ((deriv u s).ofLp 0), sq_nonneg ((deriv v s).ofLp 0)]
      exact (mul_le_mul_of_nonneg_left hker_le (abs_nonneg _)).trans
        ((mul_one _).le.trans hdiff)
    have hint_E : ∫ s in (0 : ℝ)..t, (‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2) ≤ 79601 := by
      have := hen_id t ht
      nlinarith [sq_nonneg (r t), sq_nonneg ‖deriv u t‖, sq_nonneg ‖deriv v t‖, hL0_ub]
    have hbal0_0 : (u 0).ofLp 0 ^ 2 - (v 0).ofLp 0 ^ 2 = 2 := by
      rw [hu0, hv0]; simp; norm_num
    have hdiff_bd : |(u t).ofLp 0 ^ 2 - (v t).ofLp 0 ^ 2| ≤ 159204 := by
      rw [hid, hbal0_0, mul_one]
      have htri := abs_add_le (2 : ℝ) (2 * ∫ s in (0 : ℝ)..t,
        ((deriv u s).ofLp 0 ^ 2 - (deriv v s).ofLp 0 ^ 2) * (1 - Real.exp (-(t - s) / 1)))
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith
    have hprod_bd : |(u t).ofLp 0 * (v t).ofLp 0| ≤ 400 := by
      have hrt := hr_bd t ht
      have htri := abs_add_le ((u t).ofLp 0 * (v t).ofLp 0 - 1) 1
      simp only [sub_add_cancel, abs_one] at htri
      linarith
    have hsum_sq : ((u t).ofLp 0 ^ 2 + (v t).ofLp 0 ^ 2) ^ 2 ≤ 160000 ^ 2 := by
      have hid2 : ((u t).ofLp 0 ^ 2 + (v t).ofLp 0 ^ 2) ^ 2 =
          ((u t).ofLp 0 ^ 2 - (v t).ofLp 0 ^ 2) ^ 2 + 4 * ((u t).ofLp 0 * (v t).ofLp 0) ^ 2 := by
        ring
      have h1 : ((u t).ofLp 0 ^ 2 - (v t).ofLp 0 ^ 2) ^ 2 ≤ 159204 ^ 2 := by
        rw [← sq_abs ((u t).ofLp 0 ^ 2 - (v t).ofLp 0 ^ 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff_bd 2
      have h2 : ((u t).ofLp 0 * (v t).ofLp 0) ^ 2 ≤ 400 ^ 2 := by
        rw [← sq_abs ((u t).ofLp 0 * (v t).ofLp 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) hprod_bd 2
      nlinarith
    have hsum_le : (u t).ofLp 0 ^ 2 + (v t).ofLp 0 ^ 2 ≤ 160000 :=
      (abs_le_of_sq_le_sq' hsum_sq (by norm_num)).2
    have hu_nsq : ‖u t‖ ^ 2 ≤ 401 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, (hu1_const t ht).1]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ((v t).ofLp 0)]
    have hv_nsq : ‖v t‖ ^ 2 ≤ 401 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, (hv1_const t ht).1]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ((u t).ofLp 0)]
    exact ⟨(abs_le_of_sq_le_sq' hu_nsq (by norm_num)).2,
      (abs_le_of_sq_le_sq' hv_nsq (by norm_num)).2⟩
  refine ⟨fun t ht ↦ ⟨(hu1_const t ht).1, (hu1_const t ht).2,
      (hv1_const t ht).1, (hv1_const t ht).2⟩, hr_bd, hbdd, fun t ht ↦ ?_⟩
  have hid := hen_id t ht.1
  have hkin_ub : ∀ s ≥ (0 : ℝ), ‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2 ≤
      2 * leastSquaresLoss X y (predictor (u 0) (v 0)) := fun s hs ↦ by
    have hs_id := hen_id s hs
    have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..s, (‖deriv u τ‖ ^ 2 + ‖deriv v τ‖ ^ 2) :=
      intervalIntegral.integral_nonneg hs fun _ _ ↦ by positivity
    nlinarith [sq_nonneg (r s)]
  have hint_ub : ∫ s in (0 : ℝ)..t, (‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2) ≤
      (1 / 3 : ℝ) * leastSquaresLoss X y (predictor (u 0) (v 0)) := by
    have h1 : ∫ s in (0 : ℝ)..t, (‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2) ≤
        ∫ _ in (0 : ℝ)..t, (2 * leastSquaresLoss X y (predictor (u 0) (v 0))) :=
      intervalIntegral.integral_mono_on ht.1 (hnorm_cont.intervalIntegrable 0 t)
        intervalIntegrable_const fun s hs ↦ hkin_ub s hs.1
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    have ht_le : t ≤ 1 / 6 := ht.2
    have hL0_nn : 0 ≤ leastSquaresLoss X y (predictor (u 0) (v 0)) := by linarith [hL0_lb]
    nlinarith
  have hdwP_eq : deriv (fun s ↦ (wPlus (u s) (v s)).ofLp 0) t =
      (deriv u t).ofLp 0 + (deriv v t).ofLp 0 := by
    have hu0d := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
      (hu1 t).hasDerivAt
    have hv0d := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
      (hv1 t).hasDerivAt
    exact ((hu0d.add hv0d).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [wPlus_ofLp])).deriv
  have hdwM_eq : deriv (fun s ↦ (wMinus (u s) (v s)).ofLp 0) t =
      (deriv u t).ofLp 0 - (deriv v t).ofLp 0 := by
    have hu0d := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
      (hu1 t).hasDerivAt
    have hv0d := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
      (hv1 t).hasDerivAt
    exact ((hu0d.sub hv0d).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [wMinus_ofLp])).deriv
  have hkin_eq : ‖deriv u t‖ ^ 2 + ‖deriv v t‖ ^ 2 =
      (1 / 2 : ℝ) * (deriv (fun s ↦ (wPlus (u s) (v s)).ofLp 0) t ^ 2 +
        deriv (fun s ↦ (wMinus (u s) (v s)).ofLp 0) t ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      (hu1_const t ht.1).2, (hv1_const t ht.1).2, hdwP_eq, hdwM_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  linarith [hL0_lb]

private lemma nonzero_init_witness_wM_bd
    {u v : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu0 : u 0 = !₂[(801 : ℝ) / 40, 2]) (hv0 : v 0 = !₂[(799 : ℝ) / 40, 0])
    (hsol : IsDLNMGFSolution (fun _ : Fin 1 ↦ !₂[(1 : ℝ), 0]) (fun _ : Fin 1 ↦ (1 : ℝ)) 1 u v)
    (hr_bd : ∀ t ≥ (0 : ℝ), |(u t).ofLp 0 * (v t).ofLp 0 - 1| ≤ 399) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 6),
      |(wMinus (u t) (v t)).ofLp 0| ≤ 2 ∧
        |deriv (fun s ↦ (wMinus (u s) (v s)).ofLp 0) t| ≤ 31 := by
  let X : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(1 : ℝ), 0]
  let y : Fin 1 → ℝ := fun _ ↦ 1
  let r : ℝ → ℝ := fun t ↦ (u t).ofLp 0 * (v t).ofLp 0 - 1
  have hg_eq0 : ∀ t,
      (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp 0 = r t := fun t ↦ by
    simp [gradLeastSquaresLoss_ofLp, PiLp.inner_apply, Fin.sum_univ_two, predictor_ofLp, X, y, r]
  let wM : ℝ → ℝ := fun t ↦ (wMinus (u t) (v t)).ofLp 0
  let zM : ℝ → ℝ := fun t ↦ Real.exp (t / 2) * wM t
  have hwM_c2 : ContDiff ℝ 2 wM := (contDiff_euclidean.mp hsol.contDiff_wMinus) 0
  have hzM_d : ∀ t,
      HasDerivAt zM (Real.exp (t / 2) * (deriv wM t + (1 / 2 : ℝ) * wM t)) t ∧
      HasDerivAt (deriv zM)
        (Real.exp (t / 2) * (deriv (deriv wM) t + deriv wM t + (1 / 4 : ℝ) * wM t)) t :=
    fun t ↦ hasDerivAt_exp_half_mul_sle hwM_c2 t
  let B : ℝ := 20
  have hB_pos : 0 < B := by norm_num [B]
  let q : ℝ → ℝ × ℝ := fun t ↦ (zM t, deriv zM t / B)
  have hq_deriv : ∀ t, HasDerivAt q (deriv zM t, deriv (deriv zM) t / B) t := fun t ↦
    ((hzM_d t).1.differentiableAt.hasDerivAt).prodMk
      ((hzM_d t).2.differentiableAt.hasDerivAt.div_const B)
  have hzM_ode : ∀ t ≥ (0 : ℝ), deriv (deriv zM) t = (r t + 1 / 4) * zM t := fun t ht ↦ by
    rw [(hzM_d t).2.deriv]
    have hode := hsol.wMinus_coord_ode ht 0
    change 1 * deriv (deriv wM) t + deriv wM t -
        (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp 0 * wM t = 0 at hode
    rw [one_mul, hg_eq0 t] at hode
    have hddw : deriv (deriv wM) t + deriv wM t = r t * wM t := by linarith
    rw [hddw]; dsimp [zM]; ring
  have hq0 : ‖q 0‖ ≤ 1 / 20 := by
    have hwM0 : wM 0 = 1 / 20 := by simp [wM, hu0, hv0]; norm_num
    have hdwM0 : deriv wM 0 = 0 := by
      have hd0 : deriv wM 0 = (deriv (fun s ↦ wMinus (u s) (v s)) 0).ofLp 0 :=
        deriv_ofLp_eq_sle (hsol.contDiff_wMinus.differentiable two_ne_zero) 0 0
      rw [hd0, hsol.deriv_wMinus_zero]; rfl
    have hzM0 : zM 0 = 1 / 20 := by simp [zM, hwM0]
    have hdzM0 : deriv zM 0 = 1 / 40 := by rw [(hzM_d 0).1.deriv]; simp [hwM0, hdwM0]; norm_num
    change max |zM 0| |deriv zM 0 / B| ≤ 1 / 20
    rw [hzM0, hdzM0]; norm_num [B]
  have hq_bd : ∀ t ∈ Ico (0 : ℝ) (1 / 6),
      ‖(deriv zM t, deriv (deriv zM) t / B)‖ ≤ B * ‖q t‖ + 0 := fun t ht ↦ by
    change max |deriv zM t| |deriv (deriv zM) t / B| ≤ B * ‖q t‖ + 0
    rw [add_zero]
    have h1 : |deriv zM t| ≤ B * ‖q t‖ := by
      have hqt : |deriv zM t / B| ≤ ‖q t‖ := le_max_right _ _
      calc |deriv zM t| = B * |deriv zM t / B| := by
            rw [abs_div, abs_of_pos hB_pos]; field_simp [hB_pos.ne']
        _ ≤ B * ‖q t‖ := mul_le_mul_of_nonneg_left hqt hB_pos.le
    have h2 : |deriv (deriv zM) t / B| ≤ B * ‖q t‖ := by
      rw [hzM_ode t ht.1, abs_div, abs_mul, abs_of_pos hB_pos]
      have hrt : |r t + 1 / 4| ≤ B ^ 2 := by
        have hrb := hr_bd t ht.1
        have : |r t + 1 / 4| ≤ 399 + 1 / 4 := (abs_add_le _ _).trans (by norm_num; linarith)
        exact this.trans (by norm_num [B])
      have hzt : |zM t| ≤ ‖q t‖ := le_max_left _ _
      calc |r t + 1 / 4| * |zM t| / B
          ≤ B ^ 2 * ‖q t‖ / B := by gcongr
        _ = B * ‖q t‖ := by field_simp [hB_pos.ne']
    exact max_le h1 h2
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (continuous_iff_continuousAt.mpr fun t ↦ (hq_deriv t).continuousAt).continuousOn
    (fun t _ ↦ (hq_deriv t).hasDerivWithinAt) hq0 hq_bd
  have hexp_103 : Real.exp (10 / 3 : ℝ) ≤ 30 := by
    have he : Real.exp 1 < 272 / 100 := Real.exp_one_lt_d9.trans (by norm_num)
    have h3 : Real.exp (10 / 3 : ℝ) ^ 3 = Real.exp 1 ^ 10 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    have hlt : Real.exp (10 / 3 : ℝ) ^ 3 < 30 ^ 3 := by
      rw [h3]
      calc Real.exp 1 ^ 10 < (272 / 100 : ℝ) ^ 10 := by gcongr
        _ < 30 ^ 3 := by norm_num
    exact (lt_of_pow_lt_pow_left₀ 3 (by norm_num) hlt).le
  intro t ht
  have hqt := hgron t ht
  rw [gronwallBound_ε0, sub_zero] at hqt
  have hexp_le : Real.exp (B * t) ≤ 30 :=
    (Real.exp_le_exp.mpr (by dsimp [B]; linarith [ht.2])).trans hexp_103
  have hq_le : ‖q t‖ ≤ 3 / 2 := by
    have : (1 / 20 : ℝ) * Real.exp (B * t) ≤ (1 / 20 : ℝ) * 30 :=
      mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    linarith
  have hzt : |zM t| ≤ 3 / 2 := (le_max_left _ _).trans hq_le
  have hdzt : |deriv zM t| ≤ 30 := by
    have h1 : |deriv zM t / B| ≤ 3 / 2 := (le_max_right _ _).trans hq_le
    rw [abs_div, abs_of_pos hB_pos] at h1
    have h2 : |deriv zM t| ≤ (3 / 2 : ℝ) * B := (div_le_iff₀ hB_pos).mp h1
    linarith [show (3 / 2 : ℝ) * B = 30 by norm_num [B]]
  have hexp_ge1 : 1 ≤ Real.exp (t / 2) := Real.one_le_exp (by linarith [ht.1])
  have hwM_le : |wM t| ≤ 3 / 2 := by
    have hmul : Real.exp (t / 2) * |wM t| ≤ 3 / 2 := by
      simpa [zM, abs_mul, abs_of_pos (Real.exp_pos (t / 2))] using hzt
    nlinarith [abs_nonneg (wM t)]
  have hdwM_le : |deriv wM t| ≤ 31 := by
    have h1 : Real.exp (t / 2) * |deriv wM t + (1 / 2 : ℝ) * wM t| ≤ 30 := by
      rw [(hzM_d t).1.deriv, abs_mul, abs_of_pos (Real.exp_pos (t / 2))] at hdzt
      exact hdzt
    have h2 : |deriv wM t + (1 / 2 : ℝ) * wM t| ≤ 30 := by
      nlinarith [abs_nonneg (deriv wM t + (1 / 2 : ℝ) * wM t)]
    have htri := abs_add_le (deriv wM t + (1 / 2 : ℝ) * wM t) (-((1 / 2 : ℝ) * wM t))
    simp only [add_neg_cancel_right, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
    linarith
  exact ⟨by linarith, hdwM_le⟩

private lemma nonzero_init_witness_cross
    {u v : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu0 : u 0 = !₂[(801 : ℝ) / 40, 2]) (hv0 : v 0 = !₂[(799 : ℝ) / 40, 0])
    (hsol : IsDLNMGFSolution (fun _ : Fin 1 ↦ !₂[(1 : ℝ), 0]) (fun _ : Fin 1 ↦ (1 : ℝ)) 1 u v)
    (hwM_bd : ∀ t ∈ Icc (0 : ℝ) (1 / 6),
      |(wMinus (u t) (v t)).ofLp 0| ≤ 2 ∧
        |deriv (fun s ↦ (wMinus (u s) (v s)).ofLp 0) t| ≤ 31)
    (hen_lb : ∀ t ∈ Icc (0 : ℝ) (1 / 6),
      53066 ≤ (1 / 2 : ℝ) * ((u t).ofLp 0 * (v t).ofLp 0 - 1) ^ 2 +
        (1 / 4 : ℝ) * deriv (fun s ↦ (wPlus (u s) (v s)).ofLp 0) t ^ 2 +
        (1 / 4 : ℝ) * deriv (fun s ↦ (wMinus (u s) (v s)).ofLp 0) t ^ 2) :
    ∃ t ∈ Icc (0 : ℝ) (1 / 6), (wPlus (u t) (v t)).ofLp 0 ≤ 0 := by
  let X : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(1 : ℝ), 0]
  let y : Fin 1 → ℝ := fun _ ↦ 1
  let r : ℝ → ℝ := fun t ↦ (u t).ofLp 0 * (v t).ofLp 0 - 1
  let wP : ℝ → ℝ := fun t ↦ (wPlus (u t) (v t)).ofLp 0
  let wM : ℝ → ℝ := fun t ↦ (wMinus (u t) (v t)).ofLp 0
  have hg_eq0 : ∀ t,
      (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp 0 = r t := fun t ↦ by
    simp [gradLeastSquaresLoss_ofLp, PiLp.inner_apply, Fin.sum_univ_two, predictor_ofLp, X, y, r]
  rcases differentiable_of_contDiff_two_sle hsol.contDiff_u with ⟨hu1, _⟩
  rcases differentiable_of_contDiff_two_sle hsol.contDiff_v with ⟨hv1, _⟩
  have hwP_c2 : ContDiff ℝ 2 wP := (contDiff_euclidean.mp hsol.contDiff_wPlus) 0
  rcases differentiable_of_contDiff_two_sle hwP_c2 with ⟨hwP1, hwP2⟩
  have hwP0 : wP 0 = 40 := by simp [wP, hu0, hv0]; norm_num
  have hdwP0 : deriv wP 0 = 0 := by
    have hd0 : deriv wP 0 = (deriv (fun s ↦ wPlus (u s) (v s)) 0).ofLp 0 :=
      deriv_ofLp_eq_sle (hsol.contDiff_wPlus.differentiable two_ne_zero) 0 0
    rw [hd0, hsol.deriv_wPlus_zero]; rfl
  have hr_w : ∀ t, r t = (wP t ^ 2 - wM t ^ 2) / 4 - 1 := fun t ↦ by
    have hp := predictor_ofLp_eq_wPlus_sq_sub_wMinus_sq (u t) (v t) 0
    simpa [r, wP, wM, predictor_ofLp] using congrArg (fun z : ℝ ↦ z - 1) hp
  by_contra hpos
  push Not at hpos
  have hexists_lt30 : ∃ t₀ ∈ Icc (0 : ℝ) (1 / 15), wP t₀ < 30 := by
    by_contra hge30
    push Not at hge30
    have hexp15 : Real.exp (1 / 15 : ℝ) ≤ 11 / 10 := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h15 : Real.exp (1 / 15 : ℝ) ^ 15 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      have hlt : Real.exp (1 / 15 : ℝ) ^ 15 < (11 / 10 : ℝ) ^ 15 := by
        rw [h15]; linarith [show (3 : ℝ) < (11 / 10 : ℝ) ^ 15 by norm_num]
      exact (lt_of_pow_lt_pow_left₀ 15 (by norm_num) hlt).le
    have hcont : Continuous (fun τ ↦ -(Real.exp τ * r τ * wP τ)) :=
      ((Real.continuous_exp.mul
        ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hu1.continuous).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv1.continuous)).sub
          continuous_const)).mul hwP1.continuous).neg
    have hdwP_le : ∀ s ∈ Icc (0 : ℝ) (1 / 15), deriv wP s ≤ -6000 * s := fun s hs ↦ by
      have hdg : ∀ τ ∈ Icc (0 : ℝ) s,
          HasDerivAt (fun x ↦ Real.exp x * deriv wP x) (-(Real.exp τ * r τ * wP τ)) τ :=
        fun τ hτ ↦ by
          have hode := hsol.wPlus_coord_ode hτ.1 0
          change 1 * deriv (deriv wP) τ + deriv wP τ +
              (gradLeastSquaresLoss X y (predictor (u τ) (v τ))).ofLp 0 * wP τ = 0 at hode
          rw [one_mul, hg_eq0 τ] at hode
          exact ((Real.hasDerivAt_exp τ).mul (hwP2 τ).hasDerivAt).congr_deriv (by
            linear_combination Real.exp τ * hode)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ ↦ hdg τ (by rwa [uIcc_of_le hs.1] at hτ))
        (hcont.intervalIntegrable 0 s)
      have hmono : ∫ τ in (0 : ℝ)..s, -(Real.exp τ * r τ * wP τ) ≤
          ∫ _ in (0 : ℝ)..s, (-6690 : ℝ) := by
        refine intervalIntegral.integral_mono_on hs.1 (hcont.intervalIntegrable 0 s)
          intervalIntegrable_const fun τ hτ ↦ ?_
        have hτ15 : τ ∈ Icc (0 : ℝ) (1 / 15) := ⟨hτ.1, hτ.2.trans hs.2⟩
        have hτT : τ ∈ Icc (0 : ℝ) (1 / 6) := ⟨hτ.1, hτ15.2.trans (by norm_num)⟩
        have hwM_sq : wM τ ^ 2 ≤ 4 := by
          rw [← sq_abs (wM τ)]
          calc |wM τ| ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hwM_bd τ hτT).1 2
            _ = 4 := by norm_num
        have hwP_τ : 30 ≤ wP τ := hge30 τ hτ15
        have hr_τ : 223 ≤ r τ := by rw [hr_w τ]; nlinarith
        have hexp_ge1 : 1 ≤ Real.exp τ := Real.one_le_exp hτ.1
        have hmul1 : 6690 ≤ r τ * wP τ := by nlinarith
        have hmul2 : 6690 ≤ Real.exp τ * (r τ * wP τ) := by nlinarith
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      rw [Real.exp_zero, one_mul, hdwP0, sub_zero] at hftc
      have hexp_s_le : Real.exp s ≤ 11 / 10 := (Real.exp_le_exp.mpr hs.2).trans hexp15
      have hexp_prod : Real.exp s * deriv wP s ≤ -6690 * s := by linarith
      have hdw_neg : deriv wP s ≤ 0 := by
        have := Real.exp_pos s; nlinarith [hs.1]
      nlinarith [hs.1]
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hwP1 s).hasDerivAt) (hwP2.continuous.intervalIntegrable 0 (1 / 15))
    have hmono2 : ∫ s in (0 : ℝ)..(1 / 15 : ℝ), deriv wP s ≤
        ∫ s in (0 : ℝ)..(1 / 15 : ℝ), (-6000 * s) :=
      intervalIntegral.integral_mono_on (by norm_num)
        (hwP2.continuous.intervalIntegrable 0 (1 / 15))
        ((continuous_const.mul continuous_id).intervalIntegrable 0 (1 / 15)) hdwP_le
    have hint_lin : ∫ s in (0 : ℝ)..(1 / 15 : ℝ), (-6000 * s) = -40 / 3 := by
      have hdg : ∀ s, HasDerivAt (fun x : ℝ ↦ -3000 * x ^ 2) (-6000 * s) s := fun s ↦
        (((hasDerivAt_pow 2 s).const_mul (-3000 : ℝ))).congr_deriv (by ring)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hdg s)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 (1 / 15))
      linarith [show (-3000 : ℝ) * (1 / 15 : ℝ) ^ 2 - (-3000 : ℝ) * (0 : ℝ) ^ 2 = -40 / 3 by
        norm_num]
    have hge := hge30 (1 / 15) ⟨by norm_num, le_rfl⟩
    linarith
  let S : Set ℝ := { t ∈ Icc (0 : ℝ) (1 / 15) | wP t ≤ 30 }
  have hS_ne : S.Nonempty := by
    rcases hexists_lt30 with ⟨t₀, ht₀, hlt⟩; exact ⟨t₀, ht₀, hlt.le⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hwP1.continuous continuous_const)
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₁_pos : 0 < t₁ := by
    rcases lt_or_eq_of_le ht₁_mem.1.1 with hlt | heq
    · exact hlt
    · have : wP 0 ≤ 30 := heq ▸ ht₁_mem.2; linarith [hwP0]
  have ht₁_eq30 : wP t₁ = 30 := by
    refine le_antisymm ht₁_mem.2 ?_
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      ((hwP1.continuous.continuousAt (x := t₁)).eventually (Iio_mem_nhds hlt))
    let s : ℝ := max 0 (t₁ - δ / 2)
    have hs_lt : s < t₁ := max_lt ht₁_pos (by linarith)
    have hs_mem : s ∈ S := by
      refine ⟨⟨le_max_left _ _, hs_lt.le.trans ht₁_mem.1.2⟩, (hδ ?_).le⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> [linarith [le_max_right (0 : ℝ) (t₁ - δ / 2)]; linarith]
    exact not_lt_of_ge (csInf_le hS_bdd hs_mem) hs_lt
  have hdwP_t₁_le : deriv wP t₁ ≤ 0 := by
    by_contra hgt; push Not at hgt
    have hlim : Tendsto (fun s ↦ (wP s - wP t₁) / (s - t₁)) (𝓝[<] t₁) (𝓝 (deriv wP t₁)) :=
      ((hasDerivAt_iff_tendsto_slope.mp (hwP1 t₁).hasDerivAt).mono_left
        (nhdsWithin_mono t₁ fun _ hs ↦ ne_of_lt hs)).congr fun s ↦ by
          simp [slope, smul_eq_mul, div_eq_inv_mul]
    obtain ⟨s, hs_pos, hs_lt, hs_ge0⟩ :=
      ((hlim.eventually (Ioi_mem_nhds hgt)).and
        ((eventually_nhdsWithin_of_forall fun s (hs : s < t₁) ↦ hs).and
          (nhdsWithin_le_nhds (Ici_mem_nhds ht₁_pos)))).exists
    have hs_wP : wP s < wP t₁ := by
      rcases div_pos_iff.mp hs_pos with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
    exact not_lt_of_ge (csInf_le hS_bdd
      ⟨⟨hs_ge0, hs_lt.le.trans ht₁_mem.1.2⟩, by linarith [ht₁_eq30]⟩) hs_lt
  have hspeed : ∀ t ∈ Icc (0 : ℝ) (1 / 6), wP t ≤ 30 → 320 < |deriv wP t| :=
    fun t ht hwP_le30 ↦ by
      have hwP_gt0 : 0 < wP t := hpos t ht
      have hwM_t := hwM_bd t ht
      have hwM_sq : wM t ^ 2 ≤ 4 := by
        rw [← sq_abs (wM t)]
        calc |wM t| ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hwM_t.1 2
          _ = 4 := by norm_num
      have hdwM_sq : deriv wM t ^ 2 ≤ 961 := by
        rw [← sq_abs (deriv wM t)]
        calc |deriv wM t| ^ 2 ≤ (31 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hwM_t.2 2
          _ = 961 := by norm_num
      have hr_abs : |r t| ≤ 227 := by
        rw [hr_w t, abs_le]; constructor <;> nlinarith [sq_nonneg (wM t)]
      have hr_sq : r t ^ 2 ≤ 227 ^ 2 := by
        rw [← sq_abs (r t)]; exact pow_le_pow_left₀ (abs_nonneg _) hr_abs 2
      have hdwP_sq : 320 ^ 2 < deriv wP t ^ 2 := by linarith [hen_lb t ht]
      exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) (by simpa [sq_abs] using hdwP_sq)
  have hdwP_t₁_lt : deriv wP t₁ < -320 := by
    have h1 := hspeed t₁ ⟨ht₁_mem.1.1, ht₁_mem.1.2.trans (by norm_num)⟩ ht₁_eq30.le
    rw [abs_of_nonpos hdwP_t₁_le] at h1; linarith
  have hdwP_all : ∀ t ∈ Icc t₁ (1 / 6 : ℝ), deriv wP t < -320 := by
    by_contra hnot; push Not at hnot
    let U : Set ℝ := { t ∈ Icc t₁ (1 / 6 : ℝ) | -320 ≤ deriv wP t }
    have hU_bdd : BddBelow U := ⟨t₁, fun t ht ↦ ht.1.1⟩
    have hU_closed : IsClosed U :=
      isClosed_Icc.inter (isClosed_le continuous_const hwP2.continuous)
    let t₂ : ℝ := sInf U
    have ht₂_mem : t₂ ∈ U := hU_closed.csInf_mem hnot hU_bdd
    have ht₂_gt : t₁ < t₂ := by
      rcases lt_or_eq_of_le ht₂_mem.1.1 with hlt | heq
      · exact hlt
      · have : -320 ≤ deriv wP t₁ := heq ▸ ht₂_mem.2; linarith
    have hdwP_le_t₂ : deriv wP t₂ ≤ -320 := by
      by_contra hgt; push Not at hgt
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        ((hwP2.continuous.continuousAt (x := t₂)).eventually (Ioi_mem_nhds hgt))
      let s : ℝ := max t₁ (t₂ - δ / 2)
      have hs_lt : s < t₂ := max_lt ht₂_gt (by linarith)
      have hs_mem : s ∈ U := by
        refine ⟨⟨le_max_left _ _, hs_lt.le.trans ht₂_mem.1.2⟩, (hδ ?_).le⟩
        rw [Real.dist_eq, abs_lt]
        constructor <;> [linarith [le_max_right t₁ (t₂ - δ / 2)]; linarith]
      exact not_lt_of_ge (csInf_le hU_bdd hs_mem) hs_lt
    have hdwP_eq : deriv wP t₂ = -320 := le_antisymm hdwP_le_t₂ ht₂_mem.2
    have hwP_t₂_le : wP t₂ ≤ 30 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hwP1 s).hasDerivAt) (hwP2.continuous.intervalIntegrable t₁ t₂)
      have hnonpos : ∫ s in t₁..t₂, deriv wP s ≤ 0 := by
        have h : ∫ s in t₁..t₂, deriv wP s ≤ ∫ _ in t₁..t₂, (0 : ℝ) :=
          intervalIntegral.integral_mono_on ht₂_gt.le
            (hwP2.continuous.intervalIntegrable t₁ t₂) intervalIntegrable_const fun s hs ↦ by
              rcases lt_or_eq_of_le hs.2 with hlt | rfl
              · have hnotU : s ∉ U := fun hmem ↦ not_lt_of_ge (csInf_le hU_bdd hmem) hlt
                have : deriv wP s < -320 := by
                  by_contra hge; push Not at hge
                  exact hnotU ⟨⟨hs.1, hlt.le.trans ht₂_mem.1.2⟩, hge⟩
                linarith
              · linarith [hdwP_eq]
        simpa only [intervalIntegral.integral_zero] using h
      linarith [ht₁_eq30]
    have hsp := hspeed t₂ ⟨ht₁_mem.1.1.trans ht₂_mem.1.1, ht₂_mem.1.2⟩ hwP_t₂_le
    rw [hdwP_eq] at hsp; norm_num at hsp
  have hftc_end := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ (hwP1 s).hasDerivAt) (hwP2.continuous.intervalIntegrable t₁ (1 / 6))
  have hle_end : ∫ s in t₁..(1 / 6 : ℝ), deriv wP s ≤ ∫ _ in t₁..(1 / 6 : ℝ), (-320 : ℝ) :=
    intervalIntegral.integral_mono_on (ht₁_mem.1.2.trans (by norm_num))
      (hwP2.continuous.intervalIntegrable t₁ (1 / 6)) intervalIntegrable_const
      fun s hs ↦ (hdwP_all s hs).le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle_end
  have hdiff : (1 / 10 : ℝ) ≤ 1 / 6 - t₁ := by linarith [ht₁_mem.1.2]
  have hT_neg : wP (1 / 6) ≤ -2 := by linarith [ht₁_eq30]
  linarith [hpos (1 / 6) ⟨by norm_num, le_rfl⟩]

/-- **Verified Erratum Counterexample for Proposition 3 when
$\theta_0 \neq 0$**: with $d = 2 > n = 1$, $x_1 = (1, 0)$, $y_1 = 1$, $\lambda = 1$,
$u_0 = (801 / 40, 2)$, $v_0 = (799 / 40, 0)$, the MGF trajectory satisfies all standing assumptions
including Assumption 1 (global boundedness on $[0, \infty)$), has $\Delta_{0,0} = 2$,
$\Delta_{0,1} = 4$, and $\lambda = 1 \le 2 = \frac{n}{\|y\|_2^2} \min_i \Delta_{0,i}$, yet
$\Delta_{t,0}$ hits zero on $[0, 1 / 6]$. -/
theorem not_small_lambda_of_nonzero_init :
    ∃ (n d : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : ℝ)
      (u v : ℝ → EuclideanSpace ℝ (Fin d)),
      0 < n ∧ n < d ∧ (interpolatorSet X y).Nonempty ∧ (∃ j, y j ≠ 0) ∧
      0 < lam ∧ IsDLNMGFSolution X y lam u v ∧
      (∃ R : ℝ, ∀ t ≥ 0, ‖u t‖ ≤ R ∧ ‖v t‖ ≤ R) ∧
      (∀ i, 0 < (balancedness (u 0) (v 0)).ofLp i) ∧
      (∀ i, lam ≤ ((n : ℝ) / ∑ j, y j ^ 2) * (balancedness (u 0) (v 0)).ofLp i) ∧
      ∃ t ∈ Icc (0 : ℝ) (1 / 6), ∃ i, (balancedness (u t) (v t)).ofLp i = 0 := by
  let X : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(1 : ℝ), 0]
  let y : Fin 1 → ℝ := fun _ ↦ 1
  let lam : ℝ := 1
  let u₀ : EuclideanSpace ℝ (Fin 2) := !₂[(801 : ℝ) / 40, 2]
  let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[(799 : ℝ) / 40, 0]
  obtain ⟨u, v, hu0, hv0, hsol⟩ := exists_isDLNMGFSolution X y one_pos u₀ v₀
  have hbal0 : ∀ i : Fin 2, 2 ≤ (balancedness (u 0) (v 0)).ofLp i := fun i ↦ by
    rw [hu0, hv0, balancedness_ofLp]
    fin_cases i <;> simp [u₀, v₀] <;> norm_num
  have hS : (interpolatorSet X y).Nonempty := by
    refine ⟨!₂[1, 0], ?_⟩
    rw [mem_interpolatorSet_iff]
    intro j; fin_cases j
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [X, y]
  have hysum : ∑ j : Fin 1, y j ^ 2 = 1 := by simp [y]
  obtain ⟨_, hr_bd, hbdd, hen_lb⟩ := nonzero_init_witness_bdd hu0 hv0 hsol
  have hwM_bd := nonzero_init_witness_wM_bd hu0 hv0 hsol hr_bd
  obtain ⟨t₁, ht₁, hwPt₁⟩ := nonzero_init_witness_cross hu0 hv0 hsol hwM_bd hen_lb
  refine ⟨1, 2, X, y, lam, u, v, one_pos, by norm_num, hS, ⟨0, one_ne_zero⟩, one_pos, hsol, hbdd,
    fun i ↦ lt_of_lt_of_le (by norm_num) (hbal0 i), fun i ↦ ?_, ?_⟩
  · rw [hysum, Nat.cast_one, div_one, one_mul]
    exact le_trans (by norm_num) (hbal0 i)
  let wP : ℝ → ℝ := fun t ↦ (wPlus (u t) (v t)).ofLp 0
  have hwP0 : wP 0 = 40 := by simp [wP, hu0, hv0, u₀, v₀]; norm_num
  have hwP_cont : Continuous wP :=
    (differentiable_of_contDiff_two_sle
      ((contDiff_euclidean.mp hsol.contDiff_wPlus) 0)).1.continuous
  obtain ⟨t, ht, hwt⟩ := intermediate_value_Icc' ht₁.1
    (hwP_cont.continuousOn.mono (Icc_subset_Icc_right ht₁.2))
    (⟨hwPt₁, hwP0.symm ▸ (by norm_num)⟩ : (0 : ℝ) ∈ Icc (wP t₁) (wP 0))
  refine ⟨t, ⟨ht.1, ht.2.trans ht₁.2⟩, 0, ?_⟩
  rw [balancedness_ofLp_eq_abs_wPlus_mul_wMinus]
  change |wP t * (wMinus (u t) (v t)).ofLp 0| = 0
  rw [hwt, zero_mul, abs_zero]

end NonzeroInitCounterexample

end Papers.arxiv_2403_05293
