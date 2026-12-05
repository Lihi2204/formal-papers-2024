module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Molinaro, Samuel Lanthaler, Bogdan
   Raonić, Tobias Rohner, Victor Armegioiu, Stephan Simonis, Dana Grund, Yannick Ramic, Zhong Yi
   Wan, Fei Sha, Siddhartha Mishra, Leonardo Zepeda-Núñez, "Generative AI for fast and accurate
   statistical computation of fluids", arXiv:2409.18359 (v1), https://arxiv.org/abs/2409.18359.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18359.ToyModel1Denoiser

import Papers.arxiv_2409_18359.RadialClamp
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Toy Model 1: Constrained Empirical Denoiser Equivalence (`prop:toy1-prob`)

Asymptotic and non-asymptotic $L^2$ equivalence between the Lipschitz-constrained empirical
denoiser $D^{(1/N)}$, the perturbed optimal denoiser $\tilde{D}^{(1/N)}$, and the limiting optimal
denoiser $D_{\mathrm{opt}}$ for Toy Model 1 (`Arxiv2/06SL.tex`, `arXiv:2409.18359v1`).

## Main declarations

* `Papers.arxiv_2409_18359.toy1DenoiserSliceLoss`,
  `Papers.arxiv_2409_18359.toy1DenoiserLoss`: 1D conditional denoiser training objective.
* `Papers.arxiv_2409_18359.clampUnit`: clamping projection onto $[0, 1]$.
* `Papers.arxiv_2409_18359.IsToy1AdmissibleDenoiser`,
  `Papers.arxiv_2409_18359.IsToy1ConstrainedDenoiser`: $L^\ast$-Lipschitz admissible denoisers
  and constrained empirical minimizers.
* `Papers.arxiv_2409_18359.abs_toy1DenoiserSliceLoss_sub_le`,
  `Papers.arxiv_2409_18359.abs_toy1DenoiserLoss_sub_le`: $O(1/N)$ Wasserstein-1 stability of the
  1D denoiser loss.
* `Papers.arxiv_2409_18359.toy1DenoiserLoss_sub_opt_eq`: exact Bayes–Tonelli quadratic excess-loss
  identity on the limit measure $\mu$.
* `Papers.arxiv_2409_18359.prop_toy1_prob_bound`, `Papers.arxiv_2409_18359.prop_toy1_prob`,
  `Papers.arxiv_2409_18359.prop_toy1_prob_uniform`: uniform-in-$\sigma$ $L^2$ equivalence
  between $D^{(1/N)}$, $\tilde{D}^{(1/N)}$, and $D_{\mathrm{opt}}$.
* `Papers.arxiv_2409_18359.toy1Denoiser_nonvacuity`: joint intended-domain non-vacuity witness for
  `IsToy1ConstrainedDenoiser` at $N = 1$, $\sigma = 1$, $L^\ast = 126$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_18359

/-! ### 3. Probabilistic Diffusion Denoiser Equivalence (`prop:toy1-prob`) -/

/-- 1D conditional denoiser slice loss at fixed noise $\eta \in \mathbb{R}$. -/
def toy1DenoiserSliceLoss (rho : Measure (ℝ × ℝ)) (D : ℝ → ℝ → ℝ) (eta : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, (D (z.1 + eta) z.2 - z.1) ^ 2 ∂rho

/-- Definitional unfolding of `toy1DenoiserSliceLoss`. -/
theorem toy1DenoiserSliceLoss_def (rho : Measure (ℝ × ℝ)) (D : ℝ → ℝ → ℝ) (eta : ℝ) :
    toy1DenoiserSliceLoss rho D eta = ∫ z : ℝ × ℝ, (D (z.1 + eta) z.2 - z.1) ^ 2 ∂rho := rfl

/-- 1D conditional denoiser training objective $\mathcal{J}_\rho(D; \gamma)$. -/
def toy1DenoiserLoss (rho : Measure (ℝ × ℝ)) (gamma : Measure ℝ) (D : ℝ → ℝ → ℝ) : ℝ :=
  ∫ eta : ℝ, toy1DenoiserSliceLoss rho D eta ∂gamma

/-- Definitional unfolding of `toy1DenoiserLoss`. -/
theorem toy1DenoiserLoss_def (rho : Measure (ℝ × ℝ)) (gamma : Measure ℝ) (D : ℝ → ℝ → ℝ) :
    toy1DenoiserLoss rho gamma D = ∫ eta : ℝ, toy1DenoiserSliceLoss rho D eta ∂gamma := rfl

/-- Clamping projection onto $[0, 1]$: $\mathrm{clampUnit}(\bar{u}) = \max(0, \min(1, \bar{u}))$. -/
def clampUnit (uBar : ℝ) : ℝ := max 0 (min 1 uBar)

/-- Definitional unfolding of `clampUnit`. -/
theorem clampUnit_def (uBar : ℝ) : clampUnit uBar = max 0 (min 1 uBar) := rfl

/-- The projection `clampUnit` takes values in $[0, 1]$. -/
theorem clampUnit_mem_Icc (uBar : ℝ) : clampUnit uBar ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- On $[0, 1]$, `clampUnit uBar = uBar`. -/
@[simp, grind =]
theorem clampUnit_of_mem_Icc {uBar : ℝ} (hu : uBar ∈ Set.Icc (0 : ℝ) 1) :
    clampUnit uBar = uBar := by rw [clampUnit, min_eq_right hu.2, max_eq_right hu.1]

/-- The unit-interval projection `clampUnit` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_clampUnit : LipschitzWith 1 clampUnit := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have h1 := (LipschitzWith.id.const_max 0).dist_le_mul (min 1 x) (min 1 y)
  have h2 := (LipschitzWith.id.const_min 1).dist_le_mul x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq] at h1 h2; exact h1.trans h2

private def IsToy1BoundedDenoiser (Lstar : ℝ≥0) (M : ℝ) (D : ℝ → ℝ → ℝ) : Prop :=
  LipschitzWith Lstar (fun p : ℝ × ℝ => D p.1 p.2) ∧ ∀ w uBar, |D w uBar| ≤ M

/-- Admissibility predicate for 1D conditional denoisers: jointly $L^\ast$-Lipschitz
(`06SL.tex`, `\eqref{eq:Ddelta}`). -/
def IsToy1AdmissibleDenoiser (Lstar : ℝ≥0) (D : ℝ → ℝ → ℝ) : Prop :=
  LipschitzWith Lstar (fun p : ℝ × ℝ => D p.1 p.2)

/-- Equivalence characterization of `IsToy1AdmissibleDenoiser`. -/
@[simp]
theorem isToy1AdmissibleDenoiser_iff (Lstar : ℝ≥0) (D : ℝ → ℝ → ℝ) :
    IsToy1AdmissibleDenoiser Lstar D ↔
      LipschitzWith Lstar (fun p : ℝ × ℝ => D p.1 p.2) := Iff.rfl

/-- Constrained empirical optimal denoiser predicate: $D$ is $L^\ast$-Lipschitz admissible and
minimizes $\mathcal{J}_{\mu^{(1/N)}}(\cdot; \gamma)$ over all $L^\ast$-Lipschitz denoisers
(`06SL.tex`, `\eqref{eq:Ddelta}`). -/
def IsToy1ConstrainedDenoiser (m : ℝ → ℝ) (N : ℕ) (Lstar : ℝ≥0)
    (gamma : Measure ℝ) (D : ℝ → ℝ → ℝ) : Prop :=
  IsToy1AdmissibleDenoiser Lstar D ∧
    ∀ D', IsToy1AdmissibleDenoiser Lstar D' →
      toy1DenoiserLoss (toy1EmpiricalMeasure m N) gamma D ≤
        toy1DenoiserLoss (toy1EmpiricalMeasure m N) gamma D'

/-- Equivalence characterization of `IsToy1ConstrainedDenoiser`. -/
@[simp]
theorem isToy1ConstrainedDenoiser_iff (m : ℝ → ℝ) (N : ℕ) (Lstar : ℝ≥0)
    (gamma : Measure ℝ) (D : ℝ → ℝ → ℝ) :
    IsToy1ConstrainedDenoiser m N Lstar gamma D ↔
      IsToy1AdmissibleDenoiser Lstar D ∧
        ∀ D', IsToy1AdmissibleDenoiser Lstar D' →
          toy1DenoiserLoss (toy1EmpiricalMeasure m N) gamma D ≤
            toy1DenoiserLoss (toy1EmpiricalMeasure m N) gamma D' := Iff.rfl

private theorem isToy1BoundedDenoiser_toy1LimitOptDenoiser_clampUnit
    {m : ℝ → ℝ} {Km Lstar : ℝ≥0} (hm : LipschitzWith Km m)
    {sigma : ℝ} (hsig : sigma ≠ 0) (hLstar : 125 + 126 * Km ≤ Lstar)
    {M : ℝ} (hM : |m 0| + (Km : ℝ) + 1 ≤ M) :
    IsToy1BoundedDenoiser Lstar M
      (fun w uBar => toy1LimitOptDenoiser m w (clampUnit uBar) sigma) := by
  refine ⟨LipschitzWith.of_dist_le_mul fun p q => ?_, fun w uBar => ?_⟩
  · rw [Real.dist_eq]
    have hcu : |clampUnit p.2 - clampUnit q.2| ≤ |p.2 - q.2| := by
      simpa [Real.dist_eq] using lipschitzWith_clampUnit.dist_le_mul p.2 q.2
    have hp1 : |p.1 - q.1| ≤ dist p q := by rw [← Real.dist_eq]; exact le_max_left _ _
    have hp2 : |p.2 - q.2| ≤ dist p q := by rw [← Real.dist_eq]; exact le_max_right _ _
    have hL : (125 : ℝ) + 126 * (Km : ℝ) ≤ (Lstar : ℝ) := by exact_mod_cast hLstar
    exact (lem_tm1_lipschitz_uniform hm hsig p.1 q.1 (clampUnit p.2) (clampUnit q.2)).trans
      ((by nlinarith [NNReal.coe_nonneg Km] :
        125 * |p.1 - q.1| + 126 * (Km : ℝ) * |clampUnit p.2 - clampUnit q.2| ≤
          (125 + 126 * (Km : ℝ)) * dist p q).trans (mul_le_mul_of_nonneg_right hL dist_nonneg))
  · have hmem := toy1LimitOptDenoiser_mem_Icc m w (clampUnit uBar) sigma
    have hm_b := abs_m_le_of_mem_Icc hm (clampUnit_mem_Icc uBar)
    exact abs_le.mpr ⟨by linarith [hmem.1, (abs_le.mp hm_b).1],
      by linarith [hmem.2, (abs_le.mp hm_b).2]⟩

private theorem integrable_sq_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (B : ℝ) (hB : 0 ≤ B) (hf : AEMeasurable f μ)
    (hb : ∀ᵐ x ∂μ, |f x| ≤ B) : Integrable (fun x => (f x) ^ 2) μ :=
  Integrable.of_mem_Icc 0 (B ^ 2) (hf.pow_const 2) (hb.mono fun x hx =>
    ⟨sq_nonneg _, by nlinarith [sq_abs (f x), abs_nonneg (f x)]⟩)

private theorem integrable_toy1DenoiserSliceLoss
    {rho : Measure (ℝ × ℝ)} [IsProbabilityMeasure rho] {M : ℝ} (hae : ∀ᵐ z ∂rho, |z.1| ≤ M)
    {D : ℝ → ℝ → ℝ} (hD_cont : Continuous (fun p : ℝ × ℝ => D p.1 p.2))
    (hD_bound : ∀ w uBar, |D w uBar| ≤ M) (hM_nn : 0 ≤ M)
    (gamma : Measure ℝ) [IsProbabilityMeasure gamma] :
    Integrable (toy1DenoiserSliceLoss rho D) gamma := by
  have hf_cont : Continuous (fun p : ℝ × (ℝ × ℝ) => (D (p.2.1 + p.1) p.2.2 - p.2.1) ^ 2) :=
    ((hD_cont.comp ((continuous_snd.fst.add continuous_fst).prodMk continuous_snd.snd)).sub
      continuous_snd.fst).pow 2
  refine Integrable.of_mem_Icc 0 ((2 * M) ^ 2)
    hf_cont.stronglyMeasurable.integral_prod_right'.aemeasurable
    (ae_of_all _ fun eta => ⟨integral_nonneg fun _ => sq_nonneg _, ?_⟩)
  have hc : Continuous (fun z : ℝ × ℝ => D (z.1 + eta) z.2 - z.1) :=
    (hD_cont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).sub continuous_fst
  have hbd : ∀ᵐ z ∂rho, |D (z.1 + eta) z.2 - z.1| ≤ 2 * M :=
    hae.mono fun z hz => by linarith [abs_sub (D (z.1 + eta) z.2) z.1, hD_bound (z.1 + eta) z.2]
  exact (integral_mono_ae (integrable_sq_of_bound (2 * M) (by positivity) hc.aemeasurable hbd)
    (integrable_const ((2 * M) ^ 2)) (hbd.mono fun z hz => by
      nlinarith [sq_abs (D (z.1 + eta) z.2 - z.1), abs_nonneg (D (z.1 + eta) z.2 - z.1)])).trans_eq
    (by simp)

/-- Slice-by-slice Wasserstein stability of the 1D denoiser loss:
$|\mathcal{J}_{\mu^{(1/N)}}(D; \eta) - \mathcal{J}_\mu(D; \eta)| \le
\frac{8 M (L^\ast + 1)(K_m + 1)}{N}$. -/
theorem abs_toy1DenoiserSliceLoss_sub_le {m : ℝ → ℝ} {Km Lstar : ℝ≥0}
    (hm : LipschitzWith Km m) {D : ℝ → ℝ → ℝ}
    (hD_lip : LipschitzWith Lstar (fun p : ℝ × ℝ => D p.1 p.2))
    {M : ℝ} (hM : |m 0| + (Km : ℝ) + 1 ≤ M) (hD_bound : ∀ w uBar, |D w uBar| ≤ M)
    (N : ℕ) (hN : 0 < N) (eta : ℝ) :
    |toy1DenoiserSliceLoss (toy1EmpiricalMeasure m N) D eta -
        toy1DenoiserSliceLoss (toy1LimitMeasure m) D eta| ≤
      8 * M * ((Lstar : ℝ) + 1) * ((Km : ℝ) + 1) / (N : ℝ) := by
  have hM_nn : 0 ≤ M := by linarith [abs_nonneg (m 0), NNReal.coe_nonneg Km]
  set h : ℝ × ℝ → ℝ := fun z => min |D (z.1 + eta) z.2 - z.1| (2 * M)
  set phi : ℝ × ℝ → ℝ := fun z => (h z) ^ 2
  have hphi_lip : LipschitzWith (Real.toNNReal (4 * M) * (Lstar + 1)) phi := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_; rw [Real.dist_eq]
    have hdiff_h : |h p - h q| ≤ ((Lstar : ℝ) + 1) * dist p q := by
      have hmin := (LipschitzWith.id.min_const (2 * M)).dist_le_mul
        |D (p.1 + eta) p.2 - p.1| |D (q.1 + eta) q.2 - q.1|
      simp only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq] at hmin
      have habs := abs_abs_sub_abs_le_abs_sub (D (p.1 + eta) p.2 - p.1) (D (q.1 + eta) q.2 - q.1)
      have htri : |(D (p.1 + eta) p.2 - p.1) - (D (q.1 + eta) q.2 - q.1)| ≤
          |D (p.1 + eta) p.2 - D (q.1 + eta) q.2| + |p.1 - q.1| := by
        simpa [sub_sub_sub_comm] using abs_sub (D (p.1 + eta) p.2 - D (q.1 + eta) q.2) (p.1 - q.1)
      have hD_pq : |D (p.1 + eta) p.2 - D (q.1 + eta) q.2| ≤ (Lstar : ℝ) * dist p q := by
        have hde : dist (p.1 + eta, p.2) (q.1 + eta, q.2) = dist p q := by
          simp [Prod.dist_eq, dist_add_right]
        simpa [Real.dist_eq, hde] using hD_lip.dist_le_mul (p.1 + eta, p.2) (q.1 + eta, q.2)
      have hpq1 : |p.1 - q.1| ≤ dist p q := by rw [← Real.dist_eq]; exact le_max_left _ _
      linarith
    dsimp [phi]; rw [show (h p) ^ 2 - (h q) ^ 2 = (h p + h q) * (h p - h q) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (le_min (abs_nonneg _) (by positivity))
        (le_min (abs_nonneg _) (by positivity)))]
    refine (mul_le_mul (add_le_add (min_le_right _ _) (min_le_right _ _)) hdiff_h
      (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [max_eq_left (by positivity : (0 : ℝ) ≤ 4 * M)]; ring
  have hslice_eq : ∀ {rho : Measure (ℝ × ℝ)}, (∀ᵐ z ∂rho, |z.1| ≤ M) →
      toy1DenoiserSliceLoss rho D eta = ∫ z, phi z ∂rho := fun hae =>
    integral_congr_ae (hae.mono fun z hz => by
      have hb : |D (z.1 + eta) z.2 - z.1| ≤ 2 * M := by
        linarith [abs_sub (D (z.1 + eta) z.2) z.1, hD_bound (z.1 + eta) z.2]
      dsimp [phi, h]; rw [min_eq_left hb, sq_abs])
  rw [hslice_eq ((ae_mem_toy1EmpiricalMeasure hm N hM).mono fun _ h => h.1),
    hslice_eq ((ae_mem_toy1LimitMeasure hm hM).mono fun _ h => h.1)]
  refine (lem_1d_statlim_le hm hphi_lip N hN).trans_eq ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal (4 * M) (by positivity)]; push_cast; ring

/-- Wasserstein stability of the full 1D denoiser training objective over any noise probability
distribution $\gamma$: $|\mathcal{J}_{\mu^{(1/N)}}(D; \gamma) - \mathcal{J}_\mu(D; \gamma)| \le
\frac{8 M (L^\ast + 1)(K_m + 1)}{N}$. -/
theorem abs_toy1DenoiserLoss_sub_le {m : ℝ → ℝ} {Km Lstar : ℝ≥0}
    (hm : LipschitzWith Km m) {D : ℝ → ℝ → ℝ}
    (hD_lip : LipschitzWith Lstar (fun p : ℝ × ℝ => D p.1 p.2))
    {M : ℝ} (hM : |m 0| + (Km : ℝ) + 1 ≤ M) (hD_bound : ∀ w uBar, |D w uBar| ≤ M)
    (N : ℕ) (hN : 0 < N) (gamma : Measure ℝ) [IsProbabilityMeasure gamma] :
    |toy1DenoiserLoss (toy1EmpiricalMeasure m N) gamma D -
        toy1DenoiserLoss (toy1LimitMeasure m) gamma D| ≤
      8 * M * ((Lstar : ℝ) + 1) * ((Km : ℝ) + 1) / (N : ℝ) := by
  have hM_nn : 0 ≤ M := by linarith [abs_nonneg (m 0), NNReal.coe_nonneg Km]
  have := isProbabilityMeasure_toy1EmpiricalMeasure hm.continuous N
  have := isProbabilityMeasure_toy1LimitMeasure hm.continuous
  have hint_emp := integrable_toy1DenoiserSliceLoss
    ((ae_mem_toy1EmpiricalMeasure hm N hM).mono fun _ hz => hz.1)
    hD_lip.continuous hD_bound hM_nn gamma
  have hint_lim := integrable_toy1DenoiserSliceLoss
    ((ae_mem_toy1LimitMeasure hm hM).mono fun _ hz => hz.1)
    hD_lip.continuous hD_bound hM_nn gamma
  rw [toy1DenoiserLoss, toy1DenoiserLoss, ← integral_sub hint_emp hint_lim]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hint_emp.sub hint_lim).norm
    (integrable_const _) (fun eta => abs_toy1DenoiserSliceLoss_sub_le hm hD_lip hM hD_bound N hN
      eta)).trans_eq ?_)
  rw [integral_const, probReal_univ, one_smul]

private theorem optimalDenoiser_real_eq (rho : Measure ℝ) (w sigma : ℝ) :
    optimalDenoiser rho sigma w = toy1MeasureDenoiser rho w sigma := by
  rw [optimalDenoiser_eq_inv_partitionFun_smul, toy1MeasureDenoiser_def,
    partitionFun_def, smul_eq_mul, inv_mul_eq_div]
  simp_rw [show ∀ u : ℝ, gaussianWeight sigma u w = toy1GaussianWeight w sigma u from fun u => by
    rw [gaussianWeight_def, toy1GaussianWeight_def, Real.norm_eq_abs, sq_abs],
    smul_eq_mul, mul_comm _ (_ : ℝ)]

private theorem toy1LimitOptDenoiser_bound_of_mem_Icc {m : ℝ → ℝ} {Km : ℝ≥0}
    (hm : LipschitzWith Km m) {M : ℝ} (hM : |m 0| + (Km : ℝ) + 1 ≤ M)
    (w uBar sigma : ℝ) (hu : uBar ∈ Set.Icc (0 : ℝ) 1) :
    |toy1LimitOptDenoiser m w uBar sigma| ≤ M := by
  have hmem := toy1LimitOptDenoiser_mem_Icc m w uBar sigma
  have hm_b := abs_m_le_of_mem_Icc hm hu
  exact abs_le.mpr ⟨by linarith [hmem.1, (abs_le.mp hm_b).1],
    by linarith [hmem.2, (abs_le.mp hm_b).2]⟩

private theorem integral_toy1LimitMeasure_eq_base {m : ℝ → ℝ} (hm : Continuous m)
    {F : ℝ × ℝ → ℝ} (hF_meas : Measurable F) (hF_int : Integrable F (toy1LimitMeasure m)) :
    (∫ z, F z ∂toy1LimitMeasure m) =
        ∫ uBar, (∫ y, F (m uBar + y, uBar) ∂uniformMeasure (-1) 1) ∂uniformMeasure 0 1 ∧
      Integrable (fun uBar => ∫ y, F (m uBar + y, uBar) ∂uniformMeasure (-1) 1)
        (uniformMeasure 0 1) := by
  have := isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  have hmap : Integrable (fun p : ℝ × ℝ => F (m p.1 + p.2, p.1))
      ((uniformMeasure 0 1).prod (uniformMeasure (-1) 1)) := by
    rw [toy1LimitMeasure_def] at hF_int
    exact (integrable_map_measure hF_meas.aestronglyMeasurable (by fun_prop)).mp hF_int
  exact ⟨by rw [toy1LimitMeasure_def, integral_map (by fun_prop) hF_meas.aestronglyMeasurable,
      MeasureTheory.integral_prod _ hmap], hmap.integral_prod_left⟩

private theorem integrable_sub_toy1LimitOptDenoiser {m : ℝ → ℝ} {Km Lstar : ℝ≥0}
    (hm : LipschitzWith Km m) (sigma : ℝ)
    {M : ℝ} (hM : |m 0| + (Km : ℝ) + 1 ≤ M) {D : ℝ → ℝ → ℝ}
    (hD : IsToy1BoundedDenoiser Lstar M D) (gamma : Measure ℝ) [IsProbabilityMeasure gamma] :
    (∀ z : ℝ × ℝ, Integrable (fun eta : ℝ =>
        (D (z.1 + eta) z.2 - toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2) gamma) ∧
      Integrable (fun z : ℝ × ℝ => ∫ eta : ℝ,
        (D (z.1 + eta) z.2 - toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2 ∂gamma)
        (toy1LimitMeasure m) := by
  have := isProbabilityMeasure_toy1LimitMeasure hm.continuous
  have hM_nn : 0 ≤ M := by linarith [abs_nonneg (m 0), NNReal.coe_nonneg Km]
  have hD_opt_cont := continuous_toy1LimitOptDenoiser hm.continuous sigma
  have hint_in : ∀ z : ℝ × ℝ, Integrable (fun eta : ℝ =>
      (D (z.1 + eta) z.2 - toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2) gamma :=
    fun z => integrable_sq_of_bound (M + |m z.2| + 1) (by positivity)
      (((hD.1.continuous.comp ((continuous_const.add continuous_id).prodMk continuous_const)).sub
        (hD_opt_cont.comp ((continuous_const.add continuous_id).prodMk
          continuous_const))).aemeasurable)
      (ae_of_all _ fun eta => by
        have hmem := toy1LimitOptDenoiser_mem_Icc m (z.1 + eta) z.2 sigma
        have hob : |toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma| ≤ |m z.2| + 1 :=
          abs_le.mpr ⟨by linarith [hmem.1, neg_le_abs (m z.2)],
            by linarith [hmem.2, le_abs_self (m z.2)]⟩
        linarith [abs_sub (D (z.1 + eta) z.2) (toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma),
          hD.2 (z.1 + eta) z.2])
  refine ⟨hint_in, Integrable.of_mem_Icc 0 ((2 * M) ^ 2)
    (((hD.1.continuous.comp ((continuous_fst.fst.add continuous_snd).prodMk
      continuous_fst.snd)).sub (hD_opt_cont.comp ((continuous_fst.fst.add continuous_snd).prodMk
        continuous_fst.snd))).pow 2).stronglyMeasurable.integral_prod_right'.aemeasurable ?_⟩
  refine (ae_mem_toy1LimitMeasure hm hM).mono fun z hz => ⟨integral_nonneg fun _ => sq_nonneg _, ?_⟩
  refine (integral_mono (hint_in z) (integrable_const ((2 * M) ^ 2)) fun eta => ?_).trans_eq
    (by simp)
  have hd : |D (z.1 + eta) z.2 - toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma| ≤ 2 * M := by
    linarith [abs_sub (D (z.1 + eta) z.2) (toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma),
      hD.2 (z.1 + eta) z.2, toy1LimitOptDenoiser_bound_of_mem_Icc hm hM (z.1 + eta) z.2 sigma hz.2]
  nlinarith [sq_abs (D (z.1 + eta) z.2 - toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma),
    abs_nonneg (D (z.1 + eta) z.2 - toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma)]

private theorem toy1DenoiserLoss_sub_opt_eq {m : ℝ → ℝ} {Km Lstar : ℝ≥0}
    (hm : LipschitzWith Km m) {sigma : ℝ} (hsig : sigma ≠ 0)
    {M : ℝ} (hM : |m 0| + (Km : ℝ) + 1 ≤ M) {D : ℝ → ℝ → ℝ}
    (hD : IsToy1BoundedDenoiser Lstar M D) :
    let gamma := ProbabilityTheory.gaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩
    toy1DenoiserLoss (toy1LimitMeasure m) gamma D -
        toy1DenoiserLoss (toy1LimitMeasure m) gamma
          (fun w uBar => toy1LimitOptDenoiser m w uBar sigma) =
      ∫ z : ℝ × ℝ, ∫ eta : ℝ,
        (D (z.1 + eta) z.2 - toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2
          ∂gamma ∂toy1LimitMeasure m := by
  intro gamma
  have hprob_gamma : IsProbabilityMeasure gamma :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩
  have hgamma : gamma = gaussianNoiseMeasure ℝ sigma := (gaussianNoiseMeasure_real_eq sigma).symm
  have := isProbabilityMeasure_toy1LimitMeasure hm.continuous
  have := isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  have hae_lim := ae_mem_toy1LimitMeasure hm hM
  have hM_nn : 0 ≤ M := by linarith [abs_nonneg (m 0), NNReal.coe_nonneg Km]
  set ν₀ := uniformMeasure (-1) 1
  set D_opt : ℝ → ℝ → ℝ := fun w uBar => toy1LimitOptDenoiser m w uBar sigma
  have hD_opt_cont := continuous_toy1LimitOptDenoiser hm.continuous sigma
  have hloss_iter : ∀ F : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ => F p.1 p.2) →
      (∀ w uBar, uBar ∈ Set.Icc (0 : ℝ) 1 → |F w uBar| ≤ M) →
      toy1DenoiserLoss (toy1LimitMeasure m) gamma F =
        (∫ uBar, (∫ y, ∫ eta, (F (m uBar + y + eta) uBar - (m uBar + y)) ^ 2 ∂gamma ∂ν₀)
          ∂uniformMeasure 0 1) ∧
      Integrable (fun uBar => ∫ y, ∫ eta,
        (F (m uBar + y + eta) uBar - (m uBar + y)) ^ 2 ∂gamma ∂ν₀) (uniformMeasure 0 1) := by
    intro F hF_cont hF_bound
    have hg0_cont : Continuous (fun q : (ℝ × ℝ) × ℝ => F (q.1.1 + q.2) q.1.2 - q.1.1) :=
      (hF_cont.comp ((continuous_fst.fst.add continuous_snd).prodMk continuous_fst.snd)).sub
        continuous_fst.fst
    have hprod_int : Integrable (fun q : (ℝ × ℝ) × ℝ => (F (q.1.1 + q.2) q.1.2 - q.1.1) ^ 2)
        ((toy1LimitMeasure m).prod gamma) :=
      integrable_sq_of_bound (2 * M) (by positivity) hg0_cont.aemeasurable
        ((Measure.quasiMeasurePreserving_fst.ae hae_lim).mono fun q hq => by
          linarith [abs_sub (F (q.1.1 + q.2) q.1.2) q.1.1, hF_bound (q.1.1 + q.2) q.1.2 hq.2, hq.1])
    have hswap : toy1DenoiserLoss (toy1LimitMeasure m) gamma F =
        ∫ z : ℝ × ℝ, ∫ eta : ℝ, (F (z.1 + eta) z.2 - z.1) ^ 2 ∂gamma ∂toy1LimitMeasure m := by
      rw [toy1DenoiserLoss_def]; exact (MeasureTheory.integral_integral_swap hprod_int).symm
    have hit := integral_toy1LimitMeasure_eq_base hm.continuous
      (hg0_cont.pow 2).stronglyMeasurable.integral_prod_right'.measurable
      hprod_int.integral_prod_left
    exact ⟨hswap.trans hit.1, hit.2⟩
  have h1 := hloss_iter D hD.1.continuous fun w uBar _ => hD.2 w uBar
  have h2 := hloss_iter D_opt hD_opt_cont fun w uBar hu =>
    toy1LimitOptDenoiser_bound_of_mem_Icc hm hM w uBar sigma hu
  have hν₀2 : Integrable (fun y : ℝ => ‖y‖ ^ 2) ν₀ :=
    integrable_uniformMeasure ((continuous_id.norm.pow 2).integrableOn_Ioc)
  have hopt_base : optimalDenoiser ν₀ sigma = fun w => toy1BaseOptDenoiser w sigma := funext
    fun w => (optimalDenoiser_real_eq ν₀ w sigma).trans (toy1BaseOptDenoiser_def w sigma).symm
  have hslice_eq : ∀ uBar : ℝ,
      (∫ y, ∫ eta, (D (m uBar + y + eta) uBar - (m uBar + y)) ^ 2 ∂gamma ∂ν₀) -
        (∫ y, ∫ eta, (D_opt (m uBar + y + eta) uBar - (m uBar + y)) ^ 2 ∂gamma ∂ν₀) =
      ∫ y, ∫ eta, (D (m uBar + y + eta) uBar - D_opt (m uBar + y + eta) uBar) ^ 2 ∂gamma ∂ν₀ :=
    fun uBar => by
      set D_s : ℝ → ℝ := fun w => D (m uBar + w) uBar - m uBar
      have hDs_meas : Measurable D_s :=
        ((hD.1.continuous.comp ((continuous_const.add continuous_id).prodMk continuous_const)).sub
          continuous_const).measurable
      have hae_ν₀ : ∀ᵐ y ∂ν₀, y ∈ Set.Icc (-1 : ℝ) 1 :=
        ae_mem_Ioc_uniformMeasure.mono fun _ hy => Set.Ioc_subset_Icc_self hy
      have hDs_int : Integrable (fun q : ℝ × ℝ => ‖D_s (q.1 + q.2) - q.1‖ ^ 2)
          (ν₀.prod (gaussianNoiseMeasure ℝ sigma)) := by
        have hc : Continuous (fun q : ℝ × ℝ => D_s (q.1 + q.2) - q.1) :=
          ((hD.1.continuous.comp ((continuous_const.add (continuous_fst.add continuous_snd)).prodMk
            continuous_const)).sub continuous_const).sub continuous_fst
        simp_rw [Real.norm_eq_abs, sq_abs]
        refine integrable_sq_of_bound (M + |m uBar| + 1) (by positivity) hc.aemeasurable
          ((Measure.quasiMeasurePreserving_fst.ae hae_ν₀).mono fun q hq => ?_)
        have hq1 : |q.1| ≤ 1 := abs_le.mpr hq
        have hdm : |m uBar + q.1| ≤ |m uBar| + 1 := (abs_add_le (m uBar) q.1).trans (by linarith)
        rw [show D_s (q.1 + q.2) - q.1 = D (m uBar + (q.1 + q.2)) uBar - (m uBar + q.1) by
          dsimp [D_s]; ring]
        linarith [abs_sub (D (m uBar + (q.1 + q.2)) uBar) (m uBar + q.1),
          hD.2 (m uBar + (q.1 + q.2)) uBar]
      have hlem := (lem_Dformula hν₀2 hsig hDs_meas hDs_int).1
      rw [hopt_base, uncondDenoisingLoss_def, uncondDenoisingLoss_def, ← hgamma] at hlem
      simp_rw [Real.norm_eq_abs, sq_abs] at hlem
      have he1 : ∀ y eta, D_s (y + eta) - y = D (m uBar + y + eta) uBar - (m uBar + y) :=
        fun y eta => by dsimp [D_s]; rw [show m uBar + (y + eta) = m uBar + y + eta by ring]; ring
      have he2 : ∀ y eta, toy1BaseOptDenoiser (y + eta) sigma - y =
          D_opt (m uBar + y + eta) uBar - (m uBar + y) := fun y eta => by
        dsimp [D_opt]; rw [toy1LimitOptDenoiser_eq_add_base,
          show m uBar + y + eta - m uBar = y + eta by ring]; ring
      have he3 : ∀ y eta, D_s (y + eta) - toy1BaseOptDenoiser (y + eta) sigma =
          D (m uBar + y + eta) uBar - D_opt (m uBar + y + eta) uBar := fun y eta => by
        dsimp [D_s, D_opt]; rw [toy1LimitOptDenoiser_eq_add_base,
          show m uBar + (y + eta) = m uBar + y + eta by ring,
          show m uBar + y + eta - m uBar = y + eta by ring]; ring
      simp_rw [he1, he2, he3] at hlem; exact hlem
  have hdiff_cont : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      (D (q.1.1 + q.2) q.1.2 - D_opt (q.1.1 + q.2) q.1.2) ^ 2) :=
    ((hD.1.continuous.comp ((continuous_fst.fst.add continuous_snd).prodMk continuous_fst.snd)).sub
      (hD_opt_cont.comp ((continuous_fst.fst.add continuous_snd).prodMk continuous_fst.snd))).pow 2
  have hit_diff := (integral_toy1LimitMeasure_eq_base hm.continuous
    hdiff_cont.stronglyMeasurable.integral_prod_right'.measurable
    (integrable_sub_toy1LimitOptDenoiser hm sigma hM hD gamma).2).1
  rw [h1.1, h2.1, ← integral_sub h1.2 h2.2]; simp_rw [hslice_eq]; exact hit_diff.symm

private lemma abs_le_of_isToy1ConstrainedDenoiser {m : ℝ → ℝ} {Km Lstar : ℝ≥0}
    (hm : LipschitzWith Km m) (N : ℕ) {sigma : ℝ} (hsig : sigma ≠ 0)
    {D : ℝ → ℝ → ℝ} (hD : IsToy1ConstrainedDenoiser m N Lstar
      (ProbabilityTheory.gaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩) D) :
    ∀ w : ℝ, ∀ uBar ∈ Set.Icc (0 : ℝ) 1, |D w uBar| ≤ |m 0| + (Km : ℝ) + 1 := by
  set M₀ : ℝ := |m 0| + (Km : ℝ) + 1
  have hM₀_nn : 0 ≤ M₀ := by positivity
  set gamma := ProbabilityTheory.gaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩
  have hprob_gamma : IsProbabilityMeasure gamma :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩
  have hprob_u01 : IsProbabilityMeasure (uniformMeasure 0 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  have hgamma_gauss : ProbabilityTheory.IsGaussian gamma :=
    ProbabilityTheory.isGaussian_gaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩
  have heta2 : Integrable (fun eta : ℝ => eta ^ 2) gamma := by
    have hmem := ProbabilityTheory.IsGaussian.memLp_id gamma 2 (by simp)
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm aemeasurable_id.aestronglyMeasurable).mp hmem
  have hloss_eq : ∀ F : ℝ → ℝ → ℝ,
      LipschitzWith Lstar (fun p : ℝ × ℝ => F p.1 p.2) →
      Integrable (fun p : ℝ × ℝ => (F (toy1Map m N p.1 + p.2) p.1 - toy1Map m N p.1) ^ 2)
        ((uniformMeasure 0 1).prod gamma) ∧
      toy1DenoiserLoss (toy1EmpiricalMeasure m N) gamma F =
        ∫ p : ℝ × ℝ, (F (toy1Map m N p.1 + p.2) p.1 - toy1Map m N p.1) ^ 2
          ∂((uniformMeasure 0 1).prod gamma) := by
    intro F hF_lip
    have hcont : Continuous (fun p : ℝ × ℝ =>
        (F (toy1Map m N p.1 + p.2) p.1 - toy1Map m N p.1) ^ 2) :=
      ((hF_lip.continuous.comp (((continuous_toy1Map hm.continuous N).comp
        continuous_fst).add continuous_snd |>.prodMk continuous_fst)).sub
        ((continuous_toy1Map hm.continuous N).comp continuous_fst)).pow 2
    set C : ℝ := (Lstar : ℝ) * (M₀ + 1) + |F 0 0| + M₀
    have hdom : Integrable (fun p : ℝ × ℝ => 2 * C ^ 2 + 2 * (Lstar : ℝ) ^ 2 * p.2 ^ 2)
        ((uniformMeasure 0 1).prod gamma) :=
      (integrable_const (2 * C ^ 2)).add
        ((heta2.comp_snd (uniformMeasure 0 1)).const_mul (2 * (Lstar : ℝ) ^ 2))
    have hae_u : ∀ᵐ p ∂((uniformMeasure 0 1).prod gamma), p.1 ∈ Set.Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae
        (ae_mem_Ioc_uniformMeasure.mono fun _ hy => Set.Ioc_subset_Icc_self hy)
    have hint : Integrable (fun p : ℝ × ℝ =>
        (F (toy1Map m N p.1 + p.2) p.1 - toy1Map m N p.1) ^ 2)
        ((uniformMeasure 0 1).prod gamma) := by
      refine hdom.mono' hcont.aestronglyMeasurable (hae_u.mono fun p hp => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hu_b : |toy1Map m N p.1| ≤ M₀ := by
        rw [toy1Map_apply, ← toy1OscillatoryS_apply]
        have hm_b := abs_m_le_of_mem_Icc hm hp
        have hs_b := abs_toy1OscillatoryS_le_one N p.1
        linarith [abs_add_le (m p.1) (toy1OscillatoryS N p.1)]
      have hp1_b : |p.1| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
      have hdist : dist (toy1Map m N p.1 + p.2, p.1) ((0 : ℝ), (0 : ℝ)) ≤
          (M₀ + 1) + |p.2| := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
        have h1 : |toy1Map m N p.1 + p.2| ≤ (M₀ + 1) + |p.2| := by
          linarith [abs_add_le (toy1Map m N p.1) p.2]
        have h2 : |p.1| ≤ (M₀ + 1) + |p.2| := by linarith [abs_nonneg p.2]
        exact max_le h1 h2
      have hF_diff : |F (toy1Map m N p.1 + p.2) p.1 - F 0 0| ≤
          (Lstar : ℝ) * ((M₀ + 1) + |p.2|) := by
        have := hF_lip.dist_le_mul (toy1Map m N p.1 + p.2, p.1) ((0 : ℝ), (0 : ℝ))
        rw [Real.dist_eq] at this
        exact this.trans (mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg Lstar))
      have habs : |F (toy1Map m N p.1 + p.2) p.1 - toy1Map m N p.1| ≤
          C + (Lstar : ℝ) * |p.2| := by
        have htri1 := abs_sub (F (toy1Map m N p.1 + p.2) p.1) (toy1Map m N p.1)
        have htri2 : |F (toy1Map m N p.1 + p.2) p.1| ≤ |F 0 0| +
            |F (toy1Map m N p.1 + p.2) p.1 - F 0 0| := by
          have := abs_add_le (F 0 0) (F (toy1Map m N p.1 + p.2) p.1 - F 0 0)
          rw [add_sub_cancel] at this; linarith
        dsimp only [C]; nlinarith
      have hsq : (F (toy1Map m N p.1 + p.2) p.1 - toy1Map m N p.1) ^ 2 ≤
          2 * C ^ 2 + 2 * (Lstar : ℝ) ^ 2 * p.2 ^ 2 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs] at h1
        have h2 : (C + (Lstar : ℝ) * |p.2|) ^ 2 ≤ 2 * C ^ 2 + 2 * (Lstar : ℝ) ^ 2 * p.2 ^ 2 := by
          have h3 : 0 ≤ (C - (Lstar : ℝ) * |p.2|) ^ 2 := sq_nonneg _
          nlinarith [sq_abs p.2]
        exact h1.trans h2
      exact hsq
    have hmap_emp : ∀ eta : ℝ,
        toy1DenoiserSliceLoss (toy1EmpiricalMeasure m N) F eta =
          ∫ uBar : ℝ, (F (toy1Map m N uBar + eta) uBar - toy1Map m N uBar) ^ 2
            ∂uniformMeasure 0 1 := fun eta => by
      rw [toy1DenoiserSliceLoss_def, toy1EmpiricalMeasure_def]
      have haem : AEMeasurable (fun uBar => (toy1Map m N uBar, uBar)) (uniformMeasure 0 1) :=
        ((continuous_toy1Map hm.continuous N).prodMk continuous_id).measurable.aemeasurable
      have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ => (F (z.1 + eta) z.2 - z.1) ^ 2)
          ((uniformMeasure 0 1).map (fun uBar => (toy1Map m N uBar, uBar))) :=
        (((hF_lip.continuous.comp ((continuous_fst.add continuous_const).prodMk
          continuous_snd)).sub continuous_fst).pow 2).aestronglyMeasurable
      exact integral_map haem hmeas
    refine ⟨hint, ?_⟩
    rw [toy1DenoiserLoss_def]
    simp_rw [hmap_emp]
    have hint' : Integrable (Function.uncurry fun eta uBar : ℝ =>
        (F (toy1Map m N uBar + eta) uBar - toy1Map m N uBar) ^ 2)
        (gamma.prod (uniformMeasure 0 1)) := by
      have hmp := Measure.measurePreserving_swap (μ := gamma) (ν := uniformMeasure 0 1)
      exact (hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hint
    rw [MeasureTheory.integral_integral_swap hint', ← MeasureTheory.integral_prod _ hint]
  by_contra! hcontra
  obtain ⟨w₀, uBar₀, huBar₀, hw₀⟩ := hcontra
  set D_c : ℝ → ℝ → ℝ := fun w uBar => radialClamp M₀ (D w uBar)
  have hDc_lip : LipschitzWith Lstar (fun p : ℝ × ℝ => D_c p.1 p.2) := by
    have h1 := (lipschitzWith_radialClamp (E := ℝ) hM₀_nn).comp hD.1
    simpa [one_mul, Function.comp_def, D_c] using h1
  obtain ⟨hint_D, hloss_D⟩ := hloss_eq D hD.1
  obtain ⟨hint_Dc, hloss_Dc⟩ := hloss_eq D_c hDc_lip
  set phi : ℝ × ℝ → ℝ := fun p =>
    (D (toy1Map m N p.1 + p.2) p.1 - toy1Map m N p.1) ^ 2 -
      (D_c (toy1Map m N p.1 + p.2) p.1 - toy1Map m N p.1) ^ 2
  have hphi_cont : Continuous phi :=
    (((hD.1.continuous.comp (((continuous_toy1Map hm.continuous N).comp
      continuous_fst).add continuous_snd |>.prodMk continuous_fst)).sub
      ((continuous_toy1Map hm.continuous N).comp continuous_fst)).pow 2).sub
      (((hDc_lip.continuous.comp (((continuous_toy1Map hm.continuous N).comp
        continuous_fst).add continuous_snd |>.prodMk continuous_fst)).sub
        ((continuous_toy1Map hm.continuous N).comp continuous_fst)).pow 2)
  have hphi_int : Integrable phi ((uniformMeasure 0 1).prod gamma) := hint_D.sub hint_Dc
  have hphi_nn : ∀ᵐ p ∂((uniformMeasure 0 1).prod gamma), 0 ≤ phi p := by
    refine (Measure.quasiMeasurePreserving_fst.ae
      (ae_mem_Ioc_uniformMeasure.mono fun _ hy => Set.Ioc_subset_Icc_self hy)).mono fun p hp => ?_
    have hu_b : ‖toy1Map m N p.1‖ ≤ M₀ := by
      rw [Real.norm_eq_abs, toy1Map_apply, ← toy1OscillatoryS_apply]
      have hm_b := abs_m_le_of_mem_Icc hm hp
      have hs_b := abs_toy1OscillatoryS_le_one N p.1
      linarith [abs_add_le (m p.1) (toy1OscillatoryS N p.1)]
    have hrc := norm_radialClamp_sub_le (E := ℝ) hM₀_nn hu_b (D (toy1Map m N p.1 + p.2) p.1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hrc
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hrc 2
    rw [sq_abs, sq_abs] at hsq
    dsimp only [phi, D_c]; linarith
  set eta₀ : ℝ := w₀ - toy1Map m N uBar₀
  have hphi_pos₀ : 0 < phi (uBar₀, eta₀) := by
    have hu₀_b : ‖toy1Map m N uBar₀‖ ≤ M₀ := by
      rw [Real.norm_eq_abs, toy1Map_apply, ← toy1OscillatoryS_apply]
      have hm_b := abs_m_le_of_mem_Icc hm huBar₀
      have hs_b := abs_toy1OscillatoryS_le_one N uBar₀
      linarith [abs_add_le (m uBar₀) (toy1OscillatoryS N uBar₀)]
    have hw₀' : M₀ < ‖D (toy1Map m N uBar₀ + eta₀) uBar₀‖ := by
      rw [Real.norm_eq_abs, show toy1Map m N uBar₀ + eta₀ = w₀ by dsimp [eta₀]; ring]
      exact hw₀
    have hpyth := norm_radialClamp_sub_sq_add_le (E := ℝ) hM₀_nn hu₀_b hw₀'
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hpyth
    have hgap : 0 < (|D (toy1Map m N uBar₀ + eta₀) uBar₀| - M₀) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr (by simpa [Real.norm_eq_abs] using hw₀'))
    dsimp only [phi, D_c]
    exact sub_pos.mpr (lt_of_lt_of_le (lt_add_of_pos_right _ hgap) hpyth)
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.continuousAt_iff.mp hphi_cont.continuousAt (phi (uBar₀, eta₀)) hphi_pos₀
  set a : ℝ := max 0 (uBar₀ - r)
  set b : ℝ := min 1 (uBar₀ + r)
  have hab : a < b := by
    dsimp only [a, b]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨zero_lt_one, by linarith [huBar₀.1]⟩,
      ⟨by linarith [huBar₀.2], by linarith⟩⟩
  have hab_sub : Set.Ioo a b ⊆ Set.Ioc (0 : ℝ) 1 := fun u ⟨hua, hub⟩ =>
    ⟨lt_of_le_of_lt (le_max_left 0 (uBar₀ - r)) hua,
      le_trans hub.le (min_le_left 1 (uBar₀ + r))⟩
  have hrect_sub : Set.Ioo a b ×ˢ Set.Ioo (eta₀ - r) (eta₀ + r) ⊆ Function.support phi := by
    intro p ⟨hp1, hp2⟩
    have hdist : dist p (uBar₀, eta₀) < r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : |p.1 - uBar₀| < r := abs_lt.mpr
        ⟨by linarith [hp1.1, le_max_right (0 : ℝ) (uBar₀ - r)],
          by linarith [hp1.2, min_le_right (1 : ℝ) (uBar₀ + r)]⟩
      have h2 : |p.2 - eta₀| < r := abs_lt.mpr ⟨by linarith [hp2.1], by linarith [hp2.2]⟩
      exact max_lt h1 h2
    have hlt := hr_ball hdist
    rw [Real.dist_eq] at hlt
    exact ne_of_gt (by linarith [abs_lt.mp hlt])
  have hu01_pos : 0 < uniformMeasure 0 1 (Set.Ioo a b) := by
    rw [uniformMeasure_apply, Set.inter_eq_left.mpr hab_sub, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have hgamma_pos : 0 < gamma (Set.Ioo (eta₀ - r) (eta₀ + r)) := by
    have hgamma_eq : gamma = (ProbabilityTheory.stdGaussian ℝ).map (fun z : ℝ => sigma • z) := by
      dsimp only [gamma]
      rw [← gaussianNoiseMeasure_real_eq sigma, gaussianNoiseMeasure_def]
    rw [hgamma_eq, Measure.map_apply (measurable_const_smul sigma) measurableSet_Ioo]
    set S : Set ℝ := (fun z : ℝ => sigma • z) ⁻¹' Set.Ioo (eta₀ - r) (eta₀ + r)
    have hS_open : IsOpen S := isOpen_Ioo.preimage (continuous_const_smul sigma)
    have hz₀ : sigma⁻¹ * eta₀ ∈ S := by
      change sigma • (sigma⁻¹ * eta₀) ∈ Set.Ioo (eta₀ - r) (eta₀ + r)
      rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hsig, one_mul]
      exact ⟨by linarith, by linarith⟩
    exact (Measure.mem_support_iff_forall _).mp
      (by rw [TauCeti.Probability.support_stdGaussian ℝ]; exact Set.mem_univ _)
      S (hS_open.mem_nhds hz₀)
  have hsupp_pos : 0 < ((uniformMeasure 0 1).prod gamma) (Function.support phi) := by
    refine lt_of_lt_of_le ?_ (measure_mono hrect_sub)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hu01_pos.ne' hgamma_pos.ne'
  have hint_pos : 0 < ∫ p : ℝ × ℝ, phi p ∂((uniformMeasure 0 1).prod gamma) :=
    (integral_pos_iff_support_of_nonneg_ae hphi_nn hphi_int).mpr hsupp_pos
  have hloss_lt : toy1DenoiserLoss (toy1EmpiricalMeasure m N) gamma D_c <
      toy1DenoiserLoss (toy1EmpiricalMeasure m N) gamma D := by
    rw [hloss_D, hloss_Dc]
    have hsub : (∫ p : ℝ × ℝ, (D (toy1Map m N p.1 + p.2) p.1 - toy1Map m N p.1) ^ 2
          ∂((uniformMeasure 0 1).prod gamma)) -
        (∫ p : ℝ × ℝ, (D_c (toy1Map m N p.1 + p.2) p.1 - toy1Map m N p.1) ^ 2
          ∂((uniformMeasure 0 1).prod gamma)) =
        ∫ p : ℝ × ℝ, phi p ∂((uniformMeasure 0 1).prod gamma) :=
      (integral_sub hint_D hint_Dc).symm
    linarith
  exact absurd (hD.2 D_c hDc_lip) (not_le_of_gt hloss_lt)

/-- Non-asymptotic $L^2$ error bound for the constrained empirical denoiser $D^\Delta$ and the
perturbed optimal denoiser $\tilde{D}^\Delta$:
$\mathbb{E}_{(u, \bar{u}) \sim \mu} \mathbb{E}_{\eta \sim \mathcal{N}(0,\sigma^2)}
[|D^\Delta(u + \eta, \bar{u}) - \tilde{D}^\Delta(u + \eta; \bar{u}, \sigma)|^2] \le
\frac{32 M (L^\ast + 1)(K_m + 1)}{N} + \frac{2}{(\tilde{\epsilon} N)^2}$
with $M = |m(0)| + K_m + 1$. -/
theorem prop_toy1_prob_bound {m : ℝ → ℝ} {Km Lstar : ℝ≥0}
    (hm : LipschitzWith Km m) {epsTilde : ℝ} (heps : 0 < epsTilde)
    (N : ℕ) (hN : 0 < N) {sigma : ℝ} (hsig : sigma ≠ 0)
    (hLstar : 125 + 126 * Km ≤ Lstar) {D_delta : ℝ → ℝ → ℝ}
    (hD : IsToy1ConstrainedDenoiser m N Lstar
      (ProbabilityTheory.gaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩) D_delta) :
    let gamma := ProbabilityTheory.gaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩
    let M : ℝ := |m 0| + (Km : ℝ) + 1
    (∫ z : ℝ × ℝ, (∫ eta : ℝ,
        (D_delta (z.1 + eta) z.2 - toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2 ∂gamma)
      ∂toy1LimitMeasure m ≤
        16 * M * ((Lstar : ℝ) + 1) * ((Km : ℝ) + 1) / (N : ℝ)) ∧
    (∫ z : ℝ × ℝ, (∫ eta : ℝ,
        (D_delta (z.1 + eta) z.2 -
          toy1PerturbedOptDenoiser m N epsTilde (z.1 + eta) z.2 sigma) ^ 2 ∂gamma)
      ∂toy1LimitMeasure m ≤
        32 * M * ((Lstar : ℝ) + 1) * ((Km : ℝ) + 1) / (N : ℝ) +
          2 * (1 / (epsTilde * (N : ℝ))) ^ 2) := by
  intro gamma M
  have hprob_gamma : IsProbabilityMeasure gamma :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩
  have := isProbabilityMeasure_toy1EmpiricalMeasure hm.continuous N
  have := isProbabilityMeasure_toy1LimitMeasure hm.continuous
  have hM : |m 0| + (Km : ℝ) + 1 ≤ M := le_rfl
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hD_ae_bound := abs_le_of_isToy1ConstrainedDenoiser hm N hsig hD
  set D_b : ℝ → ℝ → ℝ := fun w uBar => radialClamp M (D_delta w uBar)
  have hDb_lip : LipschitzWith Lstar (fun p : ℝ × ℝ => D_b p.1 p.2) := by
    have h1 := (lipschitzWith_radialClamp (E := ℝ) hM_nn).comp hD.1
    simpa [one_mul, Function.comp_def, D_b] using h1
  have hDb_bound : ∀ w uBar, |D_b w uBar| ≤ M := fun w uBar => by
    simpa [Real.norm_eq_abs, D_b] using norm_radialClamp_le (E := ℝ) hM_nn (D_delta w uBar)
  have hDb_bdd : IsToy1BoundedDenoiser Lstar M D_b := ⟨hDb_lip, hDb_bound⟩
  have hDb_eq_on : ∀ w : ℝ, ∀ uBar ∈ Set.Icc (0 : ℝ) 1, D_b w uBar = D_delta w uBar :=
    fun w uBar hu => by
      dsimp only [D_b]
      exact radialClamp_eq_self (E := ℝ) (by simpa [Real.norm_eq_abs] using hD_ae_bound w uBar hu)
  have hDb_loss_emp : toy1DenoiserLoss (toy1EmpiricalMeasure m N) gamma D_b =
      toy1DenoiserLoss (toy1EmpiricalMeasure m N) gamma D_delta := by
    rw [toy1DenoiserLoss_def, toy1DenoiserLoss_def]
    exact integral_congr_ae (ae_of_all _ fun _ => integral_congr_ae
      ((ae_mem_toy1EmpiricalMeasure hm N hM).mono fun z hz => by
        dsimp only; rw [hDb_eq_on _ z.2 hz.2]))
  have hDb_loss_lim : toy1DenoiserLoss (toy1LimitMeasure m) gamma D_b =
      toy1DenoiserLoss (toy1LimitMeasure m) gamma D_delta := by
    rw [toy1DenoiserLoss_def, toy1DenoiserLoss_def]
    exact integral_congr_ae (ae_of_all _ fun _ => integral_congr_ae
      ((ae_mem_toy1LimitMeasure hm hM).mono fun z hz => by
        dsimp only; rw [hDb_eq_on _ z.2 hz.2]))
  set D_opt_ext : ℝ → ℝ → ℝ := fun w uBar => toy1LimitOptDenoiser m w (clampUnit uBar) sigma
  have hOpt_bdd := isToy1BoundedDenoiser_toy1LimitOptDenoiser_clampUnit hm hsig hLstar hM
  have hD_min : toy1DenoiserLoss (toy1EmpiricalMeasure m N) gamma D_b ≤
      toy1DenoiserLoss (toy1EmpiricalMeasure m N) gamma D_opt_ext := by
    rw [hDb_loss_emp]; exact hD.2 D_opt_ext hOpt_bdd.1
  have hW_D := abs_toy1DenoiserLoss_sub_le hm hDb_lip hM hDb_bound N hN gamma
  have hW_Opt := abs_toy1DenoiserLoss_sub_le hm hOpt_bdd.1 hM hOpt_bdd.2 N hN gamma
  have h1 : toy1DenoiserLoss (toy1LimitMeasure m) gamma D_b -
      toy1DenoiserLoss (toy1EmpiricalMeasure m N) gamma D_b ≤
      8 * M * ((Lstar : ℝ) + 1) * ((Km : ℝ) + 1) / (N : ℝ) := by
    rw [abs_sub_comm] at hW_D; exact (le_abs_self _).trans hW_D
  have h2 : toy1DenoiserLoss (toy1EmpiricalMeasure m N) gamma D_opt_ext -
      toy1DenoiserLoss (toy1LimitMeasure m) gamma D_opt_ext ≤
      8 * M * ((Lstar : ℝ) + 1) * ((Km : ℝ) + 1) / (N : ℝ) := (le_abs_self _).trans hW_Opt
  have hOpt_lim_eq : toy1DenoiserLoss (toy1LimitMeasure m) gamma D_opt_ext =
      toy1DenoiserLoss (toy1LimitMeasure m) gamma
        (fun w uBar => toy1LimitOptDenoiser m w uBar sigma) := by
    rw [toy1DenoiserLoss_def, toy1DenoiserLoss_def]
    exact integral_congr_ae (ae_of_all _ fun _ => integral_congr_ae
      ((ae_mem_toy1LimitMeasure hm hM).mono fun z hz => by
        dsimp [D_opt_ext]; rw [clampUnit_of_mem_Icc hz.2]))
  have hproj := toy1DenoiserLoss_sub_opt_eq hm hsig hM hDb_bdd
  have hDb_opt_bound : ∫ z : ℝ × ℝ, (∫ eta : ℝ,
      (D_b (z.1 + eta) z.2 - toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2 ∂gamma)
    ∂toy1LimitMeasure m ≤ 16 * M * ((Lstar : ℝ) + 1) * ((Km : ℝ) + 1) / (N : ℝ) := by
    have h8_sum : 8 * M * ((Lstar : ℝ) + 1) * ((Km : ℝ) + 1) / (N : ℝ) +
        8 * M * ((Lstar : ℝ) + 1) * ((Km : ℝ) + 1) / (N : ℝ) =
        16 * M * ((Lstar : ℝ) + 1) * ((Km : ℝ) + 1) / (N : ℝ) := by ring
    linarith
  have hD_opt_eq : (∫ z : ℝ × ℝ, (∫ eta : ℝ,
      (D_delta (z.1 + eta) z.2 - toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2 ∂gamma)
    ∂toy1LimitMeasure m) =
      ∫ z : ℝ × ℝ, (∫ eta : ℝ,
        (D_b (z.1 + eta) z.2 - toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2 ∂gamma)
      ∂toy1LimitMeasure m :=
    integral_congr_ae ((ae_mem_toy1LimitMeasure hm hM).mono fun z hz =>
      integral_congr_ae (ae_of_all _ fun eta => by dsimp only; rw [hDb_eq_on _ z.2 hz.2]))
  have hD_opt_bound : ∫ z : ℝ × ℝ, (∫ eta : ℝ,
      (D_delta (z.1 + eta) z.2 - toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2 ∂gamma)
    ∂toy1LimitMeasure m ≤ 16 * M * ((Lstar : ℝ) + 1) * ((Km : ℝ) + 1) / (N : ℝ) :=
    hD_opt_eq ▸ hDb_opt_bound
  refine ⟨hD_opt_bound, ?_⟩
  obtain ⟨hint_in_b, hint_out_b⟩ := integrable_sub_toy1LimitOptDenoiser hm sigma hM hDb_bdd gamma
  have hint_in : ∀ᵐ z ∂toy1LimitMeasure m, Integrable (fun eta : ℝ =>
      (D_delta (z.1 + eta) z.2 - toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2) gamma :=
    (ae_mem_toy1LimitMeasure hm hM).mono fun z hz =>
      (hint_in_b z).congr (ae_of_all _ fun eta => by dsimp only; rw [hDb_eq_on _ z.2 hz.2])
  have hint_out : Integrable (fun z : ℝ × ℝ => ∫ eta : ℝ,
      (D_delta (z.1 + eta) z.2 - toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2 ∂gamma)
      (toy1LimitMeasure m) :=
    hint_out_b.congr ((ae_mem_toy1LimitMeasure hm hM).mono fun z hz =>
      integral_congr_ae (ae_of_all _ fun eta => by dsimp only; rw [hDb_eq_on _ z.2 hz.2]))
  set R : ℝ := 2 * (1 / (epsTilde * (N : ℝ))) ^ 2
  have hf_pert : Continuous (fun p : (ℝ × ℝ) × ℝ => (D_delta (p.1.1 + p.2) p.1.2 -
      toy1PerturbedOptDenoiser m N epsTilde (p.1.1 + p.2) p.1.2 sigma) ^ 2) :=
    ((hD.1.continuous.comp
      ((continuous_fst.fst.add continuous_snd).prodMk continuous_fst.snd)).sub
      ((continuous_toy1PerturbedOptDenoiser hm.continuous N heps sigma).comp
        ((continuous_fst.fst.add continuous_snd).prodMk continuous_fst.snd))).pow 2
  have hpt_bound : ∀ z : ℝ × ℝ, ∀ eta : ℝ, (D_delta (z.1 + eta) z.2 -
        toy1PerturbedOptDenoiser m N epsTilde (z.1 + eta) z.2 sigma) ^ 2 ≤
      2 * (D_delta (z.1 + eta) z.2 - toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2 + R := by
    intro z eta
    have hpt := cor_tm1_pointwise m N hN heps (z.1 + eta) z.2 sigma
    have hpos : 0 ≤ 1 / (epsTilde * (N : ℝ)) := by positivity
    have hsq : (toy1PerturbedOptDenoiser m N epsTilde (z.1 + eta) z.2 sigma -
        toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2 ≤
        (1 / (epsTilde * (N : ℝ))) ^ 2 := by nlinarith [abs_le.mp hpt]
    dsimp only [R]; nlinarith [sq_nonneg ((D_delta (z.1 + eta) z.2 -
      toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) + (toy1PerturbedOptDenoiser m N epsTilde
        (z.1 + eta) z.2 sigma - toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma))]
  have hpt_z : ∀ᵐ z ∂toy1LimitMeasure m,
      (∫ eta : ℝ, (D_delta (z.1 + eta) z.2 -
        toy1PerturbedOptDenoiser m N epsTilde (z.1 + eta) z.2 sigma) ^ 2 ∂gamma) ≤
      2 * (∫ eta : ℝ, (D_delta (z.1 + eta) z.2 -
        toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2 ∂gamma) + R :=
    hint_in.mono fun z hz_in => by
      have hint_rhs : Integrable (fun eta : ℝ => 2 * (D_delta (z.1 + eta) z.2 -
          toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2 + R) gamma :=
        (hz_in.const_mul 2).add (integrable_const R)
      have hint : Integrable (fun eta : ℝ => (D_delta (z.1 + eta) z.2 -
          toy1PerturbedOptDenoiser m N epsTilde (z.1 + eta) z.2 sigma) ^ 2) gamma :=
        hint_rhs.mono' (hf_pert.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (ae_of_all _ fun eta => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_bound z eta)
      have hadd : ∫ eta : ℝ, (2 * (D_delta (z.1 + eta) z.2 -
            toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2 + R) ∂gamma =
          2 * (∫ eta : ℝ, (D_delta (z.1 + eta) z.2 -
            toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2 ∂gamma) + R := by
        rw [integral_add (hz_in.const_mul 2) (integrable_const R), integral_const_mul,
          integral_const, probReal_univ, one_smul]
      exact (integral_mono hint hint_rhs (hpt_bound z)).trans_eq hadd
  have hint_out_rhs : Integrable (fun z : ℝ × ℝ => 2 * (∫ eta : ℝ, (D_delta (z.1 + eta) z.2 -
      toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2 ∂gamma) + R) (toy1LimitMeasure m) :=
    (hint_out.const_mul 2).add (integrable_const R)
  have hint_lhs : Integrable (fun z : ℝ × ℝ => ∫ eta : ℝ, (D_delta (z.1 + eta) z.2 -
      toy1PerturbedOptDenoiser m N epsTilde (z.1 + eta) z.2 sigma) ^ 2 ∂gamma)
      (toy1LimitMeasure m) :=
    hint_out_rhs.mono' hf_pert.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (hpt_z.mono fun z hz => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]; exact hz)
  have hmono := integral_mono_ae hint_lhs hint_out_rhs hpt_z
  rw [integral_add (hint_out.const_mul 2) (integrable_const R), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hmono
  have h32 : 2 * (16 * M * ((Lstar : ℝ) + 1) * ((Km : ℝ) + 1) / (N : ℝ)) =
      32 * M * ((Lstar : ℝ) + 1) * ((Km : ℝ) + 1) / (N : ℝ) := by ring
  dsimp only [R] at hmono; linarith

private theorem tendsto_two_mul_inv_eps_mul_nat_sq {epsTilde : ℝ} :
    Tendsto (fun N : ℕ => 2 * (1 / (epsTilde * (N : ℝ))) ^ 2) atTop (𝓝 0) := by
  have ha : Tendsto (fun N : ℕ => 1 / (epsTilde * (N : ℝ))) atTop (𝓝 0) := by
    rw [show (fun N : ℕ => 1 / (epsTilde * (N : ℝ))) = fun N : ℕ => (1 / (N : ℝ)) / epsTilde
      from funext fun _ => by ring]
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const epsTilde
  simpa using (ha.pow 2).const_mul 2

/-- Uniform-in-$\sigma$ and asymptotic $L^2$ convergence of $D^{(1/N)}$, $\tilde{D}^{(1/N)}$, and
$D_{\mathrm{opt}}$ as $N \to \infty$ (`\label{prop:toy1-prob}`, `06SL.tex` lines 1245–1256). -/
theorem prop_toy1_prob {m : ℝ → ℝ} {Km Lstar : ℝ≥0}
    (hm : LipschitzWith Km m) {epsTilde : ℝ} (heps : 0 < epsTilde)
    (hLstar : 125 + 126 * Km ≤ Lstar) (D_delta : ℝ → ℕ → ℝ → ℝ → ℝ)
    (hD : ∀ sigma ≠ 0, ∀ N, 0 < N → IsToy1ConstrainedDenoiser m N Lstar
      (ProbabilityTheory.gaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩) (D_delta sigma N)) :
    (∀ eps : ℝ, 0 < eps → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ sigma : ℝ, sigma ≠ 0 →
      let gamma := ProbabilityTheory.gaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩
      ∫ z : ℝ × ℝ, (∫ eta : ℝ,
          (D_delta sigma N (z.1 + eta) z.2 -
            toy1PerturbedOptDenoiser m N epsTilde (z.1 + eta) z.2 sigma) ^ 2 ∂gamma)
        ∂toy1LimitMeasure m < eps) ∧
    (∀ sigma : ℝ, sigma ≠ 0 →
      let gamma := ProbabilityTheory.gaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩
      Tendsto (fun N : ℕ => ∫ z : ℝ × ℝ, (∫ eta : ℝ,
          (D_delta sigma N (z.1 + eta) z.2 -
            toy1PerturbedOptDenoiser m N epsTilde (z.1 + eta) z.2 sigma) ^ 2 ∂gamma)
        ∂toy1LimitMeasure m) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => ∫ z : ℝ × ℝ, (∫ eta : ℝ,
          (D_delta sigma N (z.1 + eta) z.2 -
            toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2 ∂gamma)
        ∂toy1LimitMeasure m) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => ∫ z : ℝ × ℝ, (∫ eta : ℝ,
          (toy1PerturbedOptDenoiser m N epsTilde (z.1 + eta) z.2 sigma -
            toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2 ∂gamma)
        ∂toy1LimitMeasure m) atTop (𝓝 0)) := by
  set M : ℝ := |m 0| + (Km : ℝ) + 1
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  set C1 : ℝ := 16 * M * ((Lstar : ℝ) + 1) * ((Km : ℝ) + 1)
  set C2 : ℝ := 32 * M * ((Lstar : ℝ) + 1) * ((Km : ℝ) + 1)
  refine ⟨?_, fun sigma hsig => ?_⟩
  · intro eps heps'
    have h1 : Tendsto (fun N : ℕ => C2 / (N : ℝ) + 2 * (1 / (epsTilde * (N : ℝ))) ^ 2)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat C2).add
        (tendsto_two_mul_inv_eps_mul_nat_sq (epsTilde := epsTilde))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h1 eps heps')
    refine ⟨max 1 N₁, fun N hN sigma hsig => ?_⟩
    have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 N₁).trans hN)
    have hbound := (prop_toy1_prob_bound hm heps N hNpos hsig hLstar (hD sigma hsig N hNpos)).2
    have hN_lt := hN₁ N ((le_max_right 1 N₁).trans hN)
    have hC2_nn : 0 ≤ C2 := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN_lt
    exact hbound.trans_lt hN_lt
  · intro gamma
    have := ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩
    refine ⟨?_, ?_, ?_⟩
    · refine squeeze_zero' (Eventually.of_forall fun _ =>
          integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
        ((eventually_gt_atTop 0).mono fun N hN =>
          (prop_toy1_prob_bound hm heps N hN hsig hLstar (hD sigma hsig N hN)).2) ?_
      simpa [C2] using (tendsto_const_div_atTop_nhds_zero_nat C2).add
        (tendsto_two_mul_inv_eps_mul_nat_sq (epsTilde := epsTilde))
    · refine squeeze_zero' (Eventually.of_forall fun _ =>
          integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
        ((eventually_gt_atTop 0).mono fun N hN =>
          (prop_toy1_prob_bound hm heps N hN hsig hLstar (hD sigma hsig N hN)).1) ?_
      simpa [C1] using tendsto_const_div_atTop_nhds_zero_nat C1
    · refine squeeze_zero' (Eventually.of_forall fun _ =>
          integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
        ((eventually_gt_atTop 0).mono fun N hN => cor_tm1 hm.continuous N hN heps sigma gamma) ?_
      have h1 : Tendsto (fun N : ℕ => 1 / (epsTilde * (N : ℝ))) atTop (𝓝 0) := by
        rw [show (fun N : ℕ => 1 / (epsTilde * (N : ℝ))) = fun N : ℕ => (1 / (N : ℝ)) / epsTilde
          from funext fun _ => by ring]
        simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const epsTilde
      simpa using h1.pow 2

/-- Uniform-in-$\sigma$ $L^2$ convergence: the threshold $N_0$ is
independent of $\sigma \ne 0$. -/
theorem prop_toy1_prob_uniform {m : ℝ → ℝ} {Km Lstar : ℝ≥0}
    (hm : LipschitzWith Km m) {epsTilde : ℝ} (heps : 0 < epsTilde)
    (hLstar : 125 + 126 * Km ≤ Lstar) (D_delta : ℝ → ℕ → ℝ → ℝ → ℝ)
    (hD : ∀ sigma ≠ 0, ∀ N, 0 < N → IsToy1ConstrainedDenoiser m N Lstar
      (ProbabilityTheory.gaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩) (D_delta sigma N)) :
    ∀ eps : ℝ, 0 < eps → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ sigma : ℝ, sigma ≠ 0 →
      let gamma := ProbabilityTheory.gaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩
      ∫ z : ℝ × ℝ, (∫ eta : ℝ,
          (D_delta sigma N (z.1 + eta) z.2 -
            toy1PerturbedOptDenoiser m N epsTilde (z.1 + eta) z.2 sigma) ^ 2 ∂gamma)
        ∂toy1LimitMeasure m < eps :=
  (prop_toy1_prob hm heps hLstar D_delta hD).1

/-- Joint non-vacuity witness for `IsToy1ConstrainedDenoiser` and `prop_toy1_prob_bound`: for
$m = 0$ ($K_m = 0$), $N = 1$, $\sigma = 1$, and $L^\ast = 126$,
$D(w, \bar{u}) = \Lambda(\bar{u})$ is admissible, achieves zero empirical loss, and inhabits
`IsToy1ConstrainedDenoiser`. -/
theorem toy1Denoiser_nonvacuity :
    let m : ℝ → ℝ := fun _ => 0
    let gamma := ProbabilityTheory.gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩
    let D : ℝ → ℝ → ℝ := fun _ uBar => hatLambda uBar
    LipschitzWith 0 m ∧ (125 + 126 * (0 : ℝ≥0) ≤ 126) ∧
      IsToy1ConstrainedDenoiser m 1 126 gamma D := by
  intro m gamma D
  refine ⟨LipschitzWith.const' 0, by norm_num, ?_, fun D' _ => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [Real.dist_eq]; have h4 := abs_hatLambda_sub_le p.2 q.2
    have hpq : |p.2 - q.2| ≤ dist p q := by rw [← Real.dist_eq]; exact le_max_right _ _
    dsimp [D]; exact h4.trans (by nlinarith [dist_nonneg (x := p) (y := q)])
  · have hloss_zero : toy1DenoiserLoss (toy1EmpiricalMeasure m 1) gamma D = 0 := by
      have hslice : ∀ eta : ℝ, toy1DenoiserSliceLoss (toy1EmpiricalMeasure m 1) D eta = 0 := by
        intro eta; rw [toy1DenoiserSliceLoss_def, toy1EmpiricalMeasure_def]
        have haem : AEMeasurable (fun uBar => (toy1Map m 1 uBar, uBar)) (uniformMeasure 0 1) :=
          ((continuous_toy1Map continuous_const 1).prodMk continuous_id).measurable.aemeasurable
        have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ => (D (z.1 + eta) z.2 - z.1) ^ 2)
            ((uniformMeasure 0 1).map (fun uBar => (toy1Map m 1 uBar, uBar))) :=
          (((continuous_hatLambda.comp continuous_snd).sub continuous_fst).pow
            2).aestronglyMeasurable
        rw [integral_map haem hmeas, show (fun uBar : ℝ =>
            (D (toy1Map m 1 uBar + eta) uBar - toy1Map m 1 uBar) ^ 2) = fun _ => (0 : ℝ) from
          funext fun uBar => by simp [D, m, toy1Map_apply], integral_zero]
      simp_rw [toy1DenoiserLoss_def, hslice, integral_zero]
    rw [hloss_zero]; exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

end Papers.arxiv_2409_18359
