module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Chikmagalur, Bassam Bamieh, "An
   Implicit Function Method for Computing the Stability Boundaries of Hill's Equation",
   arXiv:2408.08390, https://arxiv.org/abs/2408.08390v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Karthik Chikmagalur and Bassam Bamieh,
"An Implicit Function Method for Computing the Stability Boundaries of Hill's Equation",
arXiv:2408.08390 (v1), https://arxiv.org/abs/2408.08390v1. Original paper copyright (c) 2024
Karthik Chikmagalur and Bassam Bamieh, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2408_08390/README.md.
-/

public import PaperLib.Analysis.ODE.ParametricLinear
public import Papers.arxiv_2408_08390.HillSpectrum
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Joint $C^1$ Parameter Regularity and Sensitivity ODEs for Hill's Equation

This module formalizes joint $C^1$ parameter dependence of the Hill state-transition matrix
$\Theta(t, 0; a, \epsilon)$ and monodromy matrix $\Theta(2\pi, 0; a, \epsilon)$, persistence of
elliptic stability in open neighborhoods away from the resonant locus $a = n^2 / 4$, the Duhamel
integral representations and global Cauchy-problem sensitivity differential equations for
$\frac{\partial \Theta}{\partial a}(t, 0; a, \epsilon)$ and
$\frac{\partial \Theta}{\partial \epsilon}(t, 0; a, \epsilon)$, commutation of trace with
parameter differentiation, and universal nonvanishing of
$\frac{\partial \Theta}{\partial a}(2\pi, 0; a, \epsilon)$.

## Main declarations

* `partialAGenerator`, `partialEpsGenerator`, `contDiff_hillSTM_zero`, `contDiff_hillMonodromy`,
  `contDiff_trace_hillMonodromy`, `exists_pos_nhds_stable_of_ne_nat_sq_div_four`,
  `eq_nat_sq_div_four_of_tendsto_unstable`, `exists_pos_eps_cos_stable_trace_ne_pm_two`: joint
  $C^1$ regularity in $(a, \epsilon)$, open elliptic stability neighborhoods away from $n^2 / 4$,
  and a cosine-forcing interior stability witness with $\mathrm{Tr}\{\Theta(2\pi, 0)\} \ne \pm 2$.
* `hillSensitivityA`, `hillSensitivityEps`, `hillSensitivityA_eq_integral`,
  `hillSensitivityEps_eq_integral`, `hasDerivAt_hillSensitivityA`,
  `hasDerivAt_hillSensitivityEps`, `eq_hillSensitivityA_iff`, `eq_hillSensitivityEps_iff`,
  `deriv_trace_hillMonodromy_a`, `deriv_trace_hillMonodromy_eps`,
  `hillSensitivityA_two_pi_ne_zero`: Duhamel formulas and sensitivity IVPs for
  $\partial_a \Theta$ and $\partial_\epsilon \Theta$, trace-derivative commutation, and universal
  nonvanishing of the full matrix derivative $\partial_a \Theta(2\pi, 0; a, \epsilon)$.

## Source correspondence

* Source file: `stability_plot_method.tex`.
* `\label{sec:hill-equation-properties}`, `\label{eq:hill-stability-criterion}`
  (Section 3.1, lines 148, 156):
  `exists_pos_nhds_stable_of_ne_nat_sq_div_four`, `eq_nat_sq_div_four_of_tendsto_unstable`,
  `exists_pos_eps_cos_stable_trace_ne_pm_two`.
* `\label{eq:phi-dot}`, `\label{eq:ode-d-phi-d-eps}`
  (Section 3.2, lines 189–195):
  `hillSensitivityA`, `hillSensitivityEps`, `hasDerivAt_hillSensitivityA`,
  `hasDerivAt_hillSensitivityEps`, `eq_hillSensitivityA_iff`, `eq_hillSensitivityEps_iff`,
  `deriv_trace_hillMonodromy_a`, `deriv_trace_hillMonodromy_eps`.

## Formalization Notes

* Section 3.1, line 148 writes that $\det \Theta(t, 0) = 1$ and
  $\bar{\sigma}(\Theta(2\pi, 0)) \le 1$ imply stability iff
  $\mathrm{Tr}\{\Theta(2\pi, 0)\} = \pm 2$. `exists_pos_eps_cos_stable_trace_ne_pm_two` provides a
  concrete $2\pi$-periodic zero-mean forcing $p = \cos$ with $a = 1/16 > 0$ and $\epsilon > 0$
  that is spectrally and trajectorially stable while $\mathrm{Tr}\{\Theta(2\pi, 0)\} \ne \pm 2$.
* Section 3.3, line 283 writes the matrix derivative condition
  $\partial_a [\Phi(2\pi, 0; a, \epsilon)]|_{(\epsilon_0, a_0)} = 0$ where the scalar trace
  derivative $\partial_a \mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon)]|_{(\epsilon_0, a_0)} = 0$ is
  intended (as written in Figure 3.5 caption, line 288 and Section 4, line 306).
  `hillSensitivityA_two_pi_ne_zero` proves that for every continuous forcing $p$ and every
  $(a, \epsilon) \in \mathbb{R}^2$, the full $2 \times 2$ matrix derivative
  $\partial_a \Theta(2\pi, 0; a, \epsilon)$ never vanishes.
-/

public section

namespace Papers.arxiv_2408_08390

open Set Filter intervalIntegral
open scoped Matrix Matrix.Norms.Operator Topology ContDiff

/-! ### 1. Generator Parameter Derivatives and Joint $C^1$ Regularity -/

/-- Constant $2 \times 2$ partial-derivative matrix $\frac{\partial A}{\partial a} =
\begin{bmatrix} 0 & 0 \\ -1 & 0 \end{bmatrix}$ of Hill's companion generator. -/
def partialAGenerator : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -1 else 0

/-- Unfolded `Matrix.of` definition of `partialAGenerator`. -/
theorem partialAGenerator_def :
    partialAGenerator = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then -1 else 0 := by rfl

/-- Entrywise evaluation of `partialAGenerator`. -/
@[simp, grind =]
theorem partialAGenerator_apply (i j : Fin 2) :
    partialAGenerator i j = if i = 1 ∧ j = 0 then -1 else 0 := by rfl

/-- Time-dependent $2 \times 2$ partial-derivative matrix $\frac{\partial A}{\partial \epsilon}(t)
= p(t) \frac{\partial A}{\partial a}$ of Hill's companion generator. -/
def partialEpsGenerator (p : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  p t • partialAGenerator

/-- Unfolded definition of `partialEpsGenerator`. -/
theorem partialEpsGenerator_def (p : ℝ → ℝ) (t : ℝ) :
    partialEpsGenerator p t = p t • partialAGenerator := by rfl

/-- Entrywise evaluation of `partialEpsGenerator`. -/
@[simp, grind =]
theorem partialEpsGenerator_apply (p : ℝ → ℝ) (t : ℝ) (i j : Fin 2) :
    partialEpsGenerator p t i j = if i = 1 ∧ j = 0 then -p t else 0 := by
  rw [partialEpsGenerator, Matrix.smul_apply, partialAGenerator_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma eq_sum_smul_single_finTwo_sens (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M = ∑ i : Fin 2, ∑ j : Fin 2, M i j • Matrix.single i j (1 : ℝ) := by
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single M

private lemma hasDerivAt_finTwo_of_entries_sens {F : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {F' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (h : ∀ i j : Fin 2, HasDerivAt (fun τ ↦ F τ i j) (F' i j) t) :
    HasDerivAt F F' t := by
  have hd : HasDerivAt (fun τ ↦ ∑ i : Fin 2, ∑ j : Fin 2, F τ i j • Matrix.single i j (1 : ℝ))
      (∑ i : Fin 2, ∑ j : Fin 2, F' i j • Matrix.single i j (1 : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (h i j).smul_const _
  rwa [show (fun τ ↦ ∑ i : Fin 2, ∑ j : Fin 2, F τ i j • Matrix.single i j (1 : ℝ)) = F from
    funext fun τ ↦ (eq_sum_smul_single_finTwo_sens (F τ)).symm,
    ← eq_sum_smul_single_finTwo_sens F'] at hd

private lemma hillGenerator_decomp (p : ℝ → ℝ) (a ε t : ℝ) :
    hillGenerator p a ε t = Matrix.hillCompanionMatrix (fun _ ↦ 0) 0 +
      a • partialAGenerator + (ε * p t) • partialAGenerator := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.hillCompanionMatrix_apply] ; ring

/-- Partial derivative of `hillGenerator` with respect to the spring-constant mean parameter $a$.
-/
theorem hasDerivAt_hillGenerator_a (p : ℝ → ℝ) (a ε t : ℝ) :
    HasDerivAt (fun a' ↦ hillGenerator p a' ε t) partialAGenerator a := by
  refine hasDerivAt_finTwo_of_entries_sens fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [hillGenerator_apply, partialAGenerator_apply]
  · exact hasDerivAt_const a (0 : ℝ)
  · exact hasDerivAt_const a (1 : ℝ)
  · exact (((hasDerivAt_id a).add_const (ε * p t)).neg).congr_deriv rfl
  · exact hasDerivAt_const a (0 : ℝ)

/-- Partial derivative of `hillGenerator` with respect to the forcing-amplitude parameter
$\epsilon$. -/
theorem hasDerivAt_hillGenerator_eps (p : ℝ → ℝ) (a ε t : ℝ) :
    HasDerivAt (fun ε' ↦ hillGenerator p a ε' t) (partialEpsGenerator p t) ε := by
  refine hasDerivAt_finTwo_of_entries_sens fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [hillGenerator_apply, partialEpsGenerator_apply]
  · exact hasDerivAt_const ε (0 : ℝ)
  · exact hasDerivAt_const ε (1 : ℝ)
  · exact ((((hasDerivAt_id ε).mul_const (p t)).const_add a).neg).congr_deriv (by simp)
  · exact hasDerivAt_const ε (0 : ℝ)

private noncomputable def hillGeneratorFDeriv (p : ℝ → ℝ) (_ : ℝ × ℝ) (t : ℝ) :
    (ℝ × ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight partialAGenerator +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (partialEpsGenerator p t)

private lemma hillGeneratorFDeriv_inl (p : ℝ → ℝ) (q : ℝ × ℝ) (s : ℝ) :
    hillGeneratorFDeriv p q s (1, 0) = partialAGenerator := by
  ext i j; simp [hillGeneratorFDeriv]

private lemma hillGeneratorFDeriv_inr (p : ℝ → ℝ) (q : ℝ × ℝ) (s : ℝ) :
    hillGeneratorFDeriv p q s (0, 1) = partialEpsGenerator p s := by
  ext i j; simp [hillGeneratorFDeriv]

private lemma hasFDerivAt_hillGenerator_prod (p : ℝ → ℝ) (q : ℝ × ℝ) (t : ℝ) :
    HasFDerivAt (fun q' : ℝ × ℝ ↦ hillGenerator p q'.1 q'.2 t) (hillGeneratorFDeriv p q t) q := by
  have hfun : (fun q' : ℝ × ℝ ↦ hillGenerator p q'.1 q'.2 t) =
      fun q' : ℝ × ℝ ↦ Matrix.hillCompanionMatrix (fun _ ↦ 0) 0 +
        (q'.1 • partialAGenerator + q'.2 • partialEpsGenerator p t) := by
    ext q' i j
    rw [hillGenerator_decomp, partialEpsGenerator_def, smul_smul, add_assoc]
  rw [hfun, hillGeneratorFDeriv]
  exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.smul_const partialAGenerator).add
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.smul_const (partialEpsGenerator p t))).const_add _

private lemma continuous_uncurry_hillGenerator {p : ℝ → ℝ} (hp : Continuous p) :
    Continuous (fun x : (ℝ × ℝ) × ℝ ↦ hillGenerator p x.1.1 x.1.2 x.2) := by
  have hfun : (fun x : (ℝ × ℝ) × ℝ ↦ hillGenerator p x.1.1 x.1.2 x.2) =
      fun x ↦ Matrix.hillCompanionMatrix (fun _ ↦ 0) 0 +
        x.1.1 • partialAGenerator + (x.1.2 * p x.2) • partialAGenerator :=
    funext fun x ↦ hillGenerator_decomp p x.1.1 x.1.2 x.2
  rw [hfun]
  exact (continuous_const.add ((continuous_fst.comp continuous_fst).smul continuous_const)).add
    (((continuous_snd.comp continuous_fst).mul (hp.comp continuous_snd)).smul continuous_const)

private lemma continuous_uncurry_hillGeneratorFDeriv {p : ℝ → ℝ} (hp : Continuous p) :
    Continuous (fun x : (ℝ × ℝ) × ℝ ↦ hillGeneratorFDeriv p x.1 x.2) := by
  have hfun : (fun x : (ℝ × ℝ) × ℝ ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (partialEpsGenerator p x.2)) =
      fun x ↦ p x.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight partialAGenerator := by
    refine funext fun x ↦ ContinuousLinearMap.ext fun v ↦ Matrix.ext fun i j ↦ ?_
    simp [partialEpsGenerator_apply, mul_comm]
  exact continuous_const.add (hfun ▸ (hp.comp continuous_snd).smul continuous_const)

private lemma hasFDerivAt_hillSTM_zero_prod {p : ℝ → ℝ} (hp : Continuous p) (q : ℝ × ℝ) (t : ℝ) :
    HasFDerivAt (fun q' : ℝ × ℝ ↦ hillSTM p t 0 q'.1 q'.2)
      (TauCeti.dysonLeftFDeriv (fun q' : ℝ × ℝ ↦ hillGenerator p q'.1 q'.2)
        (hillGeneratorFDeriv p) q t) q := by
  simp_rw [hillSTM_zero_right]
  exact TauCeti.hasFDerivAt_dysonSeriesLeft isOpen_univ
    (continuous_uncurry_hillGenerator hp).continuousOn
    (continuous_uncurry_hillGeneratorFDeriv hp).continuousOn
    (fun q' _ s ↦ hasFDerivAt_hillGenerator_prod p q' s) (mem_univ q) t

/-- Joint $C^1$ regularity of $(a, \epsilon) \mapsto \Theta(t, 0; a, \epsilon)$ on $\mathbb{R}^2$
for every continuous forcing profile `p`. -/
theorem contDiff_hillSTM_zero {p : ℝ → ℝ} (hp : Continuous p) (t : ℝ) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ hillSTM p t 0 q.1 q.2) := by
  rw [← contDiffOn_univ]
  simp_rw [hillSTM_zero_right]
  exact TauCeti.contDiffOn_dysonSeriesLeft isOpen_univ
    (continuous_uncurry_hillGenerator hp).continuousOn
    (continuous_uncurry_hillGeneratorFDeriv hp).continuousOn
    (fun q' _ s ↦ hasFDerivAt_hillGenerator_prod p q' s) t

/-- Joint $C^1$ regularity of the monodromy map $(a, \epsilon) \mapsto \Theta(2\pi, 0; a, \epsilon)$
on $\mathbb{R}^2$ for continuous forcing `p`. -/
theorem contDiff_hillMonodromy {p : ℝ → ℝ} (hp : Continuous p) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ hillMonodromy p q.1 q.2) := by
  simp_rw [hillMonodromy_def]
  exact contDiff_hillSTM_zero hp (2 * Real.pi)

private noncomputable def evalFinTwoCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul, Matrix.linfty_opNorm_def]
      have h1 : ‖M i j‖₊ ≤ ∑ k : Fin 2, ‖M i k‖₊ :=
        Finset.single_le_sum (f := fun k ↦ ‖M i k‖₊) (fun _ _ ↦ bot_le) (Finset.mem_univ j)
      have h2 : ∑ k : Fin 2, ‖M i k‖₊ ≤ Finset.univ.sup fun r ↦ ∑ k : Fin 2, ‖M r k‖₊ :=
        Finset.le_sup (f := fun r ↦ ∑ k : Fin 2, ‖M r k‖₊) (Finset.mem_univ i)
      exact_mod_cast h1.trans h2

private noncomputable def traceFinTwoCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  evalFinTwoCLM 0 0 + evalFinTwoCLM 1 1

private lemma traceFinTwoCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) :
    traceFinTwoCLM M = M.trace :=
  (Matrix.trace_fin_two M).symm

/-- Joint $C^1$ regularity of the monodromy trace $(a, \epsilon) \mapsto
\mathrm{Tr}\{\Theta(2\pi, 0; a, \epsilon)\}$ on $\mathbb{R}^2$ for continuous forcing `p`. -/
theorem contDiff_trace_hillMonodromy {p : ℝ → ℝ} (hp : Continuous p) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (hillMonodromy p q.1 q.2).trace) := by
  simp_rw [← traceFinTwoCLM_apply]
  exact traceFinTwoCLM.contDiff.comp (contDiff_hillMonodromy hp)

/-- **Persistence of elliptic stability in an open $(a, \epsilon)$ neighborhood away from
$n^2 / 4$**: if `p` is continuous, $0 \le a_0$, and $a_0 \ne n^2 / 4$ for all $n \in \mathbb{N}$,
then $|\mathrm{Tr}\{\Theta(2\pi, 0; a, \epsilon)\}| < 2$ on a uniform square neighborhood
$|a - a_0| < \delta$, $|\epsilon| < \delta$. -/
theorem exists_pos_nhds_stable_of_ne_nat_sq_div_four {p : ℝ → ℝ} (hp : Continuous p)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (hne : ∀ n : ℕ, a₀ ≠ (n : ℝ) ^ 2 / 4) :
    ∃ δ > 0, ∀ a ε : ℝ, |a - a₀| < δ → |ε| < δ → |(hillMonodromy p a ε).trace| < 2 := by
  have hlt : |(hillMonodromy p a₀ 0).trace| < 2 :=
    (abs_trace_hillMonodromy_eps_zero_lt_two_iff p ha₀).2 hne
  have hcont : Continuous (fun q : ℝ × ℝ ↦ |(hillMonodromy p q.1 q.2).trace|) :=
    continuous_abs.comp (contDiff_trace_hillMonodromy hp).continuous
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hcont continuous_const) (a₀, 0) hlt
  refine ⟨δ, hδ_pos, fun a ε ha hε ↦ @hball (a, ε) ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨by simpa [Real.dist_eq] using ha, by simpa [Real.dist_eq] using hε⟩

/-- **Resonant-limit necessity along unstable sequences ($\epsilon_k \to 0$)**: if $(a_k,
\epsilon_k) \to (a_0, 0)$ with $0 \le a_0$ and $2 \le |\mathrm{Tr}\{\Theta(2\pi, 0; a_k,
\epsilon_k)\}|$ for every $k \in \mathbb{N}$, then $a_0 = n^2 / 4$ for some $n \in \mathbb{N}$. -/
theorem eq_nat_sq_div_four_of_tendsto_unstable {p : ℝ → ℝ} (hp : Continuous p)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) {aseq εseq : ℕ → ℝ}
    (ha_lim : Tendsto aseq atTop (𝓝 a₀)) (hε_lim : Tendsto εseq atTop (𝓝 0))
    (hunst : ∀ k : ℕ, 2 ≤ |(hillMonodromy p (aseq k) (εseq k)).trace|) :
    ∃ n : ℕ, a₀ = (n : ℝ) ^ 2 / 4 := by
  by_contra hnot
  push Not at hnot
  have hlt : |(hillMonodromy p a₀ 0).trace| < 2 :=
    (abs_trace_hillMonodromy_eps_zero_lt_two_iff p ha₀).2 hnot
  have hcont : Continuous (fun q : ℝ × ℝ ↦ |(hillMonodromy p q.1 q.2).trace|) :=
    continuous_abs.comp (contDiff_trace_hillMonodromy hp).continuous
  have hlim : Tendsto (fun k ↦ |(hillMonodromy p (aseq k) (εseq k)).trace|) atTop
      (𝓝 |(hillMonodromy p a₀ 0).trace|) :=
    (hcont.tendsto (a₀, 0)).comp (ha_lim.prodMk_nhds hε_lim)
  linarith [ge_of_tendsto hlim (Eventually.of_forall hunst)]

/-- **Cosine-forcing interior stability witness with $\mathrm{Tr}\{\Theta(2\pi, 0)\} \ne \pm 2$**:
for the continuous, $2\pi$-periodic, zero-mean forcing $p = \cos$ and positive mean spring constant
$a = 1 / 16 > 0$, there exists $\epsilon > 0$ such that the Hill system is both spectrally stable
($\bar{\sigma}(\Theta(2\pi, 0)) \le 1$) and trajectorially bounded on all of $\mathbb{R}$, yet
$\mathrm{Tr}\{\Theta(2\pi, 0)\} \ne 2$ and $\mathrm{Tr}\{\Theta(2\pi, 0)\} \ne -2$. -/
theorem exists_pos_eps_cos_stable_trace_ne_pm_two :
    Continuous Real.cos ∧
      Function.Periodic Real.cos (2 * Real.pi) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t = 0) ∧
      (0 : ℝ) < 1 / 16 ∧
      ∃ ε > 0,
        spectralRadius ℂ ((hillMonodromy Real.cos (1 / 16) ε).map (algebraMap ℝ ℂ)) ≤ 1 ∧
        (∃ C > 0, ∀ x : ℝ → Fin 2 → ℝ,
          (∀ t, HasDerivAt x (hillGenerator Real.cos (1 / 16) ε t *ᵥ x t) t) →
          ∀ t : ℝ, ‖x t‖ ≤ C * ‖x 0‖) ∧
        (hillMonodromy Real.cos (1 / 16) ε).trace ≠ 2 ∧
        (hillMonodromy Real.cos (1 / 16) ε).trace ≠ -2 := by
  have hper : Function.Periodic Real.cos (2 * Real.pi) := Real.cos_periodic
  have hint : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t = 0 := by
    rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self]
  have hne : ∀ n : ℕ, (1 / 16 : ℝ) ≠ (n : ℝ) ^ 2 / 4 := by
    intro n hn
    have hnsq : (n : ℝ) ^ 2 = 1 / 4 := by linarith
    rcases n with _ | _ | n
    · norm_num at hnsq
    · norm_num at hnsq
    · have hge : (2 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 n
      nlinarith
  obtain ⟨δ, hδ_pos, hstab⟩ := exists_pos_nhds_stable_of_ne_nat_sq_div_four
    Real.continuous_cos (by norm_num : (0 : ℝ) ≤ 1 / 16) hne
  refine ⟨Real.continuous_cos, hper, hint, by norm_num, δ / 2, half_pos hδ_pos, ?_⟩
  have hlt : |(hillMonodromy Real.cos (1 / 16) (δ / 2)).trace| < 2 :=
    hstab (1 / 16) (δ / 2) (by simpa using hδ_pos)
      (by rw [abs_of_pos (half_pos hδ_pos)]; exact half_lt_self hδ_pos)
  refine ⟨(spectralRadius_hillMonodromy_le_one_iff Real.continuous_cos (1 / 16) (δ / 2)).2 hlt.le,
    exists_pos_forall_norm_le_of_abs_trace_lt_two Real.continuous_cos hper hlt, ?_, ?_⟩ <;>
  · intro heq; rw [heq] at hlt; norm_num at hlt

/-! ### 2. Parametric Sensitivity Matrices, Duhamel Formulas, and IVP Characterizations -/

/-- Parametric sensitivity matrix $\frac{\partial \Theta}{\partial a}(t, 0; a, \epsilon)$ of Hill's
state-transition matrix with respect to the mean spring constant $a$. -/
noncomputable def hillSensitivityA (p : ℝ → ℝ) (t a ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  deriv (fun a' ↦ hillSTM p t 0 a' ε) a

/-- Unfolded `deriv` definition of `hillSensitivityA`. -/
theorem hillSensitivityA_def (p : ℝ → ℝ) (t a ε : ℝ) :
    hillSensitivityA p t a ε = deriv (fun a' ↦ hillSTM p t 0 a' ε) a := by rfl

/-- Parametric sensitivity matrix $\frac{\partial \Theta}{\partial \epsilon}(t, 0; a, \epsilon)$ of
Hill's state-transition matrix with respect to the forcing amplitude $\epsilon$. -/
noncomputable def hillSensitivityEps (p : ℝ → ℝ) (t a ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  deriv (fun ε' ↦ hillSTM p t 0 a ε') ε

/-- Unfolded `deriv` definition of `hillSensitivityEps`. -/
theorem hillSensitivityEps_def (p : ℝ → ℝ) (t a ε : ℝ) :
    hillSensitivityEps p t a ε = deriv (fun ε' ↦ hillSTM p t 0 a ε') ε := by rfl

/-- Pointwise derivative `HasDerivAt` of $a' \mapsto \Theta(t, 0; a', \epsilon)$ with Duhamel
integral value. -/
theorem hasDerivAt_hillSTM_a {p : ℝ → ℝ} (hp : Continuous p) (t a ε : ℝ) :
    HasDerivAt (fun a' ↦ hillSTM p t 0 a' ε)
      (∫ s in (0 : ℝ)..t, hillSTM p t s a ε * partialAGenerator * hillSTM p s 0 a ε) a := by
  have hinl : HasDerivAt (fun a' : ℝ ↦ (a', ε)) (1, 0) a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a ε)
  refine ((hasFDerivAt_hillSTM_zero_prod hp (a, ε) t).comp_hasDerivAt a hinl).congr_deriv ?_
  have hDM : Continuous (hillGeneratorFDeriv p (a, ε)) :=
    (continuous_uncurry_hillGeneratorFDeriv hp).comp
      ((continuous_const : Continuous fun _ : ℝ ↦ (a, ε)).prodMk continuous_id)
  rw [TauCeti.dysonLeftFDeriv_apply (M := fun q' : ℝ × ℝ ↦ hillGenerator p q'.1 q'.2)
    (DM := hillGeneratorFDeriv p) (p := (a, ε)) (continuous_hillGenerator hp a ε) hDM t
    ((1, 0) : ℝ × ℝ)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  dsimp only
  rw [← hillSTM_def, ← hillSTM_zero_right]
  exact congrArg (fun M ↦ hillSTM p t s a ε * M * hillSTM p s 0 a ε)
    (hillGeneratorFDeriv_inl p (a, ε) s)

/-- Pointwise derivative `HasDerivAt` of $\epsilon' \mapsto \Theta(t, 0; a, \epsilon')$ with
Duhamel integral value. -/
theorem hasDerivAt_hillSTM_eps {p : ℝ → ℝ} (hp : Continuous p) (t a ε : ℝ) :
    HasDerivAt (fun ε' ↦ hillSTM p t 0 a ε')
      (∫ s in (0 : ℝ)..t, hillSTM p t s a ε * partialEpsGenerator p s * hillSTM p s 0 a ε) ε := by
  have hinr : HasDerivAt (fun ε' : ℝ ↦ (a, ε')) (0, 1) ε :=
    (hasDerivAt_const ε a).prodMk (hasDerivAt_id ε)
  refine ((hasFDerivAt_hillSTM_zero_prod hp (a, ε) t).comp_hasDerivAt ε hinr).congr_deriv ?_
  have hDM : Continuous (hillGeneratorFDeriv p (a, ε)) :=
    (continuous_uncurry_hillGeneratorFDeriv hp).comp
      ((continuous_const : Continuous fun _ : ℝ ↦ (a, ε)).prodMk continuous_id)
  rw [TauCeti.dysonLeftFDeriv_apply (M := fun q' : ℝ × ℝ ↦ hillGenerator p q'.1 q'.2)
    (DM := hillGeneratorFDeriv p) (p := (a, ε)) (continuous_hillGenerator hp a ε) hDM t
    ((0, 1) : ℝ × ℝ)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  dsimp only
  rw [← hillSTM_def, ← hillSTM_zero_right]
  exact congrArg (fun M ↦ hillSTM p t s a ε * M * hillSTM p s 0 a ε)
    (hillGeneratorFDeriv_inr p (a, ε) s)

/-- Duhamel integral representation of $\frac{\partial \Theta}{\partial a}(t, 0; a, \epsilon)$. -/
theorem hillSensitivityA_eq_integral {p : ℝ → ℝ} (hp : Continuous p) (t a ε : ℝ) :
    hillSensitivityA p t a ε =
      ∫ s in (0 : ℝ)..t, hillSTM p t s a ε * partialAGenerator * hillSTM p s 0 a ε :=
  (hasDerivAt_hillSTM_a hp t a ε).deriv

/-- Duhamel integral representation of $\frac{\partial \Theta}{\partial \epsilon}(t, 0; a,
\epsilon)$. -/
theorem hillSensitivityEps_eq_integral {p : ℝ → ℝ} (hp : Continuous p) (t a ε : ℝ) :
    hillSensitivityEps p t a ε =
      ∫ s in (0 : ℝ)..t, hillSTM p t s a ε * partialEpsGenerator p s * hillSTM p s 0 a ε :=
  (hasDerivAt_hillSTM_eps hp t a ε).deriv

/-- Uniform zero initial condition $\frac{\partial \Theta}{\partial a}(0, 0; a, \epsilon) = 0$. -/
@[simp]
theorem hillSensitivityA_zero {p : ℝ → ℝ} (hp : Continuous p) (a ε : ℝ) :
    hillSensitivityA p 0 a ε = 0 := by rw [hillSensitivityA_eq_integral hp]; simp

/-- Uniform zero initial condition $\frac{\partial \Theta}{\partial \epsilon}(0, 0; a, \epsilon)
= 0$. -/
@[simp]
theorem hillSensitivityEps_zero {p : ℝ → ℝ} (hp : Continuous p) (a ε : ℝ) :
    hillSensitivityEps p 0 a ε = 0 := by rw [hillSensitivityEps_eq_integral hp]; simp

private lemma hasDerivAt_duhamel_matrix {p : ℝ → ℝ} (hp : Continuous p) (a ε : ℝ)
    {B : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hB : Continuous B) (t : ℝ) :
    HasDerivAt
      (fun τ ↦ ∫ s in (0 : ℝ)..τ, hillSTM p τ s a ε * B s * hillSTM p s 0 a ε)
      (hillGenerator p a ε t *
          (∫ s in (0 : ℝ)..t, hillSTM p t s a ε * B s * hillSTM p s 0 a ε) +
        B t * hillSTM p t 0 a ε) t := by
  set A := hillGenerator p a ε
  have hA : Continuous A := continuous_hillGenerator hp a ε
  let L : ℝ → Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    fun τ ↦ ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ) (TauCeti.dysonSeriesLeft A τ)
  have hcont_inner : Continuous
      (fun s ↦ TauCeti.dysonSeries (-A) s * B s * TauCeti.dysonSeriesLeft A s) :=
    ((TauCeti.continuous_dysonSeries hA.neg).mul hB).mul (TauCeti.continuous_dysonSeriesLeft hA)
  have hfact : (fun τ ↦ ∫ s in (0 : ℝ)..τ, hillSTM p τ s a ε * B s * hillSTM p s 0 a ε) =
      fun τ ↦ TauCeti.dysonSeriesLeft A τ *
        ∫ s in (0 : ℝ)..τ, TauCeti.dysonSeries (-A) s * B s * TauCeti.dysonSeriesLeft A s := by
    refine funext fun τ ↦ ?_
    have hcomm := (L τ).intervalIntegral_comp_comm
      (hcont_inner.intervalIntegrable (μ := MeasureTheory.volume) 0 τ)
    refine Eq.trans ?_ hcomm
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [L, A]
    rw [hillSTM_def, hillSTM_zero_right, TauCeti.linearPropagator_def]
    simp only [Matrix.mul_assoc]
  rw [hfact]
  have hint_deriv := (hcont_inner.integral_hasStrictDerivAt 0 t).hasDerivAt
  refine ((TauCeti.hasDerivAt_dysonSeriesLeft hA t).mul hint_deriv).congr_deriv ?_
  have hcancel : TauCeti.dysonSeriesLeft A t *
      (TauCeti.dysonSeries (-A) t * B t * TauCeti.dysonSeriesLeft A t) =
      B t * hillSTM p t 0 a ε := by
    rw [← Matrix.mul_assoc (TauCeti.dysonSeriesLeft A t), ← Matrix.mul_assoc,
      TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA t, Matrix.one_mul, hillSTM_zero_right]
  rw [hcancel, Matrix.mul_assoc (A t), ← congrFun hfact t]

/-- **Sensitivity differential equation for $\frac{\partial \Theta}{\partial a}$**:
$\frac{\mathrm{d}}{\mathrm{d}t} \frac{\partial \Theta}{\partial a}(t, 0) =
A(t) \frac{\partial \Theta}{\partial a}(t, 0) + \frac{\partial A}{\partial a} \Theta(t, 0)$. -/
theorem hasDerivAt_hillSensitivityA {p : ℝ → ℝ} (hp : Continuous p) (t a ε : ℝ) :
    HasDerivAt (fun τ ↦ hillSensitivityA p τ a ε)
      (hillGenerator p a ε t * hillSensitivityA p t a ε +
        partialAGenerator * hillSTM p t 0 a ε) t := by
  rw [funext fun τ ↦ hillSensitivityA_eq_integral hp τ a ε]
  exact (hasDerivAt_duhamel_matrix hp a ε (B := fun _ ↦ partialAGenerator) continuous_const t
    |>.congr_deriv (by rw [← hillSensitivityA_eq_integral hp t a ε]))

/-- **Sensitivity differential equation for $\frac{\partial \Theta}{\partial \epsilon}$**:
$\frac{\mathrm{d}}{\mathrm{d}t} \frac{\partial \Theta}{\partial \epsilon}(t, 0) =
A(t) \frac{\partial \Theta}{\partial \epsilon}(t, 0) + \frac{\partial A}{\partial \epsilon}(t)
\Theta(t, 0)$. -/
theorem hasDerivAt_hillSensitivityEps {p : ℝ → ℝ} (hp : Continuous p) (t a ε : ℝ) :
    HasDerivAt (fun τ ↦ hillSensitivityEps p τ a ε)
      (hillGenerator p a ε t * hillSensitivityEps p t a ε +
        partialEpsGenerator p t * hillSTM p t 0 a ε) t := by
  rw [funext fun τ ↦ hillSensitivityEps_eq_integral hp τ a ε]
  have hBp : Continuous (partialEpsGenerator p) :=
    (funext fun s ↦ partialEpsGenerator_def p s) ▸ hp.smul continuous_const
  exact (hasDerivAt_duhamel_matrix hp a ε hBp t).congr_deriv
    (by rw [← hillSensitivityEps_eq_integral hp t a ε])

/-- **Global Cauchy-problem uniqueness characterization of $\frac{\partial \Theta}{\partial a}$**:
a matrix trajectory $S$ satisfies $S(0) = 0$ and $\dot{S}(t) = A(t) S(t) + (\partial_a A)
\Theta(t, 0)$ on $\mathbb{R}$ if and only if $S(t) = \frac{\partial \Theta}{\partial a}(t, 0; a,
\epsilon)$ for all $t \in \mathbb{R}$. -/
theorem eq_hillSensitivityA_iff {p : ℝ → ℝ} (hp : Continuous p) (a ε : ℝ)
    (S : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    (S 0 = 0 ∧ ∀ t, HasDerivAt S
        (hillGenerator p a ε t * S t + partialAGenerator * hillSTM p t 0 a ε) t) ↔
      ∀ t, S t = hillSensitivityA p t a ε := by
  constructor
  · rintro ⟨hS0, hSd⟩ t
    have hdiff : ∀ τ, HasDerivAt (fun u ↦ S u - hillSensitivityA p u a ε)
        (hillGenerator p a ε τ * (S τ - hillSensitivityA p τ a ε)) τ := fun τ ↦
      ((hSd τ).sub (hasDerivAt_hillSensitivityA hp τ a ε)).congr_deriv (by noncomm_ring)
    have heq := TauCeti.eq_linearPropagator_mul (continuous_hillGenerator hp a ε) hdiff t 0
    rw [hS0, hillSensitivityA_zero hp, sub_self, mul_zero] at heq
    exact sub_eq_zero.1 heq
  · intro hS
    rw [funext hS]
    exact ⟨hillSensitivityA_zero hp a ε, fun t ↦ hasDerivAt_hillSensitivityA hp t a ε⟩

/-- **Global Cauchy-problem uniqueness characterization of
$\frac{\partial \Theta}{\partial \epsilon}$**: a matrix trajectory $S$ satisfies $S(0) = 0$ and
$\dot{S}(t) = A(t) S(t) + (\partial_\epsilon A(t)) \Theta(t, 0)$ on $\mathbb{R}$ if and only if
$S(t) = \frac{\partial \Theta}{\partial \epsilon}(t, 0; a, \epsilon)$ for all $t \in \mathbb{R}$. -/
theorem eq_hillSensitivityEps_iff {p : ℝ → ℝ} (hp : Continuous p) (a ε : ℝ)
    (S : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    (S 0 = 0 ∧ ∀ t, HasDerivAt S
        (hillGenerator p a ε t * S t + partialEpsGenerator p t * hillSTM p t 0 a ε) t) ↔
      ∀ t, S t = hillSensitivityEps p t a ε := by
  constructor
  · rintro ⟨hS0, hSd⟩ t
    have hdiff : ∀ τ, HasDerivAt (fun u ↦ S u - hillSensitivityEps p u a ε)
        (hillGenerator p a ε τ * (S τ - hillSensitivityEps p τ a ε)) τ := fun τ ↦
      ((hSd τ).sub (hasDerivAt_hillSensitivityEps hp τ a ε)).congr_deriv (by noncomm_ring)
    have heq := TauCeti.eq_linearPropagator_mul (continuous_hillGenerator hp a ε) hdiff t 0
    rw [hS0, hillSensitivityEps_zero hp, sub_self, mul_zero] at heq
    exact sub_eq_zero.1 heq
  · intro hS
    rw [funext hS]
    exact ⟨hillSensitivityEps_zero hp a ε, fun t ↦ hasDerivAt_hillSensitivityEps hp t a ε⟩

/-- Commutation of matrix trace with partial differentiation in $a$:
$\frac{\partial}{\partial a} \mathrm{Tr}[\Theta(2\pi, 0; a, \epsilon)] =
\mathrm{Tr}\left[\frac{\partial \Theta}{\partial a}(2\pi, 0; a, \epsilon)\right]$. -/
theorem deriv_trace_hillMonodromy_a {p : ℝ → ℝ} (hp : Continuous p) (a ε : ℝ) :
    deriv (fun a' ↦ (hillMonodromy p a' ε).trace) a =
      (hillSensitivityA p (2 * Real.pi) a ε).trace := by
  simp_rw [← traceFinTwoCLM_apply]
  refine (HasDerivAt.deriv ?_)
  simp_rw [hillMonodromy_def]
  exact (traceFinTwoCLM.hasFDerivAt.comp_hasDerivAt a
    (hasDerivAt_hillSTM_a hp (2 * Real.pi) a ε)).congr_deriv
    (congrArg traceFinTwoCLM (hillSensitivityA_eq_integral hp (2 * Real.pi) a ε).symm)

/-- Commutation of matrix trace with partial differentiation in $\epsilon$:
$\frac{\partial}{\partial \epsilon} \mathrm{Tr}[\Theta(2\pi, 0; a, \epsilon)] =
\mathrm{Tr}\left[\frac{\partial \Theta}{\partial \epsilon}(2\pi, 0; a, \epsilon)\right]$. -/
theorem deriv_trace_hillMonodromy_eps {p : ℝ → ℝ} (hp : Continuous p) (a ε : ℝ) :
    deriv (fun ε' ↦ (hillMonodromy p a ε').trace) ε =
      (hillSensitivityEps p (2 * Real.pi) a ε).trace := by
  simp_rw [← traceFinTwoCLM_apply]
  refine (HasDerivAt.deriv ?_)
  simp_rw [hillMonodromy_def]
  exact (traceFinTwoCLM.hasFDerivAt.comp_hasDerivAt ε
    (hasDerivAt_hillSTM_eps hp (2 * Real.pi) a ε)).congr_deriv
    (congrArg traceFinTwoCLM (hillSensitivityEps_eq_integral hp (2 * Real.pi) a ε).symm)

/-- **Universal nonvanishing of the full matrix derivative $\frac{\partial \Theta}{\partial a}
(2\pi, 0; a, \epsilon)$**: for every continuous forcing profile `p` and every
$(a, \epsilon) \in \mathbb{R}^2$, the $2 \times 2$ matrix sensitivity
$\frac{\partial \Theta}{\partial a}(2\pi, 0; a, \epsilon)$ is nonzero. -/
theorem hillSensitivityA_two_pi_ne_zero {p : ℝ → ℝ} (hp : Continuous p) (a ε : ℝ) :
    hillSensitivityA p (2 * Real.pi) a ε ≠ 0 := by
  intro hzero
  set A := hillGenerator p a ε
  have hA : Continuous A := continuous_hillGenerator hp a ε
  set Θ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ hillSTM p s 0 a ε
  have hΘ_inv_eq : ∀ s, (Θ s)⁻¹ = TauCeti.dysonSeries (-A) s := fun s ↦
    Matrix.inv_eq_left_inv (A := Θ s) (B := TauCeti.dysonSeries (-A) s) <| by
      dsimp [Θ]; rw [hillSTM_zero_right]
      exact TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hA s
  set K : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ (Θ s)⁻¹ * partialAGenerator * Θ s
  have hK_cont : Continuous K := by
    have hfun : K = fun s ↦ TauCeti.dysonSeries (-A) s * partialAGenerator *
        TauCeti.dysonSeriesLeft A s :=
      funext fun s ↦ by dsimp [K, Θ]; rw [hΘ_inv_eq s, hillSTM_zero_right]
    rw [hfun]
    exact ((TauCeti.continuous_dysonSeries hA.neg).mul continuous_const).mul
      (TauCeti.continuous_dysonSeriesLeft hA)
  have hint_zero : ∫ s in (0 : ℝ)..(2 * Real.pi), K s = 0 := by
    have hrel : hillSensitivityA p (2 * Real.pi) a ε =
        Θ (2 * Real.pi) * ∫ s in (0 : ℝ)..(2 * Real.pi), K s := by
      rw [hillSensitivityA_eq_integral hp]
      let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
        ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ) (Θ (2 * Real.pi))
      have hcomm := L.intervalIntegral_comp_comm
        (hK_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
      refine Eq.trans ?_ hcomm
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      change hillSTM p (2 * Real.pi) s a ε * partialAGenerator * hillSTM p s 0 a ε =
        hillSTM p (2 * Real.pi) 0 a ε * ((Θ s)⁻¹ * partialAGenerator * Θ s)
      dsimp [Θ]
      rw [hΘ_inv_eq s, hillSTM_def, hillSTM_zero_right, hillSTM_zero_right,
        TauCeti.linearPropagator_def]
      simp only [Matrix.mul_assoc, A]
    rw [hzero] at hrel
    have hmul := congrArg (fun M ↦ (Θ (2 * Real.pi))⁻¹ * M) hrel.symm
    have hdet2pi : IsUnit (Θ (2 * Real.pi)).det := by
      dsimp [Θ]; rw [det_hillSTM_eq_one hp]; exact isUnit_one
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet2pi, Matrix.one_mul,
      Matrix.mul_zero] using hmul
  have hentry10 : ∫ s in (0 : ℝ)..(2 * Real.pi), evalFinTwoCLM 1 0 (K s) = 0 := by
    have hcomm : (∫ s in (0 : ℝ)..(2 * Real.pi), evalFinTwoCLM 1 0 (K s)) =
        evalFinTwoCLM 1 0 (∫ s in (0 : ℝ)..(2 * Real.pi), K s) :=
      (evalFinTwoCLM 1 0).intervalIntegral_comp_comm
        (hK_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
    have hz : evalFinTwoCLM 1 0 (∫ s in (0 : ℝ)..(2 * Real.pi), K s) = 0 :=
      (congrArg (evalFinTwoCLM 1 0) hint_zero).trans (map_zero _)
    exact hcomm.trans hz
  have hK10_eq : ∀ s, evalFinTwoCLM 1 0 (K s) = -(Θ s 0 0 ^ 2) := fun s ↦ by
    change K s 1 0 = -(Θ s 0 0 ^ 2)
    have hdet_s : (Θ s).det = 1 := det_hillSTM_eq_one hp s 0 a ε
    have hadj : (Θ s)⁻¹ = (Θ s).adjugate := by
      rw [Matrix.inv_def, hdet_s, Ring.inverse_one, one_smul]
    dsimp [K]; rw [hadj]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      partialAGenerator_apply, Fin.isValue, one_ne_zero, zero_ne_one, and_self, and_false,
      false_and, ↓reduceIte]
    ring
  have hcont_00 : Continuous (fun s ↦ Θ s 0 0 ^ 2) :=
    (continuous_neg.comp ((evalFinTwoCLM 1 0).continuous.comp hK_cont)).congr fun s ↦ by
      change -(evalFinTwoCLM 1 0 (K s)) = Θ s 0 0 ^ 2; rw [hK10_eq s, neg_neg]
  have hint_00 : ∫ s in (0 : ℝ)..(2 * Real.pi), Θ s 0 0 ^ 2 = 0 := by
    have hcongr : (∫ s in (0 : ℝ)..(2 * Real.pi), evalFinTwoCLM 1 0 (K s)) =
        -(∫ s in (0 : ℝ)..(2 * Real.pi), Θ s 0 0 ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ ↦ hK10_eq s
    linarith
  have hΘ0 : Θ 0 0 0 ^ 2 = 1 := by dsimp [Θ]; rw [hillSTM_self hp 0 a ε]; norm_num
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.1 hcont_00.continuousAt (1 / 2)
    (by norm_num)
  set δ := min (r / 2) (2 * Real.pi)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) Real.two_pi_pos
  have hge_half : ∀ s ∈ Set.Icc 0 δ, (1 / 2 : ℝ) ≤ Θ s 0 0 ^ 2 := fun s hs ↦ by
    have hdist : dist s 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_pos))
    have hb := hr_ball hdist
    rw [Real.dist_eq, hΘ0] at hb
    linarith [(abs_lt.1 hb).1]
  have hint_split : (∫ s in (0 : ℝ)..δ, Θ s 0 0 ^ 2) +
      (∫ s in δ..(2 * Real.pi), Θ s 0 0 ^ 2) = ∫ s in (0 : ℝ)..(2 * Real.pi), Θ s 0 0 ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont_00.intervalIntegrable (μ := MeasureTheory.volume) 0 δ)
      (hcont_00.intervalIntegrable (μ := MeasureTheory.volume) δ (2 * Real.pi))
  have hint_left : δ * (1 / 2) ≤ ∫ s in (0 : ℝ)..δ, Θ s 0 0 ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on hδ_pos.le
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (hcont_00.intervalIntegrable (μ := MeasureTheory.volume) 0 δ) hge_half
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono
  have hint_right : 0 ≤ ∫ s in δ..(2 * Real.pi), Θ s 0 0 ^ 2 :=
    intervalIntegral.integral_nonneg (min_le_right _ _) fun s _ ↦ sq_nonneg _
  linarith

end Papers.arxiv_2408_08390

end
