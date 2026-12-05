module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01441.PoincareKorn
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Probability.Concentration.Poincare.Constant

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Weighted Sobolev Spaces, Agmon Inequality, and Moment Bounds under Poincaré

Weighted $H^1(\mu)$ Hilbert space for $C^2$ log-densities $d\mu = e^{-\phi}\,dx$, weighted
integration by parts, Agmon's $\int \psi^2 \|\nabla \phi\|^2\,d\mu$ energy inequality under
$\|\nabla^2 \phi\|_{\mathrm{HS}}^2 \le \varepsilon \|\nabla \phi\|^2 + C_\varepsilon$, finite
second moments from `PoincareInequality`, and local restriction to `TauCeti.W1p` on bounded open
sets, supporting Proposition 1 Part B of Thomas A. Courtade and Max Fathi, *Stability of the
Poincaré--Korn inequality* (`arXiv:2405.01441v1`, `main.tex`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01441.integral_withDensity_exp_neg`,
  `Papers.arxiv_2405_01441.integral_fderiv_apply_mul_exp_neg_eq`: weighted density integrals
  and $C_c^1$ integration by parts under $d\mu = e^{-\phi}\,dx$.
- `Papers.arxiv_2405_01441.exists_abs_trace_fderiv_gradient_le`,
  `Papers.arxiv_2405_01441.agmon_ineq_of_hasCompactSupport`: pointwise trace bound and Agmon
  inequality for compactly supported $C^1$ functions.
- `Papers.arxiv_2405_01441.memLp_id_two_of_poincareInequality`: finite second moment from
  `PoincareInequality`.
- `Papers.arxiv_2405_01441.weightedH1Submodule`,
  `Papers.arxiv_2405_01441.WeightedH1`,
  `Papers.arxiv_2405_01441.WeightedH1.valL`,
  `Papers.arxiv_2405_01441.WeightedH1.gradL`,
  `Papers.arxiv_2405_01441.WeightedH1.ofTestFunction`: weighted $H^1(\mu)$ Hilbert space.
- `Papers.arxiv_2405_01441.WeightedH1.variance_le_mul_integral_grad_sq`,
  `Papers.arxiv_2405_01441.WeightedH1.agmon_ineq`,
  `Papers.arxiv_2405_01441.WeightedH1.const_mem_weightedH1Submodule`,
  `Papers.arxiv_2405_01441.WeightedH1.exists_w1p_restrict`: Poincaré, Agmon, constants, and
  `TauCeti.W1p` local restrictions on `WeightedH1`.

## Source correspondence

- `main.tex`, Proposition 1 (`lines 109--113`), citing
  Carrapatoso--Dolbeault--Hérau--Mischler--Mouhot `[CDHMM, Theorem 1]`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
  RealInnerProductSpace

private lemma hasCompactSupport_of_zero_outside {α β : Type*} [TopologicalSpace α] [T2Space α]
    [Zero β] {K : Set α} (hK : IsCompact K) {f : α → β} (hf : ∀ x ∉ K, f x = 0) :
    HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
    by_contra fun hxK ↦ hx (hf x hxK)

/-! ### 1. Weighted Density Measure and $C_c^1$ Integration by Parts -/

section WeightedDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Bochner integral against `volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))`
expressed as a Lebesgue integral weighted by `Real.exp (-φ x)`. -/
theorem integral_withDensity_exp_neg {φ : E → ℝ} (hφ : Continuous φ)
    {μ : Measure E} (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) :
    ∫ x, f x ∂μ = ∫ x, Real.exp (-φ x) • f x := by
  have hmeas : Measurable (fun x : E ↦ ENNReal.ofReal (Real.exp (-φ x))) :=
    (Real.continuous_exp.comp hφ.neg).measurable.ennreal_ofReal
  rw [hμ, integral_withDensity_eq_integral_toReal_smul hmeas
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Equivalence of integrability under `dμ = exp (-φ) dx` and weighted Lebesgue integrability. -/
theorem integrable_withDensity_exp_neg_iff {φ : E → ℝ} (hφ : Continuous φ)
    {μ : Measure E} (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) :
    Integrable f μ ↔ Integrable (fun x ↦ Real.exp (-φ x) • f x) volume := by
  have hmeas : Measurable (fun x : E ↦ ENNReal.ofReal (Real.exp (-φ x))) :=
    (Real.continuous_exp.comp hφ.neg).measurable.ennreal_ofReal
  rw [hμ, integrable_withDensity_iff_integrable_smul' hmeas
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- A measure with continuous log-density `exp (-φ)` is finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_withDensity_exp_neg {φ : E → ℝ} (hφ : Continuous φ)
    {μ : Measure E} (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))) :
    IsFiniteMeasureOnCompacts μ := by
  refine ⟨fun K hK ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  · obtain ⟨x₀, -, hx₀⟩ := hK.exists_isMaxOn hKne (Real.continuous_exp.comp hφ.neg).continuousOn
    let M : ℝ := Real.exp (-φ x₀)
    have hle : ∀ x ∈ K, ENNReal.ofReal (Real.exp (-φ x)) ≤ ENNReal.ofReal M := fun x hx ↦
      ENNReal.ofReal_le_ofReal (hx₀ hx)
    rw [hμ, withDensity_apply _ hK.measurableSet]
    calc ∫⁻ x in K, ENNReal.ofReal (Real.exp (-φ x)) ∂volume
        ≤ ∫⁻ _ in K, ENNReal.ofReal M ∂volume :=
          setLIntegral_mono' hK.measurableSet hle
      _ = ENNReal.ofReal M * volume K := setLIntegral_const K (ENNReal.ofReal M)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- Any continuous compactly supported function is integrable under `dμ = exp (-φ) dx`. -/
theorem integrable_of_continuous_hasCompactSupport_exp_neg {φ : E → ℝ} (hφ : Continuous φ)
    {μ : Measure E} (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : Continuous f) (hfc : HasCompactSupport f) : Integrable f μ := by
  rw [integrable_withDensity_exp_neg_iff hφ hμ]
  refine ((Real.continuous_exp.comp hφ.neg).smul hf).integrable_of_hasCompactSupport ?_
  exact hasCompactSupport_of_zero_outside hfc.isCompact fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport hx]

/-- Weighted integration by parts for compactly supported $C^1$ functions under
$d\mu = e^{-\phi}\,dx$: $\int \partial_v g \, d\mu = \int g \, \partial_v \phi \, d\mu$. -/
theorem integral_fderiv_apply_mul_exp_neg_eq {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    {μ : Measure E} (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (v : E) :
    ∫ x, fderiv ℝ g x v ∂μ = ∫ x, g x * fderiv ℝ φ x v ∂μ := by
  have hexp_cd : ContDiff ℝ 1 (fun x ↦ Real.exp (-φ x)) := Real.contDiff_exp.comp hφ.neg
  let F : E → ℝ := fun x ↦ g x * Real.exp (-φ x)
  have hF_cd : ContDiff ℝ 1 F := hg.mul hexp_cd
  have hF_supp : HasCompactSupport F :=
    hasCompactSupport_of_zero_outside hgc.isCompact fun x hx ↦ by
      simp [F, image_eq_zero_of_notMem_tsupport hx]
  have h0 : ∫ x, fderiv ℝ F x v = 0 :=
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hF_cd hF_supp v
  have hderiv (x : E) : fderiv ℝ F x v =
      Real.exp (-φ x) * fderiv ℝ g x v - Real.exp (-φ x) * (g x * fderiv ℝ φ x v) := by
    have hdg : HasFDerivAt g (fderiv ℝ g x) x := (hg.differentiable one_ne_zero x).hasFDerivAt
    have hdφ : HasFDerivAt (fun y ↦ -φ y) (-fderiv ℝ φ x) x :=
      (hφ.differentiable one_ne_zero x).hasFDerivAt.neg
    have hdexp : HasFDerivAt (fun y ↦ Real.exp (-φ y))
        (Real.exp (-φ x) • (-fderiv ℝ φ x)) x := by
      change HasFDerivAt (Real.exp ∘ fun y ↦ -φ y) _ x
      exact HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_exp (-φ x)) hdφ
    have hF_at : HasFDerivAt F
        (g x • (Real.exp (-φ x) • (-fderiv ℝ φ x)) + Real.exp (-φ x) • fderiv ℝ g x) x :=
      hdg.mul hdexp
    rw [hF_at.fderiv]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
    ring
  have h1_cont : Continuous (fun x ↦ Real.exp (-φ x) * fderiv ℝ g x v) :=
    (Real.continuous_exp.comp hφ.continuous.neg).mul
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have h1_supp : HasCompactSupport (fun x ↦ Real.exp (-φ x) * fderiv ℝ g x v) :=
    hasCompactSupport_of_zero_outside (hgc.fderiv ℝ).isCompact fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have h2_cont : Continuous (fun x ↦ Real.exp (-φ x) * (g x * fderiv ℝ φ x v)) :=
    (Real.continuous_exp.comp hφ.continuous.neg).mul
      (hg.continuous.mul ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have h2_supp : HasCompactSupport (fun x ↦ Real.exp (-φ x) * (g x * fderiv ℝ φ x v)) :=
    hasCompactSupport_of_zero_outside hgc.isCompact fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have h0' : (∫ x, Real.exp (-φ x) * fderiv ℝ g x v) -
      ∫ x, Real.exp (-φ x) * (g x * fderiv ℝ φ x v) = 0 := by
    rw [← integral_sub (h1_cont.integrable_of_hasCompactSupport h1_supp)
      (h2_cont.integrable_of_hasCompactSupport h2_supp)]
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).symm.trans h0
    exact hderiv x
  rw [integral_withDensity_exp_neg hφ.continuous hμ,
    integral_withDensity_exp_neg hφ.continuous hμ]
  simp only [smul_eq_mul]
  linarith

end WeightedDensity

/-! ### 2. Agmon Inequality -/

section AgmonInequality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Under $\forall \varepsilon > 0,\,\exists C_\varepsilon > 0$ with
$\|\nabla^2 \phi\|_{\mathrm{HS}}^2 \le \varepsilon \|\nabla \phi\|^2 + C_\varepsilon$, the trace
$\Delta \phi = \mathrm{Tr}(D(\nabla \phi))$ satisfies $|\Delta \phi(x)| \le \frac{1}{4}
\|\nabla \phi(x)\|^2 + C_A$. -/
theorem exists_abs_trace_fderiv_gradient_le {φ : E → ℝ}
    (hφ_hess : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧
      ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient φ) x) ≤ ε * ‖gradient φ x‖ ^ 2 + Cε) :
    ∃ C_A : ℝ, 0 < C_A ∧ ∀ x : E,
      |LinearMap.trace ℝ E (fderiv ℝ (gradient φ) x)| ≤ (1 / 4 : ℝ) * ‖gradient φ x‖ ^ 2 + C_A := by
  let d : ℕ := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  have hε_pos : (0 : ℝ) < 1 / (2 * ((d : ℝ) + 1)) := by positivity
  obtain ⟨Cε, hCε, hbd⟩ := hφ_hess (1 / (2 * ((d : ℝ) + 1))) hε_pos
  refine ⟨((d : ℝ) * Cε + 1) / 2, by positivity, fun x ↦ ?_⟩
  let T : E →L[ℝ] E := fderiv ℝ (gradient φ) x
  have htr_sq : |LinearMap.trace ℝ E (T : E →ₗ[ℝ] E)| ^ 2 ≤
      (d : ℝ) * TauCeti.PDE.eucHsSq T := by
    rw [LinearMap.trace_eq_sum_inner (T : E →ₗ[ℝ] E) b, sq_abs]
    have hsum_le : |∑ i : Fin d, ⟪b i, (T : E →ₗ[ℝ] E) (b i)⟫_ℝ| ≤ ∑ i : Fin d, ‖T (b i)‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      simpa [b.orthonormal.1 i, one_mul] using abs_real_inner_le_norm (b i) (T (b i))
    calc (∑ i : Fin d, ⟪b i, (T : E →ₗ[ℝ] E) (b i)⟫_ℝ) ^ 2
        = |∑ i : Fin d, ⟪b i, (T : E →ₗ[ℝ] E) (b i)⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ i : Fin d, (1 : ℝ) * ‖T (b i)‖) ^ 2 := by
          simp only [one_mul]; exact pow_le_pow_left₀ (abs_nonneg _) hsum_le 2
      _ ≤ (∑ _i : Fin d, (1 : ℝ) ^ 2) * ∑ i : Fin d, ‖T (b i)‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (d : ℝ) * TauCeti.PDE.eucHsSq T := by
          rw [TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis b T]
          simp [d]
  have hd_eps : (d : ℝ) * (1 / (2 * ((d : ℝ) + 1))) ≤ (1 / 2 : ℝ) := by
    have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hhess :
      (d : ℝ) * TauCeti.PDE.eucHsSq T ≤ (1 / 2 : ℝ) * ‖gradient φ x‖ ^ 2 + (d : ℝ) * Cε := by
    have := mul_le_mul_of_nonneg_left (hbd x) (Nat.cast_nonneg d)
    have hterm : (d : ℝ) * (1 / (2 * ((d : ℝ) + 1)) * ‖gradient φ x‖ ^ 2 + Cε) ≤
        (1 / 2 : ℝ) * ‖gradient φ x‖ ^ 2 + (d : ℝ) * Cε := by
      rw [mul_add, ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right hd_eps (sq_nonneg _)) le_rfl
    exact this.trans hterm
  have h2tr : 2 * |LinearMap.trace ℝ E (T : E →ₗ[ℝ] E)| ≤
      |LinearMap.trace ℝ E (T : E →ₗ[ℝ] E)| ^ 2 + 1 := by
    nlinarith [sq_nonneg (|LinearMap.trace ℝ E (T : E →ₗ[ℝ] E)| - 1)]
  linarith

private lemma agmon_identity_of_hasCompactSupport {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    {μ : Measure E} (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, ψ x ^ 2 * ‖gradient φ x‖ ^ 2 ∂μ =
      2 * ∫ x, ψ x * ⟪gradient ψ x, gradient φ x⟫_ℝ ∂μ +
        ∫ x, ψ x ^ 2 * LinearMap.trace ℝ E (fderiv ℝ (gradient φ) x) ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  let d : ℕ := Module.finrank ℝ E
  have hgradφ_cd : ContDiff ℝ 1 (gradient φ) :=
    ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
      (hφ.fderiv_right (m := 1) (by decide))
  have hgradψ_cont : Continuous (gradient ψ) :=
    ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).continuous.comp
      (hψ.continuous_fderiv one_ne_zero)
  have hg_cd (i : Fin d) : ContDiff ℝ 1 (fun x ↦ ψ x ^ 2 * ⟪gradient φ x, b i⟫_ℝ) :=
    (hψ.pow 2).mul (hgradφ_cd.inner ℝ contDiff_const)
  have hg_supp (i : Fin d) : HasCompactSupport (fun x ↦ ψ x ^ 2 * ⟪gradient φ x, b i⟫_ℝ) :=
    hasCompactSupport_of_zero_outside hψc.isCompact fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hibp (i : Fin d) :
      ∫ x, fderiv ℝ (fun y ↦ ψ y ^ 2 * ⟪gradient φ y, b i⟫_ℝ) x (b i) ∂μ =
        ∫ x, (ψ x ^ 2 * ⟪gradient φ x, b i⟫_ℝ) * fderiv ℝ φ x (b i) ∂μ :=
    integral_fderiv_apply_mul_exp_neg_eq (hφ.of_le (by simp)) hμ (hg_cd i) (hg_supp i) (b i)
  have hfderiv_g (i : Fin d) (x : E) :
      fderiv ℝ (fun y ↦ ψ y ^ 2 * ⟪gradient φ y, b i⟫_ℝ) x (b i) =
        2 * ψ x * ⟪gradient ψ x, b i⟫_ℝ * ⟪gradient φ x, b i⟫_ℝ +
          ψ x ^ 2 * ⟪fderiv ℝ (gradient φ) x (b i), b i⟫_ℝ := by
    have hd1 : HasFDerivAt (fun y ↦ ψ y ^ 2) ((2 * ψ x) • fderiv ℝ ψ x) x := by
      refine ((hψ.differentiable one_ne_zero x).hasFDerivAt.pow 2).congr_fderiv ?_
      ext w; simp [smul_apply, smul_eq_mul, two_mul]
    have hd2' : HasFDerivAt (fun y ↦ ⟪b i, gradient φ y⟫_ℝ)
        ((innerSL ℝ (b i)).comp (fderiv ℝ (gradient φ) x)) x :=
      (innerSL ℝ (b i)).hasFDerivAt.comp x
        ((hgradφ_cd.differentiable one_ne_zero x).hasFDerivAt)
    have hd2 : HasFDerivAt (fun y ↦ ⟪gradient φ y, b i⟫_ℝ)
        ((innerSL ℝ (b i)).comp (fderiv ℝ (gradient φ) x)) x := by
      simpa only [real_inner_comm (b i)] using hd2'
    have hmul : HasFDerivAt (fun y ↦ ψ y ^ 2 * ⟪gradient φ y, b i⟫_ℝ)
        (ψ x ^ 2 • ((innerSL ℝ (b i)).comp (fderiv ℝ (gradient φ) x)) +
          ⟪gradient φ x, b i⟫_ℝ • ((2 * ψ x) • fderiv ℝ ψ x)) x :=
      hd1.mul hd2
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
    have hgi : fderiv ℝ ψ x (b i) = ⟪gradient ψ x, b i⟫_ℝ := inner_gradient_left.symm
    rw [hgi, real_inner_comm (b i) (gradient φ x),
      real_inner_comm (b i) (fderiv ℝ (gradient φ) x (b i))]
    ring
  have hint_lhs (i : Fin d) :
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ ψ y ^ 2 * ⟪gradient φ y, b i⟫_ℝ) x (b i)) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      (((hg_cd i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hasCompactSupport_of_zero_outside hψc.isCompact fun x hx ↦ by
        rw [hfderiv_g i x, image_eq_zero_of_notMem_tsupport hx]; ring)
  have hint_rhs (i : Fin d) :
      Integrable (fun x ↦ (ψ x ^ 2 * ⟪gradient φ x, b i⟫_ℝ) * fderiv ℝ φ x (b i)) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      (((hψ.continuous.pow 2).mul (hgradφ_cd.continuous.inner continuous_const)).mul
        ((hφ.of_le (by simp)).continuous_fderiv one_ne_zero |>.clm_apply continuous_const))
      (hasCompactSupport_of_zero_outside hψc.isCompact fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx])
  have htr_cont : Continuous (fun x : E ↦ LinearMap.trace ℝ E (fderiv ℝ (gradient φ) x)) := by
    have heq : (fun x : E ↦ LinearMap.trace ℝ E (fderiv ℝ (gradient φ) x)) =
        fun x ↦ ∑ i : Fin d, ⟪b i, fderiv ℝ (gradient φ) x (b i)⟫_ℝ :=
      funext fun x ↦ LinearMap.trace_eq_sum_inner (fderiv ℝ (gradient φ) x : E →ₗ[ℝ] E) b
    rw [heq]
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.inner
      ((hgradφ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hi1 : Integrable (fun x ↦ ψ x * ⟪gradient ψ x, gradient φ x⟫_ℝ) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      (hψ.continuous.mul (hgradψ_cont.inner hgradφ_cd.continuous))
      (hasCompactSupport_of_zero_outside hψc.isCompact fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx])
  have hi2 : Integrable (fun x ↦ ψ x ^ 2 * LinearMap.trace ℝ E (fderiv ℝ (gradient φ) x)) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      ((hψ.continuous.pow 2).mul htr_cont)
      (hasCompactSupport_of_zero_outside hψc.isCompact fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx])
  have hsum_eq := Finset.sum_congr rfl fun (i : Fin d) (_ : i ∈ Finset.univ) ↦ hibp i
  rw [← integral_finsetSum _ fun i _ ↦ hint_lhs i,
    ← integral_finsetSum _ fun i _ ↦ hint_rhs i] at hsum_eq
  have hlhs_pt (x : E) : (∑ i : Fin d, fderiv ℝ (fun y ↦ ψ y ^ 2 * ⟪gradient φ y, b i⟫_ℝ) x (b i)) =
      2 * (ψ x * ⟪gradient ψ x, gradient φ x⟫_ℝ) +
        ψ x ^ 2 * LinearMap.trace ℝ E (fderiv ℝ (gradient φ) x) := by
    simp_rw [hfderiv_g, Finset.sum_add_distrib]
    congr 1
    · calc ∑ i : Fin d, 2 * ψ x * ⟪gradient ψ x, b i⟫_ℝ * ⟪gradient φ x, b i⟫_ℝ
          = 2 * ψ x * ∑ i : Fin d, ⟪gradient ψ x, b i⟫_ℝ * ⟪b i, gradient φ x⟫_ℝ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_comm (gradient φ x) (b i)]; ring
        _ = 2 * (ψ x * ⟪gradient ψ x, gradient φ x⟫_ℝ) := by
              rw [b.sum_inner_mul_inner, mul_assoc]
    · rw [← Finset.mul_sum, LinearMap.trace_eq_sum_inner (fderiv ℝ (gradient φ) x : E →ₗ[ℝ] E) b]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦
        real_inner_comm (b i) (fderiv ℝ (gradient φ) x (b i))
  have hrhs_pt (x : E) :
      (∑ i : Fin d, (ψ x ^ 2 * ⟪gradient φ x, b i⟫_ℝ) * fderiv ℝ φ x (b i)) =
        ψ x ^ 2 * ‖gradient φ x‖ ^ 2 := by
    calc ∑ i : Fin d, (ψ x ^ 2 * ⟪gradient φ x, b i⟫_ℝ) * fderiv ℝ φ x (b i)
        = ψ x ^ 2 * ∑ i : Fin d, ⟪gradient φ x, b i⟫_ℝ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_gradient_left]; ring
      _ = ψ x ^ 2 * ‖gradient φ x‖ ^ 2 := by rw [b.sum_sq_inner_left]
  rw [integral_congr_ae (ae_of_all _ hlhs_pt), integral_congr_ae (ae_of_all _ hrhs_pt),
    integral_add (hi1.const_mul 2) hi2, integral_const_mul] at hsum_eq
  exact hsum_eq.symm

/-- **Agmon's inequality for compactly supported $C^1$ functions**: under `hφ_hess`, there exists
$C_A > 0$ depending only on $\phi$ such that
$\int \psi^2 \|\nabla \phi\|^2\,d\mu \le 8 \int \|\nabla \psi\|^2\,d\mu +
4 C_A \int \psi^2\,d\mu$. -/
theorem agmon_ineq_of_hasCompactSupport {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_hess : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧
      ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient φ) x) ≤ ε * ‖gradient φ x‖ ^ 2 + Cε) :
    ∃ C_A : ℝ, 0 < C_A ∧ ∀ {μ : Measure E},
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) →
      ∀ {ψ : E → ℝ}, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∫ x, ψ x ^ 2 * ‖gradient φ x‖ ^ 2 ∂μ ≤
        8 * ∫ x, ‖gradient ψ x‖ ^ 2 ∂μ + 4 * C_A * ∫ x, ψ x ^ 2 ∂μ := by
  obtain ⟨C_A, hCA_pos, htr⟩ := exists_abs_trace_fderiv_gradient_le hφ_hess
  refine ⟨C_A, hCA_pos, fun {μ} hμ {ψ} hψ hψc ↦ ?_⟩
  have hid := agmon_identity_of_hasCompactSupport hφ hμ hψ hψc
  have hgradφ_cd : ContDiff ℝ 1 (gradient φ) :=
    ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
      (hφ.fderiv_right (m := 1) (by decide))
  have hgradψ_cont : Continuous (gradient ψ) :=
    ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).continuous.comp
      (hψ.continuous_fderiv one_ne_zero)
  have htr_cont : Continuous (fun x : E ↦ LinearMap.trace ℝ E (fderiv ℝ (gradient φ) x)) := by
    let b := stdOrthonormalBasis ℝ E
    have heq : (fun x : E ↦ LinearMap.trace ℝ E (fderiv ℝ (gradient φ) x)) =
        fun x ↦ ∑ i, ⟪b i, fderiv ℝ (gradient φ) x (b i)⟫_ℝ :=
      funext fun x ↦ LinearMap.trace_eq_sum_inner (fderiv ℝ (gradient φ) x : E →ₗ[ℝ] E) b
    rw [heq]
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.inner
      ((hgradφ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hint_lhs : Integrable (fun x ↦ ψ x ^ 2 * ‖gradient φ x‖ ^ 2) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      ((hψ.continuous.pow 2).mul (hgradφ_cd.continuous.norm.pow 2))
      (hasCompactSupport_of_zero_outside hψc.isCompact fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx])
  have hint_cross : Integrable (fun x ↦ 2 * (ψ x * ⟪gradient ψ x, gradient φ x⟫_ℝ)) μ :=
    (integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      (hψ.continuous.mul (hgradψ_cont.inner hgradφ_cd.continuous))
      (hasCompactSupport_of_zero_outside hψc.isCompact fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx])).const_mul 2
  have hint_g2 : Integrable (fun x ↦ 2 * ‖gradient ψ x‖ ^ 2) μ :=
    (integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      (hgradψ_cont.norm.pow 2)
      (hasCompactSupport_of_zero_outside (hψc.fderiv ℝ).isCompact fun x hx ↦ by
        have hf0 : fderiv ℝ ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [gradient, hf0])).const_mul 2
  have hint_psi2 : Integrable (fun x ↦ ψ x ^ 2) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      (hψ.continuous.pow 2)
      (hasCompactSupport_of_zero_outside hψc.isCompact fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx])
  have hint_tr : Integrable (fun x ↦ ψ x ^ 2 * LinearMap.trace ℝ E (fderiv ℝ (gradient φ) x)) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      ((hψ.continuous.pow 2).mul htr_cont)
      (hasCompactSupport_of_zero_outside hψc.isCompact fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx])
  have hbound_pt : ∀ x,
      2 * (ψ x * ⟪gradient ψ x, gradient φ x⟫_ℝ) +
        ψ x ^ 2 * LinearMap.trace ℝ E (fderiv ℝ (gradient φ) x) ≤
      (3 / 4 : ℝ) * (ψ x ^ 2 * ‖gradient φ x‖ ^ 2) +
        (2 * ‖gradient ψ x‖ ^ 2 + C_A * ψ x ^ 2) := fun x ↦ by
    have hcs : |ψ x * ⟪gradient ψ x, gradient φ x⟫_ℝ| ≤
        |ψ x| * ‖gradient φ x‖ * ‖gradient ψ x‖ := by
      rw [abs_mul]
      calc |ψ x| * |⟪gradient ψ x, gradient φ x⟫_ℝ|
          ≤ |ψ x| * (‖gradient ψ x‖ * ‖gradient φ x‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        _ = |ψ x| * ‖gradient φ x‖ * ‖gradient ψ x‖ := by ring
    have hyoung : 2 * (ψ x * ⟪gradient ψ x, gradient φ x⟫_ℝ) ≤
        (1 / 2 : ℝ) * (ψ x ^ 2 * ‖gradient φ x‖ ^ 2) + 2 * ‖gradient ψ x‖ ^ 2 := by
      have hsq : 0 ≤ (|ψ x| * ‖gradient φ x‖ - 2 * ‖gradient ψ x‖) ^ 2 := sq_nonneg _
      have h1 : 2 * |ψ x * ⟪gradient ψ x, gradient φ x⟫_ℝ| ≤
          2 * (|ψ x| * ‖gradient φ x‖ * ‖gradient ψ x‖) := by linarith
      nlinarith [le_abs_self (ψ x * ⟪gradient ψ x, gradient φ x⟫_ℝ), sq_abs (ψ x)]
    have htr_x : ψ x ^ 2 * LinearMap.trace ℝ E (fderiv ℝ (gradient φ) x) ≤
        ψ x ^ 2 * ((1 / 4 : ℝ) * ‖gradient φ x‖ ^ 2 + C_A) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (htr x)) (sq_nonneg _)
    linarith
  have hint_rhs2 : Integrable (fun x ↦ 2 * ‖gradient ψ x‖ ^ 2 + C_A * ψ x ^ 2) μ :=
    hint_g2.add (hint_psi2.const_mul C_A)
  have hint_sum_lhs : Integrable (fun x ↦ 2 * (ψ x * ⟪gradient ψ x, gradient φ x⟫_ℝ) +
      ψ x ^ 2 * LinearMap.trace ℝ E (fderiv ℝ (gradient φ) x)) μ :=
    hint_cross.add hint_tr
  have hint_sum_rhs : Integrable (fun x ↦ (3 / 4 : ℝ) * (ψ x ^ 2 * ‖gradient φ x‖ ^ 2) +
      (2 * ‖gradient ψ x‖ ^ 2 + C_A * ψ x ^ 2)) μ :=
    (hint_lhs.const_mul (3 / 4 : ℝ)).add hint_rhs2
  have hmono := integral_mono hint_sum_lhs hint_sum_rhs hbound_pt
  rw [integral_add hint_cross hint_tr, integral_const_mul, ← hid,
    integral_add (hint_lhs.const_mul (3 / 4 : ℝ)) hint_rhs2, integral_const_mul,
    integral_add hint_g2 (hint_psi2.const_mul C_A), integral_const_mul, integral_const_mul] at hmono
  linarith

end AgmonInequality

/-! ### 3. Finite Second Moments from a Poincaré Inequality -/

section MemLpFromPoincare

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Any probability measure on a finite-dimensional real inner product space satisfying a Poincaré
inequality has finite second moment (`MemLp id 2 μ`). -/
theorem memLp_id_two_of_poincareInequality {μ : Measure E} [IsProbabilityMeasure μ] {C_P : ℝ}
    (hP : Measure.PoincareInequality μ C_P) :
    MemLp (id : E → E) 2 μ := by
  let S := Real.smoothTransition
  have hS_cd : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  obtain ⟨L₁, hL₁⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL₁_nn : 0 ≤ L₁ := (norm_nonneg _).trans (hL₁ 0)
  let M : ℝ := 1 + 4 * L₁
  have hM_nn : 0 ≤ M := by positivity
  have htend_ball : Tendsto (fun k : ℕ ↦ (μ (Metric.closedBall (0 : E) k)).toReal)
      atTop (𝓝 1) := by
    have hU : (⋃ k : ℕ, Metric.closedBall (0 : E) k) = Set.univ := Metric.iUnion_closedBall_nat 0
    have hm := tendsto_measure_iUnion_atTop (s := fun k : ℕ ↦ Metric.closedBall (0 : E) k) (μ := μ)
      (fun m n hmn ↦ Metric.closedBall_subset_closedBall (x := (0 : E)) (Nat.cast_le.mpr hmn))
    rw [hU, measure_univ] at hm
    have hcomp := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hm
    rw [ENNReal.toReal_one] at hcomp
    exact hcomp.congr fun _ ↦ rfl
  obtain ⟨R₀, hR₀_ge, hR₀_half⟩ :
      ∃ R₀ : ℕ, 1 ≤ R₀ ∧ (1 / 2 : ℝ) ≤ (μ (Metric.closedBall 0 R₀)).toReal := by
    obtain ⟨N, hN⟩ := (htend_ball.eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists_forall_of_atTop
    exact ⟨max N 1, le_max_right N 1, hN (max N 1) (le_max_left N 1)⟩
  let b := stdOrthonormalBasis ℝ E
  let d : ℕ := Module.finrank ℝ E
  let C' : ℝ := max C_P 0
  let M₀ : ℝ := (R₀ : ℝ) + Real.sqrt (2 * (C' * M ^ 2))
  let M₂ : ℝ := C' * M ^ 2 + M₀ ^ 2
  have hcoord (i : Fin d) :
      ∫⁻ x : E, ENNReal.ofReal (⟪b i, x⟫_ℝ ^ 2) ∂μ ≤ ENNReal.ofReal M₂ := by
    let g : ℕ → ℝ → ℝ := fun k t ↦ t * S (2 - t ^ 2 / ((R₀ + k : ℕ) : ℝ) ^ 2)
    let f : ℕ → E → ℝ := fun k x ↦ g k (innerSL ℝ (b i) x)
    have hg_cd (k : ℕ) : ContDiff ℝ ∞ (g k) :=
      contDiff_id.mul (hS_cd.comp (contDiff_const.sub ((contDiff_id.pow 2).div_const _)))
    have hf_cd (k : ℕ) : ContDiff ℝ ∞ (f k) := (hg_cd k).comp (innerSL ℝ (b i)).contDiff
    have hg_deriv_bd (k : ℕ) (t : ℝ) :
        |deriv (g k) t| ≤ M := by
      let R : ℝ := ((R₀ + k : ℕ) : ℝ)
      have hR_pos : 0 < R := by positivity
      have hd : HasDerivAt (g k)
          (S (2 - t ^ 2 / R ^ 2) - (2 * t ^ 2 / R ^ 2) * deriv S (2 - t ^ 2 / R ^ 2)) t := by
        have h1 := hasDerivAt_id t
        have harg : HasDerivAt (fun s : ℝ ↦ 2 - s ^ 2 / R ^ 2)
            (0 - (2 * t ^ (2 - 1) * 1) / R ^ 2) t :=
          (hasDerivAt_const t (2 : ℝ)).sub (((hasDerivAt_id t).pow 2).div_const (R ^ 2))
        have h2 := ((hS_cd.differentiable (by simp) _).hasDerivAt).comp t harg
        refine (h1.mul h2).congr_deriv ?_
        simp [R]; ring
      rw [hd.deriv]
      by_cases hneg : 2 - t ^ 2 / R ^ 2 < 0
      · dsimp only [S]
        rw [Real.smoothTransition.zero_of_nonpos hneg.le,
          Real.smoothTransition.deriv_of_neg hneg, mul_zero, sub_zero, abs_zero]
        exact hM_nn
      · push Not at hneg
        have htr : 2 * t ^ 2 / R ^ 2 ≤ 4 := by
          have : t ^ 2 / R ^ 2 ≤ 2 := by linarith
          rw [mul_div_assoc]
          linarith
        have htr_nn : 0 ≤ 2 * t ^ 2 / R ^ 2 := by positivity
        have hS1 : |S (2 - t ^ 2 / R ^ 2)| ≤ 1 := Real.smoothTransition.abs_le_one _
        have hd1 : |deriv S (2 - t ^ 2 / R ^ 2)| ≤ L₁ := by
          simpa [Real.norm_eq_abs] using hL₁ (2 - t ^ 2 / R ^ 2)
        calc |S (2 - t ^ 2 / R ^ 2) - 2 * t ^ 2 / R ^ 2 * deriv S (2 - t ^ 2 / R ^ 2)|
            ≤ |S (2 - t ^ 2 / R ^ 2)| + |2 * t ^ 2 / R ^ 2 * deriv S (2 - t ^ 2 / R ^ 2)| :=
              abs_sub _ _
          _ ≤ 1 + (4 * L₁) := by
              refine add_le_add hS1 ?_
              rw [abs_mul, abs_of_nonneg htr_nn]
              exact mul_le_mul htr hd1 (abs_nonneg _) (by norm_num)
          _ = M := rfl
    have hf_fderiv_bd (k : ℕ) (x : E) : ‖fderiv ℝ (f k) x‖ ≤ M := by
      have hd : HasFDerivAt (f k) (deriv (g k) (innerSL ℝ (b i) x) • innerSL ℝ (b i)) x :=
        (((hg_cd k).differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x
          (innerSL ℝ (b i)).hasFDerivAt
      rw [hd.fderiv, norm_smul, Real.norm_eq_abs]
      have hbi : ‖innerSL ℝ (b i)‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
        simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (b i) y
      calc |deriv (g k) (innerSL ℝ (b i) x)| * ‖innerSL ℝ (b i)‖
          ≤ M * 1 := mul_le_mul (hg_deriv_bd k _) hbi (norm_nonneg _) hM_nn
        _ = M := mul_one M
    have hf_bd (k : ℕ) (x : E) : |f k x| ≤ 2 * ((R₀ + k : ℕ) : ℝ) := by
      let R : ℝ := ((R₀ + k : ℕ) : ℝ)
      have hR_pos : 0 < R := by dsimp only [R]; positivity
      by_cases hneg : 2 - (innerSL ℝ (b i) x) ^ 2 / R ^ 2 ≤ 0
      · dsimp only [f, g, S]
        rw [Real.smoothTransition.zero_of_nonpos hneg, mul_zero, abs_zero]
        exact (mul_pos zero_lt_two hR_pos).le
      · push Not at hneg
        have hsq : (innerSL ℝ (b i) x) ^ 2 < 2 * R ^ 2 := by
          have : (innerSL ℝ (b i) x) ^ 2 / R ^ 2 < 2 := by linarith
          exact (div_lt_iff₀ (sq_pos_of_pos hR_pos)).mp this
        have hsq2 : (innerSL ℝ (b i) x) ^ 2 ≤ (2 * R) ^ 2 := by nlinarith
        have habs : |innerSL ℝ (b i) x| ≤ 2 * R :=
          (sq_le_sq.mp hsq2).trans_eq (abs_of_nonneg (mul_pos zero_lt_two hR_pos).le)
        calc |f k x| = |innerSL ℝ (b i) x| * |S (2 - (innerSL ℝ (b i) x) ^ 2 / R ^ 2)| :=
              abs_mul _ _
          _ ≤ 2 * R * 1 := mul_le_mul habs (Real.smoothTransition.abs_le_one _) (abs_nonneg _)
              (mul_pos zero_lt_two hR_pos).le
          _ = 2 * R := mul_one _
    have hf_lp (k : ℕ) : MemLp (f k) 2 μ :=
      MemLp.of_bound (hf_cd k).continuous.aestronglyMeasurable (2 * ((R₀ + k : ℕ) : ℝ))
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hf_bd k x)
    have hfd_lp (k : ℕ) : MemLp (fun x ↦ ‖fderiv ℝ (f k) x‖) 2 μ :=
      MemLp.of_bound ((hf_cd k).continuous_fderiv (by simp)).norm.aestronglyMeasurable M
        (ae_of_all _ fun x ↦ by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hf_fderiv_bd k x)
    have hvar_bd (k : ℕ) : variance (f k) μ ≤ C' * M ^ 2 := by
      have hp := hP.apply (f k) (hf_cd k) (hf_lp k) (hfd_lp k)
      have hint_sq : ∫ x, ‖fderiv ℝ (f k) x‖ ^ 2 ∂μ ≤ M ^ 2 := by
        calc ∫ x, ‖fderiv ℝ (f k) x‖ ^ 2 ∂μ
            ≤ ∫ _ : E, M ^ 2 ∂μ := integral_mono
              ((memLp_two_iff_integrable_sq_norm
                (hfd_lp k).aestronglyMeasurable).mp (hfd_lp k) |>.congr
                (ae_of_all _ fun x ↦ by simp))
              (integrable_const _) fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (hf_fderiv_bd k x) 2
          _ = M ^ 2 := by simp
      calc variance (f k) μ ≤ C_P * ∫ x, ‖fderiv ℝ (f k) x‖ ^ 2 ∂μ := hp
        _ ≤ C' * ∫ x, ‖fderiv ℝ (f k) x‖ ^ 2 ∂μ :=
            mul_le_mul_of_nonneg_right (le_max_left C_P 0) (integral_nonneg fun _ ↦ sq_nonneg _)
        _ ≤ C' * M ^ 2 := mul_le_mul_of_nonneg_left hint_sq (le_max_right C_P 0)
    have hf_on_ball (k : ℕ) {x : E} (hx : x ∈ Metric.closedBall (0 : E) R₀) :
        f k x = ⟪b i, x⟫_ℝ ∧ |f k x| ≤ (R₀ : ℝ) := by
      have hxnorm : ‖x‖ ≤ (R₀ : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hin : |⟪b i, x⟫_ℝ| ≤ (R₀ : ℝ) :=
        (abs_real_inner_le_norm (b i) x).trans (by simpa [b.orthonormal.1 i] using hxnorm)
      have hsq : ⟪b i, x⟫_ℝ ^ 2 ≤ ((R₀ + k : ℕ) : ℝ) ^ 2 := by
        rw [← sq_abs ⟪b i, x⟫_ℝ]
        refine pow_le_pow_left₀ (abs_nonneg _) (hin.trans ?_) 2
        exact_mod_cast Nat.le_add_right R₀ k
      have hR_pos : (0 : ℝ) < ((R₀ + k : ℕ) : ℝ) := by positivity
      have h1_le : 1 ≤ 2 - ⟪b i, x⟫_ℝ ^ 2 / ((R₀ + k : ℕ) : ℝ) ^ 2 := by
        have : ⟪b i, x⟫_ℝ ^ 2 / ((R₀ + k : ℕ) : ℝ) ^ 2 ≤ 1 :=
          (div_le_one (sq_pos_of_pos hR_pos)).mpr hsq
        linarith
      have hS1 : S (2 - ⟪b i, x⟫_ℝ ^ 2 / ((R₀ + k : ℕ) : ℝ) ^ 2) = 1 :=
        Real.smoothTransition.one_of_one_le h1_le
      have hfeq : f k x = ⟪b i, x⟫_ℝ := by
        dsimp only [f, g, innerSL_apply_apply]
        rw [hS1, mul_one]
      exact ⟨hfeq, hfeq ▸ hin⟩
    have hmean_bd (k : ℕ) : |∫ y, f k y ∂μ| ≤ M₀ := by
      let m : ℝ := ∫ y, f k y ∂μ
      by_cases hm : |m| ≤ (R₀ : ℝ)
      · exact hm.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      · push Not at hm
        have hdiff :
            ∀ x ∈ Metric.closedBall (0 : E) R₀, (|m| - (R₀ : ℝ)) ^ 2 ≤ (f k x - m) ^ 2 := by
          intro x hx
          have hfx := (hf_on_ball k hx).2
          have htri : |m| - (R₀ : ℝ) ≤ |f k x - m| := by
            have := abs_sub_abs_le_abs_sub m (f k x)
            rw [abs_sub_comm] at this
            linarith
          have := pow_le_pow_left₀ (by linarith) htri 2
          simpa [sq_abs] using this
        have hvar_eq : variance (f k) μ = ∫ x, (f k x - m) ^ 2 ∂μ :=
          variance_eq_integral (hf_lp k).aemeasurable
        have hsub_int : Integrable (fun x ↦ (f k x - m) ^ 2) μ :=
          ((memLp_two_iff_integrable_sq_norm
            ((hf_lp k).sub (memLp_const m)).aestronglyMeasurable).mp
            ((hf_lp k).sub (memLp_const m))).congr (ae_of_all _ fun x ↦ by simp)
        have hset : (|m| - (R₀ : ℝ)) ^ 2 * (1 / 2 : ℝ) ≤ C' * M ^ 2 := by
          calc (|m| - (R₀ : ℝ)) ^ 2 * (1 / 2 : ℝ)
              ≤ (|m| - (R₀ : ℝ)) ^ 2 * (μ (Metric.closedBall 0 R₀)).toReal :=
                mul_le_mul_of_nonneg_left hR₀_half (sq_nonneg _)
            _ = ∫ _ in Metric.closedBall (0 : E) R₀, (|m| - (R₀ : ℝ)) ^ 2 ∂μ := by
                simp [Measure.real, mul_comm]
            _ ≤ ∫ x in Metric.closedBall (0 : E) R₀, (f k x - m) ^ 2 ∂μ :=
                setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
                  hsub_int.integrableOn measurableSet_closedBall hdiff
            _ ≤ ∫ x, (f k x - m) ^ 2 ∂μ :=
                setIntegral_le_integral hsub_int (ae_of_all _ fun _ ↦ sq_nonneg _)
            _ = variance (f k) μ := hvar_eq.symm
            _ ≤ C' * M ^ 2 := hvar_bd k
        have hsq' : (|m| - (R₀ : ℝ)) ^ 2 ≤ 2 * (C' * M ^ 2) := by linarith
        have hlin : |m| - (R₀ : ℝ) ≤ Real.sqrt (2 * (C' * M ^ 2)) :=
          Real.le_sqrt_of_sq_le hsq'
        dsimp only [M₀]; linarith
    have hl2_bd (k : ℕ) : ∫ x, f k x ^ 2 ∂μ ≤ M₂ := by
      have hsq_int : Integrable (fun x ↦ f k x ^ 2) μ :=
        (memLp_two_iff_integrable_sq_norm (hf_lp k).aestronglyMeasurable).mp (hf_lp k) |>.congr
          (ae_of_all _ fun x ↦ by simp)
      have hvar_sq : variance (f k) μ = ∫ x, f k x ^ 2 ∂μ - (∫ x, f k x ∂μ) ^ 2 :=
        variance_eq_sub (hf_lp k)
      have hm2 : (∫ x, f k x ∂μ) ^ 2 ≤ M₀ ^ 2 := by
        rw [← sq_abs (∫ x, f k x ∂μ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hmean_bd k) 2
      dsimp only [M₂]
      linarith [hvar_bd k]
    have hliminf : ∀ᵐ x ∂μ, ENNReal.ofReal (⟪b i, x⟫_ℝ ^ 2) ≤
        liminf (fun k ↦ ENNReal.ofReal (f k x ^ 2)) atTop := by
      refine ae_of_all _ fun x ↦ ?_
      have hev : ∀ᶠ k : ℕ in atTop, f k x = ⟪b i, x⟫_ℝ := by
        have hgt : ∀ᶠ k : ℕ in atTop, |⟪b i, x⟫_ℝ| ≤ ((R₀ + k : ℕ) : ℝ) := by
          obtain ⟨K, hK⟩ := exists_nat_ge |⟪b i, x⟫_ℝ|
          filter_upwards [eventually_ge_atTop K] with k hk
          exact hK.trans (by exact_mod_cast hk.trans (Nat.le_add_left k R₀))
        filter_upwards [hgt] with k hk
        have hR_pos : (0 : ℝ) < ((R₀ + k : ℕ) : ℝ) := by positivity
        have hsq : ⟪b i, x⟫_ℝ ^ 2 ≤ ((R₀ + k : ℕ) : ℝ) ^ 2 := by
          rw [← sq_abs ⟪b i, x⟫_ℝ]; exact pow_le_pow_left₀ (abs_nonneg _) hk 2
        have h1_le : 1 ≤ 2 - ⟪b i, x⟫_ℝ ^ 2 / ((R₀ + k : ℕ) : ℝ) ^ 2 := by
          have : ⟪b i, x⟫_ℝ ^ 2 / ((R₀ + k : ℕ) : ℝ) ^ 2 ≤ 1 :=
            (div_le_one (sq_pos_of_pos hR_pos)).mpr hsq
          linarith
        dsimp only [f, g, S, innerSL_apply_apply]
        rw [Real.smoothTransition.one_of_one_le h1_le, mul_one]
      have htend_x : Tendsto (fun k ↦ ENNReal.ofReal (f k x ^ 2)) atTop
          (𝓝 (ENNReal.ofReal (⟪b i, x⟫_ℝ ^ 2))) :=
        tendsto_const_nhds.congr' (hev.mono fun k hk ↦ by simp [hk])
      exact htend_x.liminf_eq.ge
    calc ∫⁻ x : E, ENNReal.ofReal (⟪b i, x⟫_ℝ ^ 2) ∂μ
        ≤ ∫⁻ x : E, liminf (fun k ↦ ENNReal.ofReal (f k x ^ 2)) atTop ∂μ :=
          lintegral_mono_ae hliminf
      _ ≤ liminf (fun k ↦ ∫⁻ x : E, ENNReal.ofReal (f k x ^ 2) ∂μ) atTop :=
          lintegral_liminf_le' fun k ↦
            ((hf_cd k).continuous.pow 2).measurable.ennreal_ofReal.aemeasurable
      _ ≤ ENNReal.ofReal M₂ := by
          refine liminf_le_of_le (by isBoundedDefault) fun c hc ↦ ?_
          obtain ⟨k, hk⟩ := hc.exists
          refine hk.trans ?_
          have hsq_int : Integrable (fun x ↦ f k x ^ 2) μ :=
            (memLp_two_iff_integrable_sq_norm (hf_lp k).aestronglyMeasurable).mp (hf_lp k) |>.congr
              (ae_of_all _ fun x ↦ by simp)
          rw [← ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hl2_bd k)
  have hnorm_lt : ∫⁻ x : E, (‖x‖ₑ : ℝ≥0∞) ^ 2 ∂μ < ⊤ := by
    have hpt (x : E) : (‖x‖ₑ : ℝ≥0∞) ^ 2 = ∑ i : Fin d, ENNReal.ofReal (⟪b i, x⟫_ℝ ^ 2) := by
      have heq : (‖x‖ₑ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x)]
      rw [heq, ← b.sum_sq_inner_right x, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    simp_rw [hpt]
    have hmeas_i (i : Fin d) : Measurable (fun x : E ↦ ENNReal.ofReal (⟪b i, x⟫_ℝ ^ 2)) :=
      (((innerSL ℝ (b i)).continuous.pow 2).measurable).ennreal_ofReal
    rw [lintegral_finsetSum Finset.univ fun i _ ↦ hmeas_i i]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦ (hcoord i).trans_lt ENNReal.ofReal_lt_top
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    aestronglyMeasurable_id, ENNReal.toReal_ofNat]
  simpa [Real.rpow_two] using hnorm_lt

end MemLpFromPoincare

/-! ### 4. Weighted $H^1(\mu)$ Hilbert Space and Restriction to `TauCeti.W1p` -/

section WeightedH1Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Ambient Hilbert space `L²(μ; ℝ × E)` for weighted $H^1(\mu)$ jets. -/
abbrev WeightedH1JetLp (μ : Measure E) := Lp (WithLp 2 (ℝ × E)) 2 μ

private lemma memLp_testFunctionJet {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (ψ : 𝓓((⊤ : Opens E), ℝ)) :
    MemLp (fun x ↦ WithLp.toLp 2 ((ψ : E → ℝ) x, gradient (ψ : E → ℝ) x)) 2 μ := by
  have hval : MemLp (ψ : E → ℝ) 2 μ :=
    ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  have hgrad : MemLp (gradient (ψ : E → ℝ)) 2 μ :=
    (((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).continuous.comp
      (ψ.contDiff.continuous_fderiv (by simp))).memLp_of_hasCompactSupport
      (hasCompactSupport_of_zero_outside (ψ.hasCompactSupport.fderiv ℝ).isCompact fun x hx ↦ by
        have hf0 : fderiv ℝ (ψ : E → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hf0])
  exact MemLp.of_fst_of_snd_prodLp ⟨by simpa, by simpa⟩

end WeightedH1Space

/-- Continuous linear map embedding a smooth compactly supported test function `ψ ∈ C_c^∞(E)`
as the jet `(ψ, ∇ψ)` in `L²(μ; ℝ × E)`. -/
def weightedH1Jet (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] :
    𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] WeightedH1JetLp μ where
  toFun ψ := (memLp_testFunctionJet ψ).toLp _
  map_add' ψ₁ ψ₂ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ ?_)
    apply (WithLp.ext_iff _).2
    exact Prod.ext rfl (TauCeti.gradient_add (ψ₁.contDiff.differentiable (by simp) x)
      (ψ₂.contDiff.differentiable (by simp) x))
  map_smul' c ψ := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ ?_)
    apply (WithLp.ext_iff _).2
    exact Prod.ext rfl (by simpa using TauCeti.gradient_const_smul (f := (ψ : E → ℝ)) (x := x) c)

section WeightedH1Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Weighted Sobolev subspace $H^1(\mu) \subset L^2(\mu; \mathbb{R} \times E)$, defined as the
$L^2(\mu)$ closure of smooth compactly supported jets `(ψ, ∇ψ)`. -/
def weightedH1Submodule (μ : Measure E) [IsFiniteMeasureOnCompacts μ] :
    Submodule ℝ (WeightedH1JetLp μ) :=
  (LinearMap.range (weightedH1Jet E μ)).topologicalClosure

/-- Bundled weighted Sobolev Hilbert space $H^1(\mu)$. -/
abbrev WeightedH1 (μ : Measure E) [IsFiniteMeasureOnCompacts μ] := weightedH1Submodule μ

namespace WeightedH1

variable {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

instance instCompleteSpace : CompleteSpace (WeightedH1 μ) :=
  (LinearMap.range (weightedH1Jet E μ)).isClosed_topologicalClosure.completeSpace_coe

/-- Test-function inclusion into `WeightedH1 μ`. -/
def ofTestFunction (ψ : 𝓓((⊤ : Opens E), ℝ)) : WeightedH1 μ :=
  ⟨weightedH1Jet E μ ψ, Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ ψ)⟩

/-- Continuous linear projection from `WeightedH1 μ` to its `L²(μ)` value component. -/
def valL : WeightedH1 μ →L[ℝ] Lp ℝ 2 μ :=
  ((WithLp.fstL 2 ℝ ℝ E).compLpL 2 μ).comp (weightedH1Submodule μ).subtypeL

/-- Continuous linear projection from `WeightedH1 μ` to its `L²(μ)` gradient component. -/
def gradL : WeightedH1 μ →L[ℝ] Lp E 2 μ :=
  ((WithLp.sndL 2 ℝ ℝ E).compLpL 2 μ).comp (weightedH1Submodule μ).subtypeL

theorem valL_ofTestFunction (ψ : 𝓓((⊤ : Opens E), ℝ)) :
    valL (ofTestFunction ψ : WeightedH1 μ) =ᵐ[μ] (ψ : E → ℝ) := by
  have h1 := (WithLp.fstL 2 ℝ ℝ E).coeFn_compLpL (μ := μ) (p := 2) (weightedH1Jet E μ ψ)
  have h2 : (weightedH1Jet E μ ψ : E → WithLp 2 (ℝ × E)) =ᵐ[μ]
      fun x ↦ WithLp.toLp 2 (ψ x, gradient (ψ : E → ℝ) x) := by
    dsimp [weightedH1Jet]
    exact MemLp.coeFn_toLp _
  filter_upwards [h1, h2] with x hx1 hx2
  change ((WithLp.fstL 2 ℝ ℝ E).compLpL 2 μ (weightedH1Jet E μ ψ)) x = ψ x
  rw [hx1, hx2]
  rfl

theorem gradL_ofTestFunction (ψ : 𝓓((⊤ : Opens E), ℝ)) :
    gradL (ofTestFunction ψ : WeightedH1 μ) =ᵐ[μ] gradient (ψ : E → ℝ) := by
  have h1 := (WithLp.sndL 2 ℝ ℝ E).coeFn_compLpL (μ := μ) (p := 2) (weightedH1Jet E μ ψ)
  have h2 : (weightedH1Jet E μ ψ : E → WithLp 2 (ℝ × E)) =ᵐ[μ]
      fun x ↦ WithLp.toLp 2 (ψ x, gradient (ψ : E → ℝ) x) := by
    dsimp [weightedH1Jet]
    exact MemLp.coeFn_toLp _
  filter_upwards [h1, h2] with x hx1 hx2
  change ((WithLp.sndL 2 ℝ ℝ E).compLpL 2 μ (weightedH1Jet E μ ψ)) x = gradient (ψ : E → ℝ) x
  rw [hx1, hx2]
  rfl

theorem inner_eq (u v : WeightedH1 μ) :
    ⟪u, v⟫_ℝ = ⟪valL u, valL v⟫_ℝ + ⟪gradL u, gradL v⟫_ℝ := by
  change ⟪(u : WeightedH1JetLp μ), (v : WeightedH1JetLp μ)⟫_ℝ = _
  rw [L2.inner_def, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner (valL u) (valL v))
      (L2.integrable_inner (gradL u) (gradL v))]
  refine integral_congr_ae ?_
  filter_upwards [(WithLp.fstL 2 ℝ ℝ E).coeFn_compLpL (μ := μ) (p := 2) u.1,
    (WithLp.fstL 2 ℝ ℝ E).coeFn_compLpL (μ := μ) (p := 2) v.1,
    (WithLp.sndL 2 ℝ ℝ E).coeFn_compLpL (μ := μ) (p := 2) u.1,
    (WithLp.sndL 2 ℝ ℝ E).coeFn_compLpL (μ := μ) (p := 2) v.1] with x hu1 hv1 hu2 hv2
  change ⟪u.1 x, v.1 x⟫_ℝ =
    ⟪((WithLp.fstL 2 ℝ ℝ E).compLpL 2 μ u.1) x,
      ((WithLp.fstL 2 ℝ ℝ E).compLpL 2 μ v.1) x⟫_ℝ +
    ⟪((WithLp.sndL 2 ℝ ℝ E).compLpL 2 μ u.1) x,
      ((WithLp.sndL 2 ℝ ℝ E).compLpL 2 μ v.1) x⟫_ℝ
  rw [WithLp.prod_inner_apply, hu1, hv1, hu2, hv2]
  rfl

theorem norm_sq_eq (u : WeightedH1 μ) :
    ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖gradL u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private lemma exists_seq_ofTestFunction_tendsto (u : WeightedH1 μ) :
    ∃ ψ : ℕ → 𝓓((⊤ : Opens E), ℝ), Tendsto (fun k ↦ ofTestFunction (ψ k)) atTop (𝓝 u) := by
  have hu : (u : WeightedH1JetLp μ) ∈ closure (Set.range (weightedH1Jet E μ)) := by
    rw [← LinearMap.coe_range, ← Submodule.topologicalClosure_coe]
    exact u.2
  have hdist (k : ℕ) : ∃ ψ : 𝓓((⊤ : Opens E), ℝ),
      dist (ofTestFunction ψ : WeightedH1 μ) u < ((k : ℝ) + 1)⁻¹ := by
    obtain ⟨y, ⟨ψ, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hu ((k : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨ψ, by simpa [Subtype.dist_eq, dist_comm, ofTestFunction] using hy⟩
  choose ψ hψ using hdist
  refine ⟨ψ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk ↦ (hψ k).trans_le ?_⟩
  have hle : ((k : ℝ) + 1)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
    rw [one_div]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  exact hle.trans hN.le

/-- Extending `PoincareInequality μ C_P` to every element of `WeightedH1 μ`. -/
theorem variance_le_mul_integral_grad_sq {C_P : ℝ} [IsProbabilityMeasure μ]
    (hP : Measure.PoincareInequality μ C_P) (u : WeightedH1 μ) :
    ∫ x, (valL u x - ∫ y, valL u y ∂μ) ^ 2 ∂μ ≤ C_P * ∫ x, ‖gradL u x‖ ^ 2 ∂μ := by
  have h_test (ψ : 𝓓((⊤ : Opens E), ℝ)) :
      ∫ x, (valL (ofTestFunction ψ : WeightedH1 μ) x -
          ∫ y, valL (ofTestFunction ψ : WeightedH1 μ) y ∂μ) ^ 2 ∂μ ≤
        C_P * ∫ x, ‖gradL (ofTestFunction ψ : WeightedH1 μ) x‖ ^ 2 ∂μ := by
    have hv := valL_ofTestFunction (μ := μ) ψ
    have hg := gradL_ofTestFunction (μ := μ) ψ
    have hm : ∫ y, valL (ofTestFunction ψ : WeightedH1 μ) y ∂μ = ∫ y, ψ y ∂μ :=
      integral_congr_ae hv
    have hlhs : ∫ x, (valL (ofTestFunction ψ : WeightedH1 μ) x -
          ∫ y, valL (ofTestFunction ψ : WeightedH1 μ) y ∂μ) ^ 2 ∂μ =
        variance (ψ : E → ℝ) μ := by
      rw [variance_eq_integral ψ.continuous.aemeasurable, hm]
      refine integral_congr_ae (hv.mono fun x hx ↦ ?_)
      simp [hx]
    have hrhs : ∫ x, ‖gradL (ofTestFunction ψ : WeightedH1 μ) x‖ ^ 2 ∂μ =
        ∫ x, ‖fderiv ℝ (ψ : E → ℝ) x‖ ^ 2 ∂μ := by
      refine integral_congr_ae (hg.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, TauCeti.norm_gradient_eq_norm_fderiv]
    have hfd_lp : MemLp (fun x ↦ ‖fderiv ℝ (ψ : E → ℝ) x‖) 2 μ := by
      have hc : Continuous (fun x ↦ ‖fderiv ℝ (ψ : E → ℝ) x‖) :=
        (ψ.contDiff.continuous_fderiv (by simp)).norm
      have hsupp : HasCompactSupport (fun x ↦ ‖fderiv ℝ (ψ : E → ℝ) x‖) :=
        ((ψ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ ↦ ‖L‖) norm_zero)
      exact hc.memLp_of_hasCompactSupport hsupp
    rw [hlhs, hrhs]
    exact hP.apply (ψ : E → ℝ) ψ.contDiff
      (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport) hfd_lp
  let meanL : Lp ℝ 2 μ →L[ℝ] ℝ := Set.setIntegralLp (𝕜 := ℝ) Set.univ (measure_lt_top μ _)
  have hvar_eq (w : WeightedH1 μ) :
      ∫ x, (valL w x - ∫ y, valL w y ∂μ) ^ 2 ∂μ =
        ‖valL w‖ ^ 2 - (meanL (valL w)) ^ 2 := by
    let f : Lp ℝ 2 μ := valL w
    let m : ℝ := ∫ y, f y ∂μ
    have hm_eq : meanL f = m := by
      dsimp [meanL, m]
      rw [Set.setIntegralLp_apply, setIntegral_univ]
    have hf1 : Integrable (fun x ↦ f x) μ := (Lp.memLp f).integrable one_le_two
    have hf2 : Integrable (fun x ↦ f x ^ 2) μ := by
      simpa using (Lp.memLp f).integrable_sq
    have hnorm : ∫ x, f x ^ 2 ∂μ = ‖f‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using Lp.integral_norm_sq_eq_norm_sq f
    have hpt : (fun x : E ↦ (f x - m) ^ 2) = fun x ↦ (f x ^ 2 - 2 * m * f x) + m ^ 2 :=
      funext fun x ↦ by ring
    have hdiff_int : Integrable (fun x : E ↦ f x ^ 2 - 2 * m * f x) μ :=
      hf2.sub (hf1.const_mul (2 * m))
    rw [hpt, integral_add hdiff_int (integrable_const (m ^ 2)),
      integral_sub hf2 (hf1.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul, hnorm, hm_eq]
    dsimp [m]
    ring
  have hgrad_norm (w : WeightedH1 μ) : ∫ x, ‖gradL w x‖ ^ 2 ∂μ = ‖gradL w‖ ^ 2 :=
    Lp.integral_norm_sq_eq_norm_sq (gradL w)
  obtain ⟨ψ, hψ_tend⟩ := exists_seq_ofTestFunction_tendsto u
  have htend_val : Tendsto (fun k ↦ valL (ofTestFunction (ψ k) : WeightedH1 μ)) atTop
      (𝓝 (valL u)) := valL.continuous.tendsto u |>.comp hψ_tend
  have htend_grad : Tendsto (fun k ↦ gradL (ofTestFunction (ψ k) : WeightedH1 μ)) atTop
      (𝓝 (gradL u)) := gradL.continuous.tendsto u |>.comp hψ_tend
  have htend_lhs :
      Tendsto (fun k ↦ ‖valL (ofTestFunction (ψ k) : WeightedH1 μ)‖ ^ 2 -
          (meanL (valL (ofTestFunction (ψ k) : WeightedH1 μ))) ^ 2) atTop
        (𝓝 (‖valL u‖ ^ 2 - (meanL (valL u)) ^ 2)) :=
    (htend_val.norm.pow 2).sub ((meanL.continuous.tendsto _ |>.comp htend_val).pow 2)
  have htend_rhs :
      Tendsto (fun k ↦ C_P * ‖gradL (ofTestFunction (ψ k) : WeightedH1 μ)‖ ^ 2) atTop
        (𝓝 (C_P * ‖gradL u‖ ^ 2)) :=
    (htend_grad.norm.pow 2).const_mul C_P
  rw [hvar_eq u, hgrad_norm u]
  refine le_of_tendsto_of_tendsto' htend_lhs htend_rhs fun k ↦ ?_
  rw [← hvar_eq, ← hgrad_norm]
  exact h_test (ψ k)

/-- Agmon's inequality extends to every `u : WeightedH1 μ` by Fatou's lemma and `H¹(μ)` density. -/
theorem agmon_ineq {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {C_A : ℝ} (hCA : 0 ≤ C_A)
    (hAg : ∀ {ψ : E → ℝ}, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∫ x, ψ x ^ 2 * ‖gradient φ x‖ ^ 2 ∂μ ≤
        8 * ∫ x, ‖gradient ψ x‖ ^ 2 ∂μ + 4 * C_A * ∫ x, ψ x ^ 2 ∂μ)
    (u : WeightedH1 μ) :
    Integrable (fun x ↦ valL u x ^ 2 * ‖gradient φ x‖ ^ 2) μ ∧
      ∫ x, valL u x ^ 2 * ‖gradient φ x‖ ^ 2 ∂μ ≤
        8 * ∫ x, ‖gradL u x‖ ^ 2 ∂μ + 4 * C_A * ∫ x, valL u x ^ 2 ∂μ := by
  obtain ⟨ψ, hψ_tend⟩ := exists_seq_ofTestFunction_tendsto u
  have htend_val : Tendsto (fun k ↦ valL (ofTestFunction (ψ k) : WeightedH1 μ)) atTop
      (𝓝 (valL u)) := valL.continuous.tendsto u |>.comp hψ_tend
  have htend_grad : Tendsto (fun k ↦ gradL (ofTestFunction (ψ k) : WeightedH1 μ)) atTop
      (𝓝 (gradL u)) := gradL.continuous.tendsto u |>.comp hψ_tend
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp htend_val).exists_seq_tendsto_ae
  have hval_ae (k : ℕ) := valL_ofTestFunction (μ := μ) (ψ (ns k))
  have hgrad_ae (k : ℕ) := gradL_ofTestFunction (μ := μ) (ψ (ns k))
  have hae_all : ∀ᵐ x ∂μ, ∀ k : ℕ, valL (ofTestFunction (ψ (ns k)) : WeightedH1 μ) x = ψ (ns k) x :=
    ae_all_iff.mpr hval_ae
  have hgradφ_cont : Continuous (gradient φ) :=
    ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).continuous.comp
      (hφ.continuous_fderiv (by decide))
  have hliminf : ∀ᵐ x ∂μ, ENNReal.ofReal (valL u x ^ 2 * ‖gradient φ x‖ ^ 2) ≤
      liminf (fun k ↦ ENNReal.ofReal (ψ (ns k) x ^ 2 * ‖gradient φ x‖ ^ 2)) atTop := by
    filter_upwards [hns_ae, hae_all] with x hx hxk
    have ht : Tendsto (fun k ↦ ENNReal.ofReal (ψ (ns k) x ^ 2 * ‖gradient φ x‖ ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (valL u x ^ 2 * ‖gradient φ x‖ ^ 2))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      refine ((hx.congr fun k ↦ hxk k).pow 2).mul_const _
    exact ht.liminf_eq.ge
  have htend_g2 : Tendsto (fun k ↦ ∫ x, ‖gradient (ψ (ns k) : E → ℝ) x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖gradL u x‖ ^ 2 ∂μ)) := by
    have hnorm : Tendsto (fun k ↦ ‖gradL (ofTestFunction (ψ (ns k)) : WeightedH1 μ)‖ ^ 2) atTop
        (𝓝 (‖gradL u‖ ^ 2)) :=
      (htend_grad.comp hns_mono.tendsto_atTop).norm.pow 2
    rw [← Lp.integral_norm_sq_eq_norm_sq (gradL u)] at hnorm
    refine hnorm.congr' (Eventually.of_forall fun k ↦ ?_)
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae ((hgrad_ae k).mono fun x hx ↦ by simp [hx])
  have htend_v2 : Tendsto (fun k ↦ ∫ x, (ψ (ns k) : E → ℝ) x ^ 2 ∂μ) atTop
      (𝓝 (∫ x, valL u x ^ 2 ∂μ)) := by
    have hnorm : Tendsto (fun k ↦ ‖valL (ofTestFunction (ψ (ns k)) : WeightedH1 μ)‖ ^ 2) atTop
        (𝓝 (‖valL u‖ ^ 2)) :=
      (htend_val.comp hns_mono.tendsto_atTop).norm.pow 2
    rw [← Lp.integral_norm_sq_eq_norm_sq (valL u)] at hnorm
    simp_rw [Real.norm_eq_abs, sq_abs] at hnorm
    refine hnorm.congr' (Eventually.of_forall fun k ↦ ?_)
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae ((hval_ae k).mono fun x hx ↦ by simp [hx])
  let B : ℝ := 8 * ∫ x, ‖gradL u x‖ ^ 2 ∂μ + 4 * C_A * ∫ x, valL u x ^ 2 ∂μ
  have htend_B : Tendsto (fun k ↦ ENNReal.ofReal
      (8 * ∫ x, ‖gradient (ψ (ns k) : E → ℝ) x‖ ^ 2 ∂μ +
        4 * C_A * ∫ x, (ψ (ns k) : E → ℝ) x ^ 2 ∂μ)) atTop (𝓝 (ENNReal.ofReal B)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((htend_g2.const_mul 8).add (htend_v2.const_mul (4 * C_A)))
  have hmeas_k (k : ℕ) :
      AEMeasurable (fun x ↦ ENNReal.ofReal (ψ (ns k) x ^ 2 * ‖gradient φ x‖ ^ 2)) μ :=
    (((ψ (ns k)).continuous.pow 2).mul
      (hgradφ_cont.norm.pow 2)).measurable.ennreal_ofReal.aemeasurable
  have hint_k (k : ℕ) : Integrable (fun x ↦ ψ (ns k) x ^ 2 * ‖gradient φ x‖ ^ 2) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      (((ψ (ns k)).continuous.pow 2).mul (hgradφ_cont.norm.pow 2))
      (hasCompactSupport_of_zero_outside (ψ (ns k)).hasCompactSupport.isCompact fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx])
  have hlint_le : ∫⁻ x, ENNReal.ofReal (valL u x ^ 2 * ‖gradient φ x‖ ^ 2) ∂μ ≤
      ENNReal.ofReal B := by
    calc ∫⁻ x, ENNReal.ofReal (valL u x ^ 2 * ‖gradient φ x‖ ^ 2) ∂μ
        ≤ ∫⁻ x, liminf (fun k ↦ ENNReal.ofReal (ψ (ns k) x ^ 2 * ‖gradient φ x‖ ^ 2)) atTop ∂μ :=
          lintegral_mono_ae hliminf
      _ ≤ liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (ψ (ns k) x ^ 2 * ‖gradient φ x‖ ^ 2) ∂μ) atTop :=
          lintegral_liminf_le' hmeas_k
      _ ≤ ENNReal.ofReal B := by
          have hle_k (k : ℕ) :
              ∫⁻ x, ENNReal.ofReal (ψ (ns k) x ^ 2 * ‖gradient φ x‖ ^ 2) ∂μ ≤
                ENNReal.ofReal (8 * ∫ x, ‖gradient (ψ (ns k) : E → ℝ) x‖ ^ 2 ∂μ +
                  4 * C_A * ∫ x, (ψ (ns k) : E → ℝ) x ^ 2 ∂μ) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hint_k k)
              (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
            exact ENNReal.ofReal_le_ofReal (hAg ((ψ (ns k)).contDiff.of_le (by simp))
              (ψ (ns k)).hasCompactSupport)
          refine liminf_le_of_le (by isBoundedDefault) fun c hc ↦ ?_
          exact ge_of_tendsto htend_B (hc.mono fun k hk ↦ hk.trans (hle_k k))
  have hae_meas : AEStronglyMeasurable (fun x ↦ valL u x ^ 2 * ‖gradient φ x‖ ^ 2) μ :=
    ((Lp.aestronglyMeasurable (valL u)).pow 2).mul
      (hgradφ_cont.norm.pow 2).aestronglyMeasurable
  have hint : Integrable (fun x ↦ valL u x ^ 2 * ‖gradient φ x‖ ^ 2) μ := by
    refine ⟨hae_meas, ?_⟩
    simpa [hasFiniteIntegral_iff_norm, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      using hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hlint_le
  have hB_nn : 0 ≤ B :=
    add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
  exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp hlint_le

/-- On a finite measure `μ`, every constant `(c, 0)` belongs to `WeightedH1 μ`. -/
theorem const_mem_weightedH1Submodule [IsFiniteMeasure μ] (c : ℝ) :
    (MemLp.of_fst_of_snd_prodLp ⟨memLp_const c, memLp_const (0 : E)⟩).toLp
        (fun _ ↦ WithLp.toLp 2 (c, (0 : E))) ∈ weightedH1Submodule μ := by
  let cJet : WeightedH1JetLp μ :=
    (MemLp.of_fst_of_snd_prodLp ⟨memLp_const c, memLp_const (0 : E)⟩).toLp
      fun _ ↦ WithLp.toLp 2 (c, (0 : E))
  let χ : ContDiffBump (0 : E) :=
    { rIn := 1
      rOut := 2
      rIn_pos := zero_lt_one
      rIn_lt_rOut := one_lt_two }
  obtain ⟨M, hM_nn, _, hgradχ⟩ := (χ.contDiff (n := 1)).exists_abs_le_and_norm_gradient_le
    χ.hasCompactSupport
  let fn : ℕ → E → ℝ := fun k x ↦ c * χ (((k : ℝ) + 1)⁻¹ • x)
  have hfn_cd (k : ℕ) : ContDiff ℝ ∞ (fn k) :=
    contDiff_const.mul (χ.contDiff.comp (contDiff_const.smul contDiff_id))
  have hfn_supp (k : ℕ) : HasCompactSupport (fn k) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E) (2 * ((k : ℝ) + 1))) fun x hx ↦ ?_
    have hχne : ((k : ℝ) + 1)⁻¹ • x ∈ Function.support χ := fun h0 ↦ hx (by simp [fn, h0])
    have hin : ((k : ℝ) + 1)⁻¹ • x ∈ Metric.ball (0 : E) 2 := by
      rwa [χ.support_eq] at hχne
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)] at hin
    rw [Metric.mem_closedBall, dist_zero_right]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact ((inv_mul_lt_iff₀' hk_pos).mp hin).le
  let ψ : ℕ → 𝓓((⊤ : Opens E), ℝ) := fun k ↦ ⟨fn k, hfn_cd k, hfn_supp k, Set.subset_univ _⟩
  have hgrad_fn (k : ℕ) (x : E) :
      gradient (fn k) x = (c * ((k : ℝ) + 1)⁻¹) • gradient χ (((k : ℝ) + 1)⁻¹ • x) := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt χ (InnerProductSpace.toDual ℝ E (gradient χ (((k : ℝ) + 1)⁻¹ • x)))
        (((k : ℝ) + 1)⁻¹ • x) :=
      ((χ.contDiff (n := 1)).differentiable one_ne_zero _).hasGradientAt.hasFDerivAt
    have h2 : HasFDerivAt (fun y : E ↦ ((k : ℝ) + 1)⁻¹ • y)
        (((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul ((k : ℝ) + 1)⁻¹
    refine ((h1.comp x h2).const_mul c).congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      InnerProductSpace.toDual_apply_apply, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, smul_eq_mul]
    ring
  have hnorm_sq (k : ℕ) :
      ‖weightedH1Jet E μ (ψ k) - cJet‖ ^ 2 =
        ∫ x, ((fn k x - c) ^ 2 + ‖gradient (fn k) x‖ ^ 2) ∂μ := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    have h1 : (weightedH1Jet E μ (ψ k) : E → WithLp 2 (ℝ × E)) =ᵐ[μ]
        fun x ↦ WithLp.toLp 2 (fn k x, gradient (fn k) x) := by
      dsimp [weightedH1Jet]
      exact MemLp.coeFn_toLp _
    have h2 : (cJet : E → WithLp 2 (ℝ × E)) =ᵐ[μ] fun _ ↦ WithLp.toLp 2 (c, (0 : E)) :=
      MemLp.coeFn_toLp _
    filter_upwards [Lp.coeFn_sub (weightedH1Jet E μ (ψ k)) cJet, h1, h2] with x hsub hx1 hx2
    rw [hsub, Pi.sub_apply, hx1, hx2, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  have hbd (k : ℕ) (x : E) :
      ‖(fn k x - c) ^ 2 + ‖gradient (fn k) x‖ ^ 2‖ ≤ (2 * |c|) ^ 2 + (|c| * M) ^ 2 := by
    have hχ1 : |χ (((k : ℝ) + 1)⁻¹ • x)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [χ.nonneg' (((k : ℝ) + 1)⁻¹ • x)], χ.le_one⟩
    have hf1 : |fn k x - c| ≤ 2 * |c| := by
      calc |fn k x - c| ≤ |fn k x| + |c| := abs_sub _ _
        _ = |c| * |χ (((k : ℝ) + 1)⁻¹ • x)| + |c| := by rw [abs_mul]
        _ ≤ |c| * 1 + |c| := by gcongr
        _ = 2 * |c| := by ring
    have hg1 : ‖gradient (fn k) x‖ ≤ |c| * M := by
      rw [hgrad_fn, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ((k : ℝ) + 1)⁻¹)]
      have hk1 : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      calc |c| * ((k : ℝ) + 1)⁻¹ * ‖gradient χ (((k : ℝ) + 1)⁻¹ • x)‖
          ≤ |c| * 1 * M := mul_le_mul (mul_le_mul_of_nonneg_left hk1 (abs_nonneg c))
              (hgradχ _) (norm_nonneg _) (by positivity)
        _ = |c| * M := by ring
    rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact add_le_add (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hf1 2)
      (pow_le_pow_left₀ (norm_nonneg _) hg1 2)
  have htend_pt (x : E) : Tendsto (fun k : ℕ ↦ (fn k x - c) ^ 2 + ‖gradient (fn k) x‖ ^ 2)
      atTop (𝓝 0) := by
    have hval0 : ∀ᶠ k : ℕ in atTop, fn k x = c := by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      filter_upwards [eventually_ge_atTop N] with k hk
      have hin : ((k : ℝ) + 1)⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [inv_mul_le_iff₀ hk_pos, mul_one]
        exact hN.trans (by exact_mod_cast hk.trans (Nat.le_succ k))
      simp [fn, χ.one_of_mem_closedBall hin]
    have ht1 : Tendsto (fun k : ℕ ↦ (fn k x - c) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hval0.mono fun k hk ↦ by simp [hk])
    have ht2 : Tendsto (fun k : ℕ ↦ ‖gradient (fn k) x‖ ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (|c| * M * ((k : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 0) := by
        simpa [one_div] using
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (|c| * M)).pow 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun _ ↦ sq_nonneg _) fun k ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [hgrad_fn, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ((k : ℝ) + 1)⁻¹)]
      calc |c| * ((k : ℝ) + 1)⁻¹ * ‖gradient χ (((k : ℝ) + 1)⁻¹ • x)‖
          ≤ |c| * ((k : ℝ) + 1)⁻¹ * M := mul_le_mul_of_nonneg_left (hgradχ _) (by positivity)
        _ = |c| * M * ((k : ℝ) + 1)⁻¹ := by ring
    simpa using ht1.add ht2
  have htend_int :
      Tendsto (fun k ↦ ∫ x, ((fn k x - c) ^ 2 + ‖gradient (fn k) x‖ ^ 2) ∂μ) atTop (𝓝 0) := by
    let toDualInv := (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
    have hgrad_cont (k : ℕ) : Continuous (gradient (fn k)) :=
      toDualInv.continuous.comp ((hfn_cd k).continuous_fderiv (by simp))
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * |c|) ^ 2 + (|c| * M) ^ 2)
      (fun k ↦ (((hfn_cd k).continuous.sub continuous_const).pow 2 |>.add
        ((hgrad_cont k).norm.pow 2)).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ ae_of_all _ (hbd k)) (ae_of_all _ htend_pt)
  have htend_jet : Tendsto (fun k ↦ weightedH1Jet E μ (ψ k)) atTop (𝓝 cJet) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k ↦ ‖weightedH1Jet E μ (ψ k) - cJet‖ ^ 2) atTop (𝓝 0) :=
      htend_int.congr (fun k ↦ (hnorm_sq k).symm)
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  rw [weightedH1Submodule, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    LinearMap.coe_range]
  exact mem_closure_of_tendsto htend_jet (Eventually.of_forall fun k ↦ LinearMap.mem_range_self _ _)

/-- Restricting any `u : WeightedH1 μ` (`dμ = exp(-φ) dx`) to a bounded open set `Omega`
with `closure Omega ⊆ closedBall 0 R` gives an element of `TauCeti.W1p volume Omega 2`. -/
theorem exists_w1p_restrict {φ : E → ℝ} (hφ : Continuous φ)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {Omega : Opens E} (hbd : Bornology.IsBounded (Omega : Set E)) (u : WeightedH1 μ) :
    ∃ uΩ : TauCeti.W1p volume Omega 2,
      (TauCeti.W1p.value uΩ : E → ℝ) =ᵐ[volume.restrict Omega] valL u ∧
      (TauCeti.W1p.gradient uΩ : E → E) =ᵐ[volume.restrict Omega] gradL u := by
  obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : E)
  let R' : ℝ := max R 0
  have hΩ_sub : (Omega : Set E) ⊆ Metric.closedBall (0 : E) R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  have hcomp : IsCompact (Metric.closedBall (0 : E) R') := isCompact_closedBall 0 R'
  have hne : (Metric.closedBall (0 : E) R').Nonempty :=
    ⟨0, Metric.mem_closedBall_self (le_max_right R 0)⟩
  obtain ⟨x₀, _, hx₀⟩ := hcomp.exists_isMaxOn hne hφ.continuousOn
  let C : ℝ≥0∞ := ENNReal.ofReal (Real.exp (φ x₀))
  have hle : volume.restrict (Omega : Set E) ≤ C • μ := by
    rw [Measure.le_iff]
    intro s hs
    have hpt (x : E) (hx : x ∈ (Omega : Set E)) :
        (1 : ℝ≥0∞) ≤ C * ENNReal.ofReal (Real.exp (-φ x)) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (sub_nonneg.mpr (hx₀ (hΩ_sub hx))))
    have hmeas : Measurable (fun x : E ↦ ENNReal.ofReal (Real.exp (-φ x))) :=
      (Real.continuous_exp.comp hφ.neg).measurable.ennreal_ofReal
    calc volume.restrict (Omega : Set E) s
        = volume (s ∩ (Omega : Set E)) := Measure.restrict_apply hs
      _ = ∫⁻ _ in s ∩ (Omega : Set E), 1 ∂volume := (setLIntegral_one _).symm
      _ ≤ ∫⁻ x in s ∩ (Omega : Set E), C * ENNReal.ofReal (Real.exp (-φ x)) ∂volume :=
          setLIntegral_mono' (hs.inter Omega.isOpen.measurableSet) fun x hx ↦ hpt x hx.2
      _ = C * ∫⁻ x in s ∩ (Omega : Set E), ENNReal.ofReal (Real.exp (-φ x)) ∂volume :=
          lintegral_const_mul _ hmeas
      _ ≤ C * ∫⁻ x in s, ENNReal.ofReal (Real.exp (-φ x)) ∂volume :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set Set.inter_subset_left) zero_le
      _ = (C • μ) s := by
          rw [smul_apply, smul_eq_mul, hμ, withDensity_apply _ hs]
  have h_ac : volume.restrict (Omega : Set E) ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
    exact le_antisymm ((Measure.le_iff.mp hle s hs).trans (by simp [hμs])) zero_le
  let res : WeightedH1JetLp μ →L[ℝ] TauCeti.Sobolev1JetLp volume Omega 2 :=
    Lp.LpToLpOfMeasureLeSMul (E := WithLp 2 (ℝ × E)) (p := 2) ENNReal.ofReal_ne_top hle
  have hres_test (ψ : 𝓓((⊤ : Opens E), ℝ)) :
      res (weightedH1Jet E μ ψ) ∈ TauCeti.w1pSubmodule volume Omega 2 := by
    let ψΩ : TauCeti.W1p volume Omega 2 :=
      TauCeti.W1p.restrictL (le_top : Omega ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
    have hres_ae : res (weightedH1Jet E μ ψ) =ᵐ[volume.restrict Omega]
        fun x ↦ WithLp.toLp 2 (ψ x, gradient (ψ : E → ℝ) x) := by
      have h1 := Lp.coeFn_LpToLpOfMeasureLeSMul (E := WithLp 2 (ℝ × E)) (p := 2)
        ENNReal.ofReal_ne_top hle (weightedH1Jet E μ ψ)
      have h2 : (weightedH1Jet E μ ψ : E → WithLp 2 (ℝ × E)) =ᵐ[μ]
          fun x ↦ WithLp.toLp 2 (ψ x, gradient (ψ : E → ℝ) x) := by
        dsimp [weightedH1Jet]
        exact MemLp.coeFn_toLp _
      exact h1.trans (h_ac.ae_eq h2)
    have hψΩ_ae : (ψΩ : TauCeti.Sobolev1JetLp volume Omega 2) =ᵐ[volume.restrict Omega]
        fun x ↦ WithLp.toLp 2 (ψ x, gradient (ψ : E → ℝ) x) := by
      have hv1 := TauCeti.W1p.value_restrictL_ae (le_top : Omega ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
      have hv2 := ae_restrict_of_ae (μ := volume) (s := (Omega : Set E))
        (TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ψ)
      have hg1 := TauCeti.W1p.gradient_restrictL_ae (le_top : Omega ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
      have hg2 := ae_restrict_of_ae (μ := volume) (s := (Omega : Set E))
        (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ψ)
      filter_upwards [TauCeti.W1p.coe_ae_eq_toLp_value_gradient ψΩ, hv1.trans hv2,
        hg1.trans hg2] with x hx hv hg
      rw [hx, hv, hg]
    have heq : res (weightedH1Jet E μ ψ) = (ψΩ : TauCeti.Sobolev1JetLp volume Omega 2) :=
      Lp.ext (hres_ae.trans hψΩ_ae.symm)
    rw [heq]
    exact ψΩ.2
  have hmem : res (u : WeightedH1JetLp μ) ∈ TauCeti.w1pSubmodule volume Omega 2 := by
    have hsub : (weightedH1Submodule μ : Set (WeightedH1JetLp μ)) ⊆
        res ⁻¹' (TauCeti.w1pSubmodule volume Omega 2 :
          Set (TauCeti.Sobolev1JetLp volume Omega 2)) := by
      rw [weightedH1Submodule, Submodule.topologicalClosure_coe, LinearMap.coe_range]
      refine closure_minimal (by rintro _ ⟨ψ, rfl⟩; exact hres_test ψ) ?_
      exact (TauCeti.w1pSubmodule volume Omega 2).isClosed.preimage res.continuous
    exact hsub u.2
  let uΩ : TauCeti.W1p volume Omega 2 := ⟨res (u : WeightedH1JetLp μ), hmem⟩
  refine ⟨uΩ, ?_, ?_⟩
  · have hres_ae := Lp.coeFn_LpToLpOfMeasureLeSMul (E := WithLp 2 (ℝ × E)) (p := 2)
      ENNReal.ofReal_ne_top hle (u : WeightedH1JetLp μ)
    have hval_ae : valL u =ᵐ[μ] fun x ↦ WithLp.fst ((u : WeightedH1JetLp μ) x) :=
      (WithLp.fstL 2 ℝ ℝ E).coeFn_compLpL (μ := μ) (p := 2) u.1
    filter_upwards [TauCeti.W1p.value_apply_ae uΩ, hres_ae, h_ac.ae_eq hval_ae] with x h1 h2 h3
    rw [h1, show (uΩ : TauCeti.Sobolev1JetLp volume Omega 2) = res (u : WeightedH1JetLp μ) from rfl,
      h2, h3]
  · have hres_ae := Lp.coeFn_LpToLpOfMeasureLeSMul (E := WithLp 2 (ℝ × E)) (p := 2)
      ENNReal.ofReal_ne_top hle (u : WeightedH1JetLp μ)
    have hgrad_ae : gradL u =ᵐ[μ] fun x ↦ WithLp.snd ((u : WeightedH1JetLp μ) x) :=
      (WithLp.sndL 2 ℝ ℝ E).coeFn_compLpL (μ := μ) (p := 2) u.1
    filter_upwards [TauCeti.W1p.gradient_apply_ae uΩ, hres_ae, h_ac.ae_eq hgrad_ae] with x h1 h2 h3
    rw [h1, show (uΩ : TauCeti.Sobolev1JetLp volume Omega 2) = res (u : WeightedH1JetLp μ) from rfl,
      h2, h3]

end WeightedH1

end WeightedH1Space

end Papers.arxiv_2405_01441
