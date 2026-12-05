module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Monmarché, Renato Spacek, Gabriel
   Stoltz, "Transient subtraction: A control variate method for computing transport
   coefficients", arXiv:2410.00212v2, https://arxiv.org/abs/2410.00212v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2410_00212.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Decoupling Times and Variance Analysis for Transient Subtraction

This module proves the synchronous-coupling Grönwall decoupling estimates, nonasymptotic
variance bounds for the transient subtraction estimator, initial-condition squared separation
identities, dissipative/neutral time-scaling bounds, and TTCF/NEMD signal-to-noise ratio
comparisons from Monmarché, Spacek, and Stoltz (`arXiv:2410.00212`), using standard Lean axioms.

## Main declarations

* `isOneSidedLipschitz_of_lipschitzWith`, `isOneSidedLipschitz_neg_stronglyMonotone`:
  sufficient global Lipschitz and strong-monotonicity criteria for `IsOneSidedLipschitz`.
* `decoupling_time_bound_pathwise`, `decoupling_time_bound_ae`: pathwise and almost-sure
  exponential bounds $\|X_t - Y_t\| \le \mathrm{e}^{tB} \|X_0 - Y_0\|$ under synchronous coupling.
* `single_trajectory_ts_sq_bound`, `variance_transient_subtraction`: single-trajectory and
  $K$-sample nonasymptotic variance bounds for `transientSubtractionEstimator`.
* `initial_sq_dist_firstOrder`, `initial_sq_dist_secondOrder`,
  `initial_sq_dist_secondOrder_uniform`: initial mean-square separation identities and uniform
  $L^2(\mu)$ bound in $|\eta| \le \eta_*$.
* `integral_exp_mul_Ioc`, `integral_exp_mul_Ioc_zero`, `dissipative_time_factor_le`: explicit
  time-integral formulas and the uniform $B^{-2}$ dissipative bound.
* `ttcfEstimator_eq_centered_add`, `nemd_ttcf_snr_threshold`, `nemd_ttcf_snr_le_iff`: TTCF
  recentering identity and fixed-cost NEMD versus recentered TTCF signal-to-noise ratio threshold.

## Source correspondence

* Section 3.1 (`subsubsec:synchronous_coup`, `main.tex:421-455`):
  `isOneSidedLipschitz_of_lipschitzWith`, `isOneSidedLipschitz_neg_stronglyMonotone`,
  `decoupling_time_bound_pathwise`, `decoupling_time_bound_ae`.
* Section 3.2 (`subsubsec:variance_analysis`, `main.tex:771-822`):
  `single_trajectory_ts_sq_bound`, `variance_transient_subtraction`,
  `initial_sq_dist_firstOrder`, `initial_sq_dist_secondOrder`,
  `initial_sq_dist_secondOrder_uniform`, `integral_exp_mul_Ioc`,
  `integral_exp_mul_Ioc_zero`, `dissipative_time_factor_le`.
* Section 3.3 (`sec:error_TTCF`, `main.tex:845-859`):
  `ttcfEstimator_eq_centered_add`, `nemd_ttcf_snr_threshold`, `nemd_ttcf_snr_le_iff`.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped NNReal

namespace Papers.arxiv_2410_00212

section CouplingAndGronwall

variable {d : ℕ}

/-- A globally Lipschitz vector field $b : \mathbb{R}^d \to \mathbb{R}^d$ with Lipschitz
constant $K \ge 0$ satisfies the one-sided Lipschitz condition with constant $B = K$. -/
theorem isOneSidedLipschitz_of_lipschitzWith
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) : IsOneSidedLipschitz b (K : ℝ) := by
  refine isOneSidedLipschitz_def.mpr fun x y => ?_
  calc
    inner ℝ (x - y) (b x - b y) ≤ ‖x - y‖ * ‖b x - b y‖ := real_inner_le_norm _ _
    _ = ‖x - y‖ * dist (b x) (b y) := by rw [dist_eq_norm]
    _ ≤ ‖x - y‖ * ((K : ℝ) * dist x y) := by
      gcongr
      exact hb.dist_le_mul x y
    _ = (K : ℝ) * ‖x - y‖ ^ 2 := by
      rw [dist_eq_norm]
      ring

/-- If $-b : \mathbb{R}^d \to \mathbb{R}^d$ is strongly monotone with modulus $m \in \mathbb{R}$,
meaning $m \|x - y\|^2 \le \langle x - y, -b(x) - (-b(y)) \rangle$ for all $x, y$, then $b$
satisfies the one-sided Lipschitz condition with constant $B = -m$ (globally dissipative when
$m > 0$). -/
theorem isOneSidedLipschitz_neg_stronglyMonotone
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {m : ℝ}
    (hm : ∀ x y : EuclideanSpace ℝ (Fin d),
      m * ‖x - y‖ ^ 2 ≤ inner ℝ (x - y) (-b x - (-b y))) :
    IsOneSidedLipschitz b (-m) := by
  refine isOneSidedLipschitz_def.mpr fun x y => ?_
  have hxy := hm x y
  have hneg : -b x - (-b y) = -(b x - b y) := by abel
  rw [hneg, inner_neg_right] at hxy
  linarith

/-- Pathwise decoupling bound: if $b$ satisfies the one-sided Lipschitz condition with constant
$B \in \mathbb{R}$ and $Z(t) = X(t) - Y(t)$ is continuous on $[0, +\infty)$ with right derivative
$b(X(t)) - b(Y(t))$ at every $t \ge 0$, then
$\|X(t) - Y(t)\| \le \mathrm{e}^{tB} \|X(0) - Y(0)\|$ for all $t \ge 0$. -/
theorem decoupling_time_bound_pathwise
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hb : IsOneSidedLipschitz b B)
    {X Y : ℝ → EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousOn (fun t => X t - Y t) (Ici (0 : ℝ)))
    (hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s => X s - Y s) (b (X t) - b (Y t)) (Ici t) t) :
    ∀ t ∈ Ici (0 : ℝ), ‖X t - Y t‖ ≤ Real.exp (t * B) * ‖X 0 - Y 0‖ := by
  intro t (ht : 0 ≤ t)
  let Z : ℝ → EuclideanSpace ℝ (Fin d) := fun s => X s - Y s
  let g : ℝ → ℝ := fun s => ‖Z s‖ ^ 2
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (hcont.mono Icc_subset_Ici_self).norm.pow 2
  have hg_deriv : ∀ s ∈ Ico (0 : ℝ) t,
      HasDerivWithinAt g (2 * inner ℝ (Z s) (b (X s) - b (Y s))) (Ici s) s :=
    fun s hs => (hderiv s hs.1).norm_sq
  have hg_liminf : ∀ s ∈ Ico (0 : ℝ) t, ∀ r : ℝ,
      2 * inner ℝ (Z s) (b (X s) - b (Y s)) < r →
      ∃ᶠ z in nhdsWithin s (Ioi s), (z - s)⁻¹ * (g z - g s) < r := by
    intro s hs r hr
    simpa only [slope_def_field, div_eq_inv_mul] using (hg_deriv s hs).liminf_right_slope_le hr
  have hg_bound : ∀ s ∈ Ico (0 : ℝ) t,
      2 * inner ℝ (Z s) (b (X s) - b (Y s)) ≤ (2 * B) * g s + 0 := by
    intro s _
    have h1 := isOneSidedLipschitz_def.mp hb (X s) (Y s)
    dsimp [g, Z]
    linarith
  have hgron := le_gronwallBound_of_liminf_deriv_right_le hg_cont hg_liminf le_rfl hg_bound
    t (right_mem_Icc.mpr ht)
  rw [sub_zero, gronwallBound_ε0] at hgron
  have hexp_sq :
      ‖Z 0‖ ^ 2 * Real.exp (2 * B * t) = (Real.exp (t * B) * ‖Z 0‖) ^ 2 := by
    have h2 : 2 * B * t = t * B + t * B := by ring
    rw [h2, Real.exp_add]
    ring
  have hsq : ‖Z t‖ ^ 2 ≤ (Real.exp (t * B) * ‖Z 0‖) ^ 2 := by
    simpa [g, hexp_sq] using hgron
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Almost-sure decoupling bound: if $b$ satisfies the one-sided Lipschitz condition with
constant $B \in \mathbb{R}$ and $(X, Y)$ are almost surely synchronously coupled paths with
right derivative $b(X_t) - b(Y_t)$ for all $t \ge 0$, then almost surely
$\|X_t - Y_t\| \le \mathrm{e}^{tB} \|X_0 - Y_0\|$ for all $t \ge 0$. -/
theorem decoupling_time_bound_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hb : IsOneSidedLipschitz b B)
    {X Y : Ω → ℝ → EuclideanSpace ℝ (Fin d)}
    (hcouple : ∀ᵐ ω ∂P,
      ContinuousOn (fun t => X ω t - Y ω t) (Ici (0 : ℝ)) ∧
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun s => X ω s - Y ω s) (b (X ω t) - b (Y ω t)) (Ici t) t) :
    ∀ᵐ ω ∂P, ∀ t ∈ Ici (0 : ℝ), ‖X ω t - Y ω t‖ ≤ Real.exp (t * B) * ‖X ω 0 - Y ω 0‖ := by
  filter_upwards [hcouple] with ω ⟨hcont, hderiv⟩
  exact decoupling_time_bound_pathwise hb hcont hderiv

end CouplingAndGronwall

section VarianceBounds

variable {d : ℕ}

/-- Single-trajectory squared bound for the transient subtraction estimator ($K = 1$): when
$R$ is globally Lipschitz with constant $L_R$, $b$ is one-sided Lipschitz with constant $B$,
and $(X, Y)$ are synchronously coupled on $[0, +\infty)$, the squared single-sample estimate
is bounded by $L_R^2 (\|X_0 - Y_0\|^2 / \eta^2) (\int_0^T \mathrm{e}^{tB}\,dt)^2$. -/
theorem single_trajectory_ts_sq_bound
    {R : EuclideanSpace ℝ (Fin d) → ℝ} {L_R : ℝ≥0} (hR : LipschitzWith L_R R)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hb : IsOneSidedLipschitz b B)
    {X Y : ℝ → EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousOn (fun t => X t - Y t) (Ici (0 : ℝ)))
    (hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s => X s - Y s) (b (X t) - b (Y t)) (Ici t) t)
    (T η : ℝ) :
    ((1 / η) * ∫ t in Ioc (0 : ℝ) T, (R (X t) - R (Y t))) ^ 2 ≤
      (L_R : ℝ) ^ 2 * (‖X 0 - Y 0‖ ^ 2 / η ^ 2) *
        (∫ t in Ioc (0 : ℝ) T, Real.exp (t * B)) ^ 2 := by
  by_cases hint : IntegrableOn (fun t => R (X t) - R (Y t)) (Ioc (0 : ℝ) T)
  · set I : ℝ := ∫ t in Ioc (0 : ℝ) T, (R (X t) - R (Y t))
    set J : ℝ := ∫ t in Ioc (0 : ℝ) T, Real.exp (t * B)
    have hmaj_int :
        IntegrableOn (fun t => (L_R : ℝ) * (Real.exp (t * B) * ‖X 0 - Y 0‖)) (Ioc (0 : ℝ) T) :=
      (by fun_prop :
        Continuous fun t => (L_R : ℝ) * (Real.exp (t * B) * ‖X 0 - Y 0‖)).integrableOn_Ioc
    have hpt : ∀ t ∈ Ioc (0 : ℝ) T,
        |R (X t) - R (Y t)| ≤ (L_R : ℝ) * (Real.exp (t * B) * ‖X 0 - Y 0‖) := by
      intro t ht
      have hlip : |R (X t) - R (Y t)| ≤ (L_R : ℝ) * ‖X t - Y t‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using hR.dist_le_mul (X t) (Y t)
      have hdec := decoupling_time_bound_pathwise hb hcont hderiv t ht.1.le
      calc
        |R (X t) - R (Y t)| ≤ (L_R : ℝ) * ‖X t - Y t‖ := hlip
        _ ≤ (L_R : ℝ) * (Real.exp (t * B) * ‖X 0 - Y 0‖) := by gcongr
    have hI_abs : |I| ≤ (L_R : ℝ) * ‖X 0 - Y 0‖ * J := by
      calc
        |I| ≤ ∫ t in Ioc (0 : ℝ) T, |R (X t) - R (Y t)| := by
          simpa [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm fun t => R (X t) - R (Y t))
        _ ≤ ∫ t in Ioc (0 : ℝ) T, (L_R : ℝ) * (Real.exp (t * B) * ‖X 0 - Y 0‖) :=
          setIntegral_mono_on hint.norm hmaj_int measurableSet_Ioc hpt
        _ = (L_R : ℝ) * ‖X 0 - Y 0‖ * J := by
          simp_rw [← mul_assoc, mul_comm ((L_R : ℝ) * Real.exp _) ‖X 0 - Y 0‖, ← mul_assoc]
          rw [integral_const_mul]
          dsimp [J]
          ring
    have hI_sq : I ^ 2 ≤ ((L_R : ℝ) * ‖X 0 - Y 0‖ * J) ^ 2 := by
      rw [← sq_abs I]
      exact pow_le_pow_left₀ (abs_nonneg I) hI_abs 2
    calc
      ((1 / η) * I) ^ 2 = (1 / η) ^ 2 * I ^ 2 := by ring
      _ ≤ (1 / η) ^ 2 * ((L_R : ℝ) * ‖X 0 - Y 0‖ * J) ^ 2 := by gcongr
      _ = (L_R : ℝ) ^ 2 * (‖X 0 - Y 0‖ ^ 2 / η ^ 2) * J ^ 2 := by ring
  · rw [integral_undef hint]
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

/-- Nonasymptotic variance bound for the transient subtraction estimator: for $K \ge 1$
pairwise independent, identically distributed synchronously coupled trajectory pairs
$(X^k, Y^k)$ under a globally Lipschitz observable $R$ with constant $L_R$ and one-sided
Lipschitz drift $b$ with constant $B$,
$\mathrm{Var}(\widehat{\rho}_{\mathrm{sub}}^{T,K,\eta}) \le \frac{L_R^2}{K}
\frac{\mathbb{E}[\|X_0^0 - Y_0^0\|^2]}{\eta^2} \left(\int_0^T \mathrm{e}^{tB}\,dt\right)^2$. -/
theorem variance_transient_subtraction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K)
    {R : EuclideanSpace ℝ (Fin d) → ℝ} {L_R : ℝ≥0} (hR : LipschitzWith L_R R)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hb : IsOneSidedLipschitz b B)
    {T η : ℝ} {X Y : Fin K → Ω → ℝ → EuclideanSpace ℝ (Fin d)}
    (hcouple : ∀ k : Fin K, ∀ᵐ ω ∂P,
      ContinuousOn (fun t => X k ω t - Y k ω t) (Ici (0 : ℝ)) ∧
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun s => X k ω s - Y k ω s) (b (X k ω t) - b (Y k ω t)) (Ici t) t)
    (hmemLp : ∀ k : Fin K,
      MemLp (fun ω => (1 / η) * ∫ t in Ioc (0 : ℝ) T, (R (X k ω t) - R (Y k ω t))) 2 P)
    (hindep : Pairwise fun i j : Fin K =>
      (fun ω => (1 / η) * ∫ t in Ioc (0 : ℝ) T, (R (X i ω t) - R (Y i ω t))) ⟂ᵢ[P]
        (fun ω => (1 / η) * ∫ t in Ioc (0 : ℝ) T, (R (X j ω t) - R (Y j ω t))))
    (hident : ∀ k : Fin K,
      IdentDistrib
        (fun ω => (1 / η) * ∫ t in Ioc (0 : ℝ) T, (R (X k ω t) - R (Y k ω t)))
        (fun ω => (1 / η) * ∫ t in Ioc (0 : ℝ) T,
          (R (X ⟨0, hK⟩ ω t) - R (Y ⟨0, hK⟩ ω t))) P P)
    (hinit : Integrable (fun ω => ‖X ⟨0, hK⟩ ω 0 - Y ⟨0, hK⟩ ω 0‖ ^ 2) P) :
    variance (transientSubtractionEstimator R T η K X Y) P ≤
      ((L_R : ℝ) ^ 2 / (K : ℝ)) *
        ((∫ ω, ‖X ⟨0, hK⟩ ω 0 - Y ⟨0, hK⟩ ω 0‖ ^ 2 ∂P) / η ^ 2) *
        (∫ t in Ioc (0 : ℝ) T, Real.exp (t * B)) ^ 2 := by
  let Z : Fin K → Ω → ℝ :=
    fun k ω => (1 / η) * ∫ t in Ioc (0 : ℝ) T, (R (X k ω t) - R (Y k ω t))
  let k₀ : Fin K := ⟨0, hK⟩
  have hest_eq :
      transientSubtractionEstimator R T η K X Y = fun ω => (1 / (K : ℝ)) * ∑ k : Fin K, Z k ω := by
    ext ω
    rw [transientSubtractionEstimator_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [Z]
    ring
  have hvar_sum :
      variance (fun ω => ∑ k : Fin K, Z k ω) P = ∑ k : Fin K, variance (Z k) P := by
    have hsum_fn : (fun ω => ∑ k : Fin K, Z k ω) = ∑ k : Fin K, Z k := by
      ext ω
      simp
    rw [hsum_fn]
    exact IndepFun.variance_sum (fun k _ => hmemLp k) (fun i _ j _ hij => hindep hij)
  have hsum_ident : ∑ k : Fin K, variance (Z k) P = (K : ℝ) * variance (Z k₀) P := by
    have h_eq : ∀ k : Fin K, variance (Z k) P = variance (Z k₀) P :=
      fun k => (hident k).variance_eq
    simp [h_eq]
  have hvar_k₀ : variance (Z k₀) P ≤ ∫ ω, Z k₀ ω ^ 2 ∂P := by
    simpa [Z, Pi.pow_apply] using
      variance_le_expectation_sq (hmemLp k₀).aestronglyMeasurable
  set C : ℝ := (L_R : ℝ) ^ 2 * (∫ t in Ioc (0 : ℝ) T, Real.exp (t * B)) ^ 2 / η ^ 2
  have hae_bound : ∀ᵐ ω ∂P, Z k₀ ω ^ 2 ≤ C * ‖X k₀ ω 0 - Y k₀ ω 0‖ ^ 2 := by
    filter_upwards [hcouple k₀] with ω ⟨hcont, hderiv⟩
    have hsingle := single_trajectory_ts_sq_bound hR hb hcont hderiv T η
    calc
      Z k₀ ω ^ 2 ≤
          (L_R : ℝ) ^ 2 * (‖X k₀ ω 0 - Y k₀ ω 0‖ ^ 2 / η ^ 2) *
            (∫ t in Ioc (0 : ℝ) T, Real.exp (t * B)) ^ 2 := hsingle
      _ = C * ‖X k₀ ω 0 - Y k₀ ω 0‖ ^ 2 := by
        dsimp [C]
        ring
  have hE_k₀ : ∫ ω, Z k₀ ω ^ 2 ∂P ≤ C * ∫ ω, ‖X k₀ ω 0 - Y k₀ ω 0‖ ^ 2 ∂P := by
    calc
      ∫ ω, Z k₀ ω ^ 2 ∂P ≤ ∫ ω, C * ‖X k₀ ω 0 - Y k₀ ω 0‖ ^ 2 ∂P :=
        integral_mono_ae (hmemLp k₀).integrable_sq (hinit.const_mul C) hae_bound
      _ = C * ∫ ω, ‖X k₀ ω 0 - Y k₀ ω 0‖ ^ 2 ∂P := integral_const_mul C _
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  calc
    variance (transientSubtractionEstimator R T η K X Y) P =
        (1 / (K : ℝ)) ^ 2 * variance (fun ω => ∑ k : Fin K, Z k ω) P := by
      rw [hest_eq, variance_const_mul]
    _ = (1 / (K : ℝ)) ^ 2 * ((K : ℝ) * variance (Z k₀) P) := by
      rw [hvar_sum, hsum_ident]
    _ = (1 / (K : ℝ)) * variance (Z k₀) P := by
      field_simp [hK_ne]
    _ ≤ (1 / (K : ℝ)) * (C * ∫ ω, ‖X k₀ ω 0 - Y k₀ ω 0‖ ^ 2 ∂P) := by
      gcongr
      exact hvar_k₀.trans hE_k₀
    _ = ((L_R : ℝ) ^ 2 / (K : ℝ)) *
          ((∫ ω, ‖X k₀ ω 0 - Y k₀ ω 0‖ ^ 2 ∂P) / η ^ 2) *
          (∫ t in Ioc (0 : ℝ) T, Real.exp (t * B)) ^ 2 := by
      dsimp [C]
      ring

end VarianceBounds

section InitialDistanceAndScaling

variable {d : ℕ}

/-- Initial mean-square separation for the first-order initial-condition perturbation map
$X_0 = \Phi_\eta^1(Y_0) = Y_0 + \eta \varphi_1(Y_0)$ with $\mathrm{Law}(Y_0) = \mu$ and
$\eta \ne 0$: $\mathbb{E}[\|X_0 - Y_0\|^2] / \eta^2 = \int \|\varphi_1(x)\|^2 \, d\mu(x)$. -/
theorem initial_sq_dist_firstOrder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {X₀ Y₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {φ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {η : ℝ}
    (hη : η ≠ 0)
    (hX₀ : ∀ ω, X₀ ω = firstOrderMap φ₁ η (Y₀ ω))
    (hY₀_meas : AEMeasurable Y₀ P)
    (hY₀_law : Measure.map Y₀ P = μ)
    (hφ₁_meas : AEStronglyMeasurable φ₁ μ) :
    (∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂P) / η ^ 2 = ∫ x, ‖φ₁ x‖ ^ 2 ∂μ := by
  have h_pt : ∀ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 = η ^ 2 * ‖φ₁ (Y₀ ω)‖ ^ 2 := by
    intro ω
    rw [hX₀ ω, firstOrderMap_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
  simp_rw [h_pt]
  rw [integral_const_mul, mul_div_cancel_left₀ _ (pow_ne_zero 2 hη), ← hY₀_law]
  exact (integral_map hY₀_meas (hY₀_law.symm ▸ hφ₁_meas.norm.pow 2)).symm

/-- Initial mean-square separation for the second-order initial-condition perturbation map
$X_0 = \Phi_\eta^2(Y_0) = Y_0 + \eta \varphi_1(Y_0) + \eta^2 \varphi_2(Y_0)$ with
$\mathrm{Law}(Y_0) = \mu$ and $\eta \ne 0$:
$\mathbb{E}[\|X_0 - Y_0\|^2] / \eta^2 = \int \|\varphi_1(x) + \eta \varphi_2(x)\|^2 \, d\mu(x)$. -/
theorem initial_sq_dist_secondOrder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {X₀ Y₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {η : ℝ}
    (hη : η ≠ 0)
    (hX₀ : ∀ ω, X₀ ω = secondOrderMap φ₁ φ₂ η (Y₀ ω))
    (hY₀_meas : AEMeasurable Y₀ P)
    (hY₀_law : Measure.map Y₀ P = μ)
    (hφ₁_meas : AEStronglyMeasurable φ₁ μ)
    (hφ₂_meas : AEStronglyMeasurable φ₂ μ) :
    (∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂P) / η ^ 2 = ∫ x, ‖φ₁ x + η • φ₂ x‖ ^ 2 ∂μ := by
  have h_pt : ∀ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 = η ^ 2 * ‖φ₁ (Y₀ ω) + η • φ₂ (Y₀ ω)‖ ^ 2 := by
    intro ω
    have hdiff : secondOrderMap φ₁ φ₂ η (Y₀ ω) - Y₀ ω = η • (φ₁ (Y₀ ω) + η • φ₂ (Y₀ ω)) := by
      rw [secondOrderMap_apply, add_assoc, add_sub_cancel_left, smul_add, smul_smul, sq]
    rw [hX₀ ω, hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hcomb_meas : AEStronglyMeasurable (fun x => ‖φ₁ x + η • φ₂ x‖ ^ 2) μ :=
    (hφ₁_meas.add (hφ₂_meas.const_smul η)).norm.pow 2
  simp_rw [h_pt]
  rw [integral_const_mul, mul_div_cancel_left₀ _ (pow_ne_zero 2 hη), ← hY₀_law]
  exact (integral_map hY₀_meas (hY₀_law.symm ▸ hcomb_meas)).symm

/-- Uniform-in-$\eta$ $L^2(\mu)$ bound for the second-order initial separation factor: for
$\varphi_1, \varphi_2 \in L^2(\mu)$ and $|\eta| \le \eta_*$,
$\int \|\varphi_1(x) + \eta \varphi_2(x)\|^2 \, d\mu(x) \le
2 \int \|\varphi_1(x)\|^2 \, d\mu(x) + 2 \eta_*^2 \int \|\varphi_2(x)\|^2 \, d\mu(x)$. -/
theorem initial_sq_dist_secondOrder_uniform
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ₁ : MemLp φ₁ 2 μ) (hφ₂ : MemLp φ₂ 2 μ)
    {η ηStar : ℝ} (hη : |η| ≤ ηStar) :
    ∫ x, ‖φ₁ x + η • φ₂ x‖ ^ 2 ∂μ ≤
      2 * ∫ x, ‖φ₁ x‖ ^ 2 ∂μ + 2 * ηStar ^ 2 * ∫ x, ‖φ₂ x‖ ^ 2 ∂μ := by
  have hpt : ∀ x,
      ‖φ₁ x + η • φ₂ x‖ ^ 2 ≤ 2 * ‖φ₁ x‖ ^ 2 + 2 * ηStar ^ 2 * ‖φ₂ x‖ ^ 2 := by
    intro x
    have htri : ‖φ₁ x + η • φ₂ x‖ ≤ ‖φ₁ x‖ + ηStar * ‖φ₂ x‖ := by
      calc
        ‖φ₁ x + η • φ₂ x‖ ≤ ‖φ₁ x‖ + ‖η • φ₂ x‖ := norm_add_le _ _
        _ = ‖φ₁ x‖ + |η| * ‖φ₂ x‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖φ₁ x‖ + ηStar * ‖φ₂ x‖ := by gcongr
    have hsq : ‖φ₁ x + η • φ₂ x‖ ^ 2 ≤ (‖φ₁ x‖ + ηStar * ‖φ₂ x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖φ₁ x‖ - ηStar * ‖φ₂ x‖)]
  have h_rhs_int :
      Integrable (fun x => 2 * ‖φ₁ x‖ ^ 2 + 2 * ηStar ^ 2 * ‖φ₂ x‖ ^ 2) μ :=
    (hφ₁.norm.integrable_sq.const_mul 2).add (hφ₂.norm.integrable_sq.const_mul (2 * ηStar ^ 2))
  have h_lhs_meas : AEStronglyMeasurable (fun x => ‖φ₁ x + η • φ₂ x‖ ^ 2) μ :=
    (hφ₁.aestronglyMeasurable.add (hφ₂.aestronglyMeasurable.const_smul η)).norm.pow 2
  have h_lhs_int : Integrable (fun x => ‖φ₁ x + η • φ₂ x‖ ^ 2) μ := by
    refine h_rhs_int.mono' h_lhs_meas (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x
  calc
    ∫ x, ‖φ₁ x + η • φ₂ x‖ ^ 2 ∂μ ≤
        ∫ x, (2 * ‖φ₁ x‖ ^ 2 + 2 * ηStar ^ 2 * ‖φ₂ x‖ ^ 2) ∂μ :=
      integral_mono h_lhs_int h_rhs_int hpt
    _ = 2 * ∫ x, ‖φ₁ x‖ ^ 2 ∂μ + 2 * ηStar ^ 2 * ∫ x, ‖φ₂ x‖ ^ 2 ∂μ := by
      rw [integral_add (hφ₁.norm.integrable_sq.const_mul 2)
        (hφ₂.norm.integrable_sq.const_mul (2 * ηStar ^ 2)),
        integral_const_mul, integral_const_mul]

/-- Explicit time-integral formula for $B \ne 0$ and $T \ge 0$:
$\int_{(0, T]} \mathrm{e}^{tB} \, dt = (\mathrm{e}^{TB} - 1) / B$. -/
theorem integral_exp_mul_Ioc {T B : ℝ} (hT : 0 ≤ T) (hB : B ≠ 0) :
    ∫ t in Ioc (0 : ℝ) T, Real.exp (t * B) = (Real.exp (T * B) - 1) / B := by
  rw [← intervalIntegral.integral_of_le hT]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s => Real.exp (s * B) / B) (Real.exp (t * B)) t := by
    intro t _
    have h1 : HasDerivAt (fun s => s * B) (1 * B) t := (hasDerivAt_id t).mul_const B
    have h2 := (Real.hasDerivAt_exp (t * B)).comp t h1
    have h3 := h2.div_const B
    have hval : Real.exp (t * B) * (1 * B) / B = Real.exp (t * B) := by
      field_simp [hB]
    rwa [hval] at h3
  have hint : IntervalIntegrable (fun t => Real.exp (t * B)) volume 0 T :=
    (by fun_prop : Continuous fun t => Real.exp (t * B)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [zero_mul, Real.exp_zero]
  ring

/-- Linear time-integral growth in the neutral regime $B = 0$ for $T \ge 0$:
$\int_{(0, T]} \mathrm{e}^{t \cdot 0} \, dt = T$. -/
theorem integral_exp_mul_Ioc_zero {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in Ioc (0 : ℝ) T, Real.exp (t * (0 : ℝ)) = T := by
  simp [hT]

/-- Uniform-in-time bound in the dissipative regime $B < 0$ for all $T \ge 0$:
$\left(\int_{(0, T]} \mathrm{e}^{tB} \, dt\right)^2 \le B^{-2}$. -/
theorem dissipative_time_factor_le {T B : ℝ} (hT : 0 ≤ T) (hB : B < 0) :
    (∫ t in Ioc (0 : ℝ) T, Real.exp (t * B)) ^ 2 ≤ B⁻¹ ^ 2 := by
  rw [integral_exp_mul_Ioc hT hB.ne]
  have hTB : T * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT hB.le
  have hexp_le : Real.exp (T * B) ≤ 1 := Real.exp_le_one_iff.mpr hTB
  have hexp_pos : 0 < Real.exp (T * B) := Real.exp_pos _
  have hnegB : 0 < -B := neg_pos.mpr hB
  have hval : (Real.exp (T * B) - 1) / B = (1 - Real.exp (T * B)) / (-B) := by
    field_simp [hB.ne]
    ring
  rw [hval]
  have hnonneg : 0 ≤ (1 - Real.exp (T * B)) / (-B) := div_nonneg (by linarith) hnegB.le
  have hle : (1 - Real.exp (T * B)) / (-B) ≤ (-B)⁻¹ := by
    rw [div_eq_mul_inv]
    nlinarith [inv_pos.mpr hnegB]
  calc
    ((1 - Real.exp (T * B)) / (-B)) ^ 2 ≤ ((-B)⁻¹) ^ 2 :=
      pow_le_pow_left₀ hnonneg hle 2
    _ = B⁻¹ ^ 2 := by
      rw [inv_neg, neg_sq]

/-- Decomposition of the uncentered TTCF estimator into the recentered TTCF estimator plus
a linear-in-$T$ drift term (`main.tex:850`): for $T \ge 0$ and integrable $t \mapsto R(Y_t^k)$
on $(0, T]$,
$\widehat{\rho}_{\mathrm{TTCF}}^{T,K} = \widehat{\rho}_{\mathrm{center}}^{T,K}(\bar{R}) +
T \bar{R} \left(\frac{1}{K} \sum_{k=1}^K S(Y_0^k)\right)$. -/
theorem ttcfEstimator_eq_centered_add {Ω : Type*}
    {R S : EuclideanSpace ℝ (Fin d) → ℝ} {Rbar T : ℝ} {K : ℕ}
    {Y : Fin K → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (ω : Ω)
    (hT : 0 ≤ T)
    (hR_int : ∀ k : Fin K, IntegrableOn (fun t => R (Y k ω t)) (Ioc (0 : ℝ) T)) :
    ttcfEstimator R S T K Y ω =
      ttcfCenteredEstimator R S Rbar T K Y ω +
        T * Rbar * ((1 / (K : ℝ)) * ∑ k : Fin K, S (Y k ω 0)) := by
  rw [ttcfEstimator_def, ttcfCenteredEstimator_def]
  have hterm : ∀ k : Fin K,
      ∫ t in Ioc (0 : ℝ) T, (R (Y k ω t) - Rbar) * S (Y k ω 0) =
        (∫ t in Ioc (0 : ℝ) T, R (Y k ω t) * S (Y k ω 0)) - T * (Rbar * S (Y k ω 0)) := by
    intro k
    have hsub :
        (fun t => (R (Y k ω t) - Rbar) * S (Y k ω 0)) =
          fun t => R (Y k ω t) * S (Y k ω 0) - Rbar * S (Y k ω 0) := by
      ext t
      ring
    rw [hsub, integral_sub ((hR_int k).mul_const (S (Y k ω 0)))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))]
    simp [hT]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Signal-to-noise ratio (SNR) threshold comparing fixed-cost NEMD
($\mathrm{SNR}_{\mathrm{NEMD}} = \eta^2 \sqrt{Kt}$) and recentered TTCF
($\mathrm{SNR}_{\mathrm{TTCF}} = 1 / \sqrt{Kt}$) for $\eta > 0$, $K \ge 1$, and $t > 0$
(`rmk:NEMD_vs_TTCF`): the two SNRs coincide if and only if
$\eta = (Kt)^{-1/2} = 1 / \sqrt{Kt}$. -/
theorem nemd_ttcf_snr_threshold {η t : ℝ} {K : ℕ} (hη : 0 < η) (hK : 0 < K) (ht : 0 < t) :
    η ^ 2 * Real.sqrt ((K : ℝ) * t) = 1 / Real.sqrt ((K : ℝ) * t) ↔
      η = ((K : ℝ) * t) ^ (-(1 / 2 : ℝ)) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hu : 0 < (K : ℝ) * t := mul_pos hK_pos ht
  have hsqrt_pos : 0 < Real.sqrt ((K : ℝ) * t) := Real.sqrt_pos.mpr hu
  have hrhs : ((K : ℝ) * t) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt ((K : ℝ) * t) := by
    rw [Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hrhs, eq_div_iff hsqrt_pos.ne', mul_assoc, Real.mul_self_sqrt hu.le]
  have hinv_sq : (1 / Real.sqrt ((K : ℝ) * t)) ^ 2 = 1 / ((K : ℝ) * t) := by
    rw [div_pow, one_pow, Real.sq_sqrt hu.le]
  constructor
  · intro h
    have hsq : η ^ 2 = (1 / Real.sqrt ((K : ℝ) * t)) ^ 2 := by
      rw [hinv_sq]
      exact (eq_div_iff hu.ne').mpr h
    exact (sq_eq_sq₀ hη.le (by positivity)).mp hsq
  · intro h
    rw [h, hinv_sq]
    exact div_mul_cancel₀ 1 hu.ne'

/-- Signal-to-noise ratio regime comparison (`rmk:NEMD_vs_TTCF`): for $\eta > 0$, $K \ge 1$,
and $t > 0$, recentered TTCF has at least as large an SNR as NEMD
($\eta^2 \sqrt{Kt} \le 1 / \sqrt{Kt}$) if and only if $\eta \le 1 / \sqrt{Kt}$. -/
theorem nemd_ttcf_snr_le_iff {η t : ℝ} {K : ℕ} (hη : 0 < η) (hK : 0 < K) (ht : 0 < t) :
    η ^ 2 * Real.sqrt ((K : ℝ) * t) ≤ 1 / Real.sqrt ((K : ℝ) * t) ↔
      η ≤ 1 / Real.sqrt ((K : ℝ) * t) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hu : 0 < (K : ℝ) * t := mul_pos hK_pos ht
  have hsqrt_pos : 0 < Real.sqrt ((K : ℝ) * t) := Real.sqrt_pos.mpr hu
  rw [le_div_iff₀ hsqrt_pos, mul_assoc, Real.mul_self_sqrt hu.le]
  have hinv_sq : (1 / Real.sqrt ((K : ℝ) * t)) ^ 2 = 1 / ((K : ℝ) * t) := by
    rw [div_pow, one_pow, Real.sq_sqrt hu.le]
  rw [← le_div_iff₀ hu, ← hinv_sq]
  exact sq_le_sq₀ hη.le (by positivity)

end InitialDistanceAndScaling

end Papers.arxiv_2410_00212
