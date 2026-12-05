module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajarshi Saha, Mohamed Seif, Michal Yemini,
   Andrea J. Goldsmith, H. Vincent Poor, "Privacy Preserving Semi-Decentralized Mean Estimation
   over Intermittently-Connected Networks", arXiv:2406.03766 (v1),
   https://arxiv.org/abs/2406.03766. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianMechanism
public import PaperLib.InformationTheory.DifferentialPrivacy.ApproxComposition
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Vector Isotropic Gaussian Mechanism, Bernoulli Mixtures, and Variance-Shift Bounds

This module develops the multivariate isotropic Gaussian privacy primitives used in the local and
central differential privacy analysis of `PriCER` (`arXiv:2406.03766v1`, Section IV and
Appendices B, C, G, and H):

1. **Isotropic Gaussian law `gaussianIso`**: $\mathcal{N}(\mu, \sigma^2 I_d)$ defined on
   `EuclideanSpace ℝ (Fin d)` as the pushforward of `ProbabilityTheory.stdGaussian` under
   $z \mapsto \mu + \sigma z$, together with its probability measure instance, degenerate
   $\sigma = 0$ Dirac collapse, orthogonal invariance under linear isometry equivalences, and
   translation covariance.
2. **$d$-dimensional isotropic Gaussian mechanism (`isApproxIndistinguishable_gaussianIso`)**:
   rotational invariance reduces the mean shift $\mu_1 - \mu_2$ via a Householder reflection to a
   single coordinate $e_0 \|\mu_1 - \mu_2\|$, where product decomposition of `stdGaussian` reduces
   $(\varepsilon, \delta)$-indistinguishability to the scalar Gaussian mechanism
   `InformationTheory.isApproxIndistinguishable_gaussianReal` on coordinate $0$ and exact
   $(0, 0)$-indistinguishability on the remaining $d - 1$ coordinates.
3. **Bernoulli-gated channel mixture (`isApproxIndistinguishable_bernoulliMix`)**: if $P_0 = Q_0$
   and $P_1 \approx_{\varepsilon, \delta} Q_1$ with $\varepsilon \ge 0$ and $p \in [0, 1]$, then
   $p P_1 + (1 - p) P_0 \approx_{\varepsilon, p \delta} p Q_1 + (1 - p) Q_0$.
4. **Variance-shifted Gaussian indistinguishability**: explicit Lebesgue density representation of
   `gaussianIso μ σ` for $\sigma > 0$, yielding the density-ratio bound
   $\mathcal{N}(\mu, \sigma_1^2 I_d)(E) \le (\sigma_2 / \sigma_1)^d
   \mathcal{N}(\mu, \sigma_2^2 I_d)(E)$ for $0 < \sigma_1 \le \sigma_2$, and the sharp one-sided
   variance-shifted bound `measureReal_gaussianIso_varShift_le` under
   $\sigma_2 \ge \kappa \Delta / \varepsilon_0$.

All declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_03766.gaussianIso`: $d$-dimensional isotropic Gaussian measure
  $\mathcal{N}(\mu, \sigma^2 I_d)$.
- `Papers.arxiv_2406_03766.gaussianIso_zero_std`: Dirac collapse $\mathcal{N}(\mu, 0) =
  \delta_\mu$.
- `Papers.arxiv_2406_03766.gaussianIso_map_linearIsometryEquiv`: orthogonal invariance under
  linear isometry equivalences.
- `Papers.arxiv_2406_03766.isApproxIndistinguishable_gaussianIso`:
  $(\varepsilon, \delta)$-approximate indistinguishability of equal-variance $d$-dimensional
  isotropic Gaussian laws.
- `Papers.arxiv_2406_03766.isDifferentiallyPrivate_gaussianIso`:
  $(\varepsilon, \delta)$-differential privacy of the $d$-dimensional isotropic Gaussian mechanism
  for $\ell_2$-bounded sensitivity.
- `Papers.arxiv_2406_03766.isApproxIndistinguishable_bernoulliMix`:
  $(\varepsilon, p \delta)$-approximate indistinguishability of Bernoulli-gated mixtures sharing a
  common null-event distribution.
- `Papers.arxiv_2406_03766.gaussianIso_eq_withDensity`,
  `Papers.arxiv_2406_03766.measureReal_gaussianIso_le_pow_mul_of_le`,
  `Papers.arxiv_2406_03766.measureReal_gaussianIso_varShift_le`: Lebesgue density of
  `gaussianIso`, variance-inflation density-ratio bound, and sharp one-sided variance-shifted
  Gaussian indistinguishability bound.

## Source correspondence

From `main.tex` (`arXiv:2406.03766v1`):
- Appendix G (Preliminaries, Gaussian mechanism) and Appendix H (Proof of Theorem 4.1):
  `gaussianIso`, `isApproxIndistinguishable_gaussianIso`, `isDifferentiallyPrivate_gaussianIso`.
- Appendix B (Proof of Theorem 4.2):
  `isApproxIndistinguishable_bernoulliMix`, `measureReal_gaussianIso_le_pow_mul_of_le`,
  `measureReal_gaussianIso_varShift_le`.
-/

public section

namespace Papers.arxiv_2406_03766

open MeasureTheory ProbabilityTheory InformationTheory
open scoped NNReal ENNReal RealInnerProductSpace

/-! ### Isotropic multivariate Gaussian law and symmetries -/

/-- The $d$-dimensional isotropic Gaussian measure $\mathcal{N}(\mu, \sigma^2 I_d)$ on
`EuclideanSpace ℝ (Fin d)`, defined as the pushforward of `ProbabilityTheory.stdGaussian` under
$z \mapsto \mu + \sigma z$. -/
@[expose] noncomputable def gaussianIso {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ μ + σ • z)

theorem gaussianIso_def {d : ℕ} :
    (@gaussianIso d : EuclideanSpace ℝ (Fin d) → ℝ → Measure (EuclideanSpace ℝ (Fin d))) =
      fun μ σ ↦
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ μ + σ • z) :=
  rfl

@[simp]
theorem gaussianIso_apply {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    gaussianIso μ σ =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ μ + σ • z) :=
  rfl

instance isProbabilityMeasure_gaussianIso {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    IsProbabilityMeasure (gaussianIso μ σ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Zero standard deviation collapses $\mathcal{N}(\mu, 0)$ to the Dirac mass $\delta_\mu$. -/
theorem gaussianIso_zero_std {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) :
    gaussianIso μ 0 = Measure.dirac μ := by
  simp [gaussianIso, Measure.map_const, measure_univ]

/-- Standard isotropic Gaussian $\mathcal{N}(0, I_d)$ coincides with `stdGaussian`. -/
theorem gaussianIso_zero_mean_one_std {d : ℕ} :
    gaussianIso (0 : EuclideanSpace ℝ (Fin d)) 1 =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  simp [gaussianIso]

/-- Orthogonal invariance: pushing $\mathcal{N}(\mu, \sigma^2 I_d)$ forward along a linear isometry
equivalence $U$ yields $\mathcal{N}(U\mu, \sigma^2 I_d)$. -/
theorem gaussianIso_map_linearIsometryEquiv {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    (gaussianIso μ σ).map U = gaussianIso (U μ) σ := by
  rw [gaussianIso_apply, gaussianIso_apply, Measure.map_map U.continuous.measurable (by fun_prop)]
  have hcomp :
      (⇑U ∘ fun z : EuclideanSpace ℝ (Fin d) ↦ μ + σ • z) =
        (fun w : EuclideanSpace ℝ (Fin d) ↦ U μ + σ • w) ∘ ⇑U := by
    ext z
    simp [map_add, map_smul]
  rw [hcomp, ← Measure.map_map (by fun_prop) U.continuous.measurable,
    ProbabilityTheory.stdGaussian_map U]

/-- Translation covariance: pushing $\mathcal{N}(\mu, \sigma^2 I_d)$ forward along $x \mapsto v + x$
yields $\mathcal{N}(v + \mu, \sigma^2 I_d)$. -/
theorem gaussianIso_map_add_const {d : ℕ} (v μ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    (gaussianIso μ σ).map (fun x ↦ v + x) = gaussianIso (v + μ) σ := by
  rw [gaussianIso_apply, gaussianIso_apply, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext z
  simp [add_assoc]

/-! ### Rotational invariance and the $d$-dimensional isotropic Gaussian mechanism -/

section IsotropicMechanism

private noncomputable def householderFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w x : E) : E :=
  x - ((2 * ⟪w, x⟫) / ‖w‖ ^ 2) • w

private lemma householderFun_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w x y : E) :
    householderFun w (x + y) = householderFun w x + householderFun w y := by
  simp only [householderFun, inner_add_right, mul_add, add_div, add_smul]
  abel

private lemma householderFun_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : E) (r : ℝ) (x : E) :
    householderFun w (r • x) = r • householderFun w x := by
  simp only [householderFun, inner_smul_right, smul_sub, smul_smul]
  congr 1
  congr 1
  ring

private lemma householderFun_involutive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w : E} (hw : w ≠ 0) (x : E) :
    householderFun w (householderFun w x) = x := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  simp only [householderFun, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hc : (2 * ⟪w, x⟫) / ‖w‖ ^ 2 * ‖w‖ ^ 2 = 2 * ⟪w, x⟫ := div_mul_cancel₀ _ hw2
  have hneg : (2 * (⟪w, x⟫ - (2 * ⟪w, x⟫) / ‖w‖ ^ 2 * ‖w‖ ^ 2)) / ‖w‖ ^ 2 =
      -((2 * ⟪w, x⟫) / ‖w‖ ^ 2) := by
    rw [hc]
    ring
  rw [hneg, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma norm_householderFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w : E} (hw : w ≠ 0) (x : E) :
    ‖householderFun w x‖ = ‖x‖ := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  set c : ℝ := (2 * ⟪w, x⟫) / ‖w‖ ^ 2
  have hcancel : 2 * (c * ⟪w, x⟫) = c ^ 2 * ‖w‖ ^ 2 := by
    dsimp only [c]
    field_simp [hw2]
  change ‖x - c • w‖ ^ 2 = ‖x‖ ^ 2
  have hcomm : ⟪x, w⟫ = ⟪w, x⟫ := real_inner_comm w x
  rw [norm_sub_sq_real, real_inner_smul_right, hcomm,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith

private noncomputable def householderEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) : E ≃ₗᵢ[ℝ] E := by
  classical
  by_cases h : u = v
  · exact LinearIsometryEquiv.refl ℝ E
  · have hw : u - v ≠ 0 := sub_ne_zero.mpr h
    exact
      { toFun := householderFun (u - v)
        invFun := householderFun (u - v)
        left_inv := householderFun_involutive hw
        right_inv := householderFun_involutive hw
        map_add' := householderFun_add (u - v)
        map_smul' := householderFun_smul (u - v)
        norm_map' := norm_householderFun hw }

private lemma householderEquiv_apply_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (huv : ‖u‖ = ‖v‖) :
    householderEquiv u v u = v := by
  classical
  dsimp only [householderEquiv]
  split_ifs with h
  · exact h
  · have hw : u - v ≠ 0 := sub_ne_zero.mpr h
    have hw2 : ‖u - v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    change householderFun (u - v) u = v
    simp only [householderFun]
    have hnorm_sq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by rw [huv]
    have hinner : 2 * ⟪u - v, u⟫ = ‖u - v‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm v u]
      linarith
    rw [hinner, div_self hw2, one_smul, sub_sub_cancel]

private lemma gaussianIso_single_zero_isApproxIndistinguishable {k : ℕ} {a Δ ε δ κ σ : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ Δ) (hΔ : 0 < Δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hκ : 0 < κ) (hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2) (hσ : κ * Δ / ε ≤ σ) :
    IsApproxIndistinguishable ε δ
      (gaussianIso (EuclideanSpace.single (0 : Fin (k + 1)) a) σ)
      (gaussianIso (0 : EuclideanSpace ℝ (Fin (k + 1))) σ) := by
  let Φ : EuclideanSpace ℝ (Fin (k + 1)) ≃ᵐ ℝ × (Fin k → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0)
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  let scaleRest : (Fin k → ℝ) → (Fin k → ℝ) := fun w j ↦ σ * w j
  have hscaleRest_meas : Measurable scaleRest :=
    Measurable.of_eval fun j ↦ measurable_const.mul (measurable_pi_apply j)
  let P_rest : Measure (Fin k → ℝ) :=
    (Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)).map scaleRest
  have hP_rest : IsProbabilityMeasure P_rest :=
    (Measure.isProbabilityMeasure_map_iff hscaleRest_meas.aemeasurable).mpr inferInstance
  have hmap_law : ∀ m : ℝ,
      (gaussianIso (EuclideanSpace.single (0 : Fin (k + 1)) m) σ).map Φ =
        (gaussianReal m v).prod P_rest := by
    intro m
    have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin (k + 1) → ℝ) →
        EuclideanSpace ℝ (Fin (k + 1))) :=
      (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).measurable
    have haff_meas : Measurable (fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦
        EuclideanSpace.single (0 : Fin (k + 1)) m + σ • z) := by fun_prop
    have h1d_fn : Measurable fun t : ℝ ↦ m + σ * t := by fun_prop
    rw [gaussianIso_apply, ← ProbabilityTheory.map_pi_eq_stdGaussian,
      Measure.map_map haff_meas htoLp_meas,
      Measure.map_map Φ.measurable (haff_meas.comp htoLp_meas)]
    have hcomp :
        (⇑Φ ∘ (fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦
            EuclideanSpace.single (0 : Fin (k + 1)) m + σ • z) ∘
          (WithLp.toLp 2 : (Fin (k + 1) → ℝ) → EuclideanSpace ℝ (Fin (k + 1)))) =
        Prod.map (fun t : ℝ ↦ m + σ * t) scaleRest ∘
          ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0) := by
      ext y
      · simp [Φ, MeasurableEquiv.piFinSuccAbove_apply]
      · simp [Φ, scaleRest, MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]
    have hpi :
        (Measure.pi (fun _ : Fin (k + 1) ↦ gaussianReal 0 1)).map
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0) =
          (gaussianReal 0 1).prod (Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)) :=
      (measurePreserving_piFinSuccAbove
        (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) 0).map_eq
    have h1d : (gaussianReal 0 1).map (fun t : ℝ ↦ m + σ * t) = gaussianReal m v := by
      have hmul : (gaussianReal 0 1).map (fun t : ℝ ↦ σ * t) = gaussianReal 0 v := by
        simpa [v] using gaussianReal_map_const_mul (μ := 0) (v := 1) σ
      have hadd : (gaussianReal 0 v).map (fun t : ℝ ↦ m + t) = gaussianReal m v := by
        simpa using gaussianReal_map_const_add (μ := 0) (v := v) m
      have hcomp1 : (fun t : ℝ ↦ m + σ * t) = (fun t : ℝ ↦ m + t) ∘ (fun t : ℝ ↦ σ * t) := rfl
      rw [hcomp1, ← Measure.map_map (by fun_prop) (by fun_prop), hmul, hadd]
    have hprod_map :
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)).map
            (Prod.map (fun t : ℝ ↦ m + σ * t) scaleRest) =
          ((gaussianReal 0 1).map (fun t : ℝ ↦ m + σ * t)).prod P_rest :=
      (Measure.map_prod_map (gaussianReal 0 1) (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)
        h1d_fn hscaleRest_meas).symm
    rw [hcomp, ← Measure.map_map (h1d_fn.prodMap hscaleRest_meas)
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).measurable,
      hpi, hprod_map, h1d]
  have ha_abs : |a - 0| ≤ Δ := by
    rw [sub_zero, abs_of_nonneg ha0]
    exact ha
  have hcoord0 : IsApproxIndistinguishable ε δ (gaussianReal a v) (gaussianReal 0 v) :=
    isApproxIndistinguishable_gaussianReal ha_abs hΔ hε hε1 hδ hκ hκ2 hσ
  have hzero_single : (0 : EuclideanSpace ℝ (Fin (k + 1))) =
      EuclideanSpace.single (0 : Fin (k + 1)) 0 := by
    ext i
    simp [PiLp.single_apply]
  have hprod : IsApproxIndistinguishable (ε + 0) (δ + 0)
      ((gaussianIso (EuclideanSpace.single (0 : Fin (k + 1)) a) σ).map Φ)
      ((gaussianIso (0 : EuclideanSpace ℝ (Fin (k + 1))) σ).map Φ) := by
    rw [hmap_law a, hzero_single, hmap_law 0]
    exact hcoord0.prod_of_isProbabilityMeasure (isApproxIndistinguishable_zero_zero_refl P_rest)
  have hback := hprod.map Φ.symm.measurable
  rw [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map, add_zero, add_zero] at hback
  exact hback

/-- **$d$-dimensional isotropic Gaussian indistinguishability**: for means
$\mu_1, \mu_2 \in \mathbb{R}^d$ with $\|\mu_1 - \mu_2\|_2 \le \Delta$ ($\Delta > 0$),
$0 < \varepsilon \le 1$, $\delta > 0$, $\kappa > 0$ satisfying $2 \ln(1.25 / \delta) \le \kappa^2$,
and $\sigma \ge \kappa \Delta / \varepsilon$, the isotropic Gaussian laws
$\mathcal{N}(\mu_1, \sigma^2 I_d)$ and $\mathcal{N}(\mu_2, \sigma^2 I_d)$ are
$(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxIndistinguishable_gaussianIso {d : ℕ}
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin d)} {Δ ε δ κ σ : ℝ}
    (hμ : ‖μ₁ - μ₂‖ ≤ Δ) (hΔ : 0 < Δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hκ : 0 < κ) (hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2) (hσ : κ * Δ / ε ≤ σ) :
    IsApproxIndistinguishable ε δ (gaussianIso μ₁ σ) (gaussianIso μ₂ σ) := by
  cases d with
  | zero =>
    have hEq : μ₁ = μ₂ := Subsingleton.elim μ₁ μ₂
    subst hEq
    exact isApproxIndistinguishable_refl (gaussianIso μ₁ σ) hε.le hδ.le
  | succ k =>
    let e₀ : EuclideanSpace ℝ (Fin (k + 1)) :=
      EuclideanSpace.single (0 : Fin (k + 1)) ‖μ₁ - μ₂‖
    have he₀_norm : ‖e₀‖ = ‖μ₁ - μ₂‖ := by
      simp [e₀, PiLp.norm_single]
    have hbase : IsApproxIndistinguishable ε δ (gaussianIso e₀ σ) (gaussianIso 0 σ) :=
      gaussianIso_single_zero_isApproxIndistinguishable
        (norm_nonneg _) hμ hΔ hε hε1 hδ hκ hκ2 hσ
    let U : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
      householderEquiv e₀ (μ₁ - μ₂)
    have hrot := hbase.map U.continuous.measurable
    rw [gaussianIso_map_linearIsometryEquiv, gaussianIso_map_linearIsometryEquiv,
      householderEquiv_apply_self he₀_norm, map_zero] at hrot
    have hshift := hrot.map (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦
      μ₂ + x)
    rw [gaussianIso_map_add_const, gaussianIso_map_add_const, add_sub_cancel, add_zero] at hshift
    exact hshift

/-- **$d$-dimensional isotropic Gaussian mechanism**: if $q : (\mathrm{Fin}\,n \to Z) \to
\mathbb{R}^d$ has $\ell_2$-sensitivity at most $\Delta > 0$, $0 < \varepsilon \le 1$, $\delta > 0$,
$\kappa > 0$ satisfies $2 \ln(1.25 / \delta) \le \kappa^2$, and $\sigma \ge \kappa \Delta /
\varepsilon$, then $x \mapsto \mathcal{N}(q(x), \sigma^2 I_d)$ is
$(\varepsilon, \delta)$-differentially private. -/
theorem isDifferentiallyPrivate_gaussianIso {Z : Type*} {n d : ℕ}
    {q : (Fin n → Z) → EuclideanSpace ℝ (Fin d)} {Δ ε δ κ σ : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ)
    (hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2) (hσ : κ * Δ / ε ≤ σ)
    (hq : ∀ x x' : Fin n → Z, AdjacentDatasets x x' → ‖q x - q x'‖ ≤ Δ) :
    IsDifferentiallyPrivate (fun x ↦ gaussianIso (q x) σ) ε δ := by
  rw [isDifferentiallyPrivate_iff]
  intro x x' hAdj
  exact isApproxIndistinguishable_gaussianIso (hq x x' hAdj) hΔ hε hε1 hδ hκ hκ2 hσ

end IsotropicMechanism

/-! ### Bernoulli-gated channel mixtures -/

section BernoulliMixture

/-- A convex combination $p P_1 + (1 - p) P_0$ of two probability measures with $p \in [0, 1]$ is a
probability measure. -/
theorem isProbabilityMeasure_bernoulliMix {α : Type*} [MeasurableSpace α]
    (P₀ P₁ : Measure α) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal p • P₁ + ENNReal.ofReal (1 - p) • P₀) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

private lemma measureReal_bernoulliMix {α : Type*} [MeasurableSpace α]
    (P₀ P₁ : Measure α) [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (E : Set α) :
    (ENNReal.ofReal p • P₁ + ENNReal.ofReal (1 - p) • P₀).real E =
      p * P₁.real E + (1 - p) * P₀.real E := by
  have h1 : ENNReal.ofReal p * P₁ E ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₁ E)
  have h0 : ENNReal.ofReal (1 - p) * P₀ E ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₀ E)
  rw [measureReal_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_add h1 h0, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    measureReal_def, measureReal_def]

/-- **Bernoulli-gated channel mixture lemma**: if two channels transmit identically ($P_0 = Q_0$)
when a link is inactive (probability $1 - p$) and satisfy $P_1 \approx_{\varepsilon, \delta} Q_1$
($\varepsilon \ge 0$) when active (probability $p \in [0, 1]$), then their Bernoulli mixtures
satisfy $(\varepsilon, p \delta)$-approximate indistinguishability. -/
theorem isApproxIndistinguishable_bernoulliMix {α : Type*} [MeasurableSpace α]
    {P₀ P₁ Q₀ Q₁ : Measure α}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    (h0 : P₀ = Q₀) {p ε δ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (h1 : IsApproxIndistinguishable ε δ P₁ Q₁) :
    IsApproxIndistinguishable ε (p * δ)
      (ENNReal.ofReal p • P₁ + ENNReal.ofReal (1 - p) • P₀)
      (ENNReal.ofReal p • Q₁ + ENNReal.ofReal (1 - p) • Q₀) := by
  have _ : IsProbabilityMeasure (ENNReal.ofReal p • P₁ + ENNReal.ofReal (1 - p) • P₀) :=
    isProbabilityMeasure_bernoulliMix P₀ P₁ hp hp1
  have _ : IsProbabilityMeasure (ENNReal.ofReal p • Q₁ + ENNReal.ofReal (1 - p) • Q₀) :=
    isProbabilityMeasure_bernoulliMix Q₀ Q₁ hp hp1
  have hone : ∀ A₀ A₁ B₀ B₁ : Measure α,
      [IsProbabilityMeasure A₀] → [IsProbabilityMeasure A₁] →
      [IsProbabilityMeasure B₀] → [IsProbabilityMeasure B₁] →
      A₀ = B₀ → IsApproxIndistinguishable ε δ A₁ B₁ →
      ∀ E : Set α, MeasurableSet E →
        (ENNReal.ofReal p • A₁ + ENNReal.ofReal (1 - p) • A₀).real E ≤
          Real.exp ε * (ENNReal.ofReal p • B₁ + ENNReal.ofReal (1 - p) • B₀).real E + p * δ := by
    intro A₀ A₁ B₀ B₁ _ _ _ _ hAB0 hAB1 E hE
    rw [measureReal_bernoulliMix A₀ A₁ hp hp1 E, measureReal_bernoulliMix B₀ B₁ hp hp1 E, hAB0]
    have hact : p * A₁.real E ≤ Real.exp ε * (p * B₁.real E) + p * δ := by
      have h := mul_le_mul_of_nonneg_left (hAB1.approxIndistinguishableReal hE).1 hp
      linarith
    have hinact : (1 - p) * B₀.real E ≤ Real.exp ε * ((1 - p) * B₀.real E) := by
      have hmul : 0 ≤ (1 - p) * B₀.real E := mul_nonneg (sub_nonneg.mpr hp1) measureReal_nonneg
      nlinarith [Real.one_le_exp hε]
    linarith
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE
  exact ⟨hone P₀ P₁ Q₀ Q₁ h0 h1 E hE, hone Q₀ Q₁ P₀ P₁ h0.symm h1.symm E hE⟩

end BernoulliMixture

/-! ### Lebesgue density and variance-shifted Gaussian indistinguishability -/

section VarianceShift

/-- Explicit Lebesgue density of `gaussianIso μ σ` on `EuclideanSpace ℝ (Fin d)` for $\sigma > 0$:
$\frac{d\mathcal{N}(\mu, \sigma^2 I_d)}{dx}(x) = (2\pi)^{-d/2} \sigma^{-d}
\exp\bigl(-\|x - \mu\|_2^2 / (2\sigma^2)\bigr)$. -/
theorem gaussianIso_eq_withDensity {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ) :
    gaussianIso μ σ =
      volume.withDensity fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * σ⁻¹ ^ d *
          Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))) := by
  let T : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    ((Homeomorph.smulOfNeZero σ hσ.ne').trans (Homeomorph.addLeft μ)).toMeasurableEquiv
  have hT_symm : ∀ x : EuclideanSpace ℝ (Fin d), T.symm x = σ⁻¹ • (-μ + x) := fun _ ↦ rfl
  have hvol_smul : (volume : Measure (EuclideanSpace ℝ (Fin d))).map (σ • ·) =
      ENNReal.ofReal (σ⁻¹ ^ d) • volume := by
    rw [Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin d))) hσ.ne',
      finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (pow_pos hσ d)), inv_pow]
  have hvol_T : (volume : Measure (EuclideanSpace ℝ (Fin d))).map T =
      ENNReal.ofReal (σ⁻¹ ^ d) • volume := by
    have hcomp : (⇑T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        (fun y ↦ μ + y) ∘ (σ • ·) := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add μ) (measurable_const_smul σ),
      hvol_smul, Measure.map_smul _ (measurable_const_add μ).aemeasurable,
      map_add_left_eq_self volume μ]
  have hgauss : gaussianIso μ σ = (stdGaussian (EuclideanSpace ℝ (Fin d))).map T := rfl
  have hmeas_dens : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-((Fintype.card (Fin d) : ℕ) : ℝ) / 2) *
        Real.exp (-‖T.symm y‖ ^ 2 / 2)) := by
    refine Measurable.ennreal_ofReal (measurable_const.mul (Real.measurable_exp.comp ?_))
    exact ((continuous_norm.measurable.comp T.symm.measurable).pow_const 2).neg.div_const 2
  rw [hgauss, TauCeti.Probability.stdGaussian_eq_withDensity, MeasurableEquiv.map_withDensity,
    hvol_T, withDensity_smul_measure, ← withDensity_smul _ hmeas_dens, Fintype.card_fin]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hσ.le) d)]
  congr 1
  have hnorm : -‖T.symm x‖ ^ 2 / 2 = -‖x - μ‖ ^ 2 / (2 * σ ^ 2) := by
    rw [hT_symm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ),
      show -μ + x = x - μ by abel, mul_pow, inv_pow]
    field_simp [hσ.ne']
  rw [hnorm]
  ring

/-- Density-ratio bound under variance inflation: for $0 < \sigma_1 \le \sigma_2$, every measurable
event $E \subseteq \mathbb{R}^d$ satisfies
$\mathcal{N}(\mu, \sigma_1^2 I_d)(E) \le (\sigma_2 / \sigma_1)^d \,
\mathcal{N}(\mu, \sigma_2^2 I_d)(E)$. -/
theorem measureReal_gaussianIso_le_pow_mul_of_le {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    (gaussianIso μ σ₁).real E ≤ (σ₂ / σ₁) ^ d * (gaussianIso μ σ₂).real E := by
  have hσ₂ : 0 < σ₂ := lt_of_lt_of_le hσ₁ hσ
  have hratio_nn : 0 ≤ (σ₂ / σ₁) ^ d := by positivity
  rw [measureReal_def, measureReal_def, gaussianIso_eq_withDensity μ hσ₁,
    gaussianIso_eq_withDensity μ hσ₂, withDensity_apply _ hE, withDensity_apply _ hE]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * σ₁⁻¹ ^ d *
        Real.exp (-‖x - μ‖ ^ 2 / (2 * σ₁ ^ 2))) ≤
      ENNReal.ofReal ((σ₂ / σ₁) ^ d) *
        ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * σ₂⁻¹ ^ d *
          Real.exp (-‖x - μ‖ ^ 2 / (2 * σ₂ ^ 2))) := by
    intro x
    rw [← ENNReal.ofReal_mul hratio_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : (σ₂ / σ₁) ^ d * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * σ₂⁻¹ ^ d) =
        (2 * Real.pi) ^ (-(d : ℝ) / 2) * σ₁⁻¹ ^ d := by
      have hdiv : (σ₂ / σ₁) ^ d * σ₂⁻¹ ^ d = σ₁⁻¹ ^ d := by
        rw [← mul_pow]
        congr 1
        field_simp [hσ₁.ne', hσ₂.ne']
      calc
        (σ₂ / σ₁) ^ d * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * σ₂⁻¹ ^ d)
            = (2 * Real.pi) ^ (-(d : ℝ) / 2) * ((σ₂ / σ₁) ^ d * σ₂⁻¹ ^ d) := by ring
        _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * σ₁⁻¹ ^ d := by rw [hdiv]
    have hexp_arg : -‖x - μ‖ ^ 2 / (2 * σ₁ ^ 2) ≤ -‖x - μ‖ ^ 2 / (2 * σ₂ ^ 2) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
    have hexp : Real.exp (-‖x - μ‖ ^ 2 / (2 * σ₁ ^ 2)) ≤
        Real.exp (-‖x - μ‖ ^ 2 / (2 * σ₂ ^ 2)) := Real.exp_le_exp.mpr hexp_arg
    calc
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * σ₁⁻¹ ^ d * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ₁ ^ 2))
          ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * σ₁⁻¹ ^ d *
              Real.exp (-‖x - μ‖ ^ 2 / (2 * σ₂ ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (σ₂ / σ₁) ^ d * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * σ₂⁻¹ ^ d *
            Real.exp (-‖x - μ‖ ^ 2 / (2 * σ₂ ^ 2))) := by
            rw [← mul_assoc, hpow]
  have hlint := setLIntegral_mono' (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    hE fun x _ ↦ hpt x
  have hmeas_rhs : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * σ₂⁻¹ ^ d *
        Real.exp (-‖x - μ‖ ^ 2 / (2 * σ₂ ^ 2))) := by
    refine Measurable.ennreal_ofReal (measurable_const.mul (Real.measurable_exp.comp ?_))
    have hnorm_m : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x + -μ‖ :=
      continuous_norm.measurable.comp (measurable_id.add_const (-μ))
    simpa [sub_eq_add_neg] using (hnorm_m.pow_const 2).neg.div_const (2 * σ₂ ^ 2)
  rw [lintegral_const_mul _ hmeas_rhs] at hlint
  have htop : ENNReal.ofReal ((σ₂ / σ₁) ^ d) *
      ∫⁻ x in E, ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * σ₂⁻¹ ^ d *
        Real.exp (-‖x - μ‖ ^ 2 / (2 * σ₂ ^ 2))) ∂volume ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [← withDensity_apply _ hE, ← gaussianIso_eq_withDensity μ hσ₂]
    exact measure_ne_top _ E
  have htoReal := ENNReal.toReal_mono htop hlint
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hratio_nn] at htoReal

private lemma varShift_quad_nonpos {s a z ε₀ : ℝ} (hs_nn : 0 ≤ s) (hs_le : s ≤ 1)
    (ha_gt : 5 / 4 < a) (ha2_sub : a ^ 2 - 2 * ε₀ ≤ 14 / 25) (hz_le : z ≤ -3 / 4) :
    -(1 - s ^ 2) * z ^ 2 + 2 * a * s * z + (a ^ 2 - 2 * ε₀) ≤ 0 := by
  have h1m : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hz_sq : (9 / 16 : ℝ) ≤ z ^ 2 := by nlinarith
  have hterm1 : -(1 - s ^ 2) * z ^ 2 ≤ -(1 - s ^ 2) * (9 / 16) := by
    nlinarith
  have hterm2 : 2 * a * s * z ≤ 2 * a * s * (-3 / 4) := by
    have h2as : 0 ≤ 2 * a * s := by positivity
    exact mul_le_mul_of_nonneg_left hz_le h2as
  have hterm3 : (9 / 16 : ℝ) * s ^ 2 - (3 / 2) * a * s ≤ 0 := by
    have hlin : (9 / 16 : ℝ) * s - (3 / 2) * a ≤ 0 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlin hs_nn
    linarith
  linarith

private lemma varShift_exp_le_of_le_threshold {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ₁ μ₂ x : E} {σ₁ σ₂ ε₀ a τ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂) (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1)
    (ha_eq : a = ‖μ₁ - μ₂‖ / σ₂) (ha_ub : a ≤ 8 / 5 * ε₀)
    (hτ : τ = if 0 ≤ ε₀ * σ₂ ^ 2 - ‖μ₁ - μ₂‖ ^ 2 / 2
      then (ε₀ * σ₂ ^ 2 - ‖μ₁ - μ₂‖ ^ 2 / 2) / (σ₁ * ‖μ₁ - μ₂‖) else -3 / 4)
    (hu_pos : 0 < ‖μ₁ - μ₂‖) (hxA : ⟪x - μ₁, μ₁ - μ₂⟫ ≤ σ₁ * ‖μ₁ - μ₂‖ * τ) :
    -‖x - μ₁‖ ^ 2 / (2 * σ₁ ^ 2) ≤ ε₀ + (-‖x - μ₂‖ ^ 2 / (2 * σ₂ ^ 2)) := by
  have hσ₂ : 0 < σ₂ := lt_of_lt_of_le hσ₁ hσ
  set t₀ : ℝ := ε₀ * σ₂ ^ 2 - ‖μ₁ - μ₂‖ ^ 2 / 2
  have hnorm_diff : ‖x - μ₂‖ ^ 2 - ‖x - μ₁‖ ^ 2 = 2 * ⟪x - μ₁, μ₁ - μ₂⟫ + ‖μ₁ - μ₂‖ ^ 2 := by
    have hsub : x - μ₂ = (x - μ₁) + (μ₁ - μ₂) := by abel
    rw [hsub, norm_add_sq_real]
    ring
  by_cases ht₀_nn : 0 ≤ t₀
  · have hτ_eq : τ = t₀ / (σ₁ * ‖μ₁ - μ₂‖) := by
      rw [hτ]
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ht₀_nn)
    have hx_t₀ : ⟪x - μ₁, μ₁ - μ₂⟫ ≤ t₀ := by
      rw [hτ_eq, mul_div_cancel₀ _ (mul_pos hσ₁ hu_pos).ne'] at hxA
      exact hxA
    have h1 : -‖x - μ₁‖ ^ 2 / (2 * σ₁ ^ 2) ≤ -‖x - μ₁‖ ^ 2 / (2 * σ₂ ^ 2) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
    have h2 : -‖x - μ₁‖ ^ 2 / (2 * σ₂ ^ 2) ≤ ε₀ + (-‖x - μ₂‖ ^ 2 / (2 * σ₂ ^ 2)) := by
      rw [← sub_le_iff_le_add']
      have hnum : ‖x - μ₂‖ ^ 2 - ‖x - μ₁‖ ^ 2 ≤ 2 * σ₂ ^ 2 * ε₀ := by
        rw [hnorm_diff]
        dsimp only [t₀] at hx_t₀
        linarith
      have hdiv : (‖x - μ₂‖ ^ 2 - ‖x - μ₁‖ ^ 2) / (2 * σ₂ ^ 2) ≤ ε₀ := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith [show (-‖x - μ₁‖ ^ 2 / (2 * σ₂ ^ 2)) - (-‖x - μ₂‖ ^ 2 / (2 * σ₂ ^ 2)) =
        (‖x - μ₂‖ ^ 2 - ‖x - μ₁‖ ^ 2) / (2 * σ₂ ^ 2) by ring]
    exact h1.trans h2
  · have hτ_eq : τ = -3 / 4 := by
      rw [hτ]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (ht₀_nn h)
    push Not at ht₀_nn
    rw [hτ_eq] at hxA
    set z : ℝ := ⟪x - μ₁, μ₁ - μ₂⟫ / (σ₁ * ‖μ₁ - μ₂‖)
    have hz_le : z ≤ -3 / 4 := by
      dsimp only [z]
      rw [div_le_iff₀ (mul_pos hσ₁ hu_pos)]
      linarith
    have hcs : (⟪x - μ₁, μ₁ - μ₂⟫) ^ 2 ≤ ‖x - μ₁‖ ^ 2 * ‖μ₁ - μ₂‖ ^ 2 := by
      have h := abs_real_inner_le_norm (x - μ₁) (μ₁ - μ₂)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs, mul_pow] at h2
    have hnorm_lb : z ^ 2 * σ₁ ^ 2 ≤ ‖x - μ₁‖ ^ 2 := by
      dsimp only [z]
      rw [div_pow, mul_pow]
      have h1 : ⟪x - μ₁, μ₁ - μ₂⟫ ^ 2 / (σ₁ ^ 2 * ‖μ₁ - μ₂‖ ^ 2) * σ₁ ^ 2 =
          ⟪x - μ₁, μ₁ - μ₂⟫ ^ 2 / ‖μ₁ - μ₂‖ ^ 2 := by
        field_simp [hσ₁.ne', hu_pos.ne']
      rw [h1, div_le_iff₀ (pow_pos hu_pos 2)]
      exact hcs
    set s : ℝ := σ₁ / σ₂
    have hs_nn : 0 ≤ s := (div_pos hσ₁ hσ₂).le
    have hs_le : s ≤ 1 := (div_le_one hσ₂).mpr hσ
    have ha_pos : 0 < a := by rw [ha_eq]; exact div_pos hu_pos hσ₂
    have ha_sq_gt : 2 * ε₀ < a ^ 2 := by
      rw [ha_eq, div_pow, lt_div_iff₀ (pow_pos hσ₂ 2)]
      dsimp only [t₀] at ht₀_nn
      linarith
    have hε_lb : 25 / 32 < ε₀ := by
      have h1 : a ^ 2 ≤ (64 / 25) * ε₀ ^ 2 :=
        (pow_le_pow_left₀ ha_pos.le ha_ub 2).trans_eq (by ring)
      nlinarith
    have ha_gt : 5 / 4 < a :=
      lt_of_pow_lt_pow_left₀ 2 ha_pos.le (by nlinarith)
    have ha2_sub : a ^ 2 - 2 * ε₀ ≤ 14 / 25 := by
      have h1 : a ^ 2 ≤ (64 / 25) * ε₀ ^ 2 :=
        (pow_le_pow_left₀ ha_pos.le ha_ub 2).trans_eq (by ring)
      nlinarith
    have hquad_neg := varShift_quad_nonpos hs_nn hs_le ha_gt ha2_sub hz_le
    have hinv_diff : 0 ≤ 1 / (2 * σ₁ ^ 2) - 1 / (2 * σ₂ ^ 2) := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hfirst_nn :
        0 ≤ (‖x - μ₁‖ ^ 2 - z ^ 2 * σ₁ ^ 2) * (1 / (2 * σ₁ ^ 2) - 1 / (2 * σ₂ ^ 2)) :=
      mul_nonneg (sub_nonneg.mpr hnorm_lb) hinv_diff
    have hexp_diff :
        ε₀ + -‖x - μ₂‖ ^ 2 / (2 * σ₂ ^ 2) - (-‖x - μ₁‖ ^ 2 / (2 * σ₁ ^ 2)) =
          (‖x - μ₁‖ ^ 2 - z ^ 2 * σ₁ ^ 2) * (1 / (2 * σ₁ ^ 2) - 1 / (2 * σ₂ ^ 2)) -
            (-(1 - s ^ 2) * z ^ 2 + 2 * a * s * z + (a ^ 2 - 2 * ε₀)) / 2 := by
      have hmx2 : ‖x - μ₂‖ ^ 2 = ‖x - μ₁‖ ^ 2 + 2 * ⟪x - μ₁, μ₁ - μ₂⟫ + ‖μ₁ - μ₂‖ ^ 2 := by
        linarith [hnorm_diff]
      have hinner_z : ⟪x - μ₁, μ₁ - μ₂⟫ = z * σ₁ * ‖μ₁ - μ₂‖ := by
        dsimp only [z]
        field_simp [hσ₁.ne', hu_pos.ne']
      have hu_eq : ‖μ₁ - μ₂‖ = a * σ₂ := by
        rw [ha_eq]
        field_simp [hσ₂.ne']
      rw [hmx2, hinner_z, hu_eq]
      dsimp only [s]
      field_simp [hσ₁.ne', hσ₂.ne']
      ring
    linarith

private lemma gaussianQ_neg_three_fourths_le :
    ProbabilityTheory.gaussianQ (-3 / 4) ≤ 7 / 8 := by
  rw [ProbabilityTheory.gaussianQ_eq_half_sub_intervalIntegral, intervalIntegral.integral_symm]
  have hint_le : ∫ v in (-3 / 4 : ℝ)..0, Real.exp (-v ^ 2 / 2) ≤ 3 / 4 := by
    have hcont : Continuous (fun v : ℝ ↦ Real.exp (-v ^ 2 / 2)) := by fun_prop
    have hle : ∫ v in (-3 / 4 : ℝ)..0, Real.exp (-v ^ 2 / 2) ≤
        ∫ _ in (-3 / 4 : ℝ)..0, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num)
        (hcont.intervalIntegrable (-3 / 4) 0) intervalIntegrable_const
        fun v _ ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg v])
    exact hle.trans_eq (by simp; norm_num)
  have hint_nn : 0 ≤ ∫ v in (-3 / 4 : ℝ)..0, Real.exp (-v ^ 2 / 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun v _ ↦ (Real.exp_pos _).le
  have hsqrt_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]
    have h4 : (2 : ℝ) ^ 2 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    linarith
  have hprod : (Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ v in (-3 / 4 : ℝ)..0, Real.exp (-v ^ 2 / 2) ≤ 3 / 8 := by
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ v in (-3 / 4 : ℝ)..0, Real.exp (-v ^ 2 / 2)
          ≤ (1 / 2) * (3 / 4) := mul_le_mul hsqrt_le hint_le hint_nn (by norm_num)
      _ = 3 / 8 := by norm_num
  linarith

/-- **Variance-shifted Gaussian indistinguishability bound**: when $0 < \sigma_1 \le \sigma_2$,
$\|\mu_1 - \mu_2\|_2 \le \Delta$ ($\Delta > 0$), $0 < \varepsilon_0 \le 1$, $\delta > 0$,
$\kappa > 0$ with $2 \ln(1.25 / \delta) \le \kappa^2$, and $\sigma_2 \ge \kappa \Delta /
\varepsilon_0$, every measurable event $E \subseteq \mathbb{R}^d$ satisfies
$\mathcal{N}(\mu_1, \sigma_1^2 I_d)(E) \le
\exp\bigl(\varepsilon_0 + d \ln(\sigma_2 / \sigma_1)\bigr) \mathcal{N}(\mu_2, \sigma_2^2 I_d)(E) +
\delta$. -/
theorem measureReal_gaussianIso_varShift_le {d : ℕ}
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin d)} {σ₁ σ₂ Δ ε₀ δ κ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂) (hμ : ‖μ₁ - μ₂‖ ≤ Δ) (hΔ : 0 < Δ)
    (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ)
    (hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2) (hσ₂ : κ * Δ / ε₀ ≤ σ₂)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    (gaussianIso μ₁ σ₁).real E ≤
      Real.exp (ε₀ + (d : ℝ) * Real.log (σ₂ / σ₁)) * (gaussianIso μ₂ σ₂).real E + δ := by
  have hκΔ_pos : 0 < κ * Δ := mul_pos hκ hΔ
  have hσ₂_pos : 0 < σ₂ := (div_pos hκΔ_pos hε₀).trans_le hσ₂
  have hratio_pos : 0 < σ₂ / σ₁ := div_pos hσ₂_pos hσ₁
  have hexp_pow : (σ₂ / σ₁) ^ d = Real.exp ((d : ℝ) * Real.log (σ₂ / σ₁)) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hratio_pos, Real.rpow_natCast]
  by_cases hδ1 : 1 ≤ δ
  · have hm1 : (gaussianIso μ₁ σ₁).real E ≤ 1 :=
      (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
    have hm2 : 0 ≤ Real.exp (ε₀ + (d : ℝ) * Real.log (σ₂ / σ₁)) * (gaussianIso μ₂ σ₂).real E :=
      mul_nonneg (Real.exp_pos _).le measureReal_nonneg
    linarith
  · push Not at hδ1
    by_cases hEq : μ₁ = μ₂
    · subst hEq
      have h1 := measureReal_gaussianIso_le_pow_mul_of_le μ₁ hσ₁ hσ hE
      have hexp0 : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀.le
      calc
        (gaussianIso μ₁ σ₁).real E
            ≤ (σ₂ / σ₁) ^ d * (gaussianIso μ₁ σ₂).real E := h1
        _ ≤ (Real.exp ε₀ * (σ₂ / σ₁) ^ d) * (gaussianIso μ₁ σ₂).real E + δ := by
              have hnn : 0 ≤ (σ₂ / σ₁) ^ d * (gaussianIso μ₁ σ₂).real E :=
                mul_nonneg (pow_nonneg hratio_pos.le d) measureReal_nonneg
              nlinarith
        _ = Real.exp (ε₀ + (d : ℝ) * Real.log (σ₂ / σ₁)) * (gaussianIso μ₁ σ₂).real E + δ := by
              rw [hexp_pow, ← Real.exp_add]
    · cases d with
      | zero =>
        exact False.elim (hEq (Subsingleton.elim μ₁ μ₂))
      | succ k =>
        set u : EuclideanSpace ℝ (Fin (k + 1)) := μ₁ - μ₂
        have hu_ne : u ≠ 0 := sub_ne_zero.mpr hEq
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
        let e₀ : EuclideanSpace ℝ (Fin (k + 1)) :=
          EuclideanSpace.single (0 : Fin (k + 1)) ‖u‖
        have he₀_norm : ‖e₀‖ = ‖u‖ := by simp [e₀, PiLp.norm_single]
        let U : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
          householderEquiv u e₀
        have hUu : U u = e₀ := householderEquiv_apply_self he₀_norm.symm
        let proj0 : EuclideanSpace ℝ (Fin (k + 1)) → ℝ := fun z ↦ z 0
        have hproj0_meas : Measurable proj0 :=
          (measurable_pi_apply (0 : Fin (k + 1))).comp
            (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm.measurable
        have hproj0_std :
            (stdGaussian (EuclideanSpace ℝ (Fin (k + 1)))).map proj0 = gaussianReal 0 1 := by
          have htoLp : Measurable (WithLp.toLp 2 : (Fin (k + 1) → ℝ) →
              EuclideanSpace ℝ (Fin (k + 1))) :=
            (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).measurable
          rw [← ProbabilityTheory.map_pi_eq_stdGaussian, Measure.map_map hproj0_meas htoLp]
          exact (measurePreserving_eval
            (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) 0).map_eq
        let t₀ : ℝ := ε₀ * σ₂ ^ 2 - ‖u‖ ^ 2 / 2
        let thr₀ : ℝ := t₀ / (σ₁ * ‖u‖)
        let τ : ℝ := if 0 ≤ t₀ then thr₀ else -3 / 4
        let A : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
          {x : EuclideanSpace ℝ (Fin (k + 1)) | ⟪x - μ₁, u⟫ ≤ σ₁ * ‖u‖ * τ}
        have hA_meas : MeasurableSet A := by
          have hcont : Continuous fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ ⟪x - μ₁, u⟫ :=
            (continuous_id.sub continuous_const).inner continuous_const
          exact measurableSet_le hcont.measurable measurable_const
        let E₁ : Set (EuclideanSpace ℝ (Fin (k + 1))) := E ∩ A
        let E₂ : Set (EuclideanSpace ℝ (Fin (k + 1))) := E ∩ Aᶜ
        have hE₁ : MeasurableSet E₁ := hE.inter hA_meas
        have hE₂ : MeasurableSet E₂ := hE.inter hA_meas.compl
        have hdisj : Disjoint E₁ E₂ :=
          Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 hx₁.2
        have hsplit : (gaussianIso μ₁ σ₁).real E =
            (gaussianIso μ₁ σ₁).real E₁ + (gaussianIso μ₁ σ₁).real E₂ := by
          have hcov : E = E₁ ∪ E₂ := (Set.inter_union_compl E A).symm
          rw [hcov, measureReal_union hdisj hE₂]
        let a : ℝ := ‖u‖ / σ₂
        have ha_pos : 0 < a := div_pos hu_pos hσ₂_pos
        have ha_le : a ≤ ε₀ / κ := by
          rw [div_le_div_iff₀ hσ₂_pos hκ]
          have h1 : κ * Δ ≤ ε₀ * σ₂ := by
            have := (div_le_iff₀ hε₀).mp hσ₂
            linarith
          have h2 : ‖u‖ * κ ≤ Δ * κ := mul_le_mul_of_nonneg_right hμ hκ.le
          linarith
        have hκ2_gt : 2 / 5 < κ ^ 2 := by
          have h54 : (5 / 4 : ℝ) < 1.25 / δ := (lt_div_iff₀ hδ).mpr (by linarith)
          have hlog54 : (1 / 5 : ℝ) ≤ Real.log (5 / 4) := by
            have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
            linarith
          have hlog_lb : (1 / 5 : ℝ) < Real.log (1.25 / δ) :=
            hlog54.trans_lt (Real.log_lt_log (by norm_num) h54)
          linarith
        have hκ_gt : 5 / 8 < κ :=
          lt_of_pow_lt_pow_left₀ 2 hκ.le (by norm_num; linarith)
        have ha_ub : a ≤ 8 / 5 * ε₀ := by
          have h1 : ε₀ / κ ≤ ε₀ / (5 / 8) :=
            div_le_div_of_nonneg_left hε₀.le (by norm_num) hκ_gt.le
          exact ha_le.trans (h1.trans_eq (by ring))
        have hbound₁ : (gaussianIso μ₁ σ₁).real E₁ ≤
            Real.exp (ε₀ + ((k + 1 : ℕ) : ℝ) * Real.log (σ₂ / σ₁)) *
              (gaussianIso μ₂ σ₂).real E := by
          have hE₁_ratio : (gaussianIso μ₁ σ₁).real E₁ ≤
              ((σ₂ / σ₁) ^ (k + 1) * Real.exp ε₀) * (gaussianIso μ₂ σ₂).real E₁ := by
            let c_scale : ℝ := (σ₂ / σ₁) ^ (k + 1) * Real.exp ε₀
            have hc_nn : 0 ≤ c_scale := by positivity
            rw [measureReal_def, measureReal_def, gaussianIso_eq_withDensity μ₁ hσ₁,
              gaussianIso_eq_withDensity μ₂ hσ₂_pos,
              withDensity_apply _ hE₁, withDensity_apply _ hE₁]
            have hpt : ∀ x ∈ E₁,
                ENNReal.ofReal ((2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2) * σ₁⁻¹ ^ (k + 1) *
                  Real.exp (-‖x - μ₁‖ ^ 2 / (2 * σ₁ ^ 2))) ≤
                ENNReal.ofReal c_scale *
                  ENNReal.ofReal ((2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2) * σ₂⁻¹ ^ (k + 1) *
                    Real.exp (-‖x - μ₂‖ ^ 2 / (2 * σ₂ ^ 2))) := by
              intro x hx
              rw [← ENNReal.ofReal_mul hc_nn]
              refine ENNReal.ofReal_le_ofReal ?_
              have hpow : (σ₂ / σ₁) ^ (k + 1) * σ₂⁻¹ ^ (k + 1) = σ₁⁻¹ ^ (k + 1) := by
                rw [← mul_pow]
                congr 1
                field_simp [hσ₁.ne', hσ₂_pos.ne']
              have hexp_le : -‖x - μ₁‖ ^ 2 / (2 * σ₁ ^ 2) ≤
                  ε₀ + (-‖x - μ₂‖ ^ 2 / (2 * σ₂ ^ 2)) :=
                varShift_exp_le_of_le_threshold hσ₁ hσ hε₀ hε₀1
                  rfl ha_ub rfl hu_pos hx.2
              calc
                (2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2) * σ₁⁻¹ ^ (k + 1) *
                    Real.exp (-‖x - μ₁‖ ^ 2 / (2 * σ₁ ^ 2))
                    ≤ (2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2) * σ₁⁻¹ ^ (k + 1) *
                        Real.exp (ε₀ + (-‖x - μ₂‖ ^ 2 / (2 * σ₂ ^ 2))) :=
                      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
                _ = c_scale * ((2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2) * σ₂⁻¹ ^ (k + 1) *
                      Real.exp (-‖x - μ₂‖ ^ 2 / (2 * σ₂ ^ 2))) := by
                      dsimp only [c_scale]
                      rw [Real.exp_add, ← hpow]
                      ring
            have hlint := setLIntegral_mono'
              (μ := (volume : Measure (EuclideanSpace ℝ (Fin (k + 1))))) hE₁ hpt
            have hmeas_rhs : Measurable fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦
                ENNReal.ofReal ((2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2) * σ₂⁻¹ ^ (k + 1) *
                  Real.exp (-‖x - μ₂‖ ^ 2 / (2 * σ₂ ^ 2))) := by
              refine Measurable.ennreal_ofReal (measurable_const.mul (Real.measurable_exp.comp ?_))
              have hnorm_m : Measurable fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ ‖x + -μ₂‖ :=
                continuous_norm.measurable.comp (measurable_id.add_const (-μ₂))
              simpa [sub_eq_add_neg] using (hnorm_m.pow_const 2).neg.div_const (2 * σ₂ ^ 2)
            rw [lintegral_const_mul _ hmeas_rhs] at hlint
            have htop : ENNReal.ofReal c_scale *
                ∫⁻ x in E₁, ENNReal.ofReal ((2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2) *
                  σ₂⁻¹ ^ (k + 1) * Real.exp (-‖x - μ₂‖ ^ 2 / (2 * σ₂ ^ 2))) ∂volume ≠ ⊤ := by
              refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
              rw [← withDensity_apply _ hE₁, ← gaussianIso_eq_withDensity μ₂ hσ₂_pos]
              exact measure_ne_top _ E₁
            have htoReal := ENNReal.toReal_mono htop hlint
            rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn] at htoReal
          have hmono_E : (gaussianIso μ₂ σ₂).real E₁ ≤ (gaussianIso μ₂ σ₂).real E :=
            measureReal_mono Set.inter_subset_left
          calc
            (gaussianIso μ₁ σ₁).real E₁
                ≤ ((σ₂ / σ₁) ^ (k + 1) * Real.exp ε₀) * (gaussianIso μ₂ σ₂).real E₁ := hE₁_ratio
            _ ≤ ((σ₂ / σ₁) ^ (k + 1) * Real.exp ε₀) * (gaussianIso μ₂ σ₂).real E := by gcongr
            _ = Real.exp (ε₀ + ((k + 1 : ℕ) : ℝ) * Real.log (σ₂ / σ₁)) *
                  (gaussianIso μ₂ σ₂).real E := by
                  rw [hexp_pow, ← Real.exp_add, add_comm]
        have hbound₂ : (gaussianIso μ₁ σ₁).real E₂ ≤ δ := by
          have hmono : (gaussianIso μ₁ σ₁).real E₂ ≤ (gaussianIso μ₁ σ₁).real Aᶜ :=
            measureReal_mono Set.inter_subset_right
          have hpre : (fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦ μ₁ + σ₁ • z) ⁻¹' Aᶜ =
              (proj0 ∘ ⇑U) ⁻¹' Set.Ioi τ := by
            ext z
            simp only [A, Set.mem_preimage, Set.mem_compl_iff, Set.mem_Ioi,
              Function.comp_apply]
            change ¬ ⟪μ₁ + σ₁ • z - μ₁, u⟫ ≤ σ₁ * ‖u‖ * τ ↔ τ < proj0 (U z)
            have hsub : μ₁ + σ₁ • z - μ₁ = σ₁ • z := add_sub_cancel_left μ₁ (σ₁ • z)
            have hinner_eq : ⟪z, u⟫ = ‖u‖ * proj0 (U z) := by
              have hiso : ⟪z, u⟫ = ⟪U z, U u⟫ := (U.inner_map_map z u).symm
              rw [hiso, hUu]
              simp [e₀, proj0, EuclideanSpace.inner_single_right, mul_comm]
            have hiff : ¬ ⟪μ₁ + σ₁ • z - μ₁, u⟫ ≤ σ₁ * ‖u‖ * τ ↔
                σ₁ * ‖u‖ * τ < σ₁ * (‖u‖ * proj0 (U z)) := by
              rw [hsub, real_inner_smul_left, hinner_eq, not_le]
            rw [hiff, ← mul_assoc]
            exact ⟨fun h ↦ lt_of_mul_lt_mul_left h (mul_pos hσ₁ hu_pos).le,
              fun h ↦ mul_lt_mul_of_pos_left h (mul_pos hσ₁ hu_pos)⟩
          have htail_eq : (gaussianIso μ₁ σ₁).real Aᶜ = ProbabilityTheory.gaussianQ τ := by
            rw [gaussianIso_apply, map_measureReal_apply (by fun_prop) hA_meas.compl, hpre,
              ← map_measureReal_apply (hproj0_meas.comp U.continuous.measurable)
                  measurableSet_Ioi,
              ← Measure.map_map hproj0_meas U.continuous.measurable,
              ProbabilityTheory.stdGaussian_map U, hproj0_std,
              ProbabilityTheory.gaussianQ_eq_measureReal_Ioi]
          by_cases ht₀_nn : 0 ≤ t₀
          · have hτ : τ = thr₀ := ite_eq_left_iff.mpr fun h ↦ False.elim (h ht₀_nn)
            have hthr_ge : ε₀ / a - a / 2 ≤ τ := by
              rw [hτ]
              have hnum_eq : ε₀ / a - a / 2 = t₀ / (σ₂ * ‖u‖) := by
                dsimp only [a, t₀]
                field_simp [hσ₂_pos.ne', hu_pos.ne']
              rw [hnum_eq]
              exact div_le_div_of_nonneg_left ht₀_nn (mul_pos hσ₁ hu_pos)
                (mul_le_mul_of_nonneg_right hσ hu_pos.le)
            have hq_mono : ProbabilityTheory.gaussianQ τ ≤
                ProbabilityTheory.gaussianQ (ε₀ / a - a / 2) :=
              ProbabilityTheory.antitone_gaussianQ hthr_ge
            have hq_le := gaussianQ_sub_le_of_kappa_sq hε₀1 hδ hδ1 hκ hκ2 ha_pos ha_le
            exact hmono.trans (htail_eq.trans_le (hq_mono.trans hq_le))
          · have hτ : τ = -3 / 4 := ite_eq_right_iff.mpr fun h ↦ False.elim (ht₀_nn h)
            push Not at ht₀_nn
            have hκ2_lt : κ ^ 2 < 1 / 2 := by
              by_contra hge
              push Not at hge
              have h1 : a ≤ 1 / κ := ha_le.trans (div_le_div_of_nonneg_right hε₀1 hκ.le)
              have h2 : a * κ ≤ 1 := (le_div_iff₀ hκ).mp h1
              have h3 : κ ≤ ε₀ / a := (le_div_iff₀ ha_pos).mpr
                (by have := (le_div_iff₀ hκ).mp ha_le; linarith)
              have h4 : 1 / 2 ≤ κ * (ε₀ / a) := by
                have hmul := mul_le_mul_of_nonneg_left h3 hκ.le
                linarith
              have h5 : a / 2 ≤ ε₀ / a := by
                have h6 : (a / 2) * κ ≤ 1 / 2 := by linarith
                exact le_of_mul_le_mul_right (by linarith [h6.trans h4]) hκ
              have hnum_eq : ε₀ / a - a / 2 = t₀ / (σ₂ * ‖u‖) := by
                dsimp only [a, t₀]
                field_simp [hσ₂_pos.ne', hu_pos.ne']
              have hneg : t₀ / (σ₂ * ‖u‖) < 0 := div_neg_of_neg_of_pos ht₀_nn (by positivity)
              linarith
            have hδ_gt : 15 / 16 < δ := by
              have hlog_lt : Real.log (1.25 / δ) < 1 / 4 := by linarith
              have hexp_lt : 1.25 / δ < Real.exp (1 / 4) := by
                rw [← Real.exp_log (div_pos (by norm_num) hδ)]
                exact Real.exp_lt_exp.mpr hlog_lt
              have h1 : 1.25 < Real.exp (1 / 4) * δ := (div_lt_iff₀ hδ).mp hexp_lt
              have h34 : 3 / 4 ≤ Real.exp (-1 / 4) := by
                linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
              have h2 := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-1 / 4 : ℝ))
              have hrhs : Real.exp (1 / 4) * δ * Real.exp (-1 / 4) = δ := by
                rw [mul_right_comm, ← Real.exp_add, show (1 / 4 : ℝ) + -1 / 4 = 0 by ring,
                  Real.exp_zero, one_mul]
              rw [hrhs] at h2
              have h3 : (15 : ℝ) / 16 ≤ 1.25 * Real.exp (-1 / 4) := by linarith
              exact h3.trans_lt h2
            rw [hτ] at htail_eq
            exact hmono.trans
              (htail_eq.trans_le (gaussianQ_neg_three_fourths_le.trans (by linarith)))
        linarith

end VarianceShift

end Papers.arxiv_2406_03766
