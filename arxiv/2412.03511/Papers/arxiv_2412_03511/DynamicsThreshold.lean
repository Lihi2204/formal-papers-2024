module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed El Alaoui, "Near-optimal shattering
   in the Ising pure p -spin and rarity of solutions returned by stable algorithms",
   arXiv:2412.03511, https://arxiv.org/abs/2412.03511, DOI:
   https://doi.org/10.1016/j.spa.2025.104792. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03511.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Hamiltonian Covariance and Ising Dynamical Threshold $\beta_d$

Formalization (under standard Lean axioms) of the exact two-point covariance identity
$\mathbb{E}[H_N(\sigma_1) H_N(\sigma_2)] = N \xi(\langle \sigma_1, \sigma_2 \rangle / N)$
(Section 1, line 138) and the replica-predicted Ising dynamical inverse-temperature threshold
$\beta_d$ (Eq. (1.2), `eq:betadyn`, lines 146–150) of Ahmed El Alaoui, *Near-optimal shattering
in the Ising pure $p$-spin and rarity of solutions returned by stable algorithms*
(`arXiv:2412.03511`).

## Main declarations

- `Papers.arxiv_2412_03511.integral_hamiltonian_mul_hamiltonian`:
  exact covariance $\mathbb{E}[H_N(\sigma_1) H_N(\sigma_2)] =
  N \xi(\langle \sigma_1, \sigma_2 \rangle / N)$ for every $N \in \mathbb{N}$ and every finite
  mixture $\gamma$.
- `Papers.arxiv_2412_03511.isingDynMap`, `Papers.arxiv_2412_03511.isingDynThreshold`:
  fixed-point map $q \mapsto \frac{\mathbb{E}[\cosh(\beta\sqrt{\xi'(q)}Z)
  \tanh^2(\beta\sqrt{\xi'(q)}Z)]}{\mathbb{E}[\cosh(\beta\sqrt{\xi'(q)}Z)]}$ and the
  replica-predicted dynamical inverse temperature $\beta_d$ (Eq. (1.2)).
- `Papers.arxiv_2412_03511.exists_isingDynMap_eq_half`,
  `Papers.arxiv_2412_03511.inv_sqrt_two_covDeriv_le_isingDynThreshold`,
  `Papers.arxiv_2412_03511.isingDynThreshold_nonneg`,
  `Papers.arxiv_2412_03511.isingDynThreshold_pos`:
  nonemptiness of the fixed-point set, lower bound $1/\sqrt{2\xi'(1)} \le \beta_d$, and strict
  positivity $0 < \beta_d$ for all nontrivial finite-degree mixtures.
- `Papers.arxiv_2412_03511.tendsto_isingDynThreshold_div_sqrt_purePSpin`:
  first-order large-$p$ asymptotic equivalence $\beta_d(p) / \sqrt{(2\log p)/p} \to 1$ as
  $p \to \infty$ for the pure $p$-spin model.

## Source correspondence

- `main.tex` (`arXiv:2412.03511`):
  - Section 1, line 138: `integral_hamiltonian_mul_hamiltonian`.
  - Section 1, Equation (1.2) (`eq:betadyn`), lines 146–150: `isingDynMap`,
    `isingDynThreshold`, `exists_isingDynMap_eq_half`, `inv_sqrt_two_covDeriv_le_isingDynThreshold`,
    `isingDynThreshold_pos`, `tendsto_isingDynThreshold_div_sqrt_purePSpin`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03511

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Exact two-point covariance $\mathbb{E}[H_N(\sigma_1) H_N(\sigma_2)]$ -/

private lemma hasLaw_inner_stdGaussian_dyn {N P : ℕ} (v : DisorderSpace N P) :
    HasLaw (fun G : DisorderSpace N P ↦ ⟪v, G⟫)
      (gaussianReal 0 (NNReal.mk (‖v‖ ^ 2) (sq_nonneg ‖v‖)))
      (stdGaussian (DisorderSpace N P)) := by
  let L : StrongDual ℝ (DisorderSpace N P) := innerSL ℝ v
  refine ⟨L.measurable.aemeasurable, ?_⟩
  change (stdGaussian (DisorderSpace N P)).map L = _
  rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian]
  congr 1; ext; simp [L, innerSL_apply_norm]

private lemma integrable_inner_sq_stdGaussian {N P : ℕ} (v : DisorderSpace N P) :
    Integrable (fun G : DisorderSpace N P ↦ ⟪v, G⟫ ^ 2) (stdGaussian (DisorderSpace N P)) :=
  (hasLaw_inner_stdGaussian_dyn v).integrable_comp (TauCeti.integrable_pow_gaussianReal 0 _ 2)

private lemma integral_inner_sq_stdGaussian {N P : ℕ} (v : DisorderSpace N P) :
    ∫ G : DisorderSpace N P, ⟪v, G⟫ ^ 2 ∂stdGaussian (DisorderSpace N P) = ‖v‖ ^ 2 := by
  have hlaw := hasLaw_inner_stdGaussian_dyn v
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2)
      ((stdGaussian (DisorderSpace N P)).map (fun G : DisorderSpace N P ↦ ⟪v, G⟫)) :=
    (continuous_pow 2).aestronglyMeasurable
  rw [← integral_map hlaw.aemeasurable hmeas, hlaw.map_eq,
    TauCeti.Probability.integral_sq_gaussianReal 0 _]
  simp

/-- Exact covariance identity $\mathbb{E}[H_N(\sigma_1) H_N(\sigma_2)] =
N \xi(\langle \sigma_1, \sigma_2 \rangle / N)$ for all $N \in \mathbb{N}$ and all finite-degree
mixtures $\gamma$. -/
theorem integral_hamiltonian_mul_hamiltonian {N P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    (σ₁ σ₂ : Fin N → Bool) :
    ∫ G : DisorderSpace N P, hamiltonian γ G σ₁ * hamiltonian γ G σ₂
        ∂stdGaussian (DisorderSpace N P) =
      (N : ℝ) * pSpinCovSeries γ (pSpinOverlap σ₁ σ₂) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : IsEmpty (DisorderIndex 0 P) := ⟨fun c ↦ Fin.elim0 (c.2 0)⟩
    have hzero : (fun G : DisorderSpace 0 P ↦
        hamiltonian γ G σ₁ * hamiltonian γ G σ₂) = 0 := by
      funext G
      have hG : G = 0 := Subsingleton.elim G 0
      simp [hG]
    simp [hzero]
  · set v₁ : DisorderSpace N P := spinFeature (P := P) γ σ₁
    set v₂ : DisorderSpace N P := spinFeature (P := P) γ σ₂
    have hpol : (fun G : DisorderSpace N P ↦ hamiltonian γ G σ₁ * hamiltonian γ G σ₂) =
        fun G ↦ (1 / 4 : ℝ) * (⟪v₁ + v₂, G⟫ ^ 2 - ⟪v₁ - v₂, G⟫ ^ 2) := by
      funext G
      simp_rw [hamiltonian_eq_inner_spinFeature, inner_add_left, inner_sub_left]
      change ⟪v₁, G⟫ * ⟪v₂, G⟫ = _
      ring
    rw [hpol, integral_const_mul,
      integral_sub (integrable_inner_sq_stdGaussian (v₁ + v₂))
        (integrable_inner_sq_stdGaussian (v₁ - v₂)),
      integral_inner_sq_stdGaussian (v₁ + v₂), integral_inner_sq_stdGaussian (v₁ - v₂),
      norm_add_sq_real, norm_sub_sq_real]
    have hinner : (1 / 4 : ℝ) * ((‖v₁‖ ^ 2 + 2 * ⟪v₁, v₂⟫ + ‖v₂‖ ^ 2) -
        (‖v₁‖ ^ 2 - 2 * ⟪v₁, v₂⟫ + ‖v₂‖ ^ 2)) = ⟪v₁, v₂⟫ := by ring
    rw [hinner]
    exact inner_spinFeature_eq hN hγ σ₁ σ₂

/-! ### Replica-predicted Ising dynamical threshold $\beta_d$ (Eq. (1.2)) -/

/-- Fixed-point map appearing in Eq. (1.2) (`eq:betadyn`) for the replica dynamical inverse
temperature $\beta_d$:
$$G_{\beta, \gamma}(q) = \frac{\mathbb{E}[\cosh(\beta \sqrt{\xi'(q)} Z)
\tanh^2(\beta \sqrt{\xi'(q)} Z)]}{\mathbb{E}[\cosh(\beta \sqrt{\xi'(q)} Z)]}.$$ -/
def isingDynMap (γ : ℕ → ℝ) (β q : ℝ) : ℝ :=
  (∫ z : ℝ, Real.cosh (β * Real.sqrt (pSpinCovDeriv γ q) * z) *
      (Real.tanh (β * Real.sqrt (pSpinCovDeriv γ q) * z)) ^ 2 ∂gaussianReal 0 1) /
    (∫ z : ℝ, Real.cosh (β * Real.sqrt (pSpinCovDeriv γ q) * z) ∂gaussianReal 0 1)

lemma isingDynMap_def (γ : ℕ → ℝ) (β q : ℝ) :
    isingDynMap γ β q =
      (∫ z : ℝ, Real.cosh (β * Real.sqrt (pSpinCovDeriv γ q) * z) *
          (Real.tanh (β * Real.sqrt (pSpinCovDeriv γ q) * z)) ^ 2 ∂gaussianReal 0 1) /
        (∫ z : ℝ, Real.cosh (β * Real.sqrt (pSpinCovDeriv γ q) * z) ∂gaussianReal 0 1) := by
  rfl

/-- Replica-predicted dynamical inverse temperature $\beta_d$ (Eq. (1.2), `eq:betadyn`):
$$\beta_d = \inf\left\{\beta > 0 : \exists \, q \in (0, 1] \text{ s.t. }
q = G_{\beta, \gamma}(q)\right\}.$$ -/
def isingDynThreshold (γ : ℕ → ℝ) : ℝ :=
  sInf {β : ℝ | 0 < β ∧ ∃ q ∈ Ioc (0 : ℝ) 1, q = isingDynMap γ β q}

lemma isingDynThreshold_def (γ : ℕ → ℝ) :
    isingDynThreshold γ =
      sInf {β : ℝ | 0 < β ∧ ∃ q ∈ Ioc (0 : ℝ) 1, q = isingDynMap γ β q} := by
  rfl

private def coshTanhMomentRatio (a : ℝ) : ℝ :=
  (∫ z : ℝ, Real.cosh (a * z) * (Real.tanh (a * z)) ^ 2 ∂gaussianReal 0 1) /
    (∫ z : ℝ, Real.cosh (a * z) ∂gaussianReal 0 1)

private lemma isingDynMap_eq_coshTanhMomentRatio (γ : ℕ → ℝ) (β q : ℝ) :
    isingDynMap γ β q = coshTanhMomentRatio (β * Real.sqrt (pSpinCovDeriv γ q)) := rfl

private lemma integrable_cosh_mul_gaussianReal (a : ℝ) :
    Integrable (fun z : ℝ ↦ Real.cosh (a * z)) (gaussianReal 0 1) := by
  have heq : (fun z : ℝ ↦ Real.cosh (a * z)) =
      fun z ↦ (Real.exp (a * z) + Real.exp ((-a) * z)) / 2 := by
    ext z; rw [Real.cosh_eq, neg_mul]
  rw [heq]
  exact ((integrable_exp_mul_gaussianReal a).add
    (integrable_exp_mul_gaussianReal (-a))).div_const 2

private lemma integral_cosh_mul_gaussianReal (a : ℝ) :
    ∫ z : ℝ, Real.cosh (a * z) ∂gaussianReal 0 1 = Real.exp (a ^ 2 / 2) := by
  have heq : (fun z : ℝ ↦ Real.cosh (a * z)) =
      fun z ↦ (Real.exp (a * z) + Real.exp ((-a) * z)) / 2 := by
    ext z; rw [Real.cosh_eq, neg_mul]
  have hlaw : HasLaw (fun z : ℝ ↦ z) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hmgf (t : ℝ) : ∫ z : ℝ, Real.exp (t * z) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
    simpa [mgf] using mgf_gaussianReal hlaw t
  rw [heq, integral_div,
    integral_add (integrable_exp_mul_gaussianReal a) (integrable_exp_mul_gaussianReal (-a)),
    hmgf a, hmgf (-a), neg_sq]
  ring

private lemma integrable_inv_cosh_mul_gaussianReal (a : ℝ) :
    Integrable (fun z : ℝ ↦ (Real.cosh (a * z))⁻¹) (gaussianReal 0 1) := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
  · exact (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
      (fun z ↦ (Real.cosh_pos _).ne') |>.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos _).le)]
    exact inv_le_one_of_one_le₀ (Real.one_le_cosh _)

private lemma cosh_mul_tanh_sq_eq (x : ℝ) :
    Real.cosh x * (Real.tanh x) ^ 2 = Real.cosh x - (Real.cosh x)⁻¹ := by
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hsq : Real.tanh x ^ 2 = 1 - 1 / Real.cosh x ^ 2 := by
    linarith [Real.one_sub_tanh_sq x]
  rw [hsq]
  field_simp [hcosh]

private lemma coshTanhMomentRatio_eq_one_sub (a : ℝ) :
    coshTanhMomentRatio a =
      1 - Real.exp (-(a ^ 2 / 2)) *
        ∫ z : ℝ, (Real.cosh (a * z))⁻¹ ∂gaussianReal 0 1 := by
  rw [coshTanhMomentRatio, integral_cosh_mul_gaussianReal]
  have heq : (fun z : ℝ ↦ Real.cosh (a * z) * (Real.tanh (a * z)) ^ 2) =
      fun z ↦ Real.cosh (a * z) - (Real.cosh (a * z))⁻¹ := by
    ext z; exact cosh_mul_tanh_sq_eq (a * z)
  rw [heq, integral_sub (integrable_cosh_mul_gaussianReal a)
    (integrable_inv_cosh_mul_gaussianReal a), integral_cosh_mul_gaussianReal, sub_div,
    div_self (Real.exp_pos _).ne', div_eq_inv_mul, ← Real.exp_neg]

private lemma coshTanhMomentRatio_zero : coshTanhMomentRatio 0 = 0 := by
  simp [coshTanhMomentRatio]

private lemma coshTanhMomentRatio_nonneg (a : ℝ) : 0 ≤ coshTanhMomentRatio a := by
  rw [coshTanhMomentRatio]
  refine div_nonneg (integral_nonneg fun z ↦ mul_nonneg (Real.cosh_pos _).le (sq_nonneg _))
    (integral_nonneg fun z ↦ (Real.cosh_pos _).le)

private lemma continuous_coshTanhMomentRatio : Continuous coshTanhMomentRatio := by
  have heq : coshTanhMomentRatio = fun a : ℝ ↦
      1 - Real.exp (-(a ^ 2 / 2)) * ∫ z : ℝ, (Real.cosh (a * z))⁻¹ ∂gaussianReal 0 1 :=
    funext coshTanhMomentRatio_eq_one_sub
  rw [heq]
  refine continuous_const.sub ((Real.continuous_exp.comp (by fun_prop)).mul ?_)
  refine continuous_of_dominated
    (F := fun a z ↦ (Real.cosh (a * z))⁻¹)
    (bound := fun _ ↦ (1 : ℝ))
    (fun a ↦ ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
      (fun _ ↦ (Real.cosh_pos _).ne')).aestronglyMeasurable)
    (fun a ↦ ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos _).le)]
      exact inv_le_one_of_one_le₀ (Real.one_le_cosh _))
    (integrable_const (1 : ℝ))
    (ae_of_all _ fun z ↦
      ((Real.continuous_cosh.comp (continuous_id.mul continuous_const)).inv₀
        (fun _ ↦ (Real.cosh_pos _).ne')))

private lemma integral_inv_cosh_mul_ge (a : ℝ) :
    (2 / 3 : ℝ) * gaussianPDFReal 0 1 1 / max |a| 1 ≤
      ∫ z : ℝ, (Real.cosh (a * z))⁻¹ ∂gaussianReal 0 1 := by
  set M : ℝ := max |a| 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  set c : ℝ := M⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hMpos
  have hc_le1 : c ≤ 1 := inv_le_one_of_one_le₀ hM1
  have hcosh1 : Real.cosh 1 ≤ 3 := by
    rw [Real.cosh_eq]
    have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hind_le : ∀ z : ℝ,
      (Icc (-c) c).indicator (fun _ ↦ (1 / 3 : ℝ)) z ≤ (Real.cosh (a * z))⁻¹ := by
    intro z
    by_cases hz : z ∈ Icc (-c) c
    · rw [Set.indicator_of_mem hz]
      have hz_abs : |z| ≤ c := abs_le.mpr hz
      have haz_abs : |a * z| ≤ 1 := by
        calc |a * z| = |a| * |z| := abs_mul a z
          _ ≤ M * c := mul_le_mul (le_max_left _ _) hz_abs (abs_nonneg z) hMpos.le
          _ = 1 := mul_inv_cancel₀ hMpos.ne'
      have hcosh_le : Real.cosh (a * z) ≤ 3 :=
        (Real.cosh_le_cosh.mpr (by simpa [abs_one] using haz_abs)).trans hcosh1
      simpa only [one_div] using inv_anti₀ (Real.cosh_pos _) hcosh_le
    · rw [Set.indicator_of_notMem hz]
      exact inv_nonneg.mpr (Real.cosh_pos _).le
  have hprob_ge : 2 * c * gaussianPDFReal 0 1 1 ≤ (gaussianReal 0 1).real (Icc (-c) c) := by
    rw [Measure.real_def, gaussianReal_apply_eq_integral _ one_ne_zero]
    have hnn : 0 ≤ ∫ x in Icc (-c) c, gaussianPDFReal 0 1 x :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ gaussianPDFReal_nonneg _ _ _
    rw [ENNReal.toReal_ofReal hnn]
    have hdom : ∀ x ∈ Icc (-c) c, gaussianPDFReal 0 1 1 ≤ gaussianPDFReal 0 1 x := by
      intro x hx
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        TauCeti.Probability.gaussianPDFReal_zero_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hx_sq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      linarith
    have hint_full : Integrable (gaussianPDFReal 0 1) := by
      simpa [smul_eq_mul] using
        (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
          (μ := 0) (v := 1) one_ne_zero (g := fun _ ↦ (1 : ℝ))).mp (integrable_const 1)
    have hint_on : IntegrableOn (gaussianPDFReal 0 1) (Icc (-c) c) := hint_full.integrableOn
    have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hint_on measurableSet_Icc hdom
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)] at hmono
    refine hmono.trans_eq' ?_
    ring
  calc (2 / 3 : ℝ) * gaussianPDFReal 0 1 1 / M
      = (1 / 3 : ℝ) * (2 * c * gaussianPDFReal 0 1 1) := by dsimp [c]; ring
    _ ≤ (1 / 3 : ℝ) * (gaussianReal 0 1).real (Icc (-c) c) :=
        mul_le_mul_of_nonneg_left hprob_ge (by norm_num)
    _ = ∫ z : ℝ, (Icc (-c) c).indicator (fun _ ↦ (1 / 3 : ℝ)) z ∂gaussianReal 0 1 := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ z : ℝ, (Real.cosh (a * z))⁻¹ ∂gaussianReal 0 1 :=
        integral_mono ((integrable_const _).indicator measurableSet_Icc)
          (integrable_inv_cosh_mul_gaussianReal a) hind_le

private lemma coshTanhMomentRatio_lt_one (a : ℝ) : coshTanhMomentRatio a < 1 := by
  rw [coshTanhMomentRatio_eq_one_sub]
  have hpos1 : 0 < Real.exp (-(a ^ 2 / 2)) := Real.exp_pos _
  have hpdf_pos : 0 < gaussianPDFReal 0 1 1 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    positivity
  have hpos2 : 0 < ∫ z : ℝ, (Real.cosh (a * z))⁻¹ ∂gaussianReal 0 1 :=
    lt_of_lt_of_le (div_pos (mul_pos (by norm_num) hpdf_pos)
      (lt_of_lt_of_le zero_lt_one (le_max_right |a| 1))) (integral_inv_cosh_mul_ge a)
  linarith [mul_pos hpos1 hpos2]

private lemma one_sub_coshTanhMomentRatio_le (a : ℝ) :
    1 - coshTanhMomentRatio a ≤ Real.exp (-(a ^ 2 / 2)) := by
  rw [coshTanhMomentRatio_eq_one_sub]
  have hint_le : ∫ z : ℝ, (Real.cosh (a * z))⁻¹ ∂gaussianReal 0 1 ≤ 1 := by
    calc ∫ z : ℝ, (Real.cosh (a * z))⁻¹ ∂gaussianReal 0 1
        ≤ ∫ _z : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
          integral_mono (integrable_inv_cosh_mul_gaussianReal a) (integrable_const 1)
            (fun z ↦ inv_le_one_of_one_le₀ (Real.one_le_cosh _))
      _ = 1 := by simp
  nlinarith [Real.exp_pos (-(a ^ 2 / 2)), hint_le]

private lemma abs_tanh_le_abs (x : ℝ) : |Real.tanh x| ≤ |x| := by
  have hderiv : ∀ y ∈ segment ℝ 0 x, ‖(1 / Real.cosh y ^ 2 : ℝ)‖ ≤ 1 := fun y _ ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (one_le_pow₀ (Real.one_le_cosh y)) (sq_nonneg _)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ ↦ (Real.hasDerivAt_tanh y).hasDerivWithinAt) hderiv (convex_segment 0 x)
    (left_mem_segment ℝ 0 x) (right_mem_segment ℝ 0 x)
  simpa [Real.norm_eq_abs, Real.tanh_zero] using hmv

private lemma integral_sq_mul_exp_gaussianReal (t : ℝ) :
    ∫ z : ℝ, z ^ 2 * Real.exp (t * z) ∂gaussianReal 0 1 =
      Real.exp (t ^ 2 / 2) * (1 + t ^ 2) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpt : (fun z : ℝ ↦ gaussianPDFReal 0 1 z • (z ^ 2 * Real.exp (t * z))) =
      fun z ↦ Real.exp (t ^ 2 / 2) * (gaussianPDFReal t 1 z • (z ^ 2)) := by
    ext z
    simp only [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one, gaussianPDFReal_def]
    have hexp : Real.exp (-(z ^ 2 / 2)) * Real.exp (t * z) =
        Real.exp (t ^ 2 / 2) * Real.exp (-(z - t) ^ 2 / (2 * (1 : ℝ≥0))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; simp; ring
    have hmul : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) * (z ^ 2 * Real.exp (t * z)) =
        Real.exp (t ^ 2 / 2) * ((Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ *
          Real.exp (-(z - t) ^ 2 / (2 * (1 : ℝ≥0))) * z ^ 2) := by
      simp only [NNReal.coe_one, mul_one] at hexp ⊢
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) * (z ^ 2 * Real.exp (t * z))
          = (Real.sqrt (2 * Real.pi))⁻¹ * z ^ 2 *
              (Real.exp (-(z ^ 2 / 2)) * Real.exp (t * z)) := by ring
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * z ^ 2 *
              (Real.exp (t ^ 2 / 2) * Real.exp (-(z - t) ^ 2 / 2)) := by rw [hexp]
        _ = Real.exp (t ^ 2 / 2) * ((Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-(z - t) ^ 2 / 2) * z ^ 2) := by ring
    exact hmul
  rw [hpt, integral_const_mul, ← integral_gaussianReal_eq_integral_smul one_ne_zero,
    TauCeti.Probability.integral_sq_gaussianReal t 1]
  simp [add_comm]

private lemma integrable_sq_mul_exp_gaussianReal (t : ℝ) :
    Integrable (fun z : ℝ ↦ z ^ 2 * Real.exp (t * z)) (gaussianReal 0 1) := by
  have hint_g : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal t 1) :=
    TauCeti.integrable_pow_gaussianReal t 1 2
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    one_ne_zero] at hint_g
  have hpt : (fun z : ℝ ↦ gaussianPDFReal 0 1 z • (z ^ 2 * Real.exp (t * z))) =
      fun z ↦ Real.exp (t ^ 2 / 2) • (gaussianPDFReal t 1 z • (z ^ 2)) := by
    ext z
    simp only [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one, gaussianPDFReal_def]
    have hexp : Real.exp (-(z ^ 2 / 2)) * Real.exp (t * z) =
        Real.exp (t ^ 2 / 2) * Real.exp (-(z - t) ^ 2 / (2 * (1 : ℝ≥0))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; simp; ring
    simp only [NNReal.coe_one, mul_one] at hexp ⊢
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) * (z ^ 2 * Real.exp (t * z))
        = (Real.sqrt (2 * Real.pi))⁻¹ * z ^ 2 *
            (Real.exp (-(z ^ 2 / 2)) * Real.exp (t * z)) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * z ^ 2 *
            (Real.exp (t ^ 2 / 2) * Real.exp (-(z - t) ^ 2 / 2)) := by rw [hexp]
      _ = Real.exp (t ^ 2 / 2) * ((Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-(z - t) ^ 2 / 2) * z ^ 2) := by ring
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero,
    hpt]
  simpa [smul_eq_mul] using hint_g.const_mul (Real.exp (t ^ 2 / 2))

private lemma coshTanhMomentRatio_le_sq_one_add_sq (a : ℝ) :
    coshTanhMomentRatio a ≤ a ^ 2 * (1 + a ^ 2) := by
  rw [coshTanhMomentRatio, integral_cosh_mul_gaussianReal]
  have hint_num : Integrable (fun z : ℝ ↦ Real.cosh (a * z) * (Real.tanh (a * z)) ^ 2)
      (gaussianReal 0 1) := by
    have heq : (fun z : ℝ ↦ Real.cosh (a * z) * (Real.tanh (a * z)) ^ 2) =
        fun z ↦ Real.cosh (a * z) - (Real.cosh (a * z))⁻¹ := by
      ext z; exact cosh_mul_tanh_sq_eq (a * z)
    rw [heq]
    exact (integrable_cosh_mul_gaussianReal a).sub (integrable_inv_cosh_mul_gaussianReal a)
  have hint_rhs : Integrable (fun z : ℝ ↦ a ^ 2 * (z ^ 2 * Real.cosh (a * z)))
      (gaussianReal 0 1) := by
    have heq : (fun z : ℝ ↦ a ^ 2 * (z ^ 2 * Real.cosh (a * z))) =
        fun z ↦ (a ^ 2 / 2) * (z ^ 2 * Real.exp (a * z) + z ^ 2 * Real.exp ((-a) * z)) := by
      ext z; rw [Real.cosh_eq, neg_mul]; ring
    rw [heq]
    exact ((integrable_sq_mul_exp_gaussianReal a).add
      (integrable_sq_mul_exp_gaussianReal (-a))).const_mul _
  have hpt : ∀ z : ℝ, Real.cosh (a * z) * (Real.tanh (a * z)) ^ 2 ≤
      a ^ 2 * (z ^ 2 * Real.cosh (a * z)) := fun z ↦ by
    have hsq : Real.tanh (a * z) ^ 2 ≤ (a * z) ^ 2 := by
      rw [← sq_abs (Real.tanh (a * z)), ← sq_abs (a * z)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_tanh_le_abs (a * z)) 2
    calc Real.cosh (a * z) * Real.tanh (a * z) ^ 2
        ≤ Real.cosh (a * z) * (a * z) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (Real.cosh_pos _).le
      _ = a ^ 2 * (z ^ 2 * Real.cosh (a * z)) := by ring
  have hmono := integral_mono hint_num hint_rhs hpt
  have hrhs_val : ∫ z : ℝ, a ^ 2 * (z ^ 2 * Real.cosh (a * z)) ∂gaussianReal 0 1 =
      a ^ 2 * (1 + a ^ 2) * Real.exp (a ^ 2 / 2) := by
    have heq : (fun z : ℝ ↦ a ^ 2 * (z ^ 2 * Real.cosh (a * z))) =
        fun z ↦ (a ^ 2 / 2) * (z ^ 2 * Real.exp (a * z) + z ^ 2 * Real.exp ((-a) * z)) := by
      ext z; rw [Real.cosh_eq, neg_mul]; ring
    rw [heq, integral_const_mul,
      integral_add (integrable_sq_mul_exp_gaussianReal a)
        (integrable_sq_mul_exp_gaussianReal (-a)),
      integral_sq_mul_exp_gaussianReal a, integral_sq_mul_exp_gaussianReal (-a), neg_sq]
    ring
  rw [hrhs_val] at hmono
  exact (div_le_iff₀ (Real.exp_pos _)).mpr hmono

private lemma IsFiniteMixture.continuousOn_covDeriv {P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) : Continuous (pSpinCovDeriv γ) := by
  have heq : pSpinCovDeriv γ =
      fun s ↦ ∑ k ∈ Finset.range (P - 1), ((k + 2 : ℕ) : ℝ) * (γ (k + 2)) ^ 2 * s ^ (k + 1) :=
    funext hγ.covDeriv_eq_sum_range
  rw [heq]
  fun_prop

private lemma IsFiniteMixture.covDeriv_pos_of_pos {P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {q : ℝ} (hq : 0 < q) : 0 < pSpinCovDeriv γ q := by
  have h1 := hγ.covSeries_one_pos
  rw [hγ.covSeries_eq_sum_range 1] at h1
  have hex : ∃ k ∈ Finset.range (P - 1), 0 < (γ (k + 2)) ^ 2 * (1 : ℝ) ^ (k + 2) := by
    by_contra hall
    push Not at hall
    linarith [Finset.sum_nonpos hall]
  obtain ⟨k, hk, hk_pos⟩ := hex
  simp only [one_pow, mul_one] at hk_pos
  rw [hγ.covDeriv_eq_sum_range q]
  refine Finset.sum_pos' (fun m _ ↦ by positivity) ⟨k, hk, ?_⟩
  positivity

private lemma IsFiniteMixture.covDeriv_le_mul_covDeriv_one {P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    pSpinCovDeriv γ q ≤ q * pSpinCovDeriv γ 1 := by
  rw [hγ.covDeriv_eq_sum_range q, hγ.covDeriv_eq_sum_range 1, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [one_pow, mul_one]
  have hpow : q ^ (k + 1) ≤ q := by
    calc q ^ (k + 1) = q * q ^ k := pow_succ' q k
      _ ≤ q * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1) hq0
      _ = q := mul_one q
  calc ((k + 2 : ℕ) : ℝ) * (γ (k + 2)) ^ 2 * q ^ (k + 1)
      ≤ ((k + 2 : ℕ) : ℝ) * (γ (k + 2)) ^ 2 * q :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = q * (((k + 2 : ℕ) : ℝ) * (γ (k + 2)) ^ 2) := by ring

/-- For every nontrivial finite-degree mixture $\gamma$, there exists $\beta > 0$ solving the
Eq. (1.2) fixed-point equation at $q = 1/2$. -/
theorem exists_isingDynMap_eq_half {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) :
    ∃ β > 0, (1 / 2 : ℝ) = isingDynMap γ β (1 / 2) := by
  have hf2 : (1 / 2 : ℝ) ≤ coshTanhMomentRatio 2 := by
    have h1 := one_sub_coshTanhMomentRatio_le 2
    have hexp_ge : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
      have heq : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hexp_neg2 : Real.exp (-(2 ^ 2 / 2 : ℝ)) < 1 / 4 := by
      rw [show -(2 ^ 2 / 2 : ℝ) = -2 by norm_num, Real.exp_neg,
        inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)]
      linarith
    linarith
  have hivt : (1 / 2 : ℝ) ∈ Icc (coshTanhMomentRatio 0) (coshTanhMomentRatio 2) := by
    rw [coshTanhMomentRatio_zero]
    exact ⟨by norm_num, hf2⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2)
    continuous_coshTanhMomentRatio.continuousOn hivt
  have ht_pos : 0 < t := by
    by_contra hle
    have h0 : t = 0 := le_antisymm (le_of_not_gt hle) ht.1
    rw [h0, coshTanhMomentRatio_zero] at hft
    norm_num at hft
  have hξ' : 0 < pSpinCovDeriv γ (1 / 2) := hγ.covDeriv_pos_of_pos (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt (pSpinCovDeriv γ (1 / 2)) := Real.sqrt_pos.mpr hξ'
  refine ⟨t / Real.sqrt (pSpinCovDeriv γ (1 / 2)), div_pos ht_pos hsqrt_pos, ?_⟩
  rw [isingDynMap_eq_coshTanhMomentRatio, div_mul_cancel₀ _ hsqrt_pos.ne']
  exact hft.symm

/-- Lower bound $1 / \sqrt{2 \xi'(1)} \le \beta_d$ for the replica-predicted dynamical threshold of
any nontrivial finite-degree mixture $\gamma$. -/
theorem inv_sqrt_two_covDeriv_le_isingDynThreshold {P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) :
    1 / Real.sqrt (2 * pSpinCovDeriv γ 1) ≤ isingDynThreshold γ := by
  obtain ⟨β₀, hβ₀_pos, hβ₀_eq⟩ := exists_isingDynMap_eq_half hγ
  have hne : {β : ℝ | 0 < β ∧ ∃ q ∈ Ioc (0 : ℝ) 1, q = isingDynMap γ β q}.Nonempty :=
    ⟨β₀, hβ₀_pos, 1 / 2, ⟨by norm_num, by norm_num⟩, hβ₀_eq⟩
  rw [isingDynThreshold_def]
  refine le_csInf hne ?_
  rintro β ⟨hβ_pos, q, hq, hq_eq⟩
  by_contra hlt
  push Not at hlt
  set a : ℝ := β * Real.sqrt (pSpinCovDeriv γ q)
  have hξ'q_nn : 0 ≤ pSpinCovDeriv γ q := (hγ.covDeriv_pos_of_pos hq.1).le
  have hξ'1_pos : 0 < pSpinCovDeriv γ 1 := hγ.covDeriv_one_pos
  have hβ_sq : β ^ 2 * pSpinCovDeriv γ 1 < 1 / 2 := by
    have h1 : β ^ 2 < (1 / Real.sqrt (2 * pSpinCovDeriv γ 1)) ^ 2 :=
      pow_lt_pow_left₀ hlt hβ_pos.le (by norm_num)
    rw [div_pow, one_pow, Real.sq_sqrt (mul_nonneg zero_le_two hξ'1_pos.le)] at h1
    have hmul : β ^ 2 * (2 * pSpinCovDeriv γ 1) < 1 :=
      (lt_div_iff₀ (mul_pos zero_lt_two hξ'1_pos)).mp h1
    linarith
  have ha_sq : a ^ 2 ≤ q / 2 := by
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt hξ'q_nn]
    calc β ^ 2 * pSpinCovDeriv γ q
        ≤ β ^ 2 * (q * pSpinCovDeriv γ 1) :=
          mul_le_mul_of_nonneg_left (hγ.covDeriv_le_mul_covDeriv_one hq.1.le hq.2) (sq_nonneg β)
      _ = q * (β ^ 2 * pSpinCovDeriv γ 1) := by ring
      _ ≤ q * (1 / 2) := mul_le_mul_of_nonneg_left hβ_sq.le hq.1.le
      _ = q / 2 := by ring
  have ha_half : a ^ 2 ≤ 1 / 2 := ha_sq.trans (by linarith [hq.2])
  have hup := coshTanhMomentRatio_le_sq_one_add_sq a
  have hstrict : coshTanhMomentRatio a < q := by
    calc coshTanhMomentRatio a ≤ a ^ 2 * (1 + a ^ 2) := hup
      _ ≤ (q / 2) * (1 + 1 / 2) :=
          mul_le_mul ha_sq (by linarith [ha_half]) (by positivity) (by linarith [hq.1])
      _ = 3 / 4 * q := by ring
      _ < q := by linarith [hq.1]
  rw [← isingDynMap_eq_coshTanhMomentRatio] at hstrict
  linarith

theorem isingDynThreshold_nonneg {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) :
    0 ≤ isingDynThreshold γ :=
  (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (2 * pSpinCovDeriv γ 1)).trans
    (inv_sqrt_two_covDeriv_le_isingDynThreshold hγ)

theorem isingDynThreshold_pos {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) :
    0 < isingDynThreshold γ :=
  lt_of_lt_of_le (one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos zero_lt_two hγ.covDeriv_one_pos)))
    (inv_sqrt_two_covDeriv_le_isingDynThreshold hγ)

/-! ### Large-$p$ pure $p$-spin asymptotic $\beta_d(p) \sim \sqrt{(2\log p)/p}$ -/

private lemma eventually_isingDynThreshold_purePSpin_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop,
      isingDynThreshold (purePSpinWeights p) ≤
        (1 + ε) * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) := by
  set lam : ℝ := min (1 / 2 : ℝ) (ε / (2 * (1 + ε)))
  have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hε (by linarith))
  have hlam_le_half : lam ≤ 1 / 2 := min_le_left _ _
  have hlam_lt1 : lam < 1 := lt_of_le_of_lt hlam_le_half (by norm_num)
  have hlam_bound : (1 + ε) ^ 2 * (1 - lam) ≥ 1 + ε / 2 := by
    have hlam_le : lam ≤ ε / (2 * (1 + ε)) := min_le_right _ _
    have h1m : 1 - lam ≥ (2 + ε) / (2 * (1 + ε)) := by
      have : (2 + ε) / (2 * (1 + ε)) = 1 - ε / (2 * (1 + ε)) := by
        field_simp [(by linarith : (1 + ε) ≠ 0)]; ring
      linarith
    have hmul : (1 + ε) ^ 2 * (1 - lam) ≥ (1 + ε) ^ 2 * ((2 + ε) / (2 * (1 + ε))) :=
      mul_le_mul_of_nonneg_left h1m (sq_nonneg _)
    have heq : (1 + ε) ^ 2 * ((2 + ε) / (2 * (1 + ε))) = (1 + ε) * (2 + ε) / 2 := by
      field_simp [(by linarith : (1 + ε) ≠ 0)]
    have hge : (1 + ε) * (2 + ε) / 2 ≥ 1 + ε / 2 := by nlinarith
    linarith
  have hpow_lim : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (-(ε / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4,
    hpow_lim.eventually (gt_mem_nhds hlam_pos)] with p hp hpow_lt
  have hp2 : 2 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by positivity
  set γ := purePSpinWeights p
  have hγ : IsFiniteMixture p γ := isFiniteMixture_purePSpinWeights hp2
  set β : ℝ := (1 + ε) * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ))
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hβ_pos : 0 < β := by positivity
  set q₁ : ℝ := 1 - lam / (p : ℝ)
  have hq₁_pos : 0 < q₁ := by
    dsimp [q₁]
    have : lam / (p : ℝ) < 1 / 4 := by
      calc lam / (p : ℝ) ≤ (1 / 2 : ℝ) / 4 :=
            div_le_div₀ (by positivity) hlam_le_half (by norm_num) (by exact_mod_cast hp)
        _ < 1 / 4 := by norm_num
    linarith
  have hq₁_lt1 : q₁ < 1 := by
    dsimp [q₁]; linarith [div_pos hlam_pos hp_pos]
  have hbern : 1 - lam ≤ q₁ ^ (p - 1) := by
    have hneg : (-2 : ℝ) ≤ -(lam / (p : ℝ)) := by
      have : lam / (p : ℝ) ≤ 1 := by
        calc lam / (p : ℝ) ≤ (1 / 2 : ℝ) / 4 :=
              div_le_div₀ (by positivity) hlam_le_half (by norm_num) (by exact_mod_cast hp)
          _ ≤ 1 := by norm_num
      linarith
    have h1 := one_add_mul_le_pow hneg (p - 1)
    have hmul : ((p - 1 : ℕ) : ℝ) * (-(lam / (p : ℝ))) ≥ -lam := by
      have hp1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast Nat.sub_le p 1
      calc ((p - 1 : ℕ) : ℝ) * (-(lam / (p : ℝ)))
          = -(((p - 1 : ℕ) : ℝ) * (lam / (p : ℝ))) := by ring
        _ ≥ -((p : ℝ) * (lam / (p : ℝ))) := by
            gcongr
        _ = -lam := by field_simp [hp_pos.ne']
    have hq_rew : 1 + (-(lam / (p : ℝ))) = q₁ := by dsimp [q₁]; ring
    rw [hq_rew] at h1
    linarith
  have ha₁_sq : (β * Real.sqrt (pSpinCovDeriv γ q₁)) ^ 2 ≥ 2 * (1 + ε / 2) * Real.log (p : ℝ) := by
    have hξ' : pSpinCovDeriv γ q₁ = (p : ℝ) * q₁ ^ (p - 1) :=
      pSpinCovDeriv_purePSpinWeights hp2 q₁
    have hξ'_nn : 0 ≤ pSpinCovDeriv γ q₁ := by rw [hξ']; positivity
    rw [mul_pow, Real.sq_sqrt hξ'_nn, hξ']
    have hβ_sq : β ^ 2 = (1 + ε) ^ 2 * (2 * Real.log (p : ℝ) / (p : ℝ)) := by
      dsimp [β]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hβ_sq]
    have heq : (1 + ε) ^ 2 * (2 * Real.log (p : ℝ) / (p : ℝ)) * ((p : ℝ) * q₁ ^ (p - 1)) =
        2 * Real.log (p : ℝ) * ((1 + ε) ^ 2 * q₁ ^ (p - 1)) := by
      field_simp [hp_pos.ne']
    rw [heq]
    have hmul : (1 + ε) ^ 2 * (1 - lam) ≤ (1 + ε) ^ 2 * q₁ ^ (p - 1) :=
      mul_le_mul_of_nonneg_left hbern (sq_nonneg _)
    nlinarith [hlam_bound, hlogp_pos]
  have hexp_le : Real.exp (-((β * Real.sqrt (pSpinCovDeriv γ q₁)) ^ 2 / 2)) ≤
      (p : ℝ) ^ (-(1 + ε / 2)) := by
    have harg : -((β * Real.sqrt (pSpinCovDeriv γ q₁)) ^ 2 / 2) ≤
        -(1 + ε / 2) * Real.log (p : ℝ) := by
      linarith
    calc Real.exp (-((β * Real.sqrt (pSpinCovDeriv γ q₁)) ^ 2 / 2))
        ≤ Real.exp (-(1 + ε / 2) * Real.log (p : ℝ)) := Real.exp_le_exp.mpr harg
      _ = (p : ℝ) ^ (-(1 + ε / 2)) := by
          rw [Real.rpow_def_of_pos hp_pos, mul_comm]
  have hp_rpow_lt : (p : ℝ) ^ (-(1 + ε / 2)) < lam / (p : ℝ) := by
    have hrew : (p : ℝ) ^ (-(1 + ε / 2)) = (p : ℝ) ^ (-(ε / 2)) / (p : ℝ) := by
      rw [show -(1 + ε / 2 : ℝ) = -(ε / 2) + (-1 : ℝ) by ring, Real.rpow_add hp_pos,
        Real.rpow_neg_one, ← div_eq_mul_inv]
    rw [hrew]
    exact div_lt_div_of_pos_right hpow_lt hp_pos
  have hf_gt_q₁ : q₁ < isingDynMap γ β q₁ := by
    rw [isingDynMap_eq_coshTanhMomentRatio]
    have h1m := one_sub_coshTanhMomentRatio_le (β * Real.sqrt (pSpinCovDeriv γ q₁))
    have : 1 - coshTanhMomentRatio (β * Real.sqrt (pSpinCovDeriv γ q₁)) < 1 - q₁ := by
      dsimp [q₁]; linarith [hexp_le, hp_rpow_lt]
    linarith
  have hf_lt_1 : isingDynMap γ β 1 < 1 := by
    rw [isingDynMap_eq_coshTanhMomentRatio]
    exact coshTanhMomentRatio_lt_one _
  let g : ℝ → ℝ := fun q ↦ isingDynMap γ β q - q
  have hg_cont : Continuous g := by
    have heq : g = fun q ↦ coshTanhMomentRatio (β * Real.sqrt (pSpinCovDeriv γ q)) - q := rfl
    rw [heq]
    exact (continuous_coshTanhMomentRatio.comp
      (continuous_const.mul hγ.continuousOn_covDeriv.sqrt)).sub continuous_id
  have hmem0 : (0 : ℝ) ∈ Icc (g 1) (g q₁) := ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
  obtain ⟨q, hq, hgq⟩ := intermediate_value_Icc' hq₁_lt1.le hg_cont.continuousOn hmem0
  have hq_mem : q ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le hq₁_pos hq.1, hq.2⟩
  have hq_fix : q = isingDynMap γ β q := by dsimp [g] at hgq; linarith
  have hbdd : BddBelow {b : ℝ | 0 < b ∧ ∃ q ∈ Ioc (0 : ℝ) 1, q = isingDynMap γ b q} :=
    ⟨0, fun _ hb ↦ hb.1.le⟩
  exact csInf_le hbdd ⟨hβ_pos, q, hq_mem, hq_fix⟩

private lemma eventually_le_isingDynThreshold_purePSpin {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ p : ℕ in atTop,
      (1 - ε) * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ≤
        isingDynThreshold (purePSpinWeights p) := by
  have hpdf1_pos : 0 < gaussianPDFReal 0 1 1 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]; positivity
  set c_pdf : ℝ := (2 / 3 : ℝ) * gaussianPDFReal 0 1 1
  have hc_pdf_pos : 0 < c_pdf := by positivity
  have h1mε_lt1 : (1 - ε) ^ 2 < 1 := by nlinarith
  set δ : ℝ := 1 - (1 - ε) ^ 2
  have hδ_pos : 0 < δ := sub_pos.mpr h1mε_lt1
  have hlim1 : Tendsto (fun p : ℕ ↦ 8 * Real.log (p : ℝ) / (2 : ℝ) ^ p) atTop (𝓝 0) := by
    have hpow2 : ∀ p : ℕ, 4 ≤ p → (p : ℝ) ^ 2 ≤ (2 : ℝ) ^ p := by
      intro p hp
      induction p, hp using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hstep : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 := by
          have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
          push_cast; nlinarith
        calc ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 := hstep
          _ ≤ 2 * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_left ih zero_le_two
          _ = (2 : ℝ) ^ (k + 1) := by rw [pow_succ']
    have h8div : Tendsto (fun p : ℕ ↦ (8 : ℝ) / (p : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (8 : ℝ))).mul
        tendsto_inv_atTop_nhds_zero_nat
    refine squeeze_zero' (eventually_ge_atTop 1 |>.mono fun p hp ↦ by
      have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
      positivity) (eventually_ge_atTop 4 |>.mono fun p hp ↦ ?_) h8div
    have hp_pos : (0 : ℝ) < p := by positivity
    have hlog_le : Real.log (p : ℝ) ≤ (p : ℝ) := by linarith [Real.log_le_sub_one_of_pos hp_pos]
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    calc 8 * Real.log (p : ℝ) / (2 : ℝ) ^ p
        ≤ 8 * (p : ℝ) / (p : ℝ) ^ 2 :=
          div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos hp_pos) (hpow2 p hp)
      _ = 8 / (p : ℝ) := by field_simp [hp_pos.ne']
  have hlim2 :
      Tendsto (fun p : ℕ ↦ 2 * Real.log (p : ℝ) * Real.exp (-((Real.log (p : ℝ)) ^ 2 / 2)))
        atTop (𝓝 0) := by
    have hlog_ge4 : ∀ᶠ p : ℕ in atTop, 4 ≤ Real.log (p : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (4 : ℝ))
    have h2div : Tendsto (fun p : ℕ ↦ (2 : ℝ) / (p : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul
        tendsto_inv_atTop_nhds_zero_nat
    refine squeeze_zero' (eventually_ge_atTop 1 |>.mono fun p hp ↦ by
      have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
      positivity) ((eventually_ge_atTop 1).and hlog_ge4 |>.mono fun p ⟨hp1, hlg⟩ ↦ ?_) h2div
    have hp_pos : (0 : ℝ) < p := by positivity
    have hlog_le : Real.log (p : ℝ) ≤ (p : ℝ) := by linarith [Real.log_le_sub_one_of_pos hp_pos]
    have harg : -((Real.log (p : ℝ)) ^ 2 / 2) ≤ -2 * Real.log (p : ℝ) := by nlinarith
    have hexp_le : Real.exp (-((Real.log (p : ℝ)) ^ 2 / 2)) ≤ (p : ℝ)⁻¹ ^ 2 := by
      calc Real.exp (-((Real.log (p : ℝ)) ^ 2 / 2))
          ≤ Real.exp (-2 * Real.log (p : ℝ)) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (Real.log (p : ℝ)))⁻¹ ^ 2 := by
            rw [show (-2 : ℝ) * Real.log (p : ℝ) = -((2 : ℕ) * Real.log (p : ℝ)) by norm_num,
              Real.exp_neg, Real.exp_nat_mul, inv_pow]
        _ = (p : ℝ)⁻¹ ^ 2 := by rw [Real.exp_log hp_pos]
    calc 2 * Real.log (p : ℝ) * Real.exp (-((Real.log (p : ℝ)) ^ 2 / 2))
        ≤ 2 * (p : ℝ) * (p : ℝ)⁻¹ ^ 2 :=
          mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (by positivity)
      _ = 2 / (p : ℝ) := by field_simp [hp_pos.ne']
  have hlim3 :
      Tendsto (fun p : ℕ ↦ (Real.log (p : ℝ)) ^ 2 * (Real.sqrt (2 * Real.log (p : ℝ)) + 1) /
        (p : ℝ) ^ δ) atTop (𝓝 0) := by
    set C : ℝ := 2 * (8 / δ) ^ 3
    have hrpow_lim : Tendsto (fun p : ℕ ↦ C * (p : ℝ) ^ (-(5 * δ / 8))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul
        ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 5 * δ / 8)).comp
          tendsto_natCast_atTop_atTop)
    have hlog_ge2 : ∀ᶠ p : ℕ in atTop, 2 ≤ Real.log (p : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (2 : ℝ))
    refine squeeze_zero' (eventually_ge_atTop 1 |>.mono fun p hp ↦ by
      have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
      positivity) ((eventually_ge_atTop 1).and hlog_ge2 |>.mono fun p ⟨hp1, hlg2⟩ ↦ ?_) hrpow_lim
    have hp_pos : (0 : ℝ) < p := by positivity
    have hlog_rpow : Real.log (p : ℝ) ≤ (8 / δ) * (p : ℝ) ^ (δ / 8) := by
      have hx_pos : 0 < (p : ℝ) ^ (δ / 8) := Real.rpow_pos_of_pos hp_pos (δ / 8)
      have h1 : Real.log ((p : ℝ) ^ (δ / 8)) ≤ (p : ℝ) ^ (δ / 8) := by
        linarith [Real.log_le_sub_one_of_pos hx_pos]
      rw [Real.log_rpow hp_pos] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 / δ)
      refine hmul.trans_eq' ?_
      field_simp [hδ_pos.ne']
    have hsqrt_le : Real.sqrt (2 * Real.log (p : ℝ)) + 1 ≤ 2 * Real.log (p : ℝ) := by
      have hsq : Real.sqrt (2 * Real.log (p : ℝ)) ≤ Real.log (p : ℝ) := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      linarith
    have hcube_le : (Real.log (p : ℝ)) ^ 2 * (Real.sqrt (2 * Real.log (p : ℝ)) + 1) ≤
        C * (p : ℝ) ^ (3 * δ / 8) := by
      calc (Real.log (p : ℝ)) ^ 2 * (Real.sqrt (2 * Real.log (p : ℝ)) + 1)
          ≤ (Real.log (p : ℝ)) ^ 2 * (2 * Real.log (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (sq_nonneg _)
        _ = 2 * (Real.log (p : ℝ)) ^ 3 := by ring
        _ ≤ 2 * ((8 / δ) * (p : ℝ) ^ (δ / 8)) ^ 3 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by linarith) hlog_rpow 3) zero_le_two
        _ = C * ((p : ℝ) ^ (δ / 8)) ^ 3 := by dsimp [C]; ring
        _ = C * (p : ℝ) ^ (3 * δ / 8) := by
            rw [← Real.rpow_natCast ((p : ℝ) ^ (δ / 8)) 3, ← Real.rpow_mul hp_pos.le]
            congr 2; ring
    have hdiv_eq : (p : ℝ) ^ (3 * δ / 8) / (p : ℝ) ^ δ = (p : ℝ) ^ (-(5 * δ / 8)) := by
      rw [← Real.rpow_sub hp_pos]
      congr 1; ring
    calc (Real.log (p : ℝ)) ^ 2 * (Real.sqrt (2 * Real.log (p : ℝ)) + 1) / (p : ℝ) ^ δ
        ≤ (C * (p : ℝ) ^ (3 * δ / 8)) / (p : ℝ) ^ δ :=
          div_le_div_of_nonneg_right hcube_le (Real.rpow_pos_of_pos hp_pos δ).le
      _ = C * ((p : ℝ) ^ (3 * δ / 8) / (p : ℝ) ^ δ) := by ring
      _ = C * (p : ℝ) ^ (-(5 * δ / 8)) := by rw [hdiv_eq]
  filter_upwards [eventually_ge_atTop 4,
    hlim1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hlim2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hlim3.eventually (gt_mem_nhds hc_pdf_pos)] with p hp4 h1 h2 h3
  have hp2 : 2 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by positivity
  set γ := purePSpinWeights p
  have hγ : IsFiniteMixture p γ := isFiniteMixture_purePSpinWeights hp2
  obtain ⟨β₀, hβ₀_pos, hβ₀_eq⟩ := exists_isingDynMap_eq_half hγ
  have hne : {b : ℝ | 0 < b ∧ ∃ q ∈ Ioc (0 : ℝ) 1, q = isingDynMap γ b q}.Nonempty :=
    ⟨β₀, hβ₀_pos, 1 / 2, ⟨by norm_num, by norm_num⟩, hβ₀_eq⟩
  rw [isingDynThreshold_def]
  refine le_csInf hne ?_
  rintro β ⟨hβ_pos, q, hq, hq_eq⟩
  by_contra hlt
  push Not at hlt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hβ_sq_p : β ^ 2 * (p : ℝ) ≤ (1 - ε) ^ 2 * (2 * Real.log (p : ℝ)) := by
    have hsq := pow_le_pow_left₀ hβ_pos.le hlt.le 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    calc β ^ 2 * (p : ℝ)
        ≤ (1 - ε) ^ 2 * (2 * Real.log (p : ℝ) / (p : ℝ)) * (p : ℝ) :=
          mul_le_mul_of_nonneg_right hsq hp_pos.le
      _ = (1 - ε) ^ 2 * (2 * Real.log (p : ℝ)) := by field_simp [hp_pos.ne']
  have hβ2p_le : β ^ 2 * (p : ℝ) ≤ 2 * Real.log (p : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h1mε_lt1.le
      (by linarith [hlogp_pos] : 0 ≤ 2 * Real.log p)
    linarith
  set a : ℝ := β * Real.sqrt (pSpinCovDeriv γ q)
  have hξ' : pSpinCovDeriv γ q = (p : ℝ) * q ^ (p - 1) := pSpinCovDeriv_purePSpinWeights hp2 q
  have ha_sq : a ^ 2 = β ^ 2 * (p : ℝ) * q ^ (p - 1) := by
    dsimp [a]
    have hnn : 0 ≤ pSpinCovDeriv γ q := by rw [hξ']; positivity [hq.1]
    rw [mul_pow, Real.sq_sqrt hnn, hξ']; ring
  rcases le_or_gt q (1 / 2 : ℝ) with hq_lo | hq_mid
  · have hq_pow : q ^ (p - 1) ≤ q * (4 / (2 : ℝ) ^ p) := by
      have hpow_add : p - 1 = 1 + (p - 2) := by omega
      have h2p_eq : (2 : ℝ) ^ p = 4 * (2 : ℝ) ^ (p - 2) := by
        have hp_eq : p = 2 + (p - 2) := by omega
        conv_lhs => rw [hp_eq, pow_add]
        norm_num
      have hle_half : q ^ (p - 2) ≤ (1 / 2 : ℝ) ^ (p - 2) :=
        pow_le_pow_left₀ hq.1.le hq_lo (p - 2)
      have hhalf_eq : (1 / 2 : ℝ) ^ (p - 2) = 4 / (2 : ℝ) ^ p := by
        rw [h2p_eq, one_div, inv_pow]; field_simp
      calc q ^ (p - 1) = q * q ^ (p - 2) := by rw [hpow_add, pow_add, pow_one]
        _ ≤ q * (4 / (2 : ℝ) ^ p) :=
            mul_le_mul_of_nonneg_left (hle_half.trans_eq hhalf_eq) hq.1.le
    have ha_up : a ^ 2 ≤ q / 2 := by
      rw [ha_sq]
      have hmul : β ^ 2 * (p : ℝ) * q ^ (p - 1) ≤
          (2 * Real.log (p : ℝ)) * (q * (4 / (2 : ℝ) ^ p)) :=
        mul_le_mul hβ2p_le hq_pow (by positivity [hq.1]) (by positivity)
      have hrew : (2 * Real.log (p : ℝ)) * (q * (4 / (2 : ℝ) ^ p)) =
          (8 * Real.log (p : ℝ) / (2 : ℝ) ^ p) * q := by ring
      rw [hrew] at hmul
      have hprod : (8 * Real.log (p : ℝ) / (2 : ℝ) ^ p) * q ≤ (1 / 2 : ℝ) * q :=
        mul_le_mul_of_nonneg_right h1.le hq.1.le
      linarith
    have ha_half : a ^ 2 ≤ 1 / 4 := ha_up.trans (by linarith)
    have hratio := coshTanhMomentRatio_le_sq_one_add_sq a
    have hlt_q : coshTanhMomentRatio a < q := by
      calc coshTanhMomentRatio a ≤ a ^ 2 * (1 + a ^ 2) := hratio
        _ ≤ (q / 2) * (1 + 1 / 4) :=
            mul_le_mul ha_up (by linarith) (by positivity) (by linarith [hq.1])
        _ = 5 / 8 * q := by ring
        _ < q := by linarith [hq.1]
    rw [← isingDynMap_eq_coshTanhMomentRatio] at hlt_q
    linarith
  · rcases le_or_gt q (1 - (Real.log (p : ℝ)) ^ 2 / (p : ℝ)) with hq_band | hq_hi
    · have hq_exp : q ≤ Real.exp (-((Real.log (p : ℝ)) ^ 2 / (p : ℝ))) := by
        have h1 := Real.add_one_le_exp (-((Real.log (p : ℝ)) ^ 2 / (p : ℝ)))
        linarith
      have hpow_exp : q ^ (p - 1) ≤ Real.exp (-((Real.log (p : ℝ)) ^ 2 / 2)) := by
        have h1 := pow_le_pow_left₀ hq.1.le hq_exp (p - 1)
        rw [← Real.exp_nat_mul] at h1
        refine h1.trans (Real.exp_le_exp.mpr ?_)
        have hp1 : ((p - 1 : ℕ) : ℝ) ≥ (p : ℝ) / 2 := by
          have : (4 : ℝ) ≤ p := by exact_mod_cast hp4
          rw [Nat.cast_sub (by omega : 1 ≤ p)]; push_cast; linarith
        have heq : ((p - 1 : ℕ) : ℝ) * -((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) =
            -(((p - 1 : ℕ) : ℝ) / (p : ℝ) * (Real.log (p : ℝ)) ^ 2) := by ring
        rw [heq]
        have hfrac : (1 / 2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) / (p : ℝ) :=
          (le_div_iff₀ hp_pos).mpr (by linarith)
        have hmul := mul_le_mul_of_nonneg_right hfrac (sq_nonneg (Real.log (p : ℝ)))
        linarith
      have ha_up : a ^ 2 < 1 / 4 := by
        rw [ha_sq]
        have hmul : β ^ 2 * (p : ℝ) * q ^ (p - 1) ≤
            (2 * Real.log (p : ℝ)) * Real.exp (-((Real.log (p : ℝ)) ^ 2 / 2)) :=
          mul_le_mul hβ2p_le hpow_exp (by positivity [hq.1]) (by positivity)
        linarith
      have hratio := coshTanhMomentRatio_le_sq_one_add_sq a
      have hlt_q : coshTanhMomentRatio a < q := by
        calc coshTanhMomentRatio a ≤ a ^ 2 * (1 + a ^ 2) := hratio
          _ ≤ (1 / 4 : ℝ) * (1 + 1 / 4) := by nlinarith [sq_nonneg a, ha_up]
          _ = 5 / 16 := by norm_num
          _ < q := by linarith
      rw [← isingDynMap_eq_coshTanhMomentRatio] at hlt_q
      linarith
    · have ha_nn : 0 ≤ a := by dsimp [a]; positivity
      have ha_sq_ub : a ^ 2 ≤ (1 - ε) ^ 2 * (2 * Real.log (p : ℝ)) := by
        rw [ha_sq]
        calc β ^ 2 * (p : ℝ) * q ^ (p - 1)
            ≤ β ^ 2 * (p : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ hq.1.le hq.2) (by positivity)
          _ ≤ (1 - ε) ^ 2 * (2 * Real.log (p : ℝ)) := by linarith
      have ha_le : a ≤ Real.sqrt (2 * Real.log (p : ℝ)) := by
        rw [← Real.sqrt_sq ha_nn]
        refine Real.sqrt_le_sqrt ?_
        have : (1 - ε) ^ 2 * (2 * Real.log (p : ℝ)) ≤ 2 * Real.log (p : ℝ) := by
          nlinarith [h1mε_lt1, hlogp_pos]
        linarith
      have hM_le : max |a| 1 ≤ Real.sqrt (2 * Real.log (p : ℝ)) + 1 := by
        rw [abs_of_nonneg ha_nn]
        exact max_le (by linarith) (by linarith [Real.sqrt_nonneg (2 * Real.log (p : ℝ))])
      have hM_pos : 0 < max |a| 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hexp_ge : (p : ℝ) ^ (-(1 - ε) ^ 2) ≤ Real.exp (-(a ^ 2 / 2)) := by
        rw [Real.rpow_def_of_pos hp_pos, mul_comm]
        exact Real.exp_le_exp.mpr (by linarith)
      have h1m_ge : (p : ℝ) ^ (-(1 - ε) ^ 2) *
          (c_pdf / (Real.sqrt (2 * Real.log (p : ℝ)) + 1)) ≤ 1 - q := by
        rw [hq_eq, isingDynMap_eq_coshTanhMomentRatio, coshTanhMomentRatio_eq_one_sub]
        have hint_ge : c_pdf / (Real.sqrt (2 * Real.log (p : ℝ)) + 1) ≤
            ∫ z : ℝ, (Real.cosh (a * z))⁻¹ ∂gaussianReal 0 1 := by
          calc c_pdf / (Real.sqrt (2 * Real.log (p : ℝ)) + 1)
              ≤ c_pdf / max |a| 1 :=
                div_le_div_of_nonneg_left hc_pdf_pos.le hM_pos hM_le
            _ ≤ ∫ z : ℝ, (Real.cosh (a * z))⁻¹ ∂gaussianReal 0 1 :=
                integral_inv_cosh_mul_ge a
        have hmul := mul_le_mul hexp_ge hint_ge (by positivity) (Real.exp_pos _).le
        linarith
      have h1m_lt : 1 - q < (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by linarith
      have hcomb := lt_of_le_of_lt h1m_ge h1m_lt
      have hmul_p := mul_lt_mul_of_pos_right hcomb hp_pos
      have hrpow_p : (p : ℝ) ^ (-(1 - ε) ^ 2) * (p : ℝ) = (p : ℝ) ^ δ := by
        have h1 : (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one p).symm
        conv_lhs => rhs; rw [h1]
        rw [← Real.rpow_add hp_pos]
        congr 1; dsimp [δ]; ring
      have hLHS_eq : (p : ℝ) ^ (-(1 - ε) ^ 2) * (c_pdf / (Real.sqrt (2 * Real.log (p : ℝ)) + 1)) *
          (p : ℝ) = c_pdf * (p : ℝ) ^ δ / (Real.sqrt (2 * Real.log (p : ℝ)) + 1) := by
        calc (p : ℝ) ^ (-(1 - ε) ^ 2) * (c_pdf / (Real.sqrt (2 * Real.log (p : ℝ)) + 1)) * (p : ℝ)
            = c_pdf * ((p : ℝ) ^ (-(1 - ε) ^ 2) * (p : ℝ)) /
                (Real.sqrt (2 * Real.log (p : ℝ)) + 1) := by ring
          _ = c_pdf * (p : ℝ) ^ δ / (Real.sqrt (2 * Real.log (p : ℝ)) + 1) := by rw [hrpow_p]
      have hRHS_eq : (Real.log (p : ℝ)) ^ 2 / (p : ℝ) * (p : ℝ) = (Real.log (p : ℝ)) ^ 2 := by
        field_simp [hp_pos.ne']
      rw [hLHS_eq, hRHS_eq] at hmul_p
      have hden_pos : 0 < Real.sqrt (2 * Real.log (p : ℝ)) + 1 := by positivity
      have hrpow_pos : 0 < (p : ℝ) ^ δ := Real.rpow_pos_of_pos hp_pos δ
      have hcontra : c_pdf < (Real.log (p : ℝ)) ^ 2 *
          (Real.sqrt (2 * Real.log (p : ℝ)) + 1) / (p : ℝ) ^ δ := by
        rw [lt_div_iff₀ hrpow_pos]
        have h1 := (div_lt_iff₀ hden_pos).mp hmul_p
        linarith
      linarith

/-- First-order large-$p$ asymptotic equivalence
$\beta_d(p) / \sqrt{(2 \log p) / p} \to 1$ as $p \to \infty$ for the Ising pure $p$-spin model
(Section 1, line 150). -/
theorem tendsto_isingDynThreshold_div_sqrt_purePSpin :
    Tendsto
      (fun p : ℕ ↦
        isingDynThreshold (purePSpinWeights p) / Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' : ℝ := min (ε / 2) (1 / 2)
  have hε'0 : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (((eventually_ge_atTop 2).and (eventually_isingDynThreshold_purePSpin_le hε'0)).and
      (eventually_le_isingDynThreshold_purePSpin hε'0 hε'1))
  refine ⟨N₀, fun p hp ↦ ?_⟩
  obtain ⟨⟨hp2, hup⟩, hlo⟩ := hN₀ p hp
  have hp_pos : (0 : ℝ) < p := by positivity
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hs_pos : 0 < Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) := by positivity
  rw [Real.dist_eq, abs_lt]
  have h1 : 1 - ε' ≤ isingDynThreshold (purePSpinWeights p) /
      Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) :=
    (le_div_iff₀ hs_pos).mpr hlo
  have h2 : isingDynThreshold (purePSpinWeights p) /
      Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ≤ 1 + ε' :=
    (div_le_iff₀ hs_pos).mpr hup
  have hε'_lt : ε' < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2412_03511
