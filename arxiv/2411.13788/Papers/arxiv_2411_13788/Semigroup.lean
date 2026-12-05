module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Qian, Beibei Zhang, "Gradient bounds
   and Liouville property for a class of hypoelliptic diffusion via coupling", arXiv:2411.13788,
   https://arxiv.org/abs/2411.13788, DOI: https://doi.org/10.1515/forum-2023-0413. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13788.Covariance
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Transition Kernel, Gaussian Measure, and Markov Semigroup for Kolmogorov Diffusions

Explicit Gaussian transition kernel $p(x, t)$, transition density
$h(x, t; \xi, \tau) = p(x - E(t - \tau)\xi, t - \tau)$, Gaussian transition probability measure
$\mu_{t, x}$, Markov semigroup $P_t f(x) = \int h(x, t; y, 0) f(y) \, dy$ (in both $\mathbb{R}$
and $\mathbb{R}_{\ge 0}^\infty$), synchronous-coupling representation via `stdGaussian`,
characteristic function, Chapman–Kolmogorov semigroup law, and polynomial-growth / exponential
moment integrability for Bin Qian and Beibei Zhang, *Gradient bounds and Liouville property for
a class of hypoelliptic diffusion via coupling* (`arXiv:2411.13788`,
`main.tex`).

## Main declarations

- `kolmogorovKernel`, `kolmogorovDensity`, `kolmogorovDensity_eq_gaussDensity`: fundamental
  solution $p(x, t)$ and transition density $h(x, t; \xi, \tau)$ (`\eqref{fs}`, lines 103–108).
- `kolmogorovMeasure`, `kolmogorovMeasure_eq_map_stdGaussian`,
  `isProbabilityMeasure_kolmogorovMeasure`, `charFun_kolmogorovMeasure`,
  `kolmogorovMeasure_bind_eq`: transition law and Chapman–Kolmogorov measure identity.
- `kolmogorovSemigroup`, `kolmogorovSemigroupENNReal`,
  `kolmogorovSemigroup_eq_integral_density`, `kolmogorovSemigroup_eq_integral_stdGaussian`,
  `kolmogorovSemigroup_add_time`, `kolmogorovSemigroupENNReal_add_time`: Markov semigroup $P_t$.
- `integrable_exp_inner_stdGaussian`, `integral_exp_inner_stdGaussian`,
  `integrable_kolmogorovMeasure_of_hasPolynomialGrowth`: Gaussian exponential and polynomial
  integrability.

## Source correspondence

- `main.tex`, §1, lines 101–108 and 135:
  `kolmogorovKernel`, `kolmogorovDensity`, `kolmogorovMeasure`, `kolmogorovSemigroup`,
  `kolmogorovSemigroup_eq_integral_density`.

## Formalization Notes

- Positive definiteness of $\mathcal{C}(t)$ (and thus non-degeneracy of `kolmogorovDensity` and
  `isProbabilityMeasure_kolmogorovMeasure`) requires `A₀.PosDef` (see
  `Papers/arxiv_2411_13788/README.md`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset Topology Matrix
open scoped NNReal ENNReal ContDiff BigOperators InnerProductSpace

namespace Papers.arxiv_2411_13788

section KernelAndMeasure

variable {r : ℕ} {m : Fin (r + 1) → ℕ}
  (A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ)
  (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ)

private lemma inner_toEuclideanLin_transpose_right' {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (M : Matrix ι₁ ι₂ ℝ)
    (x : EuclideanSpace ℝ ι₂) (y : EuclideanSpace ℝ ι₁) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply]
  change dotProduct y.ofLp (M.mulVec x.ofLp) = dotProduct (Mᵀ.mulVec y.ofLp) x.ofLp
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-! ### 1. Transition Kernel $p(x, t)$ and Density $h(x, t; \xi, \tau)$ -/

/-- Fundamental Gaussian kernel $p(x, t)$ (`main.tex`, lines 105–108), vanishing for $t \le 0$. -/
noncomputable def kolmogorovKernel (x : KolmogorovSpace m) (t : ℝ) : ℝ :=
  if 0 < t then
    (2 * Real.pi) ^ (-(Fintype.card (KolmogorovIndex m) : ℝ) / 2) *
      (Real.sqrt (kolmogorovCov A₀ B t).det)⁻¹ *
      Real.exp (-(1 / 2 : ℝ) * ⟪(kolmogorovCov A₀ B t)⁻¹.toEuclideanLin x, x⟫_ℝ)
  else 0

lemma kolmogorovKernel_def : kolmogorovKernel A₀ B = fun x t ↦
    if 0 < t then
      (2 * Real.pi) ^ (-(Fintype.card (KolmogorovIndex m) : ℝ) / 2) *
        (Real.sqrt (kolmogorovCov A₀ B t).det)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * ⟪(kolmogorovCov A₀ B t)⁻¹.toEuclideanLin x, x⟫_ℝ)
    else 0 := by rfl

lemma kolmogorovKernel_of_pos (x : KolmogorovSpace m) {t : ℝ} (ht : 0 < t) :
    kolmogorovKernel A₀ B x t =
      (2 * Real.pi) ^ (-(Fintype.card (KolmogorovIndex m) : ℝ) / 2) *
        (Real.sqrt (kolmogorovCov A₀ B t).det)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * ⟪(kolmogorovCov A₀ B t)⁻¹.toEuclideanLin x, x⟫_ℝ) := by
  rw [kolmogorovKernel_def]; simp only [ht, ↓reduceIte]

lemma kolmogorovKernel_of_nonpos (x : KolmogorovSpace m) {t : ℝ} (ht : t ≤ 0) :
    kolmogorovKernel A₀ B x t = 0 := by
  rw [kolmogorovKernel_def]; simp only [not_lt.mpr ht, ↓reduceIte]

/-- Transition probability density $h(x, t; \xi, \tau) = p(x - E(t - \tau)\xi, t - \tau)$
(`\eqref{fs}`, line 103). -/
noncomputable def kolmogorovDensity (x : KolmogorovSpace m) (t : ℝ)
    (ξ : KolmogorovSpace m) (τ : ℝ) : ℝ :=
  kolmogorovKernel A₀ B (x - (kolmogorovExp B (t - τ)).toEuclideanLin ξ) (t - τ)

lemma kolmogorovDensity_def : kolmogorovDensity A₀ B = fun x t ξ τ ↦
    kolmogorovKernel A₀ B (x - (kolmogorovExp B (t - τ)).toEuclideanLin ξ) (t - τ) := by rfl

@[simp, grind =] lemma kolmogorovDensity_apply (x : KolmogorovSpace m) (t : ℝ)
    (ξ : KolmogorovSpace m) (τ : ℝ) :
    kolmogorovDensity A₀ B x t ξ τ =
      kolmogorovKernel A₀ B (x - (kolmogorovExp B (t - τ)).toEuclideanLin ξ) (t - τ) := by rfl

/-- Exact identification of $h(x, t; y, 0)$ with the multivariate Gaussian density
$\mathcal{N}(E(-t) x, \mathcal{C}_{\mathrm{fwd}}(t))$ for $t > 0$. -/
theorem kolmogorovDensity_eq_gaussDensity {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    (x y : KolmogorovSpace m) :
    kolmogorovDensity A₀ B x t y 0 =
      gaussDensity ((kolmogorovExp B (-t)).toEuclideanLin x).ofLp
        (kolmogorovForwardCov A₀ B t) y.ofLp := by
  rw [kolmogorovDensity_apply, sub_zero, kolmogorovKernel_of_pos _ _ _ ht, gaussDensity_apply,
    det_kolmogorovForwardCov]
  congr 2
  have hdiff : x - (kolmogorovExp B t).toEuclideanLin y =
      -((kolmogorovExp B t).toEuclideanLin (y - (kolmogorovExp B (-t)).toEuclideanLin x)) := by
    rw [map_sub, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, mul_kolmogorovExp_neg,
      Matrix.toLpLin_one, LinearMap.id_apply, neg_sub]
  have hquad : ⟪(kolmogorovCov A₀ B t)⁻¹.toEuclideanLin
        (x - (kolmogorovExp B t).toEuclideanLin y),
        x - (kolmogorovExp B t).toEuclideanLin y⟫_ℝ =
      dotProduct (y.ofLp - ((kolmogorovExp B (-t)).toEuclideanLin x).ofLp)
        ((kolmogorovForwardCov A₀ B t)⁻¹.mulVec
          (y.ofLp - ((kolmogorovExp B (-t)).toEuclideanLin x).ofLp)) := by
    set u : KolmogorovSpace m := y - (kolmogorovExp B (-t)).toEuclideanLin x
    have hinner : ⟪(kolmogorovForwardCov A₀ B t)⁻¹.toEuclideanLin u, u⟫_ℝ =
        dotProduct u.ofLp ((kolmogorovForwardCov A₀ B t)⁻¹.mulVec u.ofLp) := by
      rw [PiLp.inner_apply]; simp [dotProduct, Matrix.toLpLin_apply]
    rw [← show u.ofLp = y.ofLp - ((kolmogorovExp B (-t)).toEuclideanLin x).ofLp from rfl,
      ← hinner, hdiff, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    symm
    rw [kolmogorovForwardCov_inv_eq hA₀ hB ht, Matrix.mul_assoc, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, inner_toEuclideanLin_transpose_right', Matrix.transpose_transpose,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hquad]

lemma kolmogorovDensity_pos {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    (x y : KolmogorovSpace m) : 0 < kolmogorovDensity A₀ B x t y 0 := by
  rw [kolmogorovDensity_eq_gaussDensity hA₀ hB ht]
  exact gaussDensity_pos (posDef_kolmogorovForwardCov hA₀ hB ht) y.ofLp

lemma kolmogorovDensity_nonneg {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (t : ℝ) (x y : KolmogorovSpace m) :
    0 ≤ kolmogorovDensity A₀ B x t y 0 := by
  by_cases ht : 0 < t
  · exact (kolmogorovDensity_pos hA₀ hB ht x y).le
  · rw [kolmogorovDensity_apply, sub_zero, kolmogorovKernel_of_nonpos _ _ _ (not_lt.mp ht)]

lemma continuous_kolmogorovDensity_prod {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : KolmogorovSpace m × KolmogorovSpace m ↦
      kolmogorovDensity A₀ B p.1 t p.2 0) := by
  have hfun : (fun p : KolmogorovSpace m × KolmogorovSpace m ↦
        kolmogorovDensity A₀ B p.1 t p.2 0) =
      fun p ↦ (2 * Real.pi) ^ (-(Fintype.card (KolmogorovIndex m) : ℝ) / 2) *
        (Real.sqrt (kolmogorovCov A₀ B t).det)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * ⟪(kolmogorovCov A₀ B t)⁻¹.toEuclideanLin
          (p.1 - (kolmogorovExp B t).toEuclideanLin p.2),
          p.1 - (kolmogorovExp B t).toEuclideanLin p.2⟫_ℝ) :=
    funext fun p ↦ by rw [kolmogorovDensity_apply, sub_zero, kolmogorovKernel_of_pos _ _ _ ht]
  rw [hfun]
  have hd : Continuous (fun p : KolmogorovSpace m × KolmogorovSpace m ↦
      p.1 - (kolmogorovExp B t).toEuclideanLin p.2) :=
    continuous_fst.sub
      (((kolmogorovExp B t).toEuclideanLin.continuous_of_finiteDimensional).comp continuous_snd)
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
    ((((kolmogorovCov A₀ B t)⁻¹.toEuclideanLin.continuous_of_finiteDimensional).comp hd).inner hd)))

/-! ### 2. Transition Probability Measure $\mu_{t, x}$ and `stdGaussian` Representation -/

/-- Gaussian transition probability measure $\mu_{t, x}$ on `KolmogorovSpace m` (equal to
`Measure.dirac x` for $t \le 0$ and `volume.withDensity (fun y ↦ ofReal (h(x, t; y, 0)))`
for $t > 0$). -/
noncomputable def kolmogorovMeasure (t : ℝ) (x : KolmogorovSpace m) :
    Measure (KolmogorovSpace m) :=
  if 0 < t then
    volume.withDensity (fun y ↦ ENNReal.ofReal (kolmogorovDensity A₀ B x t y 0))
  else Measure.dirac x

lemma kolmogorovMeasure_def (t : ℝ) (x : KolmogorovSpace m) :
    kolmogorovMeasure A₀ B t x =
      if 0 < t then
        volume.withDensity (fun y ↦ ENNReal.ofReal (kolmogorovDensity A₀ B x t y 0))
      else Measure.dirac x := by rfl

lemma kolmogorovMeasure_of_pos {t : ℝ} (ht : 0 < t) (x : KolmogorovSpace m) :
    kolmogorovMeasure A₀ B t x =
      volume.withDensity (fun y ↦ ENNReal.ofReal (kolmogorovDensity A₀ B x t y 0)) := by
  rw [kolmogorovMeasure_def]; simp only [ht, ↓reduceIte]

lemma kolmogorovMeasure_of_nonpos {t : ℝ} (ht : t ≤ 0) (x : KolmogorovSpace m) :
    kolmogorovMeasure A₀ B t x = Measure.dirac x := by
  rw [kolmogorovMeasure_def]; simp only [not_lt.mpr ht, ↓reduceIte]

@[simp] lemma kolmogorovMeasure_zero (x : KolmogorovSpace m) :
    kolmogorovMeasure A₀ B 0 x = Measure.dirac x :=
  kolmogorovMeasure_of_nonpos A₀ B le_rfl x

/-- Measurability of the transition kernel $x \mapsto \mu_{t, x}$. -/
theorem measurable_kolmogorovMeasure (t : ℝ) : Measurable (kolmogorovMeasure A₀ B t) := by
  by_cases ht : 0 < t
  · have hfun : kolmogorovMeasure A₀ B t = fun x ↦
        volume.withDensity (fun y ↦ ENNReal.ofReal (kolmogorovDensity A₀ B x t y 0)) :=
      funext fun x ↦ kolmogorovMeasure_of_pos A₀ B ht x
    rw [hfun]
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hval : (fun x : KolmogorovSpace m ↦
          (volume.withDensity (fun y ↦ ENNReal.ofReal (kolmogorovDensity A₀ B x t y 0))) s) =
        fun x ↦ ∫⁻ y, s.indicator (fun y ↦ ENNReal.ofReal (kolmogorovDensity A₀ B x t y 0)) y :=
      funext fun x ↦ by
        rw [withDensity_apply _ hs, lintegral_indicator hs]
    rw [hval]
    have hprod : Measurable (fun p : KolmogorovSpace m × KolmogorovSpace m ↦
        s.indicator (fun y ↦ ENNReal.ofReal (kolmogorovDensity A₀ B p.1 t y 0)) p.2) := by
      have hm : Measurable (fun p : KolmogorovSpace m × KolmogorovSpace m ↦
          ENNReal.ofReal (kolmogorovDensity A₀ B p.1 t p.2 0)) :=
        ENNReal.continuous_ofReal.measurable.comp
          (continuous_kolmogorovDensity_prod A₀ B ht).measurable
      have heq : (fun p : KolmogorovSpace m × KolmogorovSpace m ↦
            s.indicator (fun y ↦ ENNReal.ofReal (kolmogorovDensity A₀ B p.1 t y 0)) p.2) =
          (Set.univ ×ˢ s).indicator
            (fun p ↦ ENNReal.ofReal (kolmogorovDensity A₀ B p.1 t p.2 0)) := funext fun p ↦ by
        by_cases hp : p.2 ∈ s <;> simp [hp]
      rw [heq]
      exact hm.indicator (MeasurableSet.univ.prod hs)
    exact hprod.lintegral_prod_right'
  · have hfun : kolmogorovMeasure A₀ B t = Measure.dirac :=
      funext fun x ↦ kolmogorovMeasure_of_nonpos A₀ B (not_lt.mp ht) x
    rw [hfun]; exact Measure.measurable_dirac

/-- Synchronous-coupling pushforward representation: for $t > 0$, $\mu_{t, x}$ is the pushforward
of `stdGaussian (KolmogorovSpace m)` under $z \mapsto E(-t) x + S_t z$, where
$S_t = \mathrm{posDefFactor}(\mathcal{C}_{\mathrm{fwd}}(t))$. -/
theorem kolmogorovMeasure_eq_map_stdGaussian {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    (hA₀ : A₀.PosDef) {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    (x : KolmogorovSpace m) :
    kolmogorovMeasure A₀ B t x =
      (stdGaussian (KolmogorovSpace m)).map
        (fun z ↦ (kolmogorovExp B (-t)).toEuclideanLin x +
          (posDefFactor (posDef_kolmogorovForwardCov hA₀ hB ht)).toEuclideanLin z) := by
  set hC := posDef_kolmogorovForwardCov hA₀ hB ht
  set S := posDefFactor hC
  set μ_x : KolmogorovSpace m := (kolmogorovExp B (-t)).toEuclideanLin x
  set φ : KolmogorovSpace m → KolmogorovSpace m := fun z ↦ μ_x + S.toEuclideanLin z
  have hφ_cont : Continuous φ :=
    continuous_const.add S.toEuclideanLin.continuous_of_finiteDimensional
  have hstd : stdGaussian (KolmogorovSpace m) =
      (gaussianRefMeasure (KolmogorovIndex m) 1).map (WithLp.toLp 2) := by
    rw [gaussianRefMeasure_def, map_pi_eq_stdGaussian]
  rw [kolmogorovMeasure_of_pos _ _ ht, hstd,
    Measure.map_map hφ_cont.measurable (PiLp.continuous_toLp 2 _).measurable]
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply (hφ_cont.measurable.comp
    (PiLp.continuous_toLp 2 _).measurable) hs]
  have hvol : (volume : Measure (KolmogorovSpace m)) =
      (volume : Measure (KolmogorovIndex m → ℝ)).map (WithLp.toLp 2) :=
    (PiLp.volume_preserving_toLp (ι := KolmogorovIndex m)).map_eq.symm
  have hdens_meas : Measurable (fun y : KolmogorovSpace m ↦
      ENNReal.ofReal (kolmogorovDensity A₀ B x t y 0)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((continuous_kolmogorovDensity_prod A₀ B ht).comp
        (continuous_const.prodMk continuous_id)).measurable
  rw [← lintegral_indicator hs, hvol,
    lintegral_map (hdens_meas.indicator hs) (PiLp.continuous_toLp 2 _).measurable]
  have hcomp : ∀ z : KolmogorovIndex m → ℝ,
      φ (WithLp.toLp 2 z) = WithLp.toLp 2 (μ_x.ofLp + S.mulVec z) := fun z ↦ by
    ext i; simp [φ, Matrix.toLpLin_apply]
  have hind_lhs : (fun u : KolmogorovIndex m → ℝ ↦
        s.indicator (fun y ↦ ENNReal.ofReal (kolmogorovDensity A₀ B x t y 0)) (WithLp.toLp 2 u)) =
      fun u ↦ ENNReal.ofReal (s.indicator (fun _ ↦ (1 : ℝ)) (WithLp.toLp 2 u) *
        gaussDensity μ_x.ofLp (kolmogorovForwardCov A₀ B t) u) := funext fun u ↦ by
    by_cases hu : WithLp.toLp 2 u ∈ s
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, one_mul,
        kolmogorovDensity_eq_gaussDensity hA₀ hB ht]
    · simp [Set.indicator_of_notMem hu]
  have hmeas_ind : Measurable (fun u : KolmogorovIndex m → ℝ ↦
      s.indicator (fun _ ↦ (1 : ℝ)) (WithLp.toLp 2 u)) :=
    (measurable_const.indicator hs).comp (PiLp.continuous_toLp 2 _).measurable
  have hint_ind : Integrable (fun u : KolmogorovIndex m → ℝ ↦
      s.indicator (fun _ ↦ (1 : ℝ)) (WithLp.toLp 2 u) *
        gaussDensity μ_x.ofLp (kolmogorovForwardCov A₀ B t) u) volume := by
    refine (integrable_gaussDensity (m := μ_x.ofLp) hC).mono'
      (hmeas_ind.mul (contDiff_gaussDensity _ _).continuous.measurable).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussDensity_nonneg hC u)]
    by_cases hu : WithLp.toLp 2 u ∈ s
    · simp [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, abs_zero, zero_mul]
      exact gaussDensity_nonneg hC u
  rw [hind_lhs, ← ofReal_integral_eq_lintegral_ofReal hint_ind
    (ae_of_all _ fun u ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (gaussDensity_nonneg hC u)),
    integral_mul_gaussDensity_eq (m := μ_x.ofLp) hC]
  have hpre : (φ ∘ WithLp.toLp 2) ⁻¹' s = {z : KolmogorovIndex m → ℝ |
      WithLp.toLp 2 (μ_x.ofLp + S.mulVec z) ∈ s} := by
    ext z; simp [Function.comp_apply, hcomp]
  have hpre_meas : MeasurableSet ((φ ∘ WithLp.toLp 2) ⁻¹' s) :=
    (hφ_cont.measurable.comp (PiLp.continuous_toLp 2 _).measurable) hs
  have hint_rhs : Integrable (fun z : KolmogorovIndex m → ℝ ↦
      s.indicator (fun _ ↦ (1 : ℝ)) (WithLp.toLp 2 (μ_x.ofLp + S.mulVec z)))
      (gaussianRefMeasure (KolmogorovIndex m) 1) :=
    (integrable_mul_gaussDensity_iff (m := μ_x.ofLp) hC
      (fun u ↦ s.indicator (fun _ ↦ (1 : ℝ)) (WithLp.toLp 2 u))).mp hint_ind
  rw [ofReal_integral_eq_lintegral_ofReal hint_rhs
    (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
  have heq_fn : (fun z : KolmogorovIndex m → ℝ ↦
        ENNReal.ofReal (s.indicator (fun _ ↦ (1 : ℝ)) (WithLp.toLp 2 (μ_x.ofLp + S.mulVec z)))) =
      ((φ ∘ WithLp.toLp 2) ⁻¹' s).indicator 1 := funext fun z ↦ by
    rw [hpre]
    by_cases hz : WithLp.toLp 2 (μ_x.ofLp + S.mulVec z) ∈ s
    · rw [Set.indicator_of_mem hz,
        Set.indicator_of_mem (show z ∈ {z | WithLp.toLp 2 (μ_x.ofLp + S.mulVec z) ∈ s} from hz),
        ENNReal.ofReal_one, Pi.one_apply]
    · rw [Set.indicator_of_notMem hz,
        Set.indicator_of_notMem (show z ∉ {z | WithLp.toLp 2 (μ_x.ofLp + S.mulVec z) ∈ s} from hz),
        ENNReal.ofReal_zero]
  rw [heq_fn, lintegral_indicator_one hpre_meas]

/-- `kolmogorovMeasure A₀ B t x` is a probability measure for every $t \in \mathbb{R}$ and
$x \in \mathrm{KolmogorovSpace}(m)$ under `A₀.PosDef` and full column rank of $B_k$. -/
theorem isProbabilityMeasure_kolmogorovMeasure {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    (hA₀ : A₀.PosDef) {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (t : ℝ) (x : KolmogorovSpace m) :
    IsProbabilityMeasure (kolmogorovMeasure A₀ B t x) := by
  by_cases ht : 0 < t
  · rw [kolmogorovMeasure_eq_map_stdGaussian hA₀ hB ht]
    set S := posDefFactor (posDef_kolmogorovForwardCov hA₀ hB ht)
    have hcont : Continuous (fun z : KolmogorovSpace m ↦
        (kolmogorovExp B (-t)).toEuclideanLin x + S.toEuclideanLin z) :=
      continuous_const.add S.toEuclideanLin.continuous_of_finiteDimensional
    exact (Measure.isProbabilityMeasure_map_iff hcont.measurable.aemeasurable).mpr inferInstance
  · rw [kolmogorovMeasure_of_nonpos _ _ (not_lt.mp ht)]
    infer_instance

/-- Characteristic function of $\mu_{t, x}$ for $t \ge 0$:
$\widehat{\mu_{t, x}}(\xi) = \exp(i \langle E(-t) x, \xi \rangle -
\frac{1}{2} \langle \mathcal{C}_{\mathrm{fwd}}(t) \xi, \xi \rangle)$. -/
theorem charFun_kolmogorovMeasure {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 ≤ t)
    (x ξ : KolmogorovSpace m) :
    charFun (kolmogorovMeasure A₀ B t x) ξ =
      Complex.exp ((⟪(kolmogorovExp B (-t)).toEuclideanLin x, ξ⟫_ℝ : ℂ) * Complex.I -
        (⟪(kolmogorovForwardCov A₀ B t).toEuclideanLin ξ, ξ⟫_ℝ : ℂ) / 2) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [kolmogorovMeasure_zero, charFun_dirac, neg_zero, kolmogorovExp_zero,
      kolmogorovForwardCov_zero]
  · set hC := posDef_kolmogorovForwardCov hA₀ hB ht_pos
    set S := posDefFactor hC
    rw [kolmogorovMeasure_eq_map_stdGaussian hA₀ hB ht_pos]
    have hcomp : (fun z : KolmogorovSpace m ↦
          (kolmogorovExp B (-t)).toEuclideanLin x + S.toEuclideanLin z) =
        ((kolmogorovExp B (-t)).toEuclideanLin x + ·) ∘ (fun z ↦ S.toEuclideanLin z) := rfl
    have hS_cont : Continuous (fun z : KolmogorovSpace m ↦ S.toEuclideanLin z) :=
      S.toEuclideanLin.continuous_of_finiteDimensional
    rw [hcomp, ← Measure.map_map (continuous_const_add _).measurable hS_cont.measurable,
      charFun_map_const_add]
    have hlin : charFun ((stdGaussian (KolmogorovSpace m)).map (fun z ↦ S.toEuclideanLin z)) ξ =
        charFun (stdGaussian (KolmogorovSpace m)) (Sᵀ.toEuclideanLin ξ) := by
      rw [charFun_apply, charFun_apply, integral_map hS_cont.measurable.aemeasurable
        (by fun_prop : Continuous fun y : KolmogorovSpace m ↦
          Complex.exp ((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [inner_toEuclideanLin_transpose_right']
    rw [hlin, charFun_stdGaussian, ← Complex.exp_add]
    congr 1
    have hnorm_sq : ‖Sᵀ.toEuclideanLin ξ‖ ^ 2 =
        ⟪(kolmogorovForwardCov A₀ B t).toEuclideanLin ξ, ξ⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose_right',
        Matrix.transpose_transpose, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        posDefFactor_mul_transpose hC, real_inner_comm]
    rw [show (‖Sᵀ.toEuclideanLin ξ‖ : ℂ) ^ 2 = (‖Sᵀ.toEuclideanLin ξ‖ ^ 2 : ℝ) by push_cast; rfl,
      hnorm_sq]
    ring

/-- **Chapman–Kolmogorov measure identity**: for $s, t \ge 0$,
$\mu_{s, x}.\mathrm{bind}(\mu_{t, \cdot}) = \mu_{s + t, x}$. -/
theorem kolmogorovMeasure_bind_eq {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x : KolmogorovSpace m) :
    (kolmogorovMeasure A₀ B s x).bind (kolmogorovMeasure A₀ B t) =
      kolmogorovMeasure A₀ B (s + t) x := by
  have : IsProbabilityMeasure (kolmogorovMeasure A₀ B s x) :=
    isProbabilityMeasure_kolmogorovMeasure hA₀ hB s x
  have : IsProbabilityMeasure (kolmogorovMeasure A₀ B (s + t) x) :=
    isProbabilityMeasure_kolmogorovMeasure hA₀ hB (s + t) x
  have : ∀ y, IsProbabilityMeasure (kolmogorovMeasure A₀ B t y) :=
    fun y ↦ isProbabilityMeasure_kolmogorovMeasure hA₀ hB t y
  have hK : Measurable (kolmogorovMeasure A₀ B t) := measurable_kolmogorovMeasure A₀ B t
  have : IsProbabilityMeasure ((kolmogorovMeasure A₀ B s x).bind (kolmogorovMeasure A₀ B t)) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable]
    simp
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [charFun_apply, charFun_kolmogorovMeasure hA₀ hB (add_nonneg hs ht)]
  have hint : Integrable (fun z : KolmogorovSpace m ↦ Complex.exp ((⟪z, ξ⟫_ℝ : ℂ) * Complex.I))
      ((kolmogorovMeasure A₀ B s x).bind (kolmogorovMeasure A₀ B t)) := by
    refine Integrable.of_bound
      (by fun_prop : Continuous fun z : KolmogorovSpace m ↦
        Complex.exp ((⟪z, ξ⟫_ℝ : ℂ) * Complex.I)).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  rw [Measure.integral_bind hK.aemeasurable hint]
  have hinner (y : KolmogorovSpace m) :
      ∫ z, Complex.exp ((⟪z, ξ⟫_ℝ : ℂ) * Complex.I) ∂(kolmogorovMeasure A₀ B t y) =
        Complex.exp (-((⟪(kolmogorovForwardCov A₀ B t).toEuclideanLin ξ, ξ⟫_ℝ : ℂ) / 2)) *
          Complex.exp ((⟪y, (kolmogorovExp B (-t))ᵀ.toEuclideanLin ξ⟫_ℝ : ℂ) * Complex.I) := by
    rw [← charFun_apply, charFun_kolmogorovMeasure hA₀ hB ht, ← Complex.exp_add]
    congr 1
    rw [inner_toEuclideanLin_transpose_right']
    ring
  simp_rw [hinner]
  rw [integral_const_mul, ← charFun_apply, charFun_kolmogorovMeasure hA₀ hB hs,
    ← Complex.exp_add]
  congr 1
  have hexp_x : ⟪(kolmogorovExp B (-s)).toEuclideanLin x,
      (kolmogorovExp B (-t))ᵀ.toEuclideanLin ξ⟫_ℝ =
      ⟪(kolmogorovExp B (-(s + t))).toEuclideanLin x, ξ⟫_ℝ := by
    rw [← inner_toEuclideanLin_transpose_right', ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same, ← kolmogorovExp_add, show -t + -s = -(s + t) by ring]
  have hcov_add : ⟪(kolmogorovForwardCov A₀ B (s + t)).toEuclideanLin ξ, ξ⟫_ℝ =
      ⟪(kolmogorovForwardCov A₀ B t).toEuclideanLin ξ, ξ⟫_ℝ +
        ⟪(kolmogorovForwardCov A₀ B s).toEuclideanLin ((kolmogorovExp B (-t))ᵀ.toEuclideanLin ξ),
          (kolmogorovExp B (-t))ᵀ.toEuclideanLin ξ⟫_ℝ := by
    rw [add_comm s t, kolmogorovForwardCov_add, map_add (Matrix.toLpLin 2 2), LinearMap.add_apply,
      inner_add_left, Matrix.mul_assoc, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    congr 1
    exact inner_toEuclideanLin_transpose_right' _ _ _
  rw [hexp_x, hcov_add]
  push_cast
  ring

/-! ### 3. Gaussian Exponential and Polynomial Integrability -/

/-- Exponential moment integrability $\int \exp(\langle w, z \rangle) \, d\gamma(z) < \infty$
for `stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem integrable_exp_inner_stdGaussian {ι : Type*} [Fintype ι]
    (w : EuclideanSpace ℝ ι) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ Real.exp ⟪w, z⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [← map_pi_eq_stdGaussian, integrable_map_measure
    (by fun_prop : Continuous fun z : EuclideanSpace ℝ ι ↦ Real.exp ⟪w, z⟫_ℝ).aestronglyMeasurable
    (PiLp.continuous_toLp 2 _).measurable.aemeasurable]
  have hprod : (fun x : ι → ℝ ↦ Real.exp ⟪w, WithLp.toLp 2 x⟫_ℝ) =
      fun x ↦ ∏ i : ι, Real.exp (w.ofLp i * x i) := funext fun x ↦ by
    rw [PiLp.inner_apply, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ by simp [mul_comm]
  change Integrable (fun x : ι → ℝ ↦ Real.exp ⟪w, WithLp.toLp 2 x⟫_ℝ) _
  rw [hprod]
  exact Integrable.fintype_prod (f := fun i (t : ℝ) ↦ Real.exp (w.ofLp i * t))
    fun i ↦ integrable_exp_mul_gaussianReal (w.ofLp i)

/-- Exact Gaussian moment generating function
$\int \exp(\langle w, z \rangle) \, d\gamma(z) = \exp(\|w\|^2 / 2)$. -/
theorem integral_exp_inner_stdGaussian {ι : Type*} [Fintype ι]
    (w : EuclideanSpace ℝ ι) :
    ∫ z : EuclideanSpace ℝ ι, Real.exp ⟪w, z⟫_ℝ ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      Real.exp (‖w‖ ^ 2 / 2) := by
  rw [← map_pi_eq_stdGaussian, integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable
    (by fun_prop : Continuous fun z : EuclideanSpace ℝ ι ↦ Real.exp ⟪w, z⟫_ℝ).aestronglyMeasurable]
  have hprod : (fun x : ι → ℝ ↦ Real.exp ⟪w, WithLp.toLp 2 x⟫_ℝ) =
      fun x ↦ ∏ i : ι, Real.exp (w.ofLp i * x i) := funext fun x ↦ by
    rw [PiLp.inner_apply, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ by simp [mul_comm]
  rw [hprod, integral_fintype_prod_eq_prod (f := fun i (t : ℝ) ↦ Real.exp (w.ofLp i * t))]
  have h1d (i : ι) : ∫ x : ℝ, Real.exp (w.ofLp i * x) ∂(gaussianReal 0 1) =
      Real.exp ((w.ofLp i) ^ 2 / 2) := by
    have hm := mgf_gaussianReal (X := id) (μ := 0) (v := 1) (p := gaussianReal 0 1)
      ⟨aemeasurable_id, Measure.map_id⟩ (w.ofLp i)
    simpa [mgf, id_eq] using hm
  simp_rw [h1d]
  rw [← Real.exp_sum, EuclideanSpace.real_norm_sq_eq, Finset.sum_div]

/-- Integrability of any continuous polynomial-growth observable against `kolmogorovMeasure`. -/
theorem integrable_kolmogorovMeasure_of_hasPolynomialGrowth
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (t : ℝ) (x : KolmogorovSpace m)
    {f : KolmogorovSpace m → ℝ} (hf_cont : Continuous f)
    (hf_poly : HasPolynomialGrowth (fun u : KolmogorovIndex m → ℝ ↦ f (WithLp.toLp 2 u))) :
    Integrable f (kolmogorovMeasure A₀ B t x) := by
  by_cases ht : 0 < t
  · rw [kolmogorovMeasure_eq_map_stdGaussian hA₀ hB ht]
    set hC := posDef_kolmogorovForwardCov hA₀ hB ht
    set S := posDefFactor hC
    set μ_x := (kolmogorovExp B (-t)).toEuclideanLin x
    have hcont_aff : Continuous (fun z : KolmogorovSpace m ↦ μ_x + S.toEuclideanLin z) :=
      continuous_const.add S.toEuclideanLin.continuous_of_finiteDimensional
    rw [integrable_map_measure hf_cont.aestronglyMeasurable hcont_aff.measurable.aemeasurable,
      ← map_pi_eq_stdGaussian, integrable_map_measure
        (hf_cont.comp hcont_aff).aestronglyMeasurable
        (PiLp.continuous_toLp 2 _).measurable.aemeasurable, ← gaussianRefMeasure_def]
    have hcomp : (fun z : KolmogorovIndex m → ℝ ↦
          f (μ_x + S.toEuclideanLin (WithLp.toLp 2 z))) =
        fun z ↦ (fun u : KolmogorovIndex m → ℝ ↦ f (WithLp.toLp 2 u))
          (μ_x.ofLp + S.mulVec z) := funext fun z ↦ by
      congr 1
    change Integrable (fun z : KolmogorovIndex m → ℝ ↦
      f (μ_x + S.toEuclideanLin (WithLp.toLp 2 z))) _
    rw [hcomp]
    exact (integrable_mul_gaussDensity_iff (m := μ_x.ofLp) hC
      (fun u ↦ f (WithLp.toLp 2 u))).mp
      (integrable_mul_gaussDensity_of_hasPolynomialGrowth hC
        (hf_cont.comp (PiLp.continuous_toLp 2 _)) hf_poly)
  · rw [kolmogorovMeasure_of_nonpos _ _ (not_lt.mp ht)]
    exact integrable_dirac (by simp)

/-- Integrability of any continuous function with `|f y| ≤ C * (1 + ‖y‖ ^ k)` against
`kolmogorovMeasure`. -/
theorem integrable_kolmogorovMeasure_of_norm_bound
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (t : ℝ) (x : KolmogorovSpace m)
    {f : KolmogorovSpace m → ℝ} (hf_cont : Continuous f) {C : ℝ} {k : ℕ}
    (hC_nn : 0 ≤ C) (hb : ∀ y, |f y| ≤ C * (1 + ‖y‖ ^ k)) :
    Integrable f (kolmogorovMeasure A₀ B t x) := by
  refine integrable_kolmogorovMeasure_of_hasPolynomialGrowth hA₀ hB t x hf_cont ?_
  rw [hasPolynomialGrowth_iff]
  let N : ℝ := max 1 (Fintype.card (KolmogorovIndex m) : ℝ)
  have hN : 1 ≤ N := le_max_left _ _
  have hnorm_le (u : KolmogorovIndex m → ℝ) : ‖WithLp.toLp 2 u‖ ≤ Real.sqrt N * ‖u‖ := by
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ N * ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : KolmogorovIndex m, ‖u i‖ ^ 2
          ≤ ∑ _i : KolmogorovIndex m, ‖u‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
        _ = (Fintype.card (KolmogorovIndex m) : ℝ) * ‖u‖ ^ 2 := by simp
        _ ≤ N * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact hsqrt
  refine ⟨C * (Real.sqrt N) ^ k, k, by positivity, fun u ↦ ?_⟩
  have hpow : ‖WithLp.toLp 2 u‖ ^ k ≤ (Real.sqrt N) ^ k * ‖u‖ ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_le u) k
  have h1 : 1 ≤ (Real.sqrt N) ^ k := one_le_pow₀ (by rw [Real.one_le_sqrt]; exact hN)
  calc |f (WithLp.toLp 2 u)| ≤ C * (1 + ‖WithLp.toLp 2 u‖ ^ k) := hb _
    _ ≤ C * ((Real.sqrt N) ^ k + (Real.sqrt N) ^ k * ‖u‖ ^ k) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 hpow) hC_nn
    _ = C * (Real.sqrt N) ^ k * (1 + ‖u‖ ^ k) := by ring

/-! ### 4. Markov Semigroup $P_t$ (`ℝ` and `ℝ≥0∞`) and Chapman–Kolmogorov -/

/-- Markov semigroup $(P_t f)(x) = \int f(y) \, d\mu_{t, x}(y)$ on `KolmogorovSpace m`
(line 135). -/
noncomputable def kolmogorovSemigroup (t : ℝ) (f : KolmogorovSpace m → ℝ)
    (x : KolmogorovSpace m) : ℝ :=
  ∫ y, f y ∂(kolmogorovMeasure A₀ B t x)

lemma kolmogorovSemigroup_def (t : ℝ) (f : KolmogorovSpace m → ℝ) :
    kolmogorovSemigroup A₀ B t f = fun x ↦ ∫ y, f y ∂(kolmogorovMeasure A₀ B t x) := by rfl

@[grind =] lemma kolmogorovSemigroup_apply (t : ℝ) (f : KolmogorovSpace m → ℝ)
    (x : KolmogorovSpace m) :
    kolmogorovSemigroup A₀ B t f x = ∫ y, f y ∂(kolmogorovMeasure A₀ B t x) := by rfl

@[simp] lemma kolmogorovSemigroup_zero (f : KolmogorovSpace m → ℝ) (x : KolmogorovSpace m) :
    kolmogorovSemigroup A₀ B 0 f x = f x := by
  rw [kolmogorovSemigroup_apply, kolmogorovMeasure_zero, integral_dirac]

/-- Extended-real Markov semigroup $P_t^{\infty} f(x) = \int^- f(y) \, d\mu_{t, x}(y)$
for nonnegative observables (avoiding Bochner-integral truncation when $\int f = +\infty$). -/
noncomputable def kolmogorovSemigroupENNReal (t : ℝ) (f : KolmogorovSpace m → ℝ≥0∞)
    (x : KolmogorovSpace m) : ℝ≥0∞ :=
  ∫⁻ y, f y ∂(kolmogorovMeasure A₀ B t x)

lemma kolmogorovSemigroupENNReal_def (t : ℝ) (f : KolmogorovSpace m → ℝ≥0∞) :
    kolmogorovSemigroupENNReal A₀ B t f = fun x ↦ ∫⁻ y, f y ∂(kolmogorovMeasure A₀ B t x) := by rfl

@[grind =] lemma kolmogorovSemigroupENNReal_apply (t : ℝ) (f : KolmogorovSpace m → ℝ≥0∞)
    (x : KolmogorovSpace m) :
    kolmogorovSemigroupENNReal A₀ B t f x = ∫⁻ y, f y ∂(kolmogorovMeasure A₀ B t x) := by rfl

@[simp] lemma kolmogorovSemigroupENNReal_zero (f : KolmogorovSpace m → ℝ≥0∞)
    (x : KolmogorovSpace m) : kolmogorovSemigroupENNReal A₀ B 0 f x = f x := by
  rw [kolmogorovSemigroupENNReal_apply, kolmogorovMeasure_zero, lintegral_dirac]

/-- Exact density integral formula $P_t f(x) = \int h(x, t; y, 0) f(y) \, dy$ (line 135)
for $t > 0$. -/
theorem kolmogorovSemigroup_eq_integral_density {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    (hA₀ : A₀.PosDef) {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    (f : KolmogorovSpace m → ℝ) (x : KolmogorovSpace m) :
    kolmogorovSemigroup A₀ B t f x = ∫ y, kolmogorovDensity A₀ B x t y 0 * f y := by
  rw [kolmogorovSemigroup_apply, kolmogorovMeasure_of_pos _ _ ht]
  have hmeas : Measurable (fun y : KolmogorovSpace m ↦
      ENNReal.ofReal (kolmogorovDensity A₀ B x t y 0)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((continuous_kolmogorovDensity_prod A₀ B ht).comp
        (continuous_const.prodMk continuous_id)).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (kolmogorovDensity_nonneg hA₀ hB t x y)]

/-- Synchronous-coupling expectation identity
$P_t f(x) = \int f(E(-t) x + S_t z) \, d\gamma(z)$ for $t > 0$ and measurable $f$. -/
theorem kolmogorovSemigroup_eq_integral_stdGaussian {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    (hA₀ : A₀.PosDef) {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    (x : KolmogorovSpace m) {f : KolmogorovSpace m → ℝ}
    (hf : AEStronglyMeasurable f (kolmogorovMeasure A₀ B t x)) :
    kolmogorovSemigroup A₀ B t f x =
      ∫ z, f ((kolmogorovExp B (-t)).toEuclideanLin x +
        (posDefFactor (posDef_kolmogorovForwardCov hA₀ hB ht)).toEuclideanLin z)
        ∂(stdGaussian (KolmogorovSpace m)) := by
  rw [kolmogorovMeasure_eq_map_stdGaussian hA₀ hB ht] at hf
  rw [kolmogorovSemigroup_apply, kolmogorovMeasure_eq_map_stdGaussian hA₀ hB ht]
  set S := posDefFactor (posDef_kolmogorovForwardCov hA₀ hB ht)
  have hcont : Continuous (fun z : KolmogorovSpace m ↦
      (kolmogorovExp B (-t)).toEuclideanLin x + S.toEuclideanLin z) :=
    continuous_const.add S.toEuclideanLin.continuous_of_finiteDimensional
  exact integral_map hcont.measurable.aemeasurable hf

/-- Extended-real synchronous-coupling identity for $t > 0$. -/
theorem kolmogorovSemigroupENNReal_eq_lintegral_stdGaussian
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    (x : KolmogorovSpace m) {f : KolmogorovSpace m → ℝ≥0∞}
    (hf : AEMeasurable f (kolmogorovMeasure A₀ B t x)) :
    kolmogorovSemigroupENNReal A₀ B t f x =
      ∫⁻ z, f ((kolmogorovExp B (-t)).toEuclideanLin x +
        (posDefFactor (posDef_kolmogorovForwardCov hA₀ hB ht)).toEuclideanLin z)
        ∂(stdGaussian (KolmogorovSpace m)) := by
  rw [kolmogorovMeasure_eq_map_stdGaussian hA₀ hB ht] at hf
  rw [kolmogorovSemigroupENNReal_apply, kolmogorovMeasure_eq_map_stdGaussian hA₀ hB ht]
  set S := posDefFactor (posDef_kolmogorovForwardCov hA₀ hB ht)
  have hcont : Continuous (fun z : KolmogorovSpace m ↦
      (kolmogorovExp B (-t)).toEuclideanLin x + S.toEuclideanLin z) :=
    continuous_const.add S.toEuclideanLin.continuous_of_finiteDimensional
  exact lintegral_map' hf hcont.measurable.aemeasurable

lemma kolmogorovSemigroup_const {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (t : ℝ) (c : ℝ) (x : KolmogorovSpace m) :
    kolmogorovSemigroup A₀ B t (fun _ ↦ c) x = c := by
  have := isProbabilityMeasure_kolmogorovMeasure hA₀ hB t x
  rw [kolmogorovSemigroup_apply, integral_const, probReal_univ, one_smul]

lemma kolmogorovSemigroup_add {t : ℝ} {f g : KolmogorovSpace m → ℝ} {x : KolmogorovSpace m}
    (hf : Integrable f (kolmogorovMeasure A₀ B t x))
    (hg : Integrable g (kolmogorovMeasure A₀ B t x)) :
    kolmogorovSemigroup A₀ B t (fun y ↦ f y + g y) x =
      kolmogorovSemigroup A₀ B t f x + kolmogorovSemigroup A₀ B t g x :=
  integral_add hf hg

lemma kolmogorovSemigroup_sub {t : ℝ} {f g : KolmogorovSpace m → ℝ} {x : KolmogorovSpace m}
    (hf : Integrable f (kolmogorovMeasure A₀ B t x))
    (hg : Integrable g (kolmogorovMeasure A₀ B t x)) :
    kolmogorovSemigroup A₀ B t (fun y ↦ f y - g y) x =
      kolmogorovSemigroup A₀ B t f x - kolmogorovSemigroup A₀ B t g x :=
  integral_sub hf hg

lemma kolmogorovSemigroup_const_mul (t c : ℝ) (f : KolmogorovSpace m → ℝ)
    (x : KolmogorovSpace m) :
    kolmogorovSemigroup A₀ B t (fun y ↦ c * f y) x = c * kolmogorovSemigroup A₀ B t f x :=
  integral_const_mul c f

lemma kolmogorovSemigroup_nonneg {t : ℝ} {f : KolmogorovSpace m → ℝ} {x : KolmogorovSpace m}
    (hf : ∀ y, 0 ≤ f y) : 0 ≤ kolmogorovSemigroup A₀ B t f x :=
  integral_nonneg hf

lemma kolmogorovSemigroup_mono {t : ℝ} {f g : KolmogorovSpace m → ℝ} {x : KolmogorovSpace m}
    (hf : Integrable f (kolmogorovMeasure A₀ B t x))
    (hg : Integrable g (kolmogorovMeasure A₀ B t x)) (hle : ∀ y, f y ≤ g y) :
    kolmogorovSemigroup A₀ B t f x ≤ kolmogorovSemigroup A₀ B t g x :=
  integral_mono hf hg hle

lemma kolmogorovSemigroup_pos {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} {f : KolmogorovSpace m → ℝ}
    {x : KolmogorovSpace m} (hf_int : Integrable f (kolmogorovMeasure A₀ B t x))
    (hf_pos : ∀ y, 0 < f y) : 0 < kolmogorovSemigroup A₀ B t f x := by
  have := isProbabilityMeasure_kolmogorovMeasure hA₀ hB t x
  rw [kolmogorovSemigroup_apply,
    integral_pos_iff_support_of_nonneg (fun y ↦ (hf_pos y).le) hf_int]
  have hsupp : Function.support f = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun y ↦ (hf_pos y).ne'
  rw [hsupp, measure_univ]; exact zero_lt_one

lemma abs_kolmogorovSemigroup_le {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} {f : KolmogorovSpace m → ℝ}
    {x : KolmogorovSpace m} {M : ℝ} (hb : ∀ y, |f y| ≤ M) :
    |kolmogorovSemigroup A₀ B t f x| ≤ M := by
  have := isProbabilityMeasure_kolmogorovMeasure hA₀ hB t x
  rw [kolmogorovSemigroup_apply]
  have h := norm_integral_le_of_norm_le_const (μ := kolmogorovMeasure A₀ B t x) (f := f) (C := M)
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hb y)
  simpa [Real.norm_eq_abs] using h

/-- Jensen inequality $(P_t f(x))^2 \le P_t(f^2)(x)$ for $f \in L^2(\mu_{t, x})$. -/
theorem sq_kolmogorovSemigroup_le {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} {f : KolmogorovSpace m → ℝ}
    {x : KolmogorovSpace m} (hf : Integrable f (kolmogorovMeasure A₀ B t x))
    (hf2 : Integrable (fun y ↦ f y ^ 2) (kolmogorovMeasure A₀ B t x)) :
    (kolmogorovSemigroup A₀ B t f x) ^ 2 ≤ kolmogorovSemigroup A₀ B t (fun y ↦ f y ^ 2) x := by
  have := isProbabilityMeasure_kolmogorovMeasure hA₀ hB t x
  have hnn : 0 ≤ ∫ y, (f y - kolmogorovSemigroup A₀ B t f x) ^ 2
      ∂(kolmogorovMeasure A₀ B t x) := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun y ↦ (f y - kolmogorovSemigroup A₀ B t f x) ^ 2) =
      fun y ↦ (f y ^ 2 - 2 * kolmogorovSemigroup A₀ B t f x * f y) +
        (kolmogorovSemigroup A₀ B t f x) ^ 2 := funext fun _ ↦ by ring
  rw [hexp,
    integral_add (f := fun y ↦ f y ^ 2 - 2 * kolmogorovSemigroup A₀ B t f x * f y)
      (g := fun _ ↦ (kolmogorovSemigroup A₀ B t f x) ^ 2)
      (hf2.sub (hf.const_mul _)) (integrable_const _),
    integral_sub (f := fun y ↦ f y ^ 2) (g := fun y ↦ 2 * kolmogorovSemigroup A₀ B t f x * f y)
      hf2 (hf.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  simp only [kolmogorovSemigroup_apply] at hnn ⊢
  linarith

lemma kolmogorovSemigroupENNReal_eq_ofReal_of_integrable {t : ℝ} {f : KolmogorovSpace m → ℝ}
    {x : KolmogorovSpace m} (hf_nn : ∀ y, 0 ≤ f y)
    (hf_int : Integrable f (kolmogorovMeasure A₀ B t x)) :
    kolmogorovSemigroupENNReal A₀ B t (fun y ↦ ENNReal.ofReal (f y)) x =
      ENNReal.ofReal (kolmogorovSemigroup A₀ B t f x) :=
  (ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)).symm

/-- **Chapman–Kolmogorov semigroup identity** in $\mathbb{R}$:
$P_s (P_t f)(x) = P_{s + t} f(x)$ for $s, t \ge 0$ and $f \in L^1(\mu_{s + t, x})$. -/
theorem kolmogorovSemigroup_add_time {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {f : KolmogorovSpace m → ℝ} {x : KolmogorovSpace m}
    (hf : Integrable f (kolmogorovMeasure A₀ B (s + t) x)) :
    kolmogorovSemigroup A₀ B s (kolmogorovSemigroup A₀ B t f) x =
      kolmogorovSemigroup A₀ B (s + t) f x := by
  rw [← kolmogorovMeasure_bind_eq hA₀ hB hs ht x] at hf
  rw [kolmogorovSemigroup_apply, kolmogorovSemigroup_apply,
    ← kolmogorovMeasure_bind_eq hA₀ hB hs ht x]
  exact (Measure.integral_bind (measurable_kolmogorovMeasure A₀ B t).aemeasurable hf).symm

/-- **Chapman–Kolmogorov semigroup identity** in $\mathbb{R}_{\ge 0}^\infty$:
$P_s^\infty (P_t^\infty f)(x) = P_{s + t}^\infty f(x)$ for $s, t \ge 0$ and measurable $f$. -/
theorem kolmogorovSemigroupENNReal_add_time {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    (hA₀ : A₀.PosDef) {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {f : KolmogorovSpace m → ℝ≥0∞} (hf : Measurable f) (x : KolmogorovSpace m) :
    kolmogorovSemigroupENNReal A₀ B s (kolmogorovSemigroupENNReal A₀ B t f) x =
      kolmogorovSemigroupENNReal A₀ B (s + t) f x := by
  rw [kolmogorovSemigroupENNReal_apply, kolmogorovSemigroupENNReal_apply,
    ← kolmogorovMeasure_bind_eq hA₀ hB hs ht x]
  exact (Measure.lintegral_bind (measurable_kolmogorovMeasure A₀ B t).aemeasurable
    hf.aemeasurable).symm

end KernelAndMeasure

end Papers.arxiv_2411_13788
