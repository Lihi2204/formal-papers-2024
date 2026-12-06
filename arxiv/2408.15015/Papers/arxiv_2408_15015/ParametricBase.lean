module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v1,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15015.FDivergenceSmooth

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Parametric Exponentially Tilted Channels and Double-Minimization Objectives

Subgradient-parameterized and differentiable exponentially tilted transition channels, output
marginals, scaling coefficients $c[u, r]$, Newton root map $T$, implicit Optimal Alternating
Minimization (OAM) operators, and the extended-real and real double-minimization Lagrangians.

## Main declarations
* `rdpfTiltAWith`, `rdpfTiltA`, `sum_pmf_mul_rdpfTiltAWith_pos`, `sum_pmf_mul_rdpfTiltA_pos`.
* `rdpfTiltedChannelWith`, `rdpfTiltedChannel`, `rdpfTiltedMarginalWith`, `rdpfTiltedMarginal`,
  `rdpfCoeffCWith`, `rdpfCoeffC`, `rdpfCoeffCMaxWith`, `rdpfCoeffCMax`, `namRootMap`,
  `oamNextMarginal`, `oamNextChannel`.
* `rdpfDoubleObj`, `rdpfDoubleObjReal`, `rdpfDoubleObj_eq_coe`, `rdpfDoubleObj_eq_top_iff`,
  `rdpfDoubleObj_le_iff_shift`, `rdpfDoubleObj_marginal_le`, `rdpfDoubleObj_eq_marginal_iff`,
  `channelKL_rdpfTiltedChannelWith_toReal`, `channelKL_rdpfTiltedChannel_toReal`.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Exponential Tilt Kernel, Parametric Tilted Channel, Coefficient Vector, and Root Map -/

section ParametricObjects
variable {X : Type*}

/-- Subgradient-parameterized exponential tilt kernel
$A[u](x, y, s) = \exp(-s_D d(x, y) - s_P g_{\partial f}(p_X(y), u(y)))$. -/
def rdpfTiltAWith (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : X → ℝ) (x y : X) : ℝ :=
  Real.exp (-s_D * d x y - s_P * fDivDualTiltWith f df (p_X y).toReal (u y))

/-- Definitional unfolding of `rdpfTiltAWith`. -/
theorem rdpfTiltAWith_def (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : X → ℝ) (x y : X) : rdpfTiltAWith d f df p_X s_D s_P u x y =
      Real.exp (-s_D * d x y - s_P * fDivDualTiltWith f df (p_X y).toReal (u y)) := by rfl

/-- Strict positivity of `rdpfTiltAWith` at all arguments. -/
theorem rdpfTiltAWith_pos (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : X → ℝ) (x y : X) : 0 < rdpfTiltAWith d f df p_X s_D s_P u x y := by
  rw [rdpfTiltAWith_def]; exact Real.exp_pos _

/-- Nonvanishing of `rdpfTiltAWith` at all arguments. -/
theorem rdpfTiltAWith_ne_zero (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : X → ℝ) (x y : X) : rdpfTiltAWith d f df p_X s_D s_P u x y ≠ 0 :=
  (rdpfTiltAWith_pos d f df p_X s_D s_P u x y).ne'

/-- Logarithm of `rdpfTiltAWith`. -/
@[simp, grind =] theorem log_rdpfTiltAWith (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (u : X → ℝ) (x y : X) :
    Real.log (rdpfTiltAWith d f df p_X s_D s_P u x y) =
      -s_D * d x y - s_P * fDivDualTiltWith f df (p_X y).toReal (u y) := by
  rw [rdpfTiltAWith_def, Real.log_exp]

/-- Exponential tilt kernel $A[u](x, y, s) = \exp(-s_D d(x, y) - s_P g(p_X(y), u(y)))$. -/
def rdpfTiltA (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : X → ℝ) (x y : X) : ℝ :=
  rdpfTiltAWith d f (deriv f) p_X s_D s_P u x y

/-- `rdpfTiltAWith` with `deriv f` coincides with `rdpfTiltA`. -/
@[simp, grind =] theorem rdpfTiltAWith_deriv (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (u : X → ℝ) (x y : X) :
    rdpfTiltAWith d f (deriv f) p_X s_D s_P u x y = rdpfTiltA d f p_X s_D s_P u x y := by rfl

/-- Definitional unfolding of `rdpfTiltA`. -/
theorem rdpfTiltA_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : X → ℝ) (x y : X) : rdpfTiltA d f p_X s_D s_P u x y =
      Real.exp (-s_D * d x y - s_P * fDivDualTilt f (p_X y).toReal (u y)) := by
  rw [rdpfTiltA, rdpfTiltAWith_def, fDivDualTiltWith_deriv]

/-- Strict positivity of `rdpfTiltA` at all arguments. -/
theorem rdpfTiltA_pos (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : X → ℝ) (x y : X) : 0 < rdpfTiltA d f p_X s_D s_P u x y :=
  rdpfTiltAWith_pos d f (deriv f) p_X s_D s_P u x y

/-- Nonvanishing of `rdpfTiltA` at all arguments. -/
theorem rdpfTiltA_ne_zero (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : X → ℝ) (x y : X) : rdpfTiltA d f p_X s_D s_P u x y ≠ 0 :=
  rdpfTiltAWith_ne_zero d f (deriv f) p_X s_D s_P u x y

/-- Logarithm of `rdpfTiltA`. -/
@[simp, grind =] theorem log_rdpfTiltA (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : X → ℝ) (x y : X) : Real.log (rdpfTiltA d f p_X s_D s_P u x y) =
      -s_D * d x y - s_P * fDivDualTilt f (p_X y).toReal (u y) := by
  simpa only [rdpfTiltAWith_deriv, fDivDualTiltWith_deriv] using
    log_rdpfTiltAWith d f (deriv f) p_X s_D s_P u x y
end ParametricObjects

section ParametricFintype
variable {X : Type*} [Fintype X]

private lemma sum_mul_rdpfTiltAWith_pos_of_nonneg {u : X → ℝ} (hu_nn : ∀ i, 0 ≤ u i)
    (hu_pos : ∃ i, 0 < u i) (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : X → ℝ) (x : X) : 0 < ∑ i : X, u i * rdpfTiltAWith d f df p_X s_D s_P v x i := by
  obtain ⟨i₀, hi₀⟩ := hu_pos
  exact lt_of_lt_of_le (mul_pos hi₀ (rdpfTiltAWith_pos d f df p_X s_D s_P v x i₀))
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hu_nn i)
      (rdpfTiltAWith_pos d f df p_X s_D s_P v x i).le) (Finset.mem_univ i₀))

/-- For every prior $h : \mathrm{PMF}\,X$ and auxiliary vector $v : X \to \mathbb{R}$, the
subgradient-tilted partition sum $\sum_{i \in X} h(i) A[v](x, i, s)$ is strictly positive. -/
theorem sum_pmf_mul_rdpfTiltAWith_pos (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (h : PMF X) (v : X → ℝ) (x : X) :
    0 < ∑ i : X, (h i).toReal * rdpfTiltAWith d f df p_X s_D s_P v x i := by
  obtain ⟨i₀, hi₀⟩ := h.support_nonempty
  exact sum_mul_rdpfTiltAWith_pos_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
    ⟨i₀, ENNReal.toReal_pos hi₀ (h.apply_ne_top i₀)⟩ d f df p_X s_D s_P v x

/-- Partition sum positivity for `rdpfTiltA`. -/
theorem sum_pmf_mul_rdpfTiltA_pos (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h : PMF X) (v : X → ℝ) (x : X) :
    0 < ∑ i : X, (h i).toReal * rdpfTiltA d f p_X s_D s_P v x i :=
  sum_pmf_mul_rdpfTiltAWith_pos d f (deriv f) p_X s_D s_P h v x

/-- Subgradient-parameterized exponentially tilted transition channel. -/
def rdpfTiltedChannelWith (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h : PMF X) (v : X → ℝ) : DiscreteChannel X X := fun x ↦
  PMF.ofFintype (fun y ↦ ENNReal.ofReal
    ((h y).toReal * rdpfTiltAWith d f df p_X s_D s_P v x y /
      ∑ i : X, (h i).toReal * rdpfTiltAWith d f df p_X s_D s_P v x i)) (by
    have hZ := sum_pmf_mul_rdpfTiltAWith_pos d f df p_X s_D s_P h v x
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (rdpfTiltAWith_pos d f df p_X s_D s_P v x y).le) hZ.le, ← Finset.sum_div, div_self hZ.ne',
      ENNReal.ofReal_one])

/-- Definitional unfolding of `rdpfTiltedChannelWith`. -/
theorem rdpfTiltedChannelWith_def (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h : PMF X) (v : X → ℝ) (x : X) : rdpfTiltedChannelWith d f df p_X s_D s_P h v x =
      PMF.ofFintype (fun y ↦ ENNReal.ofReal
        ((h y).toReal * rdpfTiltAWith d f df p_X s_D s_P v x y /
          ∑ i : X, (h i).toReal * rdpfTiltAWith d f df p_X s_D s_P v x i)) (by
        have hZ := sum_pmf_mul_rdpfTiltAWith_pos d f df p_X s_D s_P h v x
        rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg
          (rdpfTiltAWith_pos d f df p_X s_D s_P v x y).le) hZ.le, ← Finset.sum_div,
          div_self hZ.ne', ENNReal.ofReal_one]) := by rfl

/-- Coordinate evaluation of `rdpfTiltedChannelWith`. -/
@[simp, grind =] theorem rdpfTiltedChannelWith_apply (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (h : PMF X) (v : X → ℝ) (x y : X) :
    rdpfTiltedChannelWith d f df p_X s_D s_P h v x y = ENNReal.ofReal
      ((h y).toReal * rdpfTiltAWith d f df p_X s_D s_P v x y /
        ∑ i : X, (h i).toReal * rdpfTiltAWith d f df p_X s_D s_P v x i) := by
  rw [rdpfTiltedChannelWith_def, PMF.ofFintype_apply]

/-- Real-valued transition probability of `rdpfTiltedChannelWith`. -/
theorem rdpfTiltedChannelWith_toReal (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (h : PMF X) (v : X → ℝ) (x y : X) :
    (rdpfTiltedChannelWith d f df p_X s_D s_P h v x y).toReal =
      (h y).toReal * rdpfTiltAWith d f df p_X s_D s_P v x y /
        ∑ i : X, (h i).toReal * rdpfTiltAWith d f df p_X s_D s_P v x i :=
  ENNReal.toReal_ofReal (div_nonneg (mul_nonneg ENNReal.toReal_nonneg
    (rdpfTiltAWith_pos d f df p_X s_D s_P v x y).le)
    (sum_pmf_mul_rdpfTiltAWith_pos d f df p_X s_D s_P h v x).le)

/-- Support characterization of `rdpfTiltedChannelWith`. -/
theorem rdpfTiltedChannelWith_eq_zero_iff (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (h : PMF X) (v : X → ℝ) (x y : X) :
    rdpfTiltedChannelWith d f df p_X s_D s_P h v x y = 0 ↔ h y = 0 := by
  have hZ := sum_pmf_mul_rdpfTiltAWith_pos d f df p_X s_D s_P h v x
  have hA := rdpfTiltAWith_pos d f df p_X s_D s_P v x y
  rw [rdpfTiltedChannelWith_apply, ENNReal.ofReal_eq_zero]
  refine ⟨fun hle ↦ ?_, fun hy0 ↦ by simp [hy0]⟩
  by_contra hy_ne
  exact not_lt_of_ge hle (div_pos (mul_pos (ENNReal.toReal_pos hy_ne (h.apply_ne_top y)) hA) hZ)

/-- Parametric exponentially tilted transition channel
$Q(y \mid x) = \frac{h(y) A[v](x, y, s)}{\sum_{i \in X} h(i) A[v](x, i, s)}$. -/
def rdpfTiltedChannel (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h : PMF X) (v : X → ℝ) : DiscreteChannel X X :=
  rdpfTiltedChannelWith d f (deriv f) p_X s_D s_P h v

/-- `rdpfTiltedChannelWith` with `deriv f` coincides with `rdpfTiltedChannel`. -/
@[simp, grind =] theorem rdpfTiltedChannelWith_deriv (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (h : PMF X) (v : X → ℝ) :
    rdpfTiltedChannelWith d f (deriv f) p_X s_D s_P h v =
      rdpfTiltedChannel d f p_X s_D s_P h v := by rfl

/-- Definitional unfolding of `rdpfTiltedChannel`. -/
theorem rdpfTiltedChannel_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h : PMF X) (v : X → ℝ) (x : X) : rdpfTiltedChannel d f p_X s_D s_P h v x =
      rdpfTiltedChannelWith d f (deriv f) p_X s_D s_P h v x := by rfl

/-- Coordinate evaluation of `rdpfTiltedChannel`. -/
@[simp, grind =] theorem rdpfTiltedChannel_apply (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (h : PMF X) (v : X → ℝ) (x y : X) :
    rdpfTiltedChannel d f p_X s_D s_P h v x y = ENNReal.ofReal
      ((h y).toReal * rdpfTiltA d f p_X s_D s_P v x y /
        ∑ i : X, (h i).toReal * rdpfTiltA d f p_X s_D s_P v x i) :=
  rdpfTiltedChannelWith_apply d f (deriv f) p_X s_D s_P h v x y

/-- Real-valued transition probability of `rdpfTiltedChannel`. -/
theorem rdpfTiltedChannel_toReal (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (h : PMF X) (v : X → ℝ) (x y : X) :
    (rdpfTiltedChannel d f p_X s_D s_P h v x y).toReal =
      (h y).toReal * rdpfTiltA d f p_X s_D s_P v x y /
        ∑ i : X, (h i).toReal * rdpfTiltA d f p_X s_D s_P v x i :=
  rdpfTiltedChannelWith_toReal d f (deriv f) p_X s_D s_P h v x y

/-- Support characterization of `rdpfTiltedChannel`. -/
theorem rdpfTiltedChannel_eq_zero_iff (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (h : PMF X) (v : X → ℝ) (x y : X) :
    rdpfTiltedChannel d f p_X s_D s_P h v x y = 0 ↔ h y = 0 :=
  rdpfTiltedChannelWith_eq_zero_iff d f (deriv f) p_X s_D s_P h v x y

/-- Induced output marginal of `rdpfTiltedChannelWith`. -/
def rdpfTiltedMarginalWith (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h : PMF X) (v : X → ℝ) : PMF X :=
  channelOutputPMF p_X (rdpfTiltedChannelWith d f df p_X s_D s_P h v)

/-- Definitional unfolding of `rdpfTiltedMarginalWith`. -/
theorem rdpfTiltedMarginalWith_def (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h : PMF X) (v : X → ℝ) : rdpfTiltedMarginalWith d f df p_X s_D s_P h v =
      channelOutputPMF p_X (rdpfTiltedChannelWith d f df p_X s_D s_P h v) := by rfl

/-- Induced tilted output marginal $q_Y = \sum_x p_X(x) Q(\cdot \mid x)$ of `rdpfTiltedChannel`. -/
def rdpfTiltedMarginal (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h : PMF X) (v : X → ℝ) : PMF X :=
  rdpfTiltedMarginalWith d f (deriv f) p_X s_D s_P h v

/-- `rdpfTiltedMarginalWith` with `deriv f` coincides with `rdpfTiltedMarginal`. -/
@[simp, grind =] theorem rdpfTiltedMarginalWith_deriv (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (h : PMF X) (v : X → ℝ) :
    rdpfTiltedMarginalWith d f (deriv f) p_X s_D s_P h v =
      rdpfTiltedMarginal d f p_X s_D s_P h v := by rfl

/-- Definitional unfolding of `rdpfTiltedMarginal`. -/
theorem rdpfTiltedMarginal_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h : PMF X) (v : X → ℝ) : rdpfTiltedMarginal d f p_X s_D s_P h v =
      channelOutputPMF p_X (rdpfTiltedChannel d f p_X s_D s_P h v) := by rfl

/-- Subgradient-parameterized scaling coefficient functional
$c[u, r](y) = \sum_{x \in X} \frac{p_X(x) A[r](x, y, s)}{\sum_{i \in X} u(i) A[r](x, i, s)}$. -/
def rdpfCoeffCWith (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u r : X → ℝ) (y : X) : ℝ :=
  ∑ x : X, (p_X x).toReal * rdpfTiltAWith d f df p_X s_D s_P r x y /
    ∑ i : X, u i * rdpfTiltAWith d f df p_X s_D s_P r x i

/-- Definitional unfolding of `rdpfCoeffCWith`. -/
theorem rdpfCoeffCWith_def (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u r : X → ℝ) (y : X) : rdpfCoeffCWith d f df p_X s_D s_P u r y =
      ∑ x : X, (p_X x).toReal * rdpfTiltAWith d f df p_X s_D s_P r x y /
        ∑ i : X, u i * rdpfTiltAWith d f df p_X s_D s_P r x i := by rfl

/-- Scaling coefficient functional `rdpfCoeffC` specialized to `deriv f`. -/
def rdpfCoeffC (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u r : X → ℝ) (y : X) : ℝ :=
  rdpfCoeffCWith d f (deriv f) p_X s_D s_P u r y

/-- `rdpfCoeffCWith` with `deriv f` coincides with `rdpfCoeffC`. -/
@[simp, grind =] theorem rdpfCoeffCWith_deriv (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (u r : X → ℝ) (y : X) :
    rdpfCoeffCWith d f (deriv f) p_X s_D s_P u r y = rdpfCoeffC d f p_X s_D s_P u r y := by rfl

/-- Definitional unfolding of `rdpfCoeffC`. -/
theorem rdpfCoeffC_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u r : X → ℝ) (y : X) : rdpfCoeffC d f p_X s_D s_P u r y =
      ∑ x : X, (p_X x).toReal * rdpfTiltA d f p_X s_D s_P r x y /
        ∑ i : X, u i * rdpfTiltA d f p_X s_D s_P r x i := by rfl

/-- Strict positivity of `rdpfCoeffCWith` whenever $u \ge 0$ has a positive coordinate. -/
theorem rdpfCoeffCWith_pos_of_nonneg {u : X → ℝ} (hu_nn : ∀ i, 0 ≤ u i) (hu_pos : ∃ i, 0 < u i)
    (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ) (r : X → ℝ) (y : X) :
    0 < rdpfCoeffCWith d f df p_X s_D s_P u r y := by
  obtain ⟨x₀, hx₀⟩ := p_X.support_nonempty; rw [rdpfCoeffCWith_def]
  exact lt_of_lt_of_le (div_pos (mul_pos (ENNReal.toReal_pos hx₀ (p_X.apply_ne_top x₀))
    (rdpfTiltAWith_pos d f df p_X s_D s_P r x₀ y))
    (sum_mul_rdpfTiltAWith_pos_of_nonneg hu_nn hu_pos d f df p_X s_D s_P r x₀))
    (Finset.single_le_sum (fun x _ ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (rdpfTiltAWith_pos d f df p_X s_D s_P r x y).le)
      (sum_mul_rdpfTiltAWith_pos_of_nonneg hu_nn hu_pos d f df p_X s_D s_P r x).le)
      (Finset.mem_univ x₀))

/-- Strict positivity of `rdpfCoeffC` whenever $u \ge 0$ has at least one positive coordinate. -/
theorem rdpfCoeffC_pos_of_nonneg {u : X → ℝ} (hu_nn : ∀ i, 0 ≤ u i) (hu_pos : ∃ i, 0 < u i)
    (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ) (r : X → ℝ) (y : X) :
    0 < rdpfCoeffC d f p_X s_D s_P u r y :=
  rdpfCoeffCWith_pos_of_nonneg hu_nn hu_pos d f (deriv f) p_X s_D s_P r y

/-- Strict positivity of `rdpfCoeffCWith` when the first argument comes from a `PMF X`. -/
theorem rdpfCoeffCWith_pos (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h : PMF X) (r : X → ℝ) (y : X) :
    0 < rdpfCoeffCWith d f df p_X s_D s_P (fun i ↦ (h i).toReal) r y := by
  obtain ⟨i₀, hi₀⟩ := h.support_nonempty
  exact rdpfCoeffCWith_pos_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
    ⟨i₀, ENNReal.toReal_pos hi₀ (h.apply_ne_top i₀)⟩ d f df p_X s_D s_P r y

/-- Strict positivity of `rdpfCoeffC` when the first argument comes from a `PMF X`. -/
theorem rdpfCoeffC_pos (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h : PMF X) (r : X → ℝ) (y : X) :
    0 < rdpfCoeffC d f p_X s_D s_P (fun i ↦ (h i).toReal) r y :=
  rdpfCoeffCWith_pos d f (deriv f) p_X s_D s_P h r y

/-- Multiplicative marginal-to-prior relation for `rdpfTiltedMarginalWith`. -/
theorem rdpfTiltedMarginalWith_toReal_eq_mul_rdpfCoeffCWith (d : X → X → ℝ) (f df : ℝ → ℝ)
    (p_X : PMF X) (s_D s_P : ℝ) (h : PMF X) (v : X → ℝ) (y : X) :
    (rdpfTiltedMarginalWith d f df p_X s_D s_P h v y).toReal =
      (h y).toReal * rdpfCoeffCWith d f df p_X s_D s_P (fun i ↦ (h i).toReal) v y := by
  rw [rdpfTiltedMarginalWith_def, toReal_channelOutputPMF_apply, rdpfCoeffCWith_def,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [rdpfTiltedChannelWith_toReal]; ring

/-- Multiplicative marginal-to-prior relation $(q_Y[h, v])(y) = h(y) \, c[h, v](y)$. -/
theorem rdpfTiltedMarginal_toReal_eq_mul_rdpfCoeffC (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (h : PMF X) (v : X → ℝ) (y : X) :
    (rdpfTiltedMarginal d f p_X s_D s_P h v y).toReal =
      (h y).toReal * rdpfCoeffC d f p_X s_D s_P (fun i ↦ (h i).toReal) v y :=
  rdpfTiltedMarginalWith_toReal_eq_mul_rdpfCoeffCWith d f (deriv f) p_X s_D s_P h v y

/-- Division form for `rdpfTiltedMarginalWith` whenever $h(y) \neq 0$. -/
theorem rdpfTiltedMarginalWith_div_eq_rdpfCoeffCWith (d : X → X → ℝ) (f df : ℝ → ℝ)
    (p_X : PMF X) (s_D s_P : ℝ) {h : PMF X} (v : X → ℝ) {y : X} (hy : h y ≠ 0) :
    (rdpfTiltedMarginalWith d f df p_X s_D s_P h v y).toReal / (h y).toReal =
      rdpfCoeffCWith d f df p_X s_D s_P (fun i ↦ (h i).toReal) v y := by
  rw [rdpfTiltedMarginalWith_toReal_eq_mul_rdpfCoeffCWith,
    mul_div_cancel_left₀ _ (ENNReal.toReal_pos hy (h.apply_ne_top y)).ne']

/-- Division form $\frac{(q_Y[h, v])(y)}{h(y)} = c[h, v](y)$ whenever $h(y) \neq 0$. -/
theorem rdpfTiltedMarginal_div_eq_rdpfCoeffC (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) {h : PMF X} (v : X → ℝ) {y : X} (hy : h y ≠ 0) :
    (rdpfTiltedMarginal d f p_X s_D s_P h v y).toReal / (h y).toReal =
      rdpfCoeffC d f p_X s_D s_P (fun i ↦ (h i).toReal) v y :=
  rdpfTiltedMarginalWith_div_eq_rdpfCoeffCWith d f (deriv f) p_X s_D s_P v hy

/-- Support characterization of `rdpfTiltedMarginalWith`. -/
@[simp, grind =] theorem rdpfTiltedMarginalWith_eq_zero_iff (d : X → X → ℝ) (f df : ℝ → ℝ)
    (p_X : PMF X) (s_D s_P : ℝ) (h : PMF X) (v : X → ℝ) (y : X) :
    rdpfTiltedMarginalWith d f df p_X s_D s_P h v y = 0 ↔ h y = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hy0 ↦ ?_⟩
  · have htr : (rdpfTiltedMarginalWith d f df p_X s_D s_P h v y).toReal = 0 := by simp [h0]
    rw [rdpfTiltedMarginalWith_toReal_eq_mul_rdpfCoeffCWith, mul_eq_zero] at htr
    exact ((ENNReal.toReal_eq_zero_iff (h y)).mp
      (htr.resolve_right (rdpfCoeffCWith_pos d f df p_X s_D s_P h v y).ne')).resolve_right
      (h.apply_ne_top y)
  · rw [rdpfTiltedMarginalWith_def, channelOutputPMF_apply_fintype]
    exact Finset.sum_eq_zero fun x _ ↦ by simp [hy0]

/-- Support characterization of `rdpfTiltedMarginal`. -/
@[simp, grind =] theorem rdpfTiltedMarginal_eq_zero_iff (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (h : PMF X) (v : X → ℝ) (y : X) :
    rdpfTiltedMarginal d f p_X s_D s_P h v y = 0 ↔ h y = 0 :=
  rdpfTiltedMarginalWith_eq_zero_iff d f (deriv f) p_X s_D s_P h v y

/-- Normalization identity $\sum_{y \in X} u(y) \, c[u, r](y) = 1$ for `rdpfCoeffCWith`. -/
theorem sum_mul_rdpfCoeffCWith_eq_one_of_nonneg {u : X → ℝ} (hu_nn : ∀ i, 0 ≤ u i)
    (hu_pos : ∃ i, 0 < u i) (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (r : X → ℝ) : ∑ y : X, u y * rdpfCoeffCWith d f df p_X s_D s_P u r y = 1 := by
  simp_rw [rdpfCoeffCWith_def, Finset.mul_sum]; rw [Finset.sum_comm]
  have hrow (x : X) : ∑ y : X, u y * ((p_X x).toReal * rdpfTiltAWith d f df p_X s_D s_P r x y /
      ∑ i : X, u i * rdpfTiltAWith d f df p_X s_D s_P r x i) = (p_X x).toReal := by
    have hZ := sum_mul_rdpfTiltAWith_pos_of_nonneg hu_nn hu_pos d f df p_X s_D s_P r x
    have heq : ∀ y : X, u y * ((p_X x).toReal * rdpfTiltAWith d f df p_X s_D s_P r x y /
        ∑ i : X, u i * rdpfTiltAWith d f df p_X s_D s_P r x i) =
        (p_X x).toReal * (u y * rdpfTiltAWith d f df p_X s_D s_P r x y) /
          ∑ i : X, u i * rdpfTiltAWith d f df p_X s_D s_P r x i := fun y ↦ by ring
    simp_rw [heq, ← Finset.sum_div, ← Finset.mul_sum]; exact mul_div_cancel_right₀ _ hZ.ne'
  rw [Finset.sum_congr rfl fun x _ ↦ hrow x, p_X.sum_toReal_eq_one]

/-- Normalization identity $\sum_{y \in X} u(y) \, c[u, r](y) = 1$ for $u \ge 0$ with
$u \not\equiv 0$. -/
theorem sum_mul_rdpfCoeffC_eq_one_of_nonneg {u : X → ℝ} (hu_nn : ∀ i, 0 ≤ u i)
    (hu_pos : ∃ i, 0 < u i) (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (r : X → ℝ) : ∑ y : X, u y * rdpfCoeffC d f p_X s_D s_P u r y = 1 :=
  sum_mul_rdpfCoeffCWith_eq_one_of_nonneg hu_nn hu_pos d f (deriv f) p_X s_D s_P r

/-- Normalization identity $\sum_{y \in X} h(y) \, c[h, r](y) = 1$ for `rdpfCoeffCWith`. -/
theorem sum_mul_rdpfCoeffCWith_eq_one (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h : PMF X) (r : X → ℝ) :
    ∑ y : X, (h y).toReal * rdpfCoeffCWith d f df p_X s_D s_P (fun i ↦ (h i).toReal) r y = 1 := by
  simp_rw [← rdpfTiltedMarginalWith_toReal_eq_mul_rdpfCoeffCWith]
  exact (rdpfTiltedMarginalWith d f df p_X s_D s_P h r).sum_toReal_eq_one

/-- Normalization identity $\sum_{y \in X} h(y) \, c[h, r](y) = 1$ for any $h : \mathrm{PMF}\,X$. -/
theorem sum_mul_rdpfCoeffC_eq_one (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h : PMF X) (r : X → ℝ) :
    ∑ y : X, (h y).toReal * rdpfCoeffC d f p_X s_D s_P (fun i ↦ (h i).toReal) r y = 1 :=
  sum_mul_rdpfCoeffCWith_eq_one d f (deriv f) p_X s_D s_P h r

/-- Subgradient-parameterized maximum scaling coefficient
$c_{\max}[u, r] = \max_{y \in X} c[u, r](y)$. -/
def rdpfCoeffCMaxWith (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u r : X → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨p_X.support_nonempty.some⟩)
    (rdpfCoeffCWith d f df p_X s_D s_P u r)

/-- Definitional unfolding of `rdpfCoeffCMaxWith`. -/
theorem rdpfCoeffCMaxWith_def (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u r : X → ℝ) : rdpfCoeffCMaxWith d f df p_X s_D s_P u r =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨p_X.support_nonempty.some⟩)
        (rdpfCoeffCWith d f df p_X s_D s_P u r) := by rfl

/-- Maximum scaling coefficient $c_{\max}[u, r] = \max_{y \in X} c[u, r](y)$. -/
def rdpfCoeffCMax (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ) (u r : X → ℝ) : ℝ :=
  rdpfCoeffCMaxWith d f (deriv f) p_X s_D s_P u r

/-- `rdpfCoeffCMaxWith` with `deriv f` coincides with `rdpfCoeffCMax`. -/
@[simp, grind =] theorem rdpfCoeffCMaxWith_deriv (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (u r : X → ℝ) :
    rdpfCoeffCMaxWith d f (deriv f) p_X s_D s_P u r =
      rdpfCoeffCMax d f p_X s_D s_P u r := by rfl

/-- Definitional unfolding of `rdpfCoeffCMax`. -/
theorem rdpfCoeffCMax_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u r : X → ℝ) : rdpfCoeffCMax d f p_X s_D s_P u r =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨p_X.support_nonempty.some⟩)
        (rdpfCoeffC d f p_X s_D s_P u r) := by rfl

/-- Every coordinate of `rdpfCoeffCWith` is bounded above by `rdpfCoeffCMaxWith`. -/
theorem le_rdpfCoeffCMaxWith (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u r : X → ℝ) (y : X) :
    rdpfCoeffCWith d f df p_X s_D s_P u r y ≤ rdpfCoeffCMaxWith d f df p_X s_D s_P u r :=
  Finset.le_sup' (rdpfCoeffCWith d f df p_X s_D s_P u r) (Finset.mem_univ y)

/-- Every coordinate of `rdpfCoeffC` is bounded above by `rdpfCoeffCMax`. -/
theorem le_rdpfCoeffCMax (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u r : X → ℝ) (y : X) :
    rdpfCoeffC d f p_X s_D s_P u r y ≤ rdpfCoeffCMax d f p_X s_D s_P u r :=
  le_rdpfCoeffCMaxWith d f (deriv f) p_X s_D s_P u r y

/-- Upper-bound characterization of `rdpfCoeffCMaxWith`. -/
@[simp, grind =] theorem rdpfCoeffCMaxWith_le_iff (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (u r : X → ℝ) (B : ℝ) :
    rdpfCoeffCMaxWith d f df p_X s_D s_P u r ≤ B ↔
      ∀ y : X, rdpfCoeffCWith d f df p_X s_D s_P u r y ≤ B := by
  rw [rdpfCoeffCMaxWith_def, Finset.sup'_le_iff]
  exact ⟨fun h y ↦ h y (Finset.mem_univ y), fun h y _ ↦ h y⟩

/-- Upper-bound characterization of `rdpfCoeffCMax`. -/
@[simp, grind =] theorem rdpfCoeffCMax_le_iff (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (u r : X → ℝ) (B : ℝ) :
    rdpfCoeffCMax d f p_X s_D s_P u r ≤ B ↔ ∀ y : X, rdpfCoeffC d f p_X s_D s_P u r y ≤ B :=
  rdpfCoeffCMaxWith_le_iff d f (deriv f) p_X s_D s_P u r B

/-- For any $h : \mathrm{PMF}\,X$ and $r : X \to \mathbb{R}$, $1 \le c_{\max}[h, r]$. -/
theorem one_le_rdpfCoeffCMaxWith (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h : PMF X) (r : X → ℝ) :
    1 ≤ rdpfCoeffCMaxWith d f df p_X s_D s_P (fun i ↦ (h i).toReal) r := by
  calc (1 : ℝ) = ∑ y : X, (h y).toReal *
        rdpfCoeffCWith d f df p_X s_D s_P (fun i ↦ (h i).toReal) r y :=
      (sum_mul_rdpfCoeffCWith_eq_one d f df p_X s_D s_P h r).symm
    _ ≤ ∑ y : X, (h y).toReal *
        rdpfCoeffCMaxWith d f df p_X s_D s_P (fun i ↦ (h i).toReal) r :=
      Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
        (le_rdpfCoeffCMaxWith d f df p_X s_D s_P _ r y) ENNReal.toReal_nonneg
    _ = rdpfCoeffCMaxWith d f df p_X s_D s_P (fun i ↦ (h i).toReal) r := by
      rw [← Finset.sum_mul, h.sum_toReal_eq_one, one_mul]

/-- For any $h : \mathrm{PMF}\,X$ and $r : X \to \mathbb{R}$, $1 \le c_{\max}[h, r]$. -/
theorem one_le_rdpfCoeffCMax (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h : PMF X) (r : X → ℝ) :
    1 ≤ rdpfCoeffCMax d f p_X s_D s_P (fun i ↦ (h i).toReal) r :=
  one_le_rdpfCoeffCMaxWith d f (deriv f) p_X s_D s_P h r

/-- Newton root-finding functional $T[h, u](i) = u(i) - h(i) \, c[h, u](i)$. -/
def namRootMap (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) (i : X) : ℝ :=
  u i - h i * rdpfCoeffC d f p_X s_D s_P h u i

/-- Definitional unfolding of `namRootMap`. -/
theorem namRootMap_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) (i : X) :
    namRootMap d f p_X s_D s_P h u i = u i - h i * rdpfCoeffC d f p_X s_D s_P h u i := by rfl

/-- $q$ satisfies $T[h, q] = 0$ iff $q = \mathrm{rdpfTiltedMarginal}\,d\,f\,p_X\,s_D\,s_P\,h\,q$. -/
theorem namRootMap_eq_zero_iff (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h q : PMF X) :
    namRootMap d f p_X s_D s_P (fun i ↦ (h i).toReal) (fun i ↦ (q i).toReal) = 0 ↔
      q = rdpfTiltedMarginal d f p_X s_D s_P h (fun i ↦ (q i).toReal) := by
  rw [funext_iff, PMF.ext_iff]; refine forall_congr' fun y ↦ ?_
  rw [Pi.zero_apply, namRootMap_def, sub_eq_zero, ← rdpfTiltedMarginal_toReal_eq_mul_rdpfCoeffC,
    ENNReal.toReal_eq_toReal_iff' (q.apply_ne_top y) ((rdpfTiltedMarginal ..).apply_ne_top y)]

/-- Implicit OAM output marginal $q_Y[h] \in \mathrm{PMF}\,X$ solving
$q_Y[h] = \mathrm{rdpfTiltedMarginal}\,d\,f\,p_X\,s_D\,s_P\,h\,q_Y[h]$ when solvable, and
defaulting to `rdpfTiltedMarginal d f p_X s_D s_P h (fun y ↦ (h y).toReal)` otherwise. -/
def oamNextMarginal (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ) (h : PMF X) : PMF X :=
  @dite (PMF X) (∃ q : PMF X, q = rdpfTiltedMarginal d f p_X s_D s_P h (fun y ↦ (q y).toReal))
    (Classical.propDecidable _) (fun hex ↦ Classical.choose hex)
    (fun _ ↦ rdpfTiltedMarginal d f p_X s_D s_P h (fun y ↦ (h y).toReal))

/-- Definitional unfolding of `oamNextMarginal`. -/
theorem oamNextMarginal_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ) (h : PMF X) :
    oamNextMarginal d f p_X s_D s_P h =
      @dite (PMF X) (∃ q : PMF X, q = rdpfTiltedMarginal d f p_X s_D s_P h (fun y ↦ (q y).toReal))
        (Classical.propDecidable _) (fun hex ↦ Classical.choose hex)
        (fun _ ↦ rdpfTiltedMarginal d f p_X s_D s_P h (fun y ↦ (h y).toReal)) := by rfl

/-- Implicit OAM channel update
$Q[h] = \mathrm{rdpfTiltedChannel}\,d\,f\,p_X\,s_D\,s_P\,h\,q_Y[h]$. -/
def oamNextChannel (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h : PMF X) : DiscreteChannel X X :=
  rdpfTiltedChannel d f p_X s_D s_P h (fun y ↦ (oamNextMarginal d f p_X s_D s_P h y).toReal)

/-- Definitional unfolding of `oamNextChannel`. -/
theorem oamNextChannel_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ) (h : PMF X) :
    oamNextChannel d f p_X s_D s_P h =
      rdpfTiltedChannel d f p_X s_D s_P h
        (fun y ↦ (oamNextMarginal d f p_X s_D s_P h y).toReal) := by rfl

end ParametricFintype

/-! ### 2. Double-Minimization Lagrangians and Tilted-Channel KL Identities -/

section DoubleObjMeasurable
variable {X : Type*} [Fintype X] [MeasurableSpace X]

/-- Extended-real double-minimization objective
$D_{\mathrm{KL}}(p_X Q \Vert p_X \otimes h) + s_D (\mathbb{E}_{p_X Q}[d] - D) +
s_P (D_f(p_X \Vert q_Y) - P)$ valued in $\overline{\mathbb{R}}$. -/
def rdpfDoubleObj (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (D P s_D s_P : ℝ)
    (Q : DiscreteChannel X X) (h : PMF X) : EReal :=
  ((channelKL p_X Q h + ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Q) :
    ℝ≥0∞) : EReal) + ((s_D * (expectedDistortion p_X Q d - D) - s_P * P : ℝ) : EReal)

/-- Definitional unfolding of `rdpfDoubleObj`. -/
theorem rdpfDoubleObj_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (D P s_D s_P : ℝ)
    (Q : DiscreteChannel X X) (h : PMF X) : rdpfDoubleObj d f p_X D P s_D s_P Q h =
      ((channelKL p_X Q h + ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Q) :
        ℝ≥0∞) : EReal) +
        ((s_D * (expectedDistortion p_X Q d - D) - s_P * P : ℝ) : EReal) := by rfl

/-- Real-valued double-minimization objective on finite-divergence pairs $(Q, h)$. -/
def rdpfDoubleObjReal (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (D P s_D s_P : ℝ)
    (Q : DiscreteChannel X X) (h : PMF X) : ℝ :=
  (channelKL p_X Q h).toReal + s_D * (expectedDistortion p_X Q d - D) +
    s_P * (pmfFDivReal f p_X (channelOutputPMF p_X Q) - P)

/-- Definitional unfolding of `rdpfDoubleObjReal`. -/
theorem rdpfDoubleObjReal_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (D P s_D s_P : ℝ)
    (Q : DiscreteChannel X X) (h : PMF X) : rdpfDoubleObjReal d f p_X D P s_D s_P Q h =
      (channelKL p_X Q h).toReal + s_D * (expectedDistortion p_X Q d - D) +
        s_P * (pmfFDivReal f p_X (channelOutputPMF p_X Q) - P) := by rfl

/-- Exact coercion bridge between `rdpfDoubleObj` and `rdpfDoubleObjReal` on finite pairs. -/
theorem rdpfDoubleObj_eq_coe (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (D P : ℝ)
    {s_D s_P : ℝ} (hsP : 0 ≤ s_P) {Q : DiscreteChannel X X} {h : PMF X}
    (hKL : channelKL p_X Q h ≠ ⊤)
    (hDiv : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Q) ≠ ⊤) :
    rdpfDoubleObj d f p_X D P s_D s_P Q h =
      ((rdpfDoubleObjReal d f p_X D P s_D s_P Q h : ℝ) : EReal) := by
  have hsum_ne := ENNReal.add_ne_top.mpr ⟨hKL, hDiv⟩
  rw [rdpfDoubleObj_def, ← EReal.coe_ennreal_toReal hsum_ne, ← EReal.coe_add,
    ENNReal.toReal_add hKL hDiv, ENNReal.toReal_mul, ENNReal.toReal_ofReal hsP,
    ← pmfFDivReal_def, rdpfDoubleObjReal_def]
  congr 1; ring

/-- Characterization of when `rdpfDoubleObj` takes the value `⊤`. -/
theorem rdpfDoubleObj_eq_top_iff (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (D P s_D s_P : ℝ)
    (Q : DiscreteChannel X X) (h : PMF X) :
    rdpfDoubleObj d f p_X D P s_D s_P Q h = ⊤ ↔
      channelKL p_X Q h = ⊤ ∨ ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Q) = ⊤ := by
  rw [rdpfDoubleObj_def, ← ENNReal.add_eq_top]
  set A := channelKL p_X Q h + ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Q)
  refine ⟨fun htop ↦ ?_, fun hA ↦ by rw [hA, EReal.coe_ennreal_top, EReal.top_add_coe]⟩
  by_contra hne; rw [← EReal.coe_ennreal_toReal hne, ← EReal.coe_add] at htop
  exact EReal.coe_ne_top _ htop

/-- Shifting $(D, P)$ shifts `rdpfDoubleObj` by an additive real constant, preserving minimizers. -/
theorem rdpfDoubleObj_le_iff_shift (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (D₁ P₁ D₂ P₂ s_D s_P : ℝ) (Q₁ Q₂ : DiscreteChannel X X) (h₁ h₂ : PMF X) :
    rdpfDoubleObj d f p_X D₁ P₁ s_D s_P Q₁ h₁ ≤ rdpfDoubleObj d f p_X D₁ P₁ s_D s_P Q₂ h₂ ↔
      rdpfDoubleObj d f p_X D₂ P₂ s_D s_P Q₁ h₁ ≤ rdpfDoubleObj d f p_X D₂ P₂ s_D s_P Q₂ h₂ := by
  have hshift (Q : DiscreteChannel X X) (h : PMF X) : rdpfDoubleObj d f p_X D₂ P₂ s_D s_P Q h =
      rdpfDoubleObj d f p_X D₁ P₁ s_D s_P Q h +
        ((s_D * (D₁ - D₂) + s_P * (P₁ - P₂) : ℝ) : EReal) := by
    rw [rdpfDoubleObj_def, rdpfDoubleObj_def, add_assoc, ← EReal.coe_add]; congr 2; ring
  rw [hshift Q₁ h₁, hshift Q₂ h₂]
  refine ⟨fun h ↦ add_le_add_left h _, fun h ↦ ?_⟩
  have h' := add_le_add_left h ((-(s_D * (D₁ - D₂) + s_P * (P₁ - P₂)) : ℝ) : EReal)
  simpa only [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] using h'

/-- For fixed channel $Q$, `h ↦ rdpfDoubleObj d f p_X D P s_D s_P Q h` is minimized at
$h = \mathrm{channelOutputPMF}\,p_X\,Q$. -/
theorem rdpfDoubleObj_marginal_le (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (D P s_D s_P : ℝ)
    (Q : DiscreteChannel X X) (h : PMF X) :
    rdpfDoubleObj d f p_X D P s_D s_P Q (channelOutputPMF p_X Q) ≤
      rdpfDoubleObj d f p_X D P s_D s_P Q h := by
  rw [rdpfDoubleObj_def, rdpfDoubleObj_def]
  have hle : channelKL p_X Q (channelOutputPMF p_X Q) ≤ channelKL p_X Q h := by
    rw [← channelMutualInfoENN_eq_channelKL_outputPMF, channelKL_eq_channelMutualInfoENN_add_klDiv]
    exact le_self_add
  exact add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (add_le_add_left hle _)) _
end DoubleObjMeasurable

section TiltedChannelKL
variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- When `ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Q) ≠ ⊤`,
$h = \mathrm{channelOutputPMF}\,p_X\,Q$ uniquely minimizes `h ↦ rdpfDoubleObj ... Q h`. -/
theorem rdpfDoubleObj_eq_marginal_iff (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (D P s_D s_P : ℝ) {Q : DiscreteChannel X X} {h : PMF X}
    (hDiv : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Q) ≠ ⊤) :
    rdpfDoubleObj d f p_X D P s_D s_P Q h =
        rdpfDoubleObj d f p_X D P s_D s_P Q (channelOutputPMF p_X Q) ↔
      h = channelOutputPMF p_X Q := by
  refine ⟨fun heq ↦ ?_, fun hh ↦ hh ▸ rfl⟩
  have hKL_marg_ne : channelKL p_X Q (channelOutputPMF p_X Q) ≠ ⊤ := by
    rw [← channelMutualInfoENN_eq_channelKL_outputPMF]; exact channelMutualInfoENN_ne_top p_X Q
  have hrhs_ne : rdpfDoubleObj d f p_X D P s_D s_P Q (channelOutputPMF p_X Q) ≠ ⊤ := by
    rw [Ne, rdpfDoubleObj_eq_top_iff, not_or]; exact ⟨hKL_marg_ne, hDiv⟩
  have hKL_ne : channelKL p_X Q h ≠ ⊤ := fun htop ↦
    hrhs_ne (heq ▸ (rdpfDoubleObj_eq_top_iff d f p_X D P s_D s_P Q h).mpr (Or.inl htop))
  rw [rdpfDoubleObj_def, rdpfDoubleObj_def,
    ← EReal.coe_ennreal_toReal (ENNReal.add_ne_top.mpr ⟨hKL_ne, hDiv⟩),
    ← EReal.coe_ennreal_toReal (ENNReal.add_ne_top.mpr ⟨hKL_marg_ne, hDiv⟩),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
  have htr : (channelKL p_X Q h).toReal = (channelMutualInfoENN p_X Q).toReal := by
    rw [ENNReal.toReal_add hKL_ne hDiv, ENNReal.toReal_add hKL_marg_ne hDiv,
      ← channelMutualInfoENN_eq_channelKL_outputPMF] at heq; linarith
  exact (channelKL_eq_channelMutualInfoENN_iff p_X Q h).mp
    ((ENNReal.toReal_eq_toReal_iff' hKL_ne (channelMutualInfoENN_ne_top p_X Q)).mp htr)

/-- **Exact KL divergence identity for any subgradient-tilted channel** `rdpfTiltedChannelWith`
against its prior $h : \mathrm{PMF}\,X$ (valid unconditionally, including zero-mass coordinates). -/
theorem channelKL_rdpfTiltedChannelWith_toReal (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (h : PMF X) (v : X → ℝ) :
    let Q := rdpfTiltedChannelWith d f df p_X s_D s_P h v
    let q := rdpfTiltedMarginalWith d f df p_X s_D s_P h v
    channelKL p_X Q h ≠ ⊤ ∧
      (channelKL p_X Q h).toReal =
        -s_D * expectedDistortion p_X Q d -
          s_P * (∑ y : X, (q y).toReal * fDivDualTiltWith f df (p_X y).toReal (v y)) -
          ∑ x : X, (p_X x).toReal *
            Real.log (∑ i : X, (h i).toReal * rdpfTiltAWith d f df p_X s_D s_P v x i) := by
  intro Q q
  have hsupp : ∀ x y, p_X x ≠ 0 → Q x y ≠ 0 → h y ≠ 0 := fun x y _ hQ ↦ by
    rwa [Ne, rdpfTiltedChannelWith_eq_zero_iff] at hQ
  obtain ⟨hne, hsum⟩ := channelKL_toReal_eq_sum (p_X := p_X) (Q := Q) (h := h) hsupp
  refine ⟨hne, ?_⟩
  have hpt (x y : X) : (p_X x).toReal * (Q x y).toReal * Real.log ((Q x y).toReal / (h y).toReal) =
      -(s_D * ((p_X x).toReal * (Q x y).toReal * d x y)) -
        s_P * ((p_X x).toReal * ((Q x y).toReal * fDivDualTiltWith f df (p_X y).toReal (v y))) -
        (p_X x).toReal * ((Q x y).toReal *
          Real.log (∑ i : X, (h i).toReal * rdpfTiltAWith d f df p_X s_D s_P v x i)) := by
    by_cases hhy : h y = 0
    · have hQ0 : Q x y = 0 := (rdpfTiltedChannelWith_eq_zero_iff ..).mpr hhy
      simp [hQ0]
    · have hh_pos := ENNReal.toReal_pos hhy (h.apply_ne_top y)
      have hZ := sum_pmf_mul_rdpfTiltAWith_pos d f df p_X s_D s_P h v x
      have hA := rdpfTiltAWith_pos d f df p_X s_D s_P v x y
      have hdiv : (Q x y).toReal / (h y).toReal =
          rdpfTiltAWith d f df p_X s_D s_P v x y /
            ∑ i : X, (h i).toReal * rdpfTiltAWith d f df p_X s_D s_P v x i := by
        dsimp [Q]; rw [rdpfTiltedChannelWith_toReal]; field_simp [hh_pos.ne', hZ.ne']
      rw [hdiv, Real.log_div hA.ne' hZ.ne', log_rdpfTiltAWith]; ring
  rw [hsum]; simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hd_sum : ∑ x : X, ∑ y : X, s_D * ((p_X x).toReal * (Q x y).toReal * d x y) =
      s_D * expectedDistortion p_X Q d := by
    rw [expectedDistortion_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
  have hmarg_sum : ∑ x : X, ∑ y : X,
      s_P * ((p_X x).toReal * ((Q x y).toReal * fDivDualTiltWith f df (p_X y).toReal (v y))) =
      s_P * ∑ y : X, (q y).toReal * fDivDualTiltWith f df (p_X y).toReal (v y) := by
    have hs1 : (∑ x : X, ∑ y : X, s_P * ((p_X x).toReal *
          ((Q x y).toReal * fDivDualTiltWith f df (p_X y).toReal (v y)))) =
        s_P * ∑ x : X, ∑ y : X,
          (p_X x).toReal * ((Q x y).toReal * fDivDualTiltWith f df (p_X y).toReal (v y)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
    rw [hs1]; congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp [q]; rw [rdpfTiltedMarginalWith_def, toReal_channelOutputPMF_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc ..).symm
  have hZ_sum : ∑ x : X, ∑ y : X, (p_X x).toReal * ((Q x y).toReal *
      Real.log (∑ i : X, (h i).toReal * rdpfTiltAWith d f df p_X s_D s_P v x i)) =
      ∑ x : X, (p_X x).toReal *
        Real.log (∑ i : X, (h i).toReal * rdpfTiltAWith d f df p_X s_D s_P v x i) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, (Q x).sum_toReal_eq_one, one_mul]
  rw [hd_sum, hmarg_sum, hZ_sum]; ring

/-- **Exact KL divergence identity for any tilted channel `rdpfTiltedChannel`** against its prior
$h : \mathrm{PMF}\,X$ (valid unconditionally, including when $h$ has zero-mass coordinates). -/
theorem channelKL_rdpfTiltedChannel_toReal (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (h : PMF X) (v : X → ℝ) :
    let Q := rdpfTiltedChannel d f p_X s_D s_P h v
    let q := rdpfTiltedMarginal d f p_X s_D s_P h v
    channelKL p_X Q h ≠ ⊤ ∧
      (channelKL p_X Q h).toReal =
        -s_D * expectedDistortion p_X Q d -
          s_P * (∑ y : X, (q y).toReal * fDivDualTilt f (p_X y).toReal (v y)) -
          ∑ x : X, (p_X x).toReal *
            Real.log (∑ i : X, (h i).toReal * rdpfTiltA d f p_X s_D s_P v x i) := by
  simpa only [rdpfTiltedChannelWith_deriv, rdpfTiltedMarginalWith_deriv, rdpfTiltAWith_deriv,
    fDivDualTiltWith_deriv] using
    channelKL_rdpfTiltedChannelWith_toReal d f (deriv f) p_X s_D s_P h v

end TiltedChannelKL

end Papers.arxiv_2408_15015
end
