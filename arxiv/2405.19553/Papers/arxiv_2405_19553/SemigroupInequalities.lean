module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19553.PoissonSemigroup

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Midpoint

/-!
# Semigroup Variance Convexity, Stroock–Varopoulos, and Log-Moment Differentiation

Formalizes the core-based functional inequalities for `ReversibleMarkovSemigroup` used in
Sections 6 and 8 of Lee & Santana-Gijzen (`arXiv:2405.19553v2`):

1. **Generator symmetry, Dirichlet nonnegativity, and variance differentiation**:
   `ReversibleMarkovSemigroup.integral_mul_L_symm`, `ReversibleMarkovSemigroup.integral_L_eq_zero`,
   `ReversibleMarkovSemigroup.dirichletFormGen_self_nonneg`,
   `ReversibleMarkovSemigroup.hasDerivWithinAt_integral_semigroup_mul`, and
   `ReversibleMarkovSemigroup.hasDerivWithinAt_variance_semigroup`.
2. **Convexity of semigroup variance (`Lemma \ref{l:markov}`, `main.tex:1202–1220`)**:
   proved via exact midpoint convexity `V(s) + V(s + 2h) - 2 V(s + h) = ∫ (P_{2h} u - u)² dπ ≥ 0`
   (without requiring `L (L f)` or `comm_semigroup`), yielding
   `antitoneOn_neg_two_mul_inner_generator` and strict decrease
   `strictAntiOn_neg_two_mul_inner_generator` whenever `∫ (L P_t f)² dπ > 0`.
3. **Stroock–Varopoulos power inequality (`\eqref{8.11}`, van Handel Lemma 8.11, `main.tex:1460`)**:
   `scalar_stroock_varopoulos` and `ReversibleMarkovSemigroup.inner_rpow_sub_one_generator_le`.
4. **Logarithmic time-modulated moment derivative (`\eqref{log-deriv}`, `main.tex:1456`)**:
   `ReversibleMarkovSemigroup.hasDerivWithinAt_log_integral_rpow` under integrable domination.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_19553

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

section ParametricDerivWithinHelper

/-- Dominated differentiation under an integral on a convex subset `S ⊆ ℝ`: if `s ↦ F s x` has
derivative `F' s x` within `S` for all `s ∈ S` with `|F' s x| ≤ G x` for an integrable `G`, then
`s ↦ ∫ F s x ∂μ` has derivative `∫ F' t x ∂μ` within `S` at `t ∈ S`. -/
private lemma hasDerivWithinAt_integral_of_dominated_convex {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {F F' : ℝ → E → ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    {t : ℝ} {G : E → ℝ} (ht : t ∈ S)
    (hF_int : ∀ s ∈ S, Integrable (F s) μ) (hG_int : Integrable G μ)
    (hF'_bdd : ∀ x, ∀ s ∈ S, |F' s x| ≤ G x)
    (hF_deriv : ∀ x, ∀ s ∈ S, HasDerivWithinAt (fun r ↦ F r x) (F' s x) S s) :
    HasDerivWithinAt (fun s ↦ ∫ x, F s x ∂μ) (∫ x, F' t x ∂μ) S t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hcongr : ∀ᶠ s in 𝓝[S \ {t}] t,
      slope (fun r ↦ ∫ x, F r x ∂μ) t s = ∫ x, slope (fun r ↦ F r x) t s ∂μ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [slope_def_field]
    rw [← integral_sub (hF_int s hs.1) (hF_int t ht), ← integral_div]
  refine (tendsto_integral_filter_of_dominated_convergence G ?_ ?_ hG_int ?_).congr'
    (EventuallyEq.symm hcongr)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hsl : (fun x ↦ slope (fun r ↦ F r x) t s) =
        fun x ↦ (s - t)⁻¹ * (F s x - F t x) := by
      ext x; rw [slope_def_field, div_eq_inv_mul]
    rw [hsl]
    exact (((hF_int s hs.1).sub (hF_int t ht)).const_mul _).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    refine ae_of_all _ fun x ↦ ?_
    have hst_pos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hs.2)
    have hmvt := hS.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r ↦ F r x) (C := G x) (fun r hr ↦ hF_deriv x r hr)
      (fun r hr ↦ by rw [Real.norm_eq_abs]; exact hF'_bdd x r hr) ht hs.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    rw [Real.norm_eq_abs, slope_def_field, abs_div, div_le_iff₀ hst_pos]
    exact hmvt
  · exact ae_of_all _ fun x ↦ hasDerivWithinAt_iff_tendsto_slope.mp (hF_deriv x t ht)

end ParametricDerivWithinHelper

section SemigroupProperties

variable {E : Type*} [MeasurableSpace E] {π : Measure E} [IsProbabilityMeasure π]

/-- Symmetry of the generator `⟨g, L f⟩_π = ⟨L g, f⟩_π` in `L²(π)` on core observables. -/
theorem ReversibleMarkovSemigroup.integral_mul_L_symm (S : ReversibleMarkovSemigroup π)
    {f g : E → ℝ} (hf : S.InCore f) (hg : S.InCore g) :
    ∫ x, g x * S.L f x ∂π = ∫ x, S.L g x * f x ∂π := by
  have hf_bm := S.core_bm hf
  have hg_bm := S.core_bm hg
  have heq : ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∫ x, g x * ((markovStepOp (S.P h) f x - f x) / h) ∂π) =
        ∫ x, f x * ((markovStepOp (S.P h) g x - g x) / h) ∂π := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have : IsMarkovKernel (S.P h) := S.isMarkovKernel hh.le
    have hpt1 : (fun x ↦ g x * ((markovStepOp (S.P h) f x - f x) / h)) =
        fun x ↦ h⁻¹ * (g x * markovStepOp (S.P h) f x - g x * f x) := by ext x; ring
    have hpt2 : (fun x ↦ f x * ((markovStepOp (S.P h) g x - g x) / h)) =
        fun x ↦ h⁻¹ * (f x * markovStepOp (S.P h) g x - f x * g x) := by ext x; ring
    have hi : ∀ {u v : E → ℝ}, IsBoundedMeasurable u → IsBoundedMeasurable v →
        Integrable (fun x ↦ u x * markovStepOp (S.P h) v x) π := fun hu hv ↦
      (hu.mul (isBoundedMeasurable_markovStepOp _ hv)).integrable_finite
    have hgf : Integrable (fun x ↦ g x * f x) π := (hg_bm.mul hf_bm).integrable_finite
    have hfg : Integrable (fun x ↦ f x * g x) π := (hf_bm.mul hg_bm).integrable_finite
    rw [hpt1, hpt2, integral_const_mul, integral_const_mul]
    congr 1
    rw [integral_sub (hi hg_bm hf_bm) hgf, integral_sub (hi hf_bm hg_bm) hfg,
      integral_mul_markovStepOp_comm (S.isReversible hh.le) hg_bm hf_bm,
      integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm (g _) (f _)),
      integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm (markovStepOp (S.P h) g _) (f _))]
  have hlim := tendsto_nhds_unique ((S.tendsto_diff_quotient hf hg_bm).congr' heq)
    (S.tendsto_diff_quotient hg hf_bm)
  exact hlim.trans (integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _))

/-- Zero-mean property of the generator on core observables: `∫ (L f) dπ = 0`. -/
lemma ReversibleMarkovSemigroup.integral_L_eq_zero (S : ReversibleMarkovSemigroup π)
    {f : E → ℝ} (hf : S.InCore f) :
    ∫ x, S.L f x ∂π = 0 := by
  have h1 : ∫ x, S.L f x ∂π = ∫ x, (1 : ℝ) * S.L f x ∂π := by simp
  rw [h1, S.integral_mul_L_symm hf (S.core_const 1)]
  simp [S.L_const 1]

/-- Nonnegativity of the Dirichlet energy `\mathscr{E}_L(f, f) = -⟨f, L f⟩_π ≥ 0` on core
observables. -/
theorem ReversibleMarkovSemigroup.dirichletFormGen_self_nonneg (S : ReversibleMarkovSemigroup π)
    {f : E → ℝ} (hf : S.InCore f) :
    0 ≤ dirichletFormGen π S.L f f := by
  rw [dirichletFormGen_def]
  have hf_bm := S.core_bm hf
  refine ge_of_tendsto (S.tendsto_diff_quotient hf hf_bm).neg ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have : IsMarkovKernel (S.P h) := S.isMarkovKernel hh.le
  have hpt : (fun x ↦ f x * ((markovStepOp (S.P h) f x - f x) / h)) =
      fun x ↦ h⁻¹ * (f x * markovDiffGenerator (S.P h) f x) := by
    ext x; rw [markovDiffGenerator_apply]; ring
  rw [hpt, integral_const_mul]
  have hquad := integral_compProd_sub_mul_sub_eq (S.isReversible hh.le) hf_bm hf_bm
  have hnn : 0 ≤ ∫ p, (f p.1 - f p.2) * (f p.1 - f p.2) ∂(π ⊗ₘ S.P h) :=
    integral_nonneg fun _ ↦ mul_self_nonneg _
  have hneg : 0 ≤ -∫ x, f x * markovDiffGenerator (S.P h) f x ∂π := by linarith
  change 0 ≤ -(h⁻¹ * ∫ x, f x * markovDiffGenerator (S.P h) f x ∂π)
  rw [show -(h⁻¹ * ∫ x, f x * markovDiffGenerator (S.P h) f x ∂π) =
    h⁻¹ * (-∫ x, f x * markovDiffGenerator (S.P h) f x ∂π) by ring]
  exact mul_nonneg (inv_nonneg.mpr hh.le) hneg

/-- Dominated differentiation of `t ↦ ∫ (P_t f)(x) * (P_t g)(x) dπ(x)` on `[0, ∞)` for core
observables. -/
theorem ReversibleMarkovSemigroup.hasDerivWithinAt_integral_semigroup_mul
    (S : ReversibleMarkovSemigroup π) {f g : E → ℝ}
    (hf : S.InCore f) (hg : S.InCore g) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ ∫ x, markovStepOp (S.P s) f x * markovStepOp (S.P s) g x ∂π)
      (∫ x, (S.L (markovStepOp (S.P t) f) x * markovStepOp (S.P t) g x +
        markovStepOp (S.P t) f x * S.L (markovStepOp (S.P t) g) x) ∂π)
      (Ici 0) t := by
  have hf_bm := S.core_bm hf
  have hg_bm := S.core_bm hg
  obtain ⟨Mf, hMf⟩ := hf_bm.exists_abs_le
  obtain ⟨Mg, hMg⟩ := hg_bm.exists_abs_le
  have hT0 : 0 ≤ t + 1 := by linarith
  obtain ⟨Gf, hGf_int, hGf_bdd⟩ := S.L_semigroup_dom hf hT0
  obtain ⟨Gg, hGg_int, hGg_bdd⟩ := S.L_semigroup_dom hg hT0
  let Mf' : ℝ := max Mf 0
  let Mg' : ℝ := max Mg 0
  let G : E → ℝ := fun x ↦ Gf x * Mg' + Mf' * Gg x
  let F : ℝ → E → ℝ := fun s x ↦ markovStepOp (S.P s) f x * markovStepOp (S.P s) g x
  let F' : ℝ → E → ℝ := fun s x ↦
    S.L (markovStepOp (S.P s) f) x * markovStepOp (S.P s) g x +
      markovStepOp (S.P s) f x * S.L (markovStepOp (S.P s) g) x
  have hF_int : ∀ s ∈ Icc 0 (t + 1), Integrable (F s) π := fun s hs ↦ by
    have := S.isMarkovKernel hs.1
    exact ((isBoundedMeasurable_markovStepOp _ hf_bm).mul
      (isBoundedMeasurable_markovStepOp _ hg_bm)).integrable_finite
  have hF'_bdd : ∀ x, ∀ s ∈ Icc 0 (t + 1), |F' s x| ≤ G x := fun x s hs ↦ by
    have := S.isMarkovKernel hs.1
    dsimp only [F', G]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (hGf_bdd s hs x)
        ((abs_markovStepOp_le _ hMg x).trans (le_max_left _ _))
        (abs_nonneg _) ((abs_nonneg _).trans (hGf_bdd s hs x))
    · rw [abs_mul]
      exact mul_le_mul ((abs_markovStepOp_le _ hMf x).trans (le_max_left _ _))
        (hGg_bdd s hs x) (abs_nonneg _) (le_max_right _ _)
  have hF_deriv : ∀ x, ∀ s ∈ Icc 0 (t + 1),
      HasDerivWithinAt (fun r ↦ F r x) (F' s x) (Icc 0 (t + 1)) s := fun x s hs ↦
    ((S.hasDerivWithinAt_semigroup hf hs.1 x).mul
      (S.hasDerivWithinAt_semigroup hg hs.1 x)).mono Icc_subset_Ici_self
  have hd_Icc := hasDerivWithinAt_integral_of_dominated_convex (convex_Icc 0 (t + 1))
    ⟨ht, by linarith⟩ hF_int ((hGf_int.mul_const Mg').add (hGg_int.const_mul Mf'))
    hF'_bdd hF_deriv
  have hmem : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩
  exact hd_Icc.mono_of_mem_nhdsWithin hmem

/-- First derivative of stationary variance along a reversible Markov semigroup
(`main.tex:1214, 1239`): `d/dt Var_π(P_t f) = 2 ⟨P_t f, L P_t f⟩_π` for `t ≥ 0`. -/
theorem ReversibleMarkovSemigroup.hasDerivWithinAt_variance_semigroup
    (S : ReversibleMarkovSemigroup π) {f : E → ℝ} (hf : S.InCore f)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ variance (markovStepOp (S.P s) f) π)
      (2 * ∫ x, markovStepOp (S.P t) f x * S.L (markovStepOp (S.P t) f) x ∂π)
      (Ici 0) t := by
  have hf_bm := S.core_bm hf
  have hvar_eq : ∀ s ∈ Ici (0 : ℝ),
      variance (markovStepOp (S.P s) f) π =
        (∫ x, markovStepOp (S.P s) f x * markovStepOp (S.P s) f x ∂π) -
          (∫ x, f x ∂π) ^ 2 := fun s hs ↦ by
    have := S.isMarkovKernel hs
    have hmem2 : MemLp (markovStepOp (S.P s) f) 2 π := by
      simpa using memLp_of_isBoundedMeasurable (μ := π) 2
        (isBoundedMeasurable_markovStepOp (S.P s) hf_bm)
    rw [variance_eq_sub hmem2, S.integral_semigroup hs hf_bm]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ sq _)
  have hd_sub := ((S.hasDerivWithinAt_integral_semigroup_mul hf hf ht).sub_const
    ((∫ x, f x ∂π) ^ 2)).congr hvar_eq (hvar_eq t ht)
  refine hd_sub.congr_deriv ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

private lemma variance_semigroup_midpoint_identity (S : ReversibleMarkovSemigroup π)
    {f : E → ℝ} (hf : IsBoundedMeasurable f) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    variance (markovStepOp (S.P s) f) π + variance (markovStepOp (S.P (s + 2 * h)) f) π -
        2 * variance (markovStepOp (S.P (s + h)) f) π =
      ∫ x, (markovStepOp (S.P (2 * h)) (markovStepOp (S.P s) f) x -
        markovStepOp (S.P s) f x) ^ 2 ∂π := by
  let u : E → ℝ := markovStepOp (S.P s) f
  have h2h : 0 ≤ 2 * h := by linarith
  have := S.isMarkovKernel hs
  have := S.isMarkovKernel hh
  have := S.isMarkovKernel h2h
  have := S.isMarkovKernel (by linarith : 0 ≤ s + h)
  have := S.isMarkovKernel (by linarith : 0 ≤ s + 2 * h)
  have hu_bm : IsBoundedMeasurable u := isBoundedMeasurable_markovStepOp _ hf
  have hPhu_bm : IsBoundedMeasurable (markovStepOp (S.P h) u) :=
    isBoundedMeasurable_markovStepOp _ hu_bm
  have hP2hu_bm : IsBoundedMeasurable (markovStepOp (S.P (2 * h)) u) :=
    isBoundedMeasurable_markovStepOp _ hu_bm
  have hsh_eq : markovStepOp (S.P (s + h)) f = markovStepOp (S.P h) u := by
    ext x; rw [add_comm s h]; exact S.semigroup_add hh hs hf x
  have hs2h_eq : markovStepOp (S.P (s + 2 * h)) f = markovStepOp (S.P (2 * h)) u := by
    ext x; rw [add_comm s (2 * h)]; exact S.semigroup_add h2h hs hf x
  have h2h_eq : markovStepOp (S.P (2 * h)) u =
      markovStepOp (S.P h) (markovStepOp (S.P h) u) := by
    ext x; rw [show 2 * h = h + h by ring]; exact S.semigroup_add hh hh hu_bm x
  have hvar_eq : ∀ {g : E → ℝ}, IsBoundedMeasurable g →
      variance g π = (∫ x, g x ^ 2 ∂π) - (∫ x, g x ∂π) ^ 2 := fun {g} hg ↦
    variance_eq_sub (by simpa using memLp_of_isBoundedMeasurable (μ := π) 2 hg)
  rw [hsh_eq, hs2h_eq, hvar_eq hu_bm, hvar_eq hP2hu_bm, hvar_eq hPhu_bm,
    S.integral_semigroup hh hu_bm, S.integral_semigroup h2h hu_bm]
  have hrev_id : ∫ x, u x * markovStepOp (S.P (2 * h)) u x ∂π =
      ∫ x, markovStepOp (S.P h) u x ^ 2 ∂π := by
    rw [h2h_eq, integral_mul_markovStepOp_comm (S.isReversible hh) hu_bm hPhu_bm]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (sq _).symm)
  have hi1 : Integrable (fun x ↦ markovStepOp (S.P (2 * h)) u x ^ 2) π :=
    (hP2hu_bm.pow 2).integrable_finite
  have hi2 : Integrable (fun x ↦ u x ^ 2) π := (hu_bm.pow 2).integrable_finite
  have hi12 : Integrable (fun x ↦ markovStepOp (S.P (2 * h)) u x ^ 2 + u x ^ 2) π := hi1.add hi2
  have hi3 : Integrable (fun x ↦ 2 * (u x * markovStepOp (S.P (2 * h)) u x)) π :=
    ((hu_bm.mul hP2hu_bm).const_mul 2).integrable_finite
  have hrhs : ∫ x, (markovStepOp (S.P (2 * h)) u x - u x) ^ 2 ∂π =
      (∫ x, markovStepOp (S.P (2 * h)) u x ^ 2 ∂π + ∫ x, u x ^ 2 ∂π) -
        2 * ∫ x, u x * markovStepOp (S.P (2 * h)) u x ∂π := by
    rw [show (fun x ↦ (markovStepOp (S.P (2 * h)) u x - u x) ^ 2) =
        fun x ↦ (markovStepOp (S.P (2 * h)) u x ^ 2 + u x ^ 2) -
          2 * (u x * markovStepOp (S.P (2 * h)) u x) by ext x; ring,
      integral_sub hi12 hi3, integral_add hi1 hi2, integral_const_mul]
  rw [hrhs, hrev_id]; ring

private lemma convexOn_variance_semigroup (S : ReversibleMarkovSemigroup π)
    {f : E → ℝ} (hf : S.InCore f) :
    ConvexOn ℝ (Ici 0) (fun s ↦ variance (markovStepOp (S.P s) f) π) := by
  let V : ℝ → ℝ := fun s ↦ variance (markovStepOp (S.P s) f) π
  have hcont : ContinuousOn V (Ici 0) :=
    fun s hs ↦ (S.hasDerivWithinAt_variance_semigroup hf hs).continuousWithinAt
  have hmid : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), V (midpoint ℝ s t) ≤ (V s + V t) / 2 := by
    intro s hs t ht
    wlog hst : s ≤ t generalizing s t
    · rw [midpoint_comm, add_comm (V s) (V t)]
      exact this t ht s hs (le_of_not_ge hst)
    have hid := variance_semigroup_midpoint_identity S (S.core_bm hf) hs
      (by linarith : 0 ≤ (t - s) / 2)
    have hnn : 0 ≤ ∫ x, (markovStepOp (S.P (2 * ((t - s) / 2)))
        (markovStepOp (S.P s) f) x - markovStepOp (S.P s) f x) ^ 2 ∂π :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hm1 : midpoint ℝ s t = s + (t - s) / 2 := by
      rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]; ring
    have hm2 : s + 2 * ((t - s) / 2) = t := by ring
    change V (midpoint ℝ s t) ≤ (V s + V t) / 2
    rw [hm1]; rw [hm2] at hid; dsimp only [V] at *; linarith
  exact TauCeti.convexOn_of_midpoint (convex_Ici 0) hcont.upperSemicontinuousOn hmid

/-- **Monotonicity of Dirichlet dissipation (`Lemma \ref{l:markov}`, `main.tex:1208`)**:
`-2 ⟨P_t f, L P_t f⟩_π` is antitone (nonincreasing) on `[0, ∞)` for every core observable `f`
(see `counterexample_lemma_markov_not_strictAnti` in `Counterexamples.lean`). -/
theorem ReversibleMarkovSemigroup.antitoneOn_neg_two_mul_inner_generator
    (S : ReversibleMarkovSemigroup π) {f : E → ℝ} (hf : S.InCore f) :
    AntitoneOn
      (fun t ↦ -2 * ∫ x, markovStepOp (S.P t) f x * S.L (markovStepOp (S.P t) f) x ∂π)
      (Ici 0) := by
  have hconv := convexOn_variance_semigroup S hf
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  have h1 := hconv.le_slope_of_hasDerivWithinAt hs ht hlt
    (S.hasDerivWithinAt_variance_semigroup hf hs)
  have h2 := hconv.slope_le_of_hasDerivWithinAt hs ht hlt
    (S.hasDerivWithinAt_variance_semigroup hf ht)
  linarith

/-- Strict decrease of `-2 ⟨P_t f, L P_t f⟩_π` on `[a, b]` (`0 ≤ a < b`) whenever
`0 < ∫ (L P_t f)² dπ` on `(a, b)` (`Lemma \ref{l:markov}`, `main.tex:1208`). -/
theorem ReversibleMarkovSemigroup.strictAntiOn_neg_two_mul_inner_generator
    (S : ReversibleMarkovSemigroup π) {f : E → ℝ} (hf : S.InCore f)
    {a b : ℝ} (ha : 0 ≤ a)
    (hpos : ∀ t ∈ Ioo a b, 0 < ∫ x, (S.L (markovStepOp (S.P t) f) x) ^ 2 ∂π) :
    StrictAntiOn
      (fun t ↦ -2 * ∫ x, markovStepOp (S.P t) f x * S.L (markovStepOp (S.P t) f) x ∂π)
      (Icc a b) := by
  let V : ℝ → ℝ := fun t ↦ variance (markovStepOp (S.P t) f) π
  let V' : ℝ → ℝ := fun t ↦
    2 * ∫ x, markovStepOp (S.P t) f x * S.L (markovStepOp (S.P t) f) x ∂π
  have hconv := convexOn_variance_semigroup S hf
  have hanti := S.antitoneOn_neg_two_mul_inner_generator hf
  intro s hs t ht hst
  have hs0 : 0 ≤ s := ha.trans hs.1
  have ht0 : 0 ≤ t := ha.trans ht.1
  have hV_le : V' s ≤ V' t := by
    have h := hanti hs0 ht0 hst.le; dsimp only [V']; linarith
  by_contra hnot
  have hV_eq : V' s = V' t := le_antisymm hV_le (by dsimp only [V']; linarith)
  let u : ℝ := (s + t) / 2
  have hu : u ∈ Ioo a b := ⟨lt_of_le_of_lt hs.1 (by dsimp only [u]; linarith),
    lt_of_lt_of_le (by dsimp only [u]; linarith) ht.2⟩
  have hu0 : 0 ≤ u := hs0.trans (by dsimp only [u]; linarith)
  let w : E → ℝ := markovStepOp (S.P u) f
  have hw : S.InCore w := S.core_semigroup hu0 hf
  have hw_bm : IsBoundedMeasurable w := S.core_bm hw
  have hslope_const : ∀ {y : ℝ}, u < y → y ≤ t → V y - V u = (y - u) * V' u := by
    intro y huy hyt
    have hy0 : 0 ≤ y := hu0.trans huy.le
    have hsu := hanti hs0 hu0 (by dsimp only [u]; linarith)
    have huy' := hanti hu0 hy0 huy.le
    have hyt' := hanti hy0 ht0 hyt
    have hVu_eq : V' u = V' s := by dsimp only [V'] at hV_eq ⊢; linarith
    have hVy_eq : V' y = V' u := by dsimp only [V'] at hV_eq hVu_eq ⊢; linarith
    have h1 := hconv.le_slope_of_hasDerivWithinAt hu0 hy0 huy
      (S.hasDerivWithinAt_variance_semigroup hf hu0)
    have h2 := hconv.slope_le_of_hasDerivWithinAt hu0 hy0 huy
      (S.hasDerivWithinAt_variance_semigroup hf hy0)
    have hsl_eq : slope V u y = V' u := by dsimp only [V'] at hVy_eq ⊢; linarith
    rw [slope_def_field] at hsl_eq
    exact ((div_eq_iff (sub_ne_zero.mpr huy.ne')).mp hsl_eq).trans (mul_comm _ _)
  have hdiff_zero : ∀ r ∈ Ioo 0 (t - u),
      ∫ x, (markovStepOp (S.P r) w x - w x) ^ 2 ∂π = 0 := by
    intro r hr
    have hr1 : V (u + r) - V u = r * V' u := by
      simpa using hslope_const (y := u + r) (by linarith [hr.1]) (by linarith [hr.2])
    have hr2 : V (u + r / 2) - V u = (r / 2) * V' u := by
      simpa using hslope_const (y := u + r / 2) (by linarith [hr.1]) (by linarith [hr.1, hr.2])
    have hid := variance_semigroup_midpoint_identity S (S.core_bm hf) hu0 (half_pos hr.1).le
    rw [show 2 * (r / 2) = r by ring] at hid
    dsimp only [V, w] at hr1 hr2 ⊢
    linarith
  have htest_zero : ∀ {g : E → ℝ}, IsBoundedMeasurable g → ∫ x, g x * S.L w x ∂π = 0 := by
    intro g hg
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
        ∫ x, g x * ((markovStepOp (S.P r) w x - w x) / r) ∂π = 0 := by
      filter_upwards [Ioo_mem_nhdsGT (by dsimp only [u]; linarith : 0 < t - u)] with r hr
      have := S.isMarkovKernel hr.1.le
      have hdiff_bm : IsBoundedMeasurable (fun x ↦ markovStepOp (S.P r) w x - w x) :=
        (isBoundedMeasurable_markovStepOp _ hw_bm).sub hw_bm
      have hpt : (fun x ↦ g x * ((markovStepOp (S.P r) w x - w x) / r)) =
          fun x ↦ r⁻¹ * (g x * (markovStepOp (S.P r) w x - w x)) := by ext x; ring
      have hcs := abs_integral_mul_le_sqrt_mul_sqrt π hg hdiff_bm
      rw [hdiff_zero r hr, Real.sqrt_zero, mul_zero, abs_nonpos_iff] at hcs
      rw [hpt, integral_const_mul, hcs, mul_zero]
    exact tendsto_nhds_unique (S.tendsto_diff_quotient hw hg)
      (tendsto_const_nhds.congr' (EventuallyEq.symm hev))
  let ψ : E → ℝ := (S.L_integrable hw).aestronglyMeasurable.mk (S.L w)
  have hψ_ae : S.L w =ᵐ[π] ψ := (S.L_integrable hw).aestronglyMeasurable.ae_eq_mk
  let g : E → ℝ := fun x ↦ if 0 ≤ ψ x then 1 else -1
  have hg_bm : IsBoundedMeasurable g :=
    ⟨Measurable.ite (measurableSet_le measurable_const
        (S.L_integrable hw).aestronglyMeasurable.measurable_mk) measurable_const measurable_const,
      1, fun x ↦ by dsimp only [g]; split_ifs <;> norm_num⟩
  have hint_abs : ∫ x, |ψ x| ∂π = 0 := by
    have hcongr : (fun x ↦ g x * S.L w x) =ᵐ[π] fun x ↦ |ψ x| :=
      hψ_ae.mono fun x hx ↦ by
        dsimp only [g]; rw [hx]
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    rw [← integral_congr_ae hcongr]
    exact htest_zero hg_bm
  have hψ_abs_zero : (fun x ↦ |ψ x|) =ᵐ[π] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
      ((S.L_integrable hw).congr hψ_ae).abs).mp hint_abs
  have hsq0 : (fun x ↦ (S.L w x) ^ 2) =ᵐ[π] 0 :=
    (hψ_ae.trans (hψ_abs_zero.mono fun _ hx ↦ abs_eq_zero.mp hx)).mono fun _ hx ↦ by simp [hx]
  exact (hpos u hu).ne' (by
    change ∫ x, (S.L w x) ^ 2 ∂π = 0
    simpa using integral_congr_ae hsq0)

end SemigroupProperties

section StroockVaropoulos

/-- Scalar Stroock–Varopoulos / van Handel numerical inequality (`main.tex:1460`):
for `q > 1` and `a, b ≥ 0`,
`(4 * (q - 1) / q ^ 2) * (b ^ (q / 2) - a ^ (q / 2)) ^ 2 ≤ (b ^ (q - 1) - a ^ (q - 1)) * (b - a)`.
Proved from the Fundamental Theorem of Calculus and Cauchy–Schwarz on `[a, b]`. -/
theorem scalar_stroock_varopoulos {q a b : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (4 * (q - 1) / q ^ 2) * (b ^ (q / 2) - a ^ (q / 2)) ^ 2 ≤
      (b ^ (q - 1) - a ^ (q - 1)) * (b - a) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hq2 : 0 < q / 2 := by positivity
  wlog hab : a ≤ b generalizing a b
  · have h := this hb ha (le_of_not_ge hab)
    have h1 : (a ^ (q / 2) - b ^ (q / 2)) ^ 2 = (b ^ (q / 2) - a ^ (q / 2)) ^ 2 := by ring
    have h2 : (a ^ (q - 1) - b ^ (q - 1)) * (a - b) =
        (b ^ (q - 1) - a ^ (q - 1)) * (b - a) := by ring
    linarith
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  have h_pos : ∀ {u v : ℝ}, 0 < u → u ≤ v →
      (4 * (q - 1) / q ^ 2) * (v ^ (q / 2) - u ^ (q / 2)) ^ 2 ≤
        (v ^ (q - 1) - u ^ (q - 1)) * (v - u) := by
    intro u v hu huv
    have hIcc_pos : ∀ x ∈ uIcc u v, 0 < x := fun x hx ↦ by
      rw [uIcc_of_le huv] at hx; exact lt_of_lt_of_le hu hx.1
    have hd_half : ∀ x ∈ uIcc u v,
        HasDerivAt (fun t : ℝ ↦ t ^ (q / 2)) ((q / 2) * x ^ (q / 2 - 1)) x := fun x hx ↦ by
      simpa using Real.hasDerivAt_rpow_const (Or.inl (hIcc_pos x hx).ne') (p := q / 2)
    have hd_qm1 : ∀ x ∈ uIcc u v,
        HasDerivAt (fun t : ℝ ↦ t ^ (q - 1)) ((q - 1) * x ^ (q - 2)) x := fun x hx ↦ by
      have h := Real.hasDerivAt_rpow_const (Or.inl (hIcc_pos x hx).ne') (p := q - 1)
      rw [show q - 1 - 1 = q - 2 by ring] at h
      simpa using h
    have hcont_r : ∀ r : ℝ, ContinuousOn (fun x : ℝ ↦ x ^ r) (Icc u v) := fun r x hx ↦
      (Real.continuousAt_rpow_const x r (Or.inl (lt_of_lt_of_le hu hx.1).ne')).continuousWithinAt
    have hc_half : ContinuousOn (fun x : ℝ ↦ (q / 2) * x ^ (q / 2 - 1)) (uIcc u v) :=
      continuousOn_const.mul ((hcont_r (q / 2 - 1)).mono (by rw [uIcc_of_le huv]))
    have hc_qm1 : ContinuousOn (fun x : ℝ ↦ (q - 1) * x ^ (q - 2)) (uIcc u v) :=
      continuousOn_const.mul ((hcont_r (q - 2)).mono (by rw [uIcc_of_le huv]))
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_half hc_half.intervalIntegrable
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_qm1 hc_qm1.intervalIntegrable
    rw [intervalIntegral.integral_const_mul] at hftc1 hftc2
    have hftc1' : v ^ (q / 2) - u ^ (q / 2) = (q / 2) * ∫ x in Ioc u v, x ^ (q / 2 - 1) := by
      rw [← hftc1, intervalIntegral.integral_of_le huv]
    have hftc2' : v ^ (q - 1) - u ^ (q - 1) = (q - 1) * ∫ x in Ioc u v, x ^ (q - 2) := by
      rw [← hftc2, intervalIntegral.integral_of_le huv]
    let μI : Measure ℝ := volume.restrict (Ioc u v)
    have hint_g : Integrable (fun x : ℝ ↦ x ^ (q / 2 - 1)) μI :=
      (hcont_r (q / 2 - 1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_g2 : Integrable (fun x : ℝ ↦ x ^ (q - 2)) μI :=
      (hcont_r (q - 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hsq_g : ∀ x ∈ Ioc u v, (x ^ (q / 2 - 1)) ^ 2 = x ^ (q - 2) := fun x hx ↦ by
      rw [← Real.rpow_natCast (x ^ (q / 2 - 1)) 2, ← Real.rpow_mul (hu.trans hx.1).le,
        Nat.cast_ofNat]
      congr 1; ring
    have hcs : (∫ x, x ^ (q / 2 - 1) ∂μI) ^ 2 ≤ (∫ x, x ^ (q - 2) ∂μI) * (v - u) := by
      rcases (sub_nonneg.mpr huv).eq_or_lt with hvu0 | hvu_pos
      · have huv_eq : u = v := by linarith
        subst huv_eq; simp [μI]
      · let A : ℝ := ∫ x, x ^ (q - 2) ∂μI
        let B : ℝ := ∫ x, x ^ (q / 2 - 1) ∂μI
        let C : ℝ := v - u
        have hC_ne : C ≠ 0 := hvu_pos.ne'
        have hC_eq : ∫ _x : ℝ, (1 : ℝ) ∂μI = C := by
          simp [μI, C, Real.volume_real_Ioc_of_le huv]
        let t₀ : ℝ := B / C
        have hquad_nn : 0 ≤ ∫ x, (x ^ (q / 2 - 1) - t₀) ^ 2 ∂μI :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have h1 : ∀ᵐ x ∂μI, (x ^ (q / 2 - 1) - t₀) ^ 2 =
            (x ^ (q - 2) - (2 * t₀) * x ^ (q / 2 - 1)) + t₀ ^ 2 * (1 : ℝ) := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          exact ae_of_all _ fun x hx ↦ by rw [← hsq_g x hx]; ring
        have hi_sub : Integrable (fun x : ℝ ↦ x ^ (q - 2) - (2 * t₀) * x ^ (q / 2 - 1)) μI :=
          hint_g2.sub (hint_g.const_mul (2 * t₀))
        have hexp_eq : ∫ x, (x ^ (q / 2 - 1) - t₀) ^ 2 ∂μI = A - 2 * t₀ * B + t₀ ^ 2 * C := by
          rw [integral_congr_ae h1,
            integral_add hi_sub ((integrable_const (1 : ℝ)).const_mul (t₀ ^ 2)),
            integral_sub hint_g2 (hint_g.const_mul (2 * t₀)),
            integral_const_mul, integral_const_mul, hC_eq]
        rw [hexp_eq] at hquad_nn
        have hcalc : A * C - B ^ 2 = C * (A - 2 * t₀ * B + t₀ ^ 2 * C) := by
          dsimp only [t₀]; field_simp [hC_ne]; ring
        nlinarith
    rw [hftc1', hftc2']
    have hcoef_eq : (4 * (q - 1) / q ^ 2) * ((q / 2) * ∫ x, x ^ (q / 2 - 1) ∂μI) ^ 2 =
        (q - 1) * (∫ x, x ^ (q / 2 - 1) ∂μI) ^ 2 := by field_simp [hq0.ne']; ring
    change (4 * (q - 1) / q ^ 2) * ((q / 2) * ∫ x, x ^ (q / 2 - 1) ∂μI) ^ 2 ≤
      ((q - 1) * ∫ x, x ^ (q - 2) ∂μI) * (v - u)
    rw [hcoef_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcs hq1.le
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hcontL : Continuous (fun ε : ℝ ↦
        (4 * (q - 1) / q ^ 2) * ((b + |ε|) ^ (q / 2) - |ε| ^ (q / 2)) ^ 2) :=
      continuous_const.mul ((((continuous_const.add continuous_abs).rpow_const
        fun _ ↦ Or.inr hq2.le).sub (continuous_abs.rpow_const fun _ ↦ Or.inr hq2.le)).pow 2)
    have hcontR : Continuous (fun ε : ℝ ↦ ((b + |ε|) ^ (q - 1) - |ε| ^ (q - 1)) * b) :=
      (((continuous_const.add continuous_abs).rpow_const fun _ ↦ Or.inr hq1.le).sub
        (continuous_abs.rpow_const fun _ ↦ Or.inr hq1.le)).mul continuous_const
    have hineq := le_of_tendsto_of_tendsto
      ((hcontL.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      ((hcontR.tendsto 0).mono_left nhdsWithin_le_nhds) (by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        simpa using h_pos (abs_pos.mpr hε.ne') (by linarith [abs_nonneg ε] : |ε| ≤ b + |ε|))
    simpa [Real.zero_rpow hq2.ne', Real.zero_rpow hq1.ne'] using hineq
  · exact h_pos ha_pos hab_lt.le

/-- **Stroock–Varopoulos Power Inequality (`\eqref{8.11}`, van Handel Lemma 8.11,
`main.tex:1460`)**: for any reversible Markov semigroup `S` on `(E, π)`, any `q > 1`, and any
nonnegative core observable `f : E → ℝ` with `f ^ (q / 2)` in `S.InCore`,
`⟨f^{q-1}, L f⟩_π ≤ (4(q - 1)/q²) ⟨f^{q/2}, L(f^{q/2})⟩_π`. -/
theorem ReversibleMarkovSemigroup.inner_rpow_sub_one_generator_le
    {E : Type*} [MeasurableSpace E] {π : Measure E} [IsProbabilityMeasure π]
    (S : ReversibleMarkovSemigroup π) {q : ℝ} (hq : 1 < q)
    {f : E → ℝ} (hf : S.InCore f) (hfp : S.InCore (fun y ↦ f y ^ (q / 2)))
    (hf_nn : ∀ x, 0 ≤ f x) :
    ∫ x, f x ^ (q - 1) * S.L f x ∂π ≤
      (4 * (q - 1) / q ^ 2) * ∫ x, f x ^ (q / 2) * S.L (fun y ↦ f y ^ (q / 2)) x ∂π := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hf_bm := S.core_bm hf
  have hf_q2_bm := S.core_bm hfp
  obtain ⟨M, hM⟩ := hf_bm.exists_abs_le
  have hf_qm1_bm : IsBoundedMeasurable (fun x ↦ f x ^ (q - 1)) :=
    ⟨hf_bm.measurable.pow_const (q - 1), (max M 0) ^ (q - 1), fun x ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (hf_nn x) _)]
      exact Real.rpow_le_rpow (hf_nn x)
        ((le_abs_self _).trans ((hM x).trans (le_max_left _ _))) hq1.le⟩
  refine le_of_tendsto_of_tendsto (S.tendsto_diff_quotient hf hf_qm1_bm)
    ((S.tendsto_diff_quotient hfp hf_q2_bm).const_mul (4 * (q - 1) / q ^ 2)) ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have : IsMarkovKernel (S.P h) := S.isMarkovKernel hh.le
  have hptL : (fun x ↦ f x ^ (q - 1) * ((markovStepOp (S.P h) f x - f x) / h)) =
      fun x ↦ h⁻¹ * (f x ^ (q - 1) * markovDiffGenerator (S.P h) f x) := by
    ext x; rw [markovDiffGenerator_apply]; ring
  have hptR : (fun x ↦ f x ^ (q / 2) *
        ((markovStepOp (S.P h) (fun y ↦ f y ^ (q / 2)) x - f x ^ (q / 2)) / h)) =
      fun x ↦ h⁻¹ * (f x ^ (q / 2) * markovDiffGenerator (S.P h) (fun y ↦ f y ^ (q / 2)) x) := by
    ext x; rw [markovDiffGenerator_apply]; ring
  rw [hptL, hptR, integral_const_mul, integral_const_mul]
  have hquad1 := integral_compProd_sub_mul_sub_eq (S.isReversible hh.le) hf_qm1_bm hf_bm
  have hquad2 := integral_compProd_sub_mul_sub_eq (S.isReversible hh.le) hf_q2_bm hf_q2_bm
  have hbm_diff : ∀ {u : E → ℝ}, IsBoundedMeasurable u →
      IsBoundedMeasurable (fun p : E × E ↦ u p.1 - u p.2) := fun hu ↦
    IsBoundedMeasurable.sub
      ⟨hu.measurable.comp measurable_fst, _, fun p ↦ hu.exists_abs_le.choose_spec p.1⟩
      ⟨hu.measurable.comp measurable_snd, _, fun p ↦ hu.exists_abs_le.choose_spec p.2⟩
  have hintA : Integrable (fun p : E × E ↦ (4 * (q - 1) / q ^ 2) *
      ((f p.1 ^ (q / 2) - f p.2 ^ (q / 2)) * (f p.1 ^ (q / 2) - f p.2 ^ (q / 2))))
      (π ⊗ₘ S.P h) :=
    (((hbm_diff hf_q2_bm).mul (hbm_diff hf_q2_bm)).const_mul _).integrable_finite
  have hintB : Integrable (fun p : E × E ↦
      (f p.1 ^ (q - 1) - f p.2 ^ (q - 1)) * (f p.1 - f p.2)) (π ⊗ₘ S.P h) :=
    ((hbm_diff hf_qm1_bm).mul (hbm_diff hf_bm)).integrable_finite
  have hint_sv : (4 * (q - 1) / q ^ 2) *
        ∫ p, (f p.1 ^ (q / 2) - f p.2 ^ (q / 2)) *
          (f p.1 ^ (q / 2) - f p.2 ^ (q / 2)) ∂(π ⊗ₘ S.P h) ≤
      ∫ p, (f p.1 ^ (q - 1) - f p.2 ^ (q - 1)) * (f p.1 - f p.2) ∂(π ⊗ₘ S.P h) := by
    rw [← integral_const_mul]
    refine integral_mono hintA hintB fun p ↦ ?_
    dsimp only; rw [← sq]; exact scalar_stroock_varopoulos hq (hf_nn p.2) (hf_nn p.1)
  rw [hquad1, hquad2] at hint_sv
  have hinner : ∫ x, f x ^ (q - 1) * markovDiffGenerator (S.P h) f x ∂π ≤
      (4 * (q - 1) / q ^ 2) *
        ∫ x, f x ^ (q / 2) * markovDiffGenerator (S.P h) (fun y ↦ f y ^ (q / 2)) x ∂π := by
    linarith
  have hm := mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hh.le)
  linarith

end StroockVaropoulos

section LogMomentDerivative

/-- **Logarithmic derivative of `𝔼_π[(P_t f)^{q(t)}]` (`\eqref{log-deriv}`, `main.tex:1456–1472`)**:
for a reversible Markov semigroup `S`, uniformly positive core observable `f` (`c ≤ f x ≤ M`,
`c > 0`), and differentiable exponent curve `q : ℝ → ℝ` with `q(t) > 0` on `[0, T]`,
`d/dt log(𝔼_π[(P_t f)^{q(t)}]) =
  (q'(t) / (q(t) 𝔼_π[(P_t f)^{q(t)}])) 𝔼_π[log((P_t f)^{q(t)}) (P_t f)^{q(t)}] +
  (q(t) / 𝔼_π[(P_t f)^{q(t)}]) 𝔼_π[(P_t f)^{q(t)-1} L(P_t f)]`. -/
theorem ReversibleMarkovSemigroup.hasDerivWithinAt_log_integral_rpow
    {E : Type*} [MeasurableSpace E] {π : Measure E} [IsProbabilityMeasure π]
    (S : ReversibleMarkovSemigroup π) {f : E → ℝ} (hf : S.InCore f)
    {c M : ℝ} (hc : 0 < c) (hfc : ∀ x, c ≤ f x) (hfM : ∀ x, f x ≤ M)
    {q q' : ℝ → ℝ} {T : ℝ} (hq_cont : ContinuousOn q (Icc 0 T))
    (hq'_cont : ContinuousOn q' (Icc 0 T))
    (hq_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt q (q' t) (Icc 0 T) t)
    (hq_pos : ∀ t ∈ Icc 0 T, 0 < q t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt
      (fun s ↦ Real.log (∫ x, markovStepOp (S.P s) f x ^ q s ∂π))
      ((q' t / (q t * ∫ x, markovStepOp (S.P t) f x ^ q t ∂π)) *
          (∫ x, Real.log (markovStepOp (S.P t) f x ^ q t) *
            markovStepOp (S.P t) f x ^ q t ∂π) +
        (q t / ∫ x, markovStepOp (S.P t) f x ^ q t ∂π) *
          (∫ x, markovStepOp (S.P t) f x ^ (q t - 1) *
            S.L (markovStepOp (S.P t) f) x ∂π))
      (Icc 0 T) t := by
  have hf_bm := S.core_bm hf
  have hPs_bounds : ∀ s ≥ 0, ∀ x, c ≤ markovStepOp (S.P s) f x ∧ markovStepOp (S.P s) f x ≤ M :=
    fun s hs x ↦ by
      have := S.isMarkovKernel hs
      exact ⟨(markovStepOp_const _ c x).symm.trans_le
          (markovStepOp_mono _ (integrable_const c) hf_bm.integrable_finite hfc),
        (markovStepOp_mono _ hf_bm.integrable_finite (integrable_const M) hfM).trans_eq
          (markovStepOp_const _ M x)⟩
  obtain ⟨tQ, _, hQ_max⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hq_cont
  obtain ⟨tQ', _, hQ'_max⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hq'_cont.norm
  let Qmax : ℝ := max (q tQ) 1
  have hQmax_pos : 0 < Qmax := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let Q'max : ℝ := ‖q' tQ'‖
  obtain ⟨G_L, hG_L_int, hG_L_bdd⟩ := S.L_semigroup_dom hf (ht.1.trans ht.2)
  let Rmax : ℝ := max (M ^ Qmax) (c ^ (-Qmax))
  let Llog : ℝ := max |Real.log c| |Real.log M|
  let G_dom : E → ℝ := fun x ↦ (Q'max * Llog + Qmax * (G_L x / c)) * Rmax
  let G : ℝ → E → ℝ := fun s x ↦ markovStepOp (S.P s) f x ^ q s
  let G' : ℝ → E → ℝ := fun s x ↦
    (q' s * Real.log (markovStepOp (S.P s) f x) +
      q s * (S.L (markovStepOp (S.P s) f) x / markovStepOp (S.P s) f x)) *
      markovStepOp (S.P s) f x ^ q s
  have hrpow_bdd : ∀ s ∈ Icc 0 T, ∀ x, |G s x| ≤ Rmax := fun s hs x ↦ by
    dsimp only [G, Rmax]
    have hux := hPs_bounds s hs.1 x
    have hpos_u : 0 < markovStepOp (S.P s) f x := hc.trans_le hux.1
    rw [abs_of_pos (Real.rpow_pos_of_pos hpos_u _)]
    by_cases hu1 : 1 ≤ markovStepOp (S.P s) f x
    · exact ((Real.rpow_le_rpow_of_exponent_le hu1 ((hQ_max hs).trans (le_max_left _ _))).trans
        (Real.rpow_le_rpow hpos_u.le hux.2 hQmax_pos.le)).trans (le_max_left _ _)
    · exact ((Real.rpow_le_rpow_of_exponent_ge hpos_u (not_le.mp hu1).le
        (by linarith [hq_pos s hs])).trans
        (Real.rpow_le_rpow_of_nonpos hc hux.1 (by linarith))).trans (le_max_right _ _)
  have hG_int : ∀ s ∈ Icc 0 T, Integrable (G s) π := fun s hs ↦ by
    have := S.isMarkovKernel hs.1
    exact Integrable.of_bound
      ((isBoundedMeasurable_markovStepOp _ hf_bm).measurable.pow_const (q s)).aestronglyMeasurable
      Rmax (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hrpow_bdd s hs x)
  have hlog_bdd_fn : ∀ s ∈ Icc 0 T, ∀ x, |Real.log (markovStepOp (S.P s) f x)| ≤ Llog := by
    intro s hs x
    have hux := hPs_bounds s hs.1 x
    have hlow : -Llog ≤ Real.log c := by
      have : |Real.log c| ≤ Llog := le_max_left _ _
      linarith [neg_abs_le (Real.log c)]
    exact abs_le.mpr ⟨hlow.trans (Real.log_le_log hc hux.1),
      (Real.log_le_log (hc.trans_le hux.1) hux.2).trans
        ((le_abs_self _).trans (le_max_right _ _))⟩
  have hG_dom_int : Integrable G_dom π :=
    ((integrable_const (Q'max * Llog)).add ((hG_L_int.div_const c).const_mul Qmax)).mul_const Rmax
  have hG'_bdd : ∀ x, ∀ s ∈ Icc 0 T, |G' s x| ≤ G_dom x := fun x s hs ↦ by
    dsimp only [G', G_dom]
    rw [abs_mul]
    have hux := hPs_bounds s hs.1 x
    have hpos_u : 0 < markovStepOp (S.P s) f x := hc.trans_le hux.1
    have hnum : |S.L (markovStepOp (S.P s) f) x| ≤ G_L x := hG_L_bdd s hs x
    have hG_L_nn : 0 ≤ G_L x := (abs_nonneg _).trans hnum
    have hLu_bdd : |S.L (markovStepOp (S.P s) f) x / markovStepOp (S.P s) f x| ≤ G_L x / c := by
      rw [abs_div, abs_of_pos hpos_u]
      exact div_le_div₀ hG_L_nn hnum hc hux.1
    have hq'_le : |q' s| ≤ Q'max := by simpa [Q'max, Real.norm_eq_abs] using hQ'_max hs
    have hq_le : |q s| ≤ Qmax :=
      (abs_of_pos (hq_pos s hs)).symm ▸ (hQ_max hs).trans (le_max_left _ _)
    have h1 : |q' s * Real.log (markovStepOp (S.P s) f x) +
          q s * (S.L (markovStepOp (S.P s) f) x / markovStepOp (S.P s) f x)| ≤
        Q'max * Llog + Qmax * (G_L x / c) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul hq'_le (hlog_bdd_fn s hs x) (abs_nonneg _) (norm_nonneg _)
      · rw [abs_mul]; exact mul_le_mul hq_le hLu_bdd (abs_nonneg _) hQmax_pos.le
    exact mul_le_mul h1 (hrpow_bdd s hs x) (abs_nonneg _)
      (add_nonneg (mul_nonneg (norm_nonneg _) (le_max_of_le_left (abs_nonneg _)))
        (mul_nonneg hQmax_pos.le (div_nonneg hG_L_nn hc.le)))
  have hG_deriv : ∀ x, ∀ s ∈ Icc 0 T, HasDerivWithinAt (G · x) (G' s x) (Icc 0 T) s := by
    intro x s hs
    have hpos_u : 0 < markovStepOp (S.P s) f x := hc.trans_le (hPs_bounds s hs.1 x).1
    have hdu : HasDerivWithinAt (fun r ↦ markovStepOp (S.P r) f x)
        (S.L (markovStepOp (S.P s) f) x) (Icc 0 T) s :=
      (S.hasDerivWithinAt_semigroup hf hs.1 x).mono Icc_subset_Ici_self
    have hdexp := ((hq_deriv s hs).mul (hdu.log hpos_u.ne')).exp
    have hfn : ∀ r ∈ Icc 0 T,
        G r x = Real.exp (q r * Real.log (markovStepOp (S.P r) f x)) := fun r hr ↦ by
      dsimp only [G]
      rw [Real.rpow_def_of_pos (hc.trans_le (hPs_bounds r hr.1 x).1), mul_comm]
    refine (hdexp.congr hfn (hfn s hs)).congr_deriv ?_
    rw [Pi.mul_apply, mul_comm (q s), ← Real.rpow_def_of_pos hpos_u]
    dsimp only [G']; ring
  have hd_int := hasDerivWithinAt_integral_of_dominated_convex (convex_Icc 0 T) ht hG_int
    hG_dom_int hG'_bdd hG_deriv
  have hint_pos : 0 < ∫ x, G t x ∂π := by
    have hle := integral_mono (integrable_const (c ^ q t)) (hG_int t ht) fun x ↦
      Real.rpow_le_rpow hc.le (hPs_bounds t ht.1 x).1 (hq_pos t ht).le
    rw [integral_const, probReal_univ, one_smul] at hle
    exact (Real.rpow_pos_of_pos hc _).trans_le hle
  refine ((Real.hasDerivAt_log hint_pos.ne').comp_hasDerivWithinAt t hd_int).congr_deriv ?_
  have := S.isMarkovKernel ht.1
  let u : E → ℝ := markovStepOp (S.P t) f
  have hu_pos : ∀ x, 0 < u x := fun x ↦ hc.trans_le (hPs_bounds t ht.1 x).1
  have hu_bm : IsBoundedMeasurable u := isBoundedMeasurable_markovStepOp (S.P t) hf_bm
  have hlog_bm : IsBoundedMeasurable (fun x ↦ Real.log (u x)) :=
    ⟨hu_bm.measurable.log, Llog, hlog_bdd_fn t ht⟩
  have huq_bm : IsBoundedMeasurable (fun x ↦ u x ^ q t) :=
    ⟨hu_bm.measurable.pow_const (q t), Rmax, hrpow_bdd t ht⟩
  have huqm1_bdd : ∀ x, |u x ^ (q t - 1)| ≤ Rmax / c := fun x ↦ by
    have hp := hu_pos x
    rw [abs_of_pos (Real.rpow_pos_of_pos hp _), Real.rpow_sub hp, Real.rpow_one]
    exact div_le_div₀ ((abs_nonneg _).trans (hrpow_bdd t ht x))
      ((le_abs_self _).trans (hrpow_bdd t ht x)) hc (hPs_bounds t ht.1 x).1
  have hsplit_pt : G' t = fun x ↦
      (q' t / q t) * (Real.log (u x ^ q t) * u x ^ q t) + q t * (u x ^ (q t - 1) * S.L u x) := by
    ext x
    change (q' t * Real.log (u x) + q t * (S.L u x / u x)) * u x ^ q t =
      (q' t / q t) * (Real.log (u x ^ q t) * u x ^ q t) + q t * (u x ^ (q t - 1) * S.L u x)
    have hp := hu_pos x
    rw [Real.log_rpow hp, Real.rpow_sub hp, Real.rpow_one]
    field_simp [hp.ne', (hq_pos t ht).ne']
  have hint1 : Integrable (fun x ↦ (q' t / q t) * (Real.log (u x ^ q t) * u x ^ q t)) π := by
    have hl_eq : (fun x ↦ (q' t / q t) * (Real.log (u x ^ q t) * u x ^ q t)) =
        fun x ↦ (q' t / q t) * (q t * (Real.log (u x) * u x ^ q t)) := by
      ext x; rw [Real.log_rpow (hu_pos x)]; ring
    rw [hl_eq]
    exact ((hlog_bm.mul huq_bm).const_mul (q t)).integrable_finite.const_mul _
  have hint2 : Integrable (fun x ↦ q t * (u x ^ (q t - 1) * S.L u x)) π :=
    ((S.L_integrable (S.core_semigroup ht.1 hf)).bdd_mul
      (hu_bm.measurable.pow_const (q t - 1)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact huqm1_bdd x)).const_mul (q t)
  rw [hsplit_pt, integral_add hint1 hint2, integral_const_mul, integral_const_mul]
  dsimp only [G, u]
  field_simp [hint_pos.ne', (hq_pos t ht).ne']

end LogMomentDerivative

end Papers.arxiv_2405_19553
