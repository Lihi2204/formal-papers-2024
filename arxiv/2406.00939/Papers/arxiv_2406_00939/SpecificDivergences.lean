module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinchun Yu, Shuangqing Wei, Xiao-Ping
   Zhang, "Bounds on f-Divergences between Distributions within Generalized
   Quasi-$\varepsilon$-Neighborhood", arXiv:2406.00939 (v1), https://arxiv.org/abs/2406.00939.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2406_00939.NeighborhoodBounds

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Sections V.A.1 and V.A.2: KL and $\chi^2$ Divergences vs Total Variation

Formalization of Sections V.A.1 and V.A.2 of Yu–Wei–Zhang (`arXiv:2406.00939v1`) under
standard Lean axioms, instantiating the local reverse Pinsker and $f$-divergence bounds from
`NeighborhoodBounds.lean` along with shared calculus, extrema, and finite-measure helpers:

* Shared helpers: iterated derivatives on `(0, ∞)`, boundary infima/suprema of monotone/antitone
  functions on open intervals, cubic-remainder extrema for generators with nonpositive monotone
  third derivative, strict monotonicity on `(0, ∞)` from positivity away from `1`, punctured-to-full
  limit extension at `1`, and finite-alphabet absolute continuity / finite $\chi^2$ criteria.
* Section V.A.1 (KL vs TV): base-2 KL generator $g_{\mathrm{KL}}(t) = t \log_2 t$, local reverse
  Pinsker sandwich, Sason–Verdú's auxiliary slope function $\varphi(t)$ and linear total-variation
  upper bound, the repaired quadratic comparison threshold between local reverse Pinsker and
  Sason–Verdú linear lower bounds, and Sason–Verdú's finite-alphabet logarithmic bound.
* Section V.A.2 ($\chi^2$ vs TV): Pearson $\chi^2$ generator $g_{\chi^2}(t) = t^2 - 1$, local
  reverse Pinsker bound (`c = 0`), and equivalence with Sason–Verdú's density-ratio linear
  $\chi^2$ bound.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators Pointwise

namespace Papers.arxiv_2406_00939

/-! ### Common Calculus, Extrema, and Measure Helpers -/

section Helpers

private lemma deriv_eqOn_Ioi {f g : ℝ → ℝ} (h : Set.EqOn f g (Set.Ioi 0))
    {t : ℝ} (ht : 0 < t) : deriv f t = deriv g t :=
  (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) h).deriv_eq

/-- Second iterated derivative on `(0, ∞)` from explicit first and second derivative witnesses. -/
theorem iteratedDeriv_two_eq_of_hasDerivAt_Ioi {f f' f'' : ℝ → ℝ}
    (h1 : ∀ t > 0, HasDerivAt f (f' t) t) (h2 : ∀ t > 0, HasDerivAt f' (f'' t) t)
    {t : ℝ} (ht : 0 < t) : iteratedDeriv 2 f t = f'' t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    deriv_eqOn_Ioi (fun _ hs ↦ (h1 _ hs).deriv) ht, (h2 t ht).deriv]

/-- Third iterated derivative on `(0, ∞)` from explicit first, second, and third derivative
witnesses. -/
theorem iteratedDeriv_three_eq_of_hasDerivAt_Ioi {f f' f'' f''' : ℝ → ℝ}
    (h1 : ∀ t > 0, HasDerivAt f (f' t) t) (h2 : ∀ t > 0, HasDerivAt f' (f'' t) t)
    (h3 : ∀ t > 0, HasDerivAt f'' (f''' t) t) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 3 f t = f''' t := by
  rw [iteratedDeriv_succ, deriv_eqOn_Ioi
    (fun _ hs ↦ iteratedDeriv_two_eq_of_hasDerivAt_Ioi h1 h2 hs) ht, (h3 t ht).deriv]

/-- Infimum of a monotone function on `(a, b)` equals its right-continuous value at `a`. -/
theorem sInf_image_Ioo_of_monotoneOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hmono : MonotoneOn f (Set.Icc a b)) (hcont : ContinuousWithinAt f (Set.Ioi a) a) :
    sInf (f '' Set.Ioo a b) = f a := by
  have hne : (f '' Set.Ioo a b).Nonempty := ⟨f ((a + b) / 2), _, ⟨by linarith, by linarith⟩, rfl⟩
  have hbd : BddBelow (f '' Set.Ioo a b) :=
    ⟨f a, fun _ ⟨s, hs, hs'⟩ ↦ hs' ▸ hmono ⟨le_rfl, hab.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1.le⟩
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    (le_csInf hne fun _ ⟨_, hθ, hθ'⟩ ↦ hθ' ▸ hmono ⟨le_rfl, hab.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1.le)
  obtain ⟨θ, hθ_lt, hθ_mem⟩ :=
    ((hcont.eventually (eventually_lt_nhds (by linarith : f a < f a + δ))).and
      (Ioo_mem_nhdsGT hab)).exists
  exact (csInf_le hbd ⟨θ, hθ_mem, rfl⟩).trans hθ_lt.le

/-- Supremum of an antitone function on `(a, b)` equals its right-continuous value at `a`. -/
theorem sSup_image_Ioo_of_antitoneOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hanti : AntitoneOn f (Set.Icc a b)) (hcont : ContinuousWithinAt f (Set.Ioi a) a) :
    sSup (f '' Set.Ioo a b) = f a := by
  have hneg : (fun x ↦ -f x) '' Set.Ioo a b = -(f '' Set.Ioo a b) := by
    ext y; simp only [Set.mem_image, Set.mem_neg]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩⟩
  have hinf := sInf_image_Ioo_of_monotoneOn hab hanti.neg hcont.neg
  rw [hneg, Real.sInf_neg] at hinf; linarith

/-- Supremum of a monotone function on `(a, b)` equals its left-continuous value at `b`. -/
theorem sSup_image_Ioo_of_monotoneOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hmono : MonotoneOn f (Set.Icc a b)) (hcont : ContinuousWithinAt f (Set.Iio b) b) :
    sSup (f '' Set.Ioo a b) = f b := by
  let g : ℝ → ℝ := fun x ↦ f (-x)
  have himg : g '' Set.Ioo (-b) (-a) = f '' Set.Ioo a b := by
    ext y; simp only [Set.mem_image, Set.mem_Ioo, g]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨-x, ⟨by linarith, by linarith⟩, h⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨-x, ⟨by linarith, by linarith⟩, by simpa using h⟩⟩
  have hanti : AntitoneOn g (Set.Icc (-b) (-a)) := fun _ hx _ hy hxy ↦
    hmono ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
      (neg_le_neg hxy)
  have hcont' : ContinuousWithinAt g (Set.Ioi (-b)) (-b) :=
    (hcont.tendsto.comp tendsto_neg_nhdsGT_neg).trans_eq (by simp [g])
  rw [← himg, sSup_image_Ioo_of_antitoneOn (neg_lt_neg hab) hanti hcont']; simp [g]

/-- Exact evaluation of `gammaSup` and `gammaInf` when the third derivative is nonpositive and
monotone on `[1 - m * ε, 1 + M * ε]`. -/
theorem gamma_of_thirdDeriv_nonpos_mono {g : ℝ → ℝ} (hg : ContDiffOn ℝ 3 g (Set.Ioi 0))
    {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) (hmε : 0 < 1 - m * ε)
    (hneg : ∀ θ ∈ Set.Ioo (1 - m * ε) (1 + M * ε), iteratedDeriv 3 g θ ≤ 0)
    (hmono : MonotoneOn (iteratedDeriv 3 g) (Set.Icc (1 - m * ε) (1 + M * ε)))
    (hcont : ContinuousWithinAt (iteratedDeriv 3 g) (Set.Ioi (1 - m * ε)) (1 - m * ε)) :
    gammaSup g ε m M = -m * iteratedDeriv 3 g (1 - m * ε) ∧
      gammaInf g ε m M = M * iteratedDeriv 3 g (1 - m * ε) := by
  have hsplit := gammaSup_gammaInf_of_thirdDeriv_nonpos hg hε hm hM hmε hneg
  rwa [sInf_image_Ioo_of_monotoneOn (by nlinarith) hmono hcont] at hsplit

/-- A continuous function on `(0, ∞)` with positive derivative on `(0, 1) ∪ (1, ∞)` is strictly
monotone on `(0, ∞)`. -/
theorem strictMonoOn_Ioi_of_deriv_pos_ne_one {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioi 0))
    (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), t ≠ 1 → 0 < deriv f t) :
    StrictMonoOn f (Set.Ioi 0) := by
  have hleft : StrictMonoOn f (Set.Ioc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioc 0 1) (hcont.mono Set.Ioc_subset_Ioi_self) fun t ht ↦
      by rw [interior_Ioc] at ht; exact hpos t ht.1 ht.2.ne
  have hright : StrictMonoOn f (Set.Ici 1) :=
    strictMonoOn_of_deriv_pos (convex_Ici 1) (hcont.mono (Set.Ici_subset_Ioi.mpr zero_lt_one))
      fun t ht ↦ by rw [interior_Ici] at ht; exact hpos t (zero_lt_one.trans ht) ht.ne'
  intro x hx y hy hxy
  rcases le_or_gt x 1 with hx1 | hx1
  · rcases le_or_gt y 1 with hy1 | hy1
    · exact hleft ⟨hx, hx1⟩ ⟨hy, hy1⟩ hxy
    · rcases hx1.eq_or_lt with rfl | hlt
      · exact hright le_rfl hy1.le hxy
      · exact (hleft ⟨hx, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hlt).trans (hright le_rfl hy1.le hy1)
  · exact hright hx1.le (hx1.trans hxy).le hxy

/-- Extend convergence to `1` along `𝓝[≠] 1` to full `𝓝 1` when `f 1 = 1`. -/
theorem tendsto_nhds_one_of_nhdsNE {f : ℝ → ℝ} (hf1 : f 1 = 1)
    (h : Tendsto f (𝓝[≠] 1) (𝓝 1)) : Tendsto f (𝓝 1) (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  filter_upwards [eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp h δ hδ)] with t ht
  by_cases ht1 : t = 1; · simpa [ht1, hf1] using hδ
  · exact ht ht1

/-- On a finite measurable space with singleton atoms, positive reference singleton masses imply
`P₁ ≪ P₀` and finiteness of `chiSqDiv P₁ P₀`. -/
theorem ac_and_chiSq_ne_top_of_finite {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P₁ P₀ : Measure Ω) [IsFiniteMeasure P₀]
    (hQ_pos : ∀ x : Ω, P₀ {x} ≠ 0) :
    P₁ ≪ P₀ ∧ InformationTheory.chiSqDiv P₁ P₀ ≠ ⊤ := by
  cases nonempty_fintype Ω
  have hPQ := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero (μ := P₁) hQ_pos
  refine ⟨hPQ, ?_⟩
  rw [InformationTheory.chiSqDiv_of_ac hPQ, lintegral_fintype]
  exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)

end Helpers

/-! ### Section V.A.1: Base-2 Kullback–Leibler Divergence vs Total Variation -/

section KLvsTV

/-- Base-2 Kullback–Leibler generator $g_{\mathrm{KL}}(t) = t \log_2 t$. -/
noncomputable def gKL (t : ℝ) : ℝ := t * (Real.log t / Real.log 2)

/-- Definitional unfolding of `gKL`. -/
theorem gKL_def (t : ℝ) : gKL t = t * (Real.log t / Real.log 2) := rfl

/-- Normalization of `gKL` at `t = 1`. -/
@[simp, grind =] theorem gKL_one : gKL 1 = 0 := by simp [gKL_def]

/-- Boundary value of `gKL` at `t = 0`. -/
@[simp, grind =] theorem gKL_zero : gKL 0 = 0 := by simp [gKL_def]

/-- Identification of `(InformationTheory.fDiv gKL P₁ P₀).toReal` with `klDivBase2 P₁ P₀`. -/
theorem toReal_fDiv_gKL {Ω : Type*} [MeasurableSpace Ω] (P₁ P₀ : Measure Ω)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] :
    (InformationTheory.fDiv gKL P₁ P₀).toReal = klDivBase2 P₁ P₀ := by
  rw [show gKL = fun t ↦ t * (Real.log t / Real.log 2) from funext gKL_def]
  exact (klDivBase2_eq_toReal_fDiv P₁ P₀).symm

/-- `gKL` belongs to the second generator class $D_2$. -/
theorem isD2Generator_gKL : IsD2Generator gKL := by
  have hcvx : ConvexOn ℝ (Set.Ioi 0) gKL :=
    ((convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)).smul
      (inv_nonneg.mpr (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))).congr
        fun t _ ↦ by dsimp [gKL]; ring
  have hcd : ContDiffOn ℝ 3 gKL (Set.Ioi 0) := fun t ht ↦
    (contDiffAt_id.mul ((contDiffAt_id.log (ne_of_gt ht)).div_const _)).contDiffWithinAt
  exact (isD2Generator_iff gKL).mpr ⟨hcvx, gKL_one, hcd⟩

private lemma hasDerivAt_gKL {t : ℝ} (ht : 0 < t) :
    HasDerivAt gKL ((Real.log t + 1) / Real.log 2) t := by
  rw [show gKL = fun x ↦ (x * Real.log x) / Real.log 2 from funext fun x ↦ by rw [gKL_def]; ring]
  exact (hasDerivAt_mul_log ht.ne').div_const (Real.log 2)

/-- First derivative of `gKL` on `(0, ∞)`. -/
theorem deriv_gKL {t : ℝ} (ht : 0 < t) : deriv gKL t = (Real.log t + 1) / Real.log 2 :=
  (hasDerivAt_gKL ht).deriv

/-- First derivative of `gKL` at `t = 1`. -/
@[simp, grind =] theorem deriv_gKL_one : deriv gKL 1 = (Real.log 2)⁻¹ := by
  simp [deriv_gKL zero_lt_one]

/-- Second derivative of `gKL` on `(0, ∞)`. -/
theorem iteratedDeriv_two_gKL {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 gKL t = (t * Real.log 2)⁻¹ :=
  iteratedDeriv_two_eq_of_hasDerivAt_Ioi (f'' := fun x ↦ (x * Real.log 2)⁻¹)
    (fun _ ↦ hasDerivAt_gKL) (fun _ hx ↦
      (((hasDerivAt_log hx.ne').add_const 1).div_const (Real.log 2)).congr_deriv
        (by rw [div_eq_inv_mul, mul_inv]; ring)) ht

/-- Second derivative of `gKL` at `t = 1`. -/
@[simp, grind =] theorem iteratedDeriv_two_gKL_one : iteratedDeriv 2 gKL 1 = (Real.log 2)⁻¹ := by
  simpa using iteratedDeriv_two_gKL zero_lt_one

/-- Third derivative of `gKL` on `(0, ∞)`. -/
theorem iteratedDeriv_three_gKL {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 3 gKL t = -(t ^ 2 * Real.log 2)⁻¹ :=
  iteratedDeriv_three_eq_of_hasDerivAt_Ioi (f'' := fun x ↦ (x * Real.log 2)⁻¹)
    (f''' := fun x ↦ -(x ^ 2 * Real.log 2)⁻¹) (fun _ ↦ hasDerivAt_gKL)
    (fun _ hx ↦ (((hasDerivAt_log hx.ne').add_const 1).div_const (Real.log 2)).congr_deriv
      (by rw [div_eq_inv_mul, mul_inv]; ring))
    (fun _ hx ↦ by
      rw [show (fun x ↦ (x * Real.log 2)⁻¹) = fun x ↦ x⁻¹ / Real.log 2 from
        funext fun x ↦ by rw [div_eq_inv_mul, mul_inv]; ring]
      exact ((hasDerivAt_inv hx.ne').div_const (Real.log 2)).congr_deriv
        (by rw [neg_div, mul_inv, div_eq_mul_inv])) ht

private lemma gamma_gKL_aux {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (hmε : 0 < 1 - m * ε) :
    gammaSup gKL ε m M = m / ((1 - m * ε) ^ 2 * Real.log 2) ∧
      gammaInf gKL ε m M = -M / ((1 - m * ε) ^ 2 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsplit := gamma_of_thirdDeriv_nonpos_mono isD2Generator_gKL.contDiff hε hm hM hmε
    (fun θ hθ ↦ by rw [iteratedDeriv_three_gKL (hmε.trans hθ.1), neg_nonpos]; positivity)
    (fun x hx y _ hxy ↦ by
      have hx0 : 0 < x := hmε.trans_le hx.1
      rw [iteratedDeriv_three_gKL hx0, iteratedDeriv_three_gKL (hx0.trans_le hxy), neg_le_neg_iff]
      exact inv_anti₀ (mul_pos (sq_pos_of_pos hx0) hlog2)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0.le hxy 2) hlog2.le))
    ((show ContinuousAt (fun θ : ℝ ↦ -(θ ^ 2 * Real.log 2)⁻¹) (1 - m * ε) by
      fun_prop (disch := positivity)).continuousWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun θ (hθ : 1 - m * ε < θ) ↦
        iteratedDeriv_three_gKL (hmε.trans hθ)) (iteratedDeriv_three_gKL hmε))
  rw [iteratedDeriv_three_gKL hmε] at hsplit
  exact ⟨by rw [hsplit.1]; ring, by rw [hsplit.2]; ring⟩

/-- Exact evaluation of `gammaSup gKL ε m M` for `0 < 1 - m * ε`. -/
theorem gammaSup_gKL {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (hmε : 0 < 1 - m * ε) :
    gammaSup gKL ε m M = m / ((1 - m * ε) ^ 2 * Real.log 2) :=
  (gamma_gKL_aux hε hm hM hmε).1

/-- Exact evaluation of `gammaInf gKL ε m M` for `0 < 1 - m * ε`. -/
theorem gammaInf_gKL {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (hmε : 0 < 1 - m * ε) :
    gammaInf gKL ε m M = -M / ((1 - m * ε) ^ 2 * Real.log 2) :=
  (gamma_gKL_aux hε hm hM hmε).2

/-- Exact value of the normalized cubic remainder threshold for `gKL`. -/
theorem eps_mul_gammaSup_div_gKL {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (hmε : 0 < 1 - m * ε) :
    ε * gammaSup gKL ε m M / (3 * iteratedDeriv 2 gKL 1) = ε * m / (3 * (1 - m * ε) ^ 2) := by
  rw [gammaSup_gKL hε hm hM hmε, iteratedDeriv_two_gKL_one]
  field_simp [(Real.log_pos one_lt_two).ne', hmε.ne']

/-- Local reverse Pinsker and Pinsker sandwich for base-2 KL divergence and total variation. -/
theorem kl_reverse_pinsker_sandwich {Ω : Type*} [MeasurableSpace Ω] {ε m M c : ℝ}
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmε : 0 < 1 - m * ε)
    (hc : ε * m / (3 * (1 - m * ε) ^ 2) ≤ c) :
    Real.sqrt (deltaCoeff ε P₁ P₀ * klDivBase2 P₁ P₀ * Real.log 2 /
        (2 * (1 + c) * (max m M) ^ 2)) ≤ ProbabilityTheory.probTvDist P₁ P₀ ∧
      ProbabilityTheory.probTvDist P₁ P₀ ≤ Real.sqrt ((Real.log 2 / 2) * klDivBase2 P₁ P₀) ∧
      Real.sqrt ((Real.log 2 / 2) * klDivBase2 P₁ P₀) ≤
        Real.sqrt ((1 / 2) * klDivBase2 P₁ P₀) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hg2 : 0 < iteratedDeriv 2 gKL 1 := by rw [iteratedDeriv_two_gKL_one]; exact inv_pos.mpr hlog2
  have hc' : ε * gammaSup gKL ε m M / (3 * iteratedDeriv 2 gKL 1) ≤ c := by
    rwa [eps_mul_gammaSup_div_gKL h.pos_eps h.pos_m h.pos_M hmε]
  have hrev := (local_reverse_pinsker isD2Generator_gKL hg2 h hmε hc').2.2
  rw [toReal_fDiv_gKL, iteratedDeriv_two_gKL_one, show deltaCoeff ε P₁ P₀ * klDivBase2 P₁ P₀ /
      (2 * (1 + c) * (Real.log 2)⁻¹ * (max m M) ^ 2) =
      deltaCoeff ε P₁ P₀ * klDivBase2 P₁ P₀ * Real.log 2 / (2 * (1 + c) * (max m M) ^ 2) by
    field_simp [hlog2.ne']] at hrev
  have hkl_ne_top : InformationTheory.klDiv P₁ P₀ ≠ ⊤ :=
    ne_top_of_le_ne_top h.chiSq_ne_top (InformationTheory.klDiv_le_chiSqDiv P₁ P₀)
  have hlog2_le : Real.log 2 ≤ 1 :=
    (Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq
      (Real.log_exp 1)
  exact ⟨hrev, probTvDist_le_sqrt_half_log_two_mul_klDivBase2 hkl_ne_top,
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) (klDivBase2_nonneg P₁ P₀))⟩

/-- Squared ratio between the local reverse Pinsker lower bound and the classical Pinsker upper
bound for base-2 KL divergence. -/
theorem kl_tv_bound_ratio {Ω : Type*} [MeasurableSpace Ω] {ε m M c : ℝ}
    {P₁ P₀ : Measure Ω} (hγ : max m M ≠ 0) (hc : -1 < c) (hkl : 0 < klDivBase2 P₁ P₀) :
    (Real.sqrt (deltaCoeff ε P₁ P₀ * klDivBase2 P₁ P₀ * Real.log 2 /
        (2 * (1 + c) * (max m M) ^ 2)) / Real.sqrt ((1 / 2) * klDivBase2 P₁ P₀)) ^ 2 =
      (deltaCoeff ε P₁ P₀ / (max m M) ^ 2) * (Real.log 2 / (1 + c)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc1 : 0 < 1 + c := by linarith
  have hnum_nn : 0 ≤ deltaCoeff ε P₁ P₀ * klDivBase2 P₁ P₀ * Real.log 2 /
      (2 * (1 + c) * (max m M) ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (deltaCoeff_nonneg _ _ _) hkl.le) hlog2.le) (by positivity)
  rw [div_pow, Real.sq_sqrt hnum_nn, Real.sq_sqrt (by positivity)]
  field_simp [hc1.ne', hγ, hkl.ne']

/-- Specialization of `kl_reverse_pinsker_sandwich` at `ε = 1 / 10`, `max m M = 1`, and `c = 1`. -/
theorem kl_reverse_pinsker_eps_tenth {Ω : Type*} [MeasurableSpace Ω] {m M : ℝ}
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps (1 / 10) m M P₁ P₀) (hmax : max m M = 1) :
    (1 / 2 : ℝ) * Real.sqrt (klDivBase2 P₁ P₀ * deltaCoeff (1 / 10) P₁ P₀ * Real.log 2) ≤
      ProbabilityTheory.probTvDist P₁ P₀ := by
  have hm1 : m ≤ 1 := hmax ▸ le_max_left m M
  have hmε : 0 < 1 - m * (1 / 10) := by linarith
  have hc : (1 / 10 : ℝ) * m / (3 * (1 - m * (1 / 10)) ^ 2) ≤ 1 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by linarith : 9 / 10 ≤ 1 - m * (1 / 10)) 2
    rw [div_le_one (by positivity)]; nlinarith
  have hrev := (kl_reverse_pinsker_sandwich h hmε hc).1
  have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rwa [← show (1 / 2 : ℝ) *
      Real.sqrt (klDivBase2 P₁ P₀ * deltaCoeff (1 / 10) P₁ P₀ * Real.log 2) =
      Real.sqrt (deltaCoeff (1 / 10) P₁ P₀ * klDivBase2 P₁ P₀ * Real.log 2 /
        (2 * (1 + 1) * (max m M) ^ 2)) by
    rw [hmax, hhalf, ← Real.sqrt_mul (by norm_num)]; congr 1; ring] at hrev

/-- Sason–Verdú's auxiliary slope function $\varphi(t)$ for linear KL-vs-TV comparison. -/
noncomputable def verduPhi (t : ℝ) : ℝ :=
  if t = 0 then 0 else if t = 1 then (Real.log 2)⁻¹ else t * (Real.log t / Real.log 2) / (t - 1)

/-- Definitional unfolding of `verduPhi`. -/
theorem verduPhi_def (t : ℝ) :
    verduPhi t = if t = 0 then 0
      else if t = 1 then (Real.log 2)⁻¹ else t * (Real.log t / Real.log 2) / (t - 1) := rfl

/-- Evaluation of `verduPhi` at `0`. -/
@[simp, grind =] theorem verduPhi_zero : verduPhi 0 = 0 := by simp [verduPhi_def]

/-- Evaluation of `verduPhi` at `1`. -/
@[simp, grind =] theorem verduPhi_one : verduPhi 1 = (Real.log 2)⁻¹ := by simp [verduPhi_def]

/-- Evaluation of `verduPhi` away from `0` and `1`. -/
theorem verduPhi_of_ne_zero_of_ne_one {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    verduPhi t = t * (Real.log t / Real.log 2) / (t - 1) := by
  rw [verduPhi_def, ite_eq_right ht0, ite_eq_right ht1]

/-- Natural-logarithm rescaling $\psi(t) = (\log 2) \varphi(t)$ on `(0, ∞)`. -/
noncomputable def verduPsi (t : ℝ) : ℝ := if t = 1 then 1 else t * Real.log t / (t - 1)

/-- Definitional unfolding of `verduPsi`. -/
theorem verduPsi_def (t : ℝ) : verduPsi t = if t = 1 then 1 else t * Real.log t / (t - 1) := rfl

private lemma verduPhi_eq_mul_verduPsi {t : ℝ} (ht : 0 < t) :
    verduPhi t = (Real.log 2)⁻¹ * verduPsi t := by
  by_cases ht1 : t = 1; · subst ht1; simp [verduPsi_def]
  · rw [verduPhi_of_ne_zero_of_ne_one ht.ne' ht1, verduPsi_def, ite_eq_right ht1]; ring

/-- Continuity limit of `verduPsi` at `t = 1`. -/
theorem tendsto_verduPsi_one : Tendsto verduPsi (𝓝 (1 : ℝ)) (𝓝 1) := by
  have hslope : Tendsto (fun t : ℝ ↦ (Real.log t - Real.log 1) / (t - 1)) (𝓝[≠] 1) (𝓝 1) :=
    (hasDerivAt_iff_tendsto_slope.mp
      ((Real.hasDerivAt_log one_ne_zero).congr_deriv inv_one)).congr
      fun t ↦ by rw [slope_def_field]
  have hmul : Tendsto (fun t : ℝ ↦ t * ((Real.log t - Real.log 1) / (t - 1)))
      (𝓝[≠] 1) (𝓝 1) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul hslope
  refine tendsto_nhds_one_of_nhdsNE (by simp [verduPsi_def]) (hmul.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht1 : t ≠ 1)
  rw [verduPsi_def, ite_eq_right ht1, Real.log_one, sub_zero]; ring

private lemma hasDerivAt_verduPsi {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    HasDerivAt verduPsi ((t - 1 - Real.log t) / (t - 1) ^ 2) t := by
  have hq : HasDerivAt (fun x ↦ x * Real.log x / (x - 1))
      ((t - 1 - Real.log t) / (t - 1) ^ 2) t :=
    ((hasDerivAt_mul_log ht.ne').fun_div ((hasDerivAt_id t).sub_const 1)
      (sub_ne_zero.mpr ht1)).congr_deriv (by simp only [id_eq]; ring)
  refine hq.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds ht1] with x (hx1 : x ≠ 1)
  rw [verduPsi_def, ite_eq_right hx1]

private lemma strictMonoOn_verduPsi_Ioi : StrictMonoOn verduPsi (Set.Ioi 0) := by
  refine strictMonoOn_Ioi_of_deriv_pos_ne_one (fun t ht ↦ ?_) (fun t ht ht1 ↦ ?_)
  · by_cases ht1 : t = 1
    · subst ht1
      exact (tendsto_verduPsi_one.mono_left nhdsWithin_le_nhds).trans_eq (by simp [verduPsi_def])
    · exact (hasDerivAt_verduPsi ht ht1).continuousAt.continuousWithinAt
  · rw [(hasDerivAt_verduPsi ht ht1).deriv]
    exact div_pos (sub_pos.mpr (Real.log_lt_sub_one_of_pos ht ht1))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr ht1))

/-- `verduPhi` is strictly monotone increasing on `[0, ∞)`. -/
theorem strictMonoOn_verduPhi : StrictMonoOn verduPhi (Set.Ici 0) := by
  have hlog2 : 0 < (Real.log 2)⁻¹ := inv_pos.mpr (Real.log_pos one_lt_two)
  have hpos {t : ℝ} (ht : 0 < t) : 0 < verduPhi t := by
    rw [verduPhi_eq_mul_verduPsi ht]; refine mul_pos hlog2 ?_
    by_cases ht1 : t = 1; · subst ht1; simp [verduPsi_def]
    · rw [verduPsi_def, ite_eq_right ht1]
      rcases lt_or_gt_of_ne ht1 with hlt | hgt
      · exact div_pos_of_neg_of_neg
          (mul_neg_of_pos_of_neg ht (Real.log_neg ht hlt)) (sub_neg.mpr hlt)
      · exact div_pos (mul_pos ht (Real.log_pos hgt)) (sub_pos.mpr hgt)
  intro x hx y _ hxy
  rcases (Set.mem_Ici.mp hx).eq_or_lt with rfl | hx0
  · rw [verduPhi_zero]; exact hpos hxy
  · rw [verduPhi_eq_mul_verduPsi hx0, verduPhi_eq_mul_verduPsi (hx0.trans hxy)]
    exact mul_lt_mul_of_pos_left (strictMonoOn_verduPsi_Ioi hx0 (hx0.trans hxy) hxy) hlog2

/-- `verduPhi` is monotone nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_verduPhi : MonotoneOn verduPhi (Set.Ici 0) :=
  strictMonoOn_verduPhi.monotoneOn

/-- Sason–Verdú linear total-variation upper bound on `klDivBase2` in a local
quasi-$\varepsilon$-neighborhood. -/
theorem klDivBase2_le_verdu_linear {Ω : Type*} [MeasurableSpace Ω] {ε m M : ℝ}
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmε : 0 < 1 - m * ε) :
    klDivBase2 P₁ P₀ ≤
      (verduPhi (1 + M * ε) - verduPhi (1 - m * ε)) * ProbabilityTheory.probTvDist P₁ P₀ := by
  have hm1 : 1 - m * ε ≠ 1 := by nlinarith [h.pos_m, h.pos_eps]
  have hM0 : 0 < 1 + M * ε := by nlinarith [h.pos_M, h.pos_eps]
  have hM1 : 1 + M * ε ≠ 1 := by nlinarith [h.pos_M, h.pos_eps]
  have hbin := fDiv_toReal_le_binette isD2Generator_gKL h hmε
  have hslope : gKL (1 - m * ε) / (m * ε) + gKL (1 + M * ε) / (M * ε) =
      verduPhi (1 + M * ε) - verduPhi (1 - m * ε) := by
    rw [verduPhi_of_ne_zero_of_ne_one hM0.ne' hM1, verduPhi_of_ne_zero_of_ne_one hmε.ne' hm1,
      gKL_def, gKL_def, add_sub_cancel_left, show (1 - m * ε) - 1 = -(m * ε) by ring]
    ring
  rw [toReal_fDiv_gKL, hslope, mul_comm] at hbin; exact hbin

/-- Repaired quadratic tightness condition comparing the local reverse Pinsker lower bound
with the Sason–Verdú linear lower bound. -/
theorem kl_reverse_pinsker_tighter_than_verdu_linear_iff {ε m M c D Δ : ℝ}
    (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) (hmε : 0 < 1 - m * ε) (hc : -1 < c)
    (hΔ : 0 < Δ) (hD : 0 ≤ D) :
    D / (verduPhi (1 + M * ε) - verduPhi (1 - m * ε)) ≤
        Real.sqrt (Δ * D * Real.log 2 / (2 * (1 + c) * (max m M) ^ 2)) ↔
      D ≤ (verduPhi (1 + M * ε) - verduPhi (1 - m * ε)) ^ 2 * Δ * Real.log 2 /
        (2 * (1 + c) * (max m M) ^ 2) := by
  set K : ℝ := verduPhi (1 + M * ε) - verduPhi (1 - m * ε)
  have hK_pos : 0 < K := sub_pos.mpr (strictMonoOn_verduPhi (Set.mem_Ici.mpr hmε.le)
    (Set.mem_Ici.mpr (by nlinarith)) (by nlinarith))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc1 : 0 < 1 + c := by linarith
  have hγ : 0 < max m M := lt_of_lt_of_le hm (le_max_left m M)
  set den : ℝ := 2 * (1 + c) * (max m M) ^ 2
  have hden_pos : 0 < den := by positivity
  rw [Real.le_sqrt (div_nonneg hD hK_pos.le) (by positivity), div_pow]
  rcases hD.eq_or_lt with rfl | hD_pos
  · simp [show 0 ≤ K ^ 2 * Δ * Real.log 2 / den by positivity]
  · rw [div_le_div_iff₀ (sq_pos_of_pos hK_pos) hden_pos, le_div_iff₀ hden_pos]
    exact ⟨fun h ↦ by nlinarith [show D * (D * den) ≤ D * (K ^ 2 * Δ * Real.log 2) by nlinarith],
      fun h ↦ by nlinarith⟩

/-- Discrete split bound $\chi^2(P_1 \| P_0) \le 2 TV(P_1, P_0)^2 / q_{\min}$ on a finite
alphabet. -/
theorem chiSqDivReal_le_two_mul_probTvDist_sq_div {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₀] {qMin : ℝ} (hq : 0 < qMin) (hq_le : ∀ x : Ω, qMin ≤ P₀.real {x}) :
    chiSqDivReal P₁ P₀ ≤ 2 * (ProbabilityTheory.probTvDist P₁ P₀) ^ 2 / qMin := by
  classical
  cases nonempty_fintype Ω
  have hPQ : P₁ ≪ P₀ := (ac_and_chiSq_ne_top_of_finite P₁ P₀ fun x hx ↦ by
    have hr := hq_le x; simp [Measure.real, hx] at hr; linarith).1
  have hpos_sum : ∑ x : Ω, max 0 (P₁.real {x} - P₀.real {x}) = ProbabilityTheory.probTvDist P₁ P₀ :=
    by rw [← InformationTheory.probTvDist_eq_sum_pos_part P₀ P₁, ProbabilityTheory.probTvDist_comm]
  have hneg_sum : ∑ x : Ω, max 0 (P₀.real {x} - P₁.real {x}) = ProbabilityTheory.probTvDist P₁ P₀ :=
    (InformationTheory.probTvDist_eq_sum_pos_part P₁ P₀).symm
  have hsum_sq : ∑ x : Ω, (P₁.real {x} - P₀.real {x}) ^ 2 ≤
      2 * (ProbabilityTheory.probTvDist P₁ P₀) ^ 2 := by
    have hsq_eq (x : Ω) : (P₁.real {x} - P₀.real {x}) ^ 2 =
        (max 0 (P₁.real {x} - P₀.real {x})) ^ 2 + (max 0 (P₀.real {x} - P₁.real {x})) ^ 2 := by
      rcases le_total (P₁.real {x}) (P₀.real {x}) with hr | hr
      · rw [max_eq_left (sub_nonpos.mpr hr), max_eq_right (sub_nonneg.mpr hr)]; ring
      · rw [max_eq_right (sub_nonneg.mpr hr), max_eq_left (sub_nonpos.mpr hr)]; ring
    simp_rw [hsq_eq, Finset.sum_add_distrib]
    linarith [hpos_sum ▸ Finset.sum_sq_le_sq_sum_of_nonneg (f := fun x : Ω ↦
      max 0 (P₁.real {x} - P₀.real {x})) fun _ _ ↦ le_max_left _ _,
      hneg_sum ▸ Finset.sum_sq_le_sq_sum_of_nonneg (f := fun x : Ω ↦
        max 0 (P₀.real {x} - P₁.real {x})) fun _ _ ↦ le_max_left _ _]
  rw [chiSqDivReal_fintype_eq hPQ]
  calc ∑ x : Ω, (P₁.real {x} - P₀.real {x}) ^ 2 / P₀.real {x}
      ≤ ∑ x : Ω, (P₁.real {x} - P₀.real {x}) ^ 2 / qMin :=
        Finset.sum_le_sum fun x _ ↦ div_le_div_of_nonneg_left (sq_nonneg _) hq (hq_le x)
    _ = (∑ x : Ω, (P₁.real {x} - P₀.real {x}) ^ 2) / qMin := (Finset.sum_div _ _ _).symm
    _ ≤ 2 * (ProbabilityTheory.probTvDist P₁ P₀) ^ 2 / qMin :=
        div_le_div_of_nonneg_right hsum_sq hq.le

/-- Finite-alphabet upper bound on `klDivBase2` in terms of `probTvDist` and minimum
reference probability `qMin` (Sason–Verdú finite-alphabet logarithmic bound). -/
theorem klDivBase2_le_logb_two_one_add_tv_sq_div {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₀] {qMin : ℝ} (hq : 0 < qMin) (hq_le : ∀ x : Ω, qMin ≤ P₀.real {x}) :
    klDivBase2 P₁ P₀ ≤ Real.logb 2 (1 + 2 * (ProbabilityTheory.probTvDist P₁ P₀) ^ 2 / qMin) := by
  have hchi_ne_top : InformationTheory.chiSqDiv P₁ P₀ ≠ ⊤ :=
    (ac_and_chiSq_ne_top_of_finite P₁ P₀ fun x hx ↦ by
      have hr := hq_le x; simp [Measure.real, hx] at hr; linarith).2
  have hkl_log := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (InformationTheory.klDiv_le_ofReal_log_one_add_toReal_chiSqDiv (μ := P₁) (ν := P₀) hchi_ne_top)
  rw [ENNReal.toReal_ofReal (Real.log_nonneg
    (by linarith [ENNReal.toReal_nonneg (a := InformationTheory.chiSqDiv P₁ P₀)]))] at hkl_log
  have hchi_le := chiSqDivReal_le_two_mul_probTvDist_sq_div (P₁ := P₁) (P₀ := P₀) hq hq_le
  rw [chiSqDivReal_def] at hchi_le
  have hlog_le := Real.log_le_log
    (by positivity : 0 < 1 + (InformationTheory.chiSqDiv P₁ P₀).toReal)
    (add_le_add le_rfl hchi_le)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [klDivBase2_def, Real.logb, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hkl_log.trans hlog_le) hlog2.le

end KLvsTV

/-! ### Section V.A.2: Pearson $\chi^2$-Divergence vs Total Variation -/

section ChiSqVsTV

/-- Pearson $\chi^2$ generator $g_{\chi^2}(t) = t^2 - 1$. -/
def gChiSq (t : ℝ) : ℝ := t ^ 2 - 1

/-- Definitional unfolding of `gChiSq`. -/
theorem gChiSq_def (t : ℝ) : gChiSq t = t ^ 2 - 1 := rfl

/-- Normalization of `gChiSq` at `t = 1`. -/
@[simp, grind =] theorem gChiSq_one : gChiSq 1 = 0 := by simp [gChiSq_def]

/-- Identification of `(InformationTheory.fDiv gChiSq P₁ P₀).toReal` with `chiSqDivReal P₁ P₀`. -/
theorem toReal_fDiv_gChiSq {Ω : Type*} [MeasurableSpace Ω] (P₁ P₀ : Measure Ω)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] :
    (InformationTheory.fDiv gChiSq P₁ P₀).toReal = chiSqDivReal P₁ P₀ := by
  rw [show gChiSq = fun t ↦ t ^ 2 - 1 from funext gChiSq_def]
  exact (chiSqDivReal_eq_toReal_fDiv_sq_sub_one P₁ P₀).symm

/-- `gChiSq` belongs to the second generator class $D_2$. -/
theorem isD2Generator_gChiSq : IsD2Generator gChiSq := by
  have hcvx : ConvexOn ℝ (Set.Ioi 0) gChiSq := ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab ↦ by
    have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
      (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul, gChiSq_def] at h ⊢; linarith⟩
  exact (isD2Generator_iff gChiSq).mpr
    ⟨hcvx, gChiSq_one, ((contDiff_id.pow 2).sub contDiff_const).contDiffOn⟩

/-- First derivative of `gChiSq`. -/
theorem deriv_gChiSq (t : ℝ) : deriv gChiSq t = 2 * t := by
  rw [show gChiSq = fun x : ℝ ↦ x ^ 2 - 1 from funext gChiSq_def]
  simp [((hasDerivAt_pow 2 t).sub_const 1).deriv]

/-- Second derivative of `gChiSq`. -/
theorem iteratedDeriv_two_gChiSq (t : ℝ) : iteratedDeriv 2 gChiSq t = 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv gChiSq = fun x ↦ 2 * x from
    funext deriv_gChiSq, (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ) :
      HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t).deriv]

/-- Second derivative of `gChiSq` at `t = 1`. -/
@[simp, grind =] theorem iteratedDeriv_two_gChiSq_one : iteratedDeriv 2 gChiSq 1 = 2 :=
  iteratedDeriv_two_gChiSq 1

/-- Third derivative of `gChiSq`. -/
theorem iteratedDeriv_three_gChiSq (t : ℝ) : iteratedDeriv 3 gChiSq t = 0 := by
  rw [iteratedDeriv_succ, show iteratedDeriv 2 gChiSq = fun _ ↦ 2 from
    funext iteratedDeriv_two_gChiSq]; simp

/-- Exact evaluation of `gammaSup gChiSq ε m M = 0`. -/
theorem gammaSup_gChiSq {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) :
    gammaSup gChiSq ε m M = 0 :=
  (gammaSup_gammaInf_eq_zero_of_thirdDeriv_eq_zero hε hm hM
    fun θ _ ↦ iteratedDeriv_three_gChiSq θ).1

/-- Exact evaluation of `gammaInf gChiSq ε m M = 0`. -/
theorem gammaInf_gChiSq {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) :
    gammaInf gChiSq ε m M = 0 :=
  (gammaSup_gammaInf_eq_zero_of_thirdDeriv_eq_zero hε hm hM
    fun θ _ ↦ iteratedDeriv_three_gChiSq θ).2

/-- Local reverse Pinsker inequality for $\chi^2$-divergence (`c = 0`), simplifying to
`chiSqDivReal P₁ P₀ / (2 * ε * max m M) ≤ probTvDist P₁ P₀`. -/
theorem chiSq_reverse_pinsker {Ω : Type*} [MeasurableSpace Ω] {ε m M : ℝ}
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) :
    (1 / 2 : ℝ) * Real.sqrt (deltaCoeff ε P₁ P₀ * chiSqDivReal P₁ P₀ / (max m M) ^ 2) =
        chiSqDivReal P₁ P₀ / (2 * ε * max m M) ∧
      chiSqDivReal P₁ P₀ / (2 * ε * max m M) ≤ ProbabilityTheory.probTvDist P₁ P₀ := by
  have hγ : 0 < max m M := lt_of_lt_of_le h.pos_m (le_max_left m M)
  have hsqrt : (1 / 2 : ℝ) * Real.sqrt (deltaCoeff ε P₁ P₀ * chiSqDivReal P₁ P₀ / (max m M) ^ 2) =
      chiSqDivReal P₁ P₀ / (2 * ε * max m M) := by
    rw [deltaCoeff_eq_chiSqDivReal_div h.pos_eps.ne' h.chiSq_ne_top,
      show (chiSqDivReal P₁ P₀ / ε ^ 2) * chiSqDivReal P₁ P₀ / (max m M) ^ 2 =
        (chiSqDivReal P₁ P₀ / (ε * max m M)) ^ 2 by field_simp [h.pos_eps.ne', hγ.ne'],
      Real.sqrt_sq (div_nonneg (chiSqDivReal_nonneg P₁ P₀) (mul_pos h.pos_eps hγ).le)]
    ring
  have htv := chiSqDivReal_le_two_mul_gamma_mul_eps_mul_probTvDist h
  rw [show 2 * max m M * ε * ProbabilityTheory.probTvDist P₁ P₀ =
    (2 * ε * max m M) * ProbabilityTheory.probTvDist P₁ P₀ by ring] at htv
  exact ⟨hsqrt, (div_le_iff₀' (mul_pos (mul_pos two_pos h.pos_eps) hγ)).mpr htv⟩

/-- Specialization of `chiSq_reverse_pinsker` when `max m M = 1`. -/
theorem chiSq_reverse_pinsker_max_eq_one {Ω : Type*} [MeasurableSpace Ω] {ε m M : ℝ}
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmax : max m M = 1) :
    (1 / 2 : ℝ) * Real.sqrt (chiSqDivReal P₁ P₀ * deltaCoeff ε P₁ P₀) =
        chiSqDivReal P₁ P₀ / (2 * ε) ∧
      chiSqDivReal P₁ P₀ / (2 * ε) ≤ ProbabilityTheory.probTvDist P₁ P₀ := by
  simpa [hmax, mul_comm (deltaCoeff ε P₁ P₀)] using chiSq_reverse_pinsker h

/-- Equivalence between the local $\chi^2$-TV bound and Sason–Verdú's density-ratio linear
$\chi^2$ bound on `[1 - m * ε, 1 + M * ε]`. -/
theorem chiSq_local_equiv_verdu {Ω : Type*} [MeasurableSpace Ω] {ε m M : ℝ}
    {P₁ P₀ : Measure Ω} (hε : 0 < ε) (hγ : 0 < max m M) :
    chiSqDivReal P₁ P₀ ≤
        2 * max ((1 + M * ε) - 1) (1 - (1 - m * ε)) * ProbabilityTheory.probTvDist P₁ P₀ ↔
      chiSqDivReal P₁ P₀ / (2 * ε * max m M) ≤ ProbabilityTheory.probTvDist P₁ P₀ := by
  have hmax_eq : max ((1 + M * ε) - 1) (1 - (1 - m * ε)) = ε * max m M := by
    rw [add_sub_cancel_left, sub_sub_cancel, max_comm, mul_comm m ε, mul_comm M ε,
      ← mul_max_of_nonneg _ _ hε.le]
  rw [hmax_eq, div_le_iff₀' (by positivity), show 2 * (ε * max m M) *
    ProbabilityTheory.probTvDist P₁ P₀ =
    2 * ε * max m M * ProbabilityTheory.probTvDist P₁ P₀ by ring]

end ChiSqVsTV

end Papers.arxiv_2406_00939
