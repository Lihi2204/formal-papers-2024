module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19587.ContinuousIPS
public import PaperLib.Probability.LogSobolev.BakryEmery

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovClassical
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Overdamped Langevin Gibbs Stationarity and Uniqueness on Finite-Dimensional Euclidean Space

Stationarity and uniqueness under standard Lean axioms of `volume.tilted (fun x ↦ -V x)` for
overdamped Langevin SDEs on `EuclideanSpace ℝ (Fin D)` with `C¹` locally Lipschitz gradient and
strongly convex `V`, plus Haar-tilted rescaling pushforward and Brownian pullback bridges supporting
Proposition 1 (`tIPLA_arxiv.tex`, ll. 243–246) of `arXiv:2403.19587`.

## Main declarations

* `memLp_id_two_tilted_neg_of_strongConvexOn`, `map_tilted_continuousLinearEquiv`,
  `map_tIplaUnrescale_tilted_tIplaPhi`, `map_tIplaRescale_tilted_sum_pair`,
  `isStandardBrownianVec_comp_measurePreserving` (`Papers.arxiv_2403_19587`).
* `map_eq_tilted_of_solvesAdditiveSDE`, `eq_tilted_of_forall_map_eq_of_solvesAdditiveSDE`,
  `eq_tilted_of_invariant_solvesAdditiveSDE` (`Papers.arxiv_2403_19587`).

## Source correspondence & errata

* `tIPLA_arxiv.tex` (`arXiv:2403.19587`): Section 3.2,
  Proposition 1 (`\hypertarget{Prop1}{}`, ll. 243–246). Source discrepancies: None.
-/

public section
noncomputable section

open Filter MeasureTheory Matrix Metric PaperLib.Optimization.FirstOrder ProbabilityTheory Set
  Topology
open scoped Convolution ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2403_19587

local notation3 "tPair(" dθ ", " dx ")" => EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)
local notation3 "tState(" dθ ", " dx ", " N ")" => EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))

/-! ### Part 1: Gibbs second moments, Haar-tilted pushforwards, and Brownian pullbacks -/

section GibbsAndBrownianPrelims

/-- Any `α`-strongly convex potential (`0 < α`) on a finite-dimensional real Hilbert space has a
Gibbs measure `(volume : Measure E).tilted (fun x ↦ -V x)` with finite second moment. -/
theorem memLp_id_two_tilted_neg_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : E → ℝ} {α : ℝ} (hV : StrongConvexOn Set.univ α V) (hα : 0 < α) :
    MemLp id 2 ((volume : Measure E).tilted (fun x ↦ -V x)) := by
  have hint_exp := MeasureTheory.Measure.integrable_exp_neg_of_strongConvexOn hV hα
  rw [memLp_two_iff_integrable_sq_norm aemeasurable_id.aestronglyMeasurable,
    integrable_tilted_iff hint_exp]
  obtain ⟨A, B, hquad⟩ := MeasureTheory.Measure.exists_quadratic_le_of_strongConvexOn hV
  let C : ℝ := |A| + 2; let M : ℝ := 4 * Real.exp (B + C ^ 2 / (2 * α))
  refine ((TauCeti.integrable_exp_neg_mul_norm (volume : Measure E) zero_lt_one).const_mul M).mono'
    (hint_exp.1.aemeasurable.mul
      (continuous_norm.pow 2).measurable.aemeasurable).aestronglyMeasurable (.of_forall fun x ↦ by
      dsimp only [id_eq, smul_eq_mul]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      have hsq : ‖x‖ ^ 2 ≤ 4 * Real.exp ‖x‖ := by
        have h2 := pow_le_pow_left₀ (by positivity) ((by linarith :
          ‖x‖ / 2 ≤ ‖x‖ / 2 + 1).trans (Real.add_one_le_exp (‖x‖ / 2))) 2
        rw [div_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (‖x‖ / 2) = ‖x‖ by
          push_cast; ring] at h2; linarith
      have hexp : -V x + ‖x‖ ≤ (B + C ^ 2 / (2 * α)) - ‖x‖ := by
        have := mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg x)
        have hcs : 0 ≤ (α / 2) * (‖x‖ - C / α) ^ 2 := by positivity
        have hid : (α / 2) * (‖x‖ - C / α) ^ 2 = (α / 2) * ‖x‖ ^ 2 - (|A| * ‖x‖ + 2 * ‖x‖) +
            C ^ 2 / (2 * α) := by dsimp [C]; field_simp [hα.ne']; ring
        linarith [hquad x]
      calc Real.exp (-V x) * ‖x‖ ^ 2 ≤ Real.exp (-V x) * (4 * Real.exp ‖x‖) := by gcongr
        _ = 4 * Real.exp (-V x + ‖x‖) := by rw [Real.exp_add]; ring
        _ ≤ 4 * Real.exp ((B + C ^ 2 / (2 * α)) - ‖x‖) := by gcongr
        _ = M * Real.exp (-(1 * ‖x‖)) := by dsimp [M]; rw [sub_eq_add_neg, Real.exp_add]; ring_nf)

/-- Exponentially tilting an additive Haar measure `μ` by `f ∘ e` and pushing forward under a
continuous linear equivalence `e : E ≃L[ℝ] F` between finite-dimensional real normed spaces yields
`ν.tilted f` for any additive Haar measure `ν` on `F`. -/
theorem map_tilted_continuousLinearEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (μ : Measure E) [μ.IsAddHaarMeasure]
    (ν : Measure F) [ν.IsAddHaarMeasure] (e : E ≃L[ℝ] F) (f : F → ℝ) :
    (μ.tilted (fun x ↦ f (e x))).map e = ν.tilted f := by
  let em : E ≃ᵐ F := e.toHomeomorph.toMeasurableEquiv
  have : Measure.IsAddHaarMeasure (μ.map e) := e.isAddHaarMeasure_map μ
  let c : ℝ≥0 := Measure.addHaarScalarFactor (μ.map e) ν
  have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.mpr
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _)
  have hmap : μ.map e = c • ν := Measure.isAddLeftInvariant_eq_smul (μ.map e) ν
  have hint_eq : ∫ x : E, Real.exp (f (e x)) ∂μ = (c : ℝ) * ∫ y : F, Real.exp (f y) ∂ν := by
    change ∫ x : E, Real.exp (f (em x)) ∂μ = _
    rw [← integral_map_equiv em (fun y ↦ Real.exp (f y)), show (μ.map em) = μ.map e from rfl,
      hmap, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  ext s hs
  rw [Measure.map_apply e.continuous.measurable hs, tilted_apply' _ _ (e.continuous.measurable hs),
    tilted_apply' _ _ hs, ← lintegral_indicator (e.continuous.measurable hs),
    ← lintegral_indicator hs]
  have h_ind : (fun x : E ↦ (e ⁻¹' s).indicator
      (fun a ↦ ENNReal.ofReal (Real.exp (f (e a)) / ∫ u, Real.exp (f (e u)) ∂μ)) x) =
      fun x : E ↦ s.indicator
        (fun y ↦ ENNReal.ofReal (Real.exp (f y) / ∫ u, Real.exp (f (e u)) ∂μ)) (em x) :=
    funext fun x ↦ by by_cases hx : e x ∈ s <;> simp [em, hx]
  rw [h_ind, ← lintegral_map_equiv _ em]; change ∫⁻ y, s.indicator _ y ∂(μ.map e) = _
  rw [hmap, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, hint_eq,
    ← lintegral_const_mul' (c : ℝ≥0∞) _ ENNReal.coe_ne_top]
  refine lintegral_congr fun y ↦ ?_; by_cases hy : y ∈ s
  · simp only [hy, indicator_of_mem, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hc_pos.le]
    congr 1; field_simp [hc_pos.ne']
  · simp [hy]

private def tIplaRescaleCLE {dθ dx N : ℕ} (hN : 0 < N) :
    tState(dθ, dx, N) ≃L[ℝ] tState(dθ, dx, N) :=
  ContinuousLinearEquiv.equivOfInverse (tIplaRescale N) (tIplaUnrescale N)
    (tIplaUnrescale_tIplaRescale hN) (tIplaRescale_tIplaUnrescale hN)

/-- Pushing the rescaled collective Gibbs measure `(volume).tilted (fun z ↦ -tIplaPhi N U z)`
forward under `tIplaUnrescale N` (`0 < N`) yields the unrescaled `N`-particle Gibbs measure
`(volume).tilted (fun s ↦ -∑ i : Fin N, U (tIplaStatePair s i))`. -/
theorem map_tIplaUnrescale_tilted_tIplaPhi {dθ dx N : ℕ} (hN : 0 < N) (U : tPair(dθ, dx) → ℝ) :
    ((volume : Measure (tState(dθ, dx, N))).tilted (fun z ↦ -tIplaPhi N U z)).map
      (tIplaUnrescale N) =
      (volume : Measure (tState(dθ, dx, N))).tilted
        (fun s ↦ -∑ i : Fin N, U (tIplaStatePair s i)) :=
  map_tilted_continuousLinearEquiv volume volume (tIplaRescaleCLE hN).symm
    (fun s ↦ -∑ i : Fin N, U (tIplaStatePair s i))

/-- Pushing the unrescaled `N`-particle Gibbs measure forward under `tIplaRescale N` (`0 < N`)
yields the rescaled collective Gibbs measure `(volume).tilted (fun z ↦ -tIplaPhi N U z)`. -/
theorem map_tIplaRescale_tilted_sum_pair {dθ dx N : ℕ} (hN : 0 < N) (U : tPair(dθ, dx) → ℝ) :
    ((volume : Measure (tState(dθ, dx, N))).tilted
      (fun s ↦ -∑ i : Fin N, U (tIplaStatePair s i))).map (tIplaRescale N) =
      (volume : Measure (tState(dθ, dx, N))).tilted (fun z ↦ -tIplaPhi N U z) := by
  rw [show (fun s : tState(dθ, dx, N) ↦ -∑ i : Fin N, U (tIplaStatePair s i)) =
      fun s ↦ -tIplaPhi N U (tIplaRescaleCLE hN s) from funext fun s ↦ by
    simp [tIplaRescaleCLE, tIplaPhi_def, tIplaUnrescale_tIplaRescale hN]]
  exact map_tilted_continuousLinearEquiv volume volume (tIplaRescaleCLE hN)
    (fun z ↦ -tIplaPhi N U z)

/-- Pulling a standard `D`-dimensional Brownian motion `W` on `(Ω, P)` back along any
measure-preserving map `g : Ω' → Ω` yields a standard `D`-dimensional Brownian motion on
`(Ω', P')`. -/
theorem isStandardBrownianVec_comp_measurePreserving {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {D : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin D)} (hW : IsStandardBrownianVec W P)
    {g : Ω' → Ω} (hg : MeasurePreserving g P' P) :
    IsStandardBrownianVec (fun t ω' ↦ W t (g ω')) P' where
  init_zero ω' := hW.init_zero (g ω')
  continuous_path ω' := hW.continuous_path (g ω')
  measurable_eval t := (hW.measurable_eval t).comp hg.measurable
  coord_preBrownian i := ⟨fun I ↦ ((hW.coord_preBrownian i).hasLaw I).fun_comp hg.hasLaw⟩
  coord_indep := by
    have : IsProbabilityMeasure P := hW.isProbabilityMeasure
    have : IsProbabilityMeasure P' := ⟨by
      have hu := hg.measure_preimage MeasurableSet.univ.nullMeasurableSet
      rw [Set.preimage_univ] at hu; exact hu.trans measure_univ⟩
    have hc : ∀ i : Fin D, Measurable (fun ω (t : ℝ≥0) ↦ W t ω i) := fun i ↦ measurable_pi_iff.mpr
      fun t ↦ (PiLp.continuous_apply 2 (fun _ : Fin D ↦ ℝ) i).measurable.comp (hW.measurable_eval t)
    have hcd : ∀ i : Fin D, Measurable (fun ω' (t : ℝ≥0) ↦ W t (g ω') i) := fun i ↦
      (hc i).comp hg.measurable
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hcd i).aemeasurable,
      show (fun ω' (i : Fin D) (t : ℝ≥0) ↦ W t (g ω') i) =
        (fun ω (i : Fin D) (t : ℝ≥0) ↦ W t ω i) ∘ g from rfl,
      ← Measure.map_map (measurable_pi_iff.mpr hc) hg.measurable, hg.map_eq,
      hW.coord_indep.map_fun_eq_pi_map fun i ↦ (hc i).aemeasurable]
    exact congrArg Measure.pi (funext fun i ↦ by
      rw [show (fun ω' (t : ℝ≥0) ↦ W t (g ω') i) = (fun ω (t : ℝ≥0) ↦ W t ω i) ∘ g from rfl,
        ← Measure.map_map (hc i) hg.measurable, hg.map_eq])

end GibbsAndBrownianPrelims

/-! ### Part 2: Smooth quadratic-tail mollification and Kolmogorov generator stationarity -/

section SmoothStationarity

private lemma abs_integral_le_max_of_bd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {M₀ : ℝ} (hf : ∀ a, |f a| ≤ M₀) :
    |∫ a, f a ∂P| ≤ max M₀ 0 := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (integrable_const (max M₀ 0)) (.of_forall fun a ↦ by
    rw [Real.norm_eq_abs]; exact (hf a).trans (le_max_left _ _))).trans_eq (by simp)

private lemma integrable_exp_sub_linear_majorant {D : ℕ} {α A B : ℝ} (hα : 0 < α)
    {W : EuclideanSpace ℝ (Fin D) → ℝ} (hW_lb : ∀ x, (α / 2) * ‖x‖ ^ 2 - A * ‖x‖ - B ≤ W x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, Real.exp (-W x) ≤ K * Real.exp (-(1 * ‖x‖)) := by
  let C : ℝ := |A| + 1; refine ⟨Real.exp (B + C ^ 2 / (2 * α)), (Real.exp_pos _).le, fun x ↦ ?_⟩
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have := mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg x)
  have hcs : 0 ≤ (α / 2) * (‖x‖ - C / α) ^ 2 := by positivity
  have hid : (α / 2) * (‖x‖ - C / α) ^ 2 =
      (α / 2) * ‖x‖ ^ 2 - (|A| * ‖x‖ + ‖x‖) + C ^ 2 / (2 * α) := by
    dsimp [C]; field_simp [hα.ne']; ring
  linarith [hW_lb x]

private lemma integrable_affine_mul_exp_quad {D : ℕ} {α M_g : ℝ} (hα : 0 < α)
    {W : EuclideanSpace ℝ (Fin D) → ℝ} (hW_meas : Measurable W)
    (hW_quad : ∀ x, |W x - (α / 2) * ‖x‖ ^ 2| ≤ M_g) (a b : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ (a + b * ‖x‖) * Real.exp (-W x)) volume := by
  obtain ⟨K, _, hK⟩ := integrable_exp_sub_linear_majorant (A := 0) (B := M_g) (W := W) hα
    (fun x ↦ by linarith [(abs_le.mp (hW_quad x)).1])
  let C : ℝ := |a| + |b|
  have hmaj := (TauCeti.integrable_exp_neg_mul_norm (volume : Measure (EuclideanSpace ℝ (Fin D)))
    (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (2 * C * K)
  refine hmaj.mono' (((measurable_const.add (measurable_const.mul continuous_norm.measurable)).mul
      hW_meas.neg.exp).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have htri := abs_add_le a (b * ‖x‖); rw [abs_mul, abs_of_nonneg (norm_nonneg x)] at htri
  have h1 : |a + b * ‖x‖| ≤ (2 * C) * Real.exp (‖x‖ / 2) := by
    have := Real.add_one_le_exp (‖x‖ / 2)
    nlinarith [norm_nonneg x, abs_nonneg a, abs_nonneg b, Real.exp_pos (‖x‖ / 2)]
  calc |a + b * ‖x‖| * Real.exp (-W x)
      ≤ ((2 * C) * Real.exp (‖x‖ / 2)) * (K * Real.exp (-(1 * ‖x‖))) :=
        mul_le_mul h1 (hK x) (Real.exp_pos _).le (by positivity)
    _ = (2 * C * K) * Real.exp (-((1 / 2 : ℝ) * ‖x‖)) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf

private lemma integral_directional_deriv_eq_zero {D : ℕ} (i : Fin D)
    {ψ ψ' : EuclideanSpace ℝ (Fin D) → ℝ} (hψ : Integrable ψ volume) (hψ' : Integrable ψ' volume)
    (hderiv : ∀ x : EuclideanSpace ℝ (Fin D),
      HasDerivAt (fun r : ℝ ↦ ψ (x + r • EuclideanSpace.single i (1 : ℝ))) (ψ' x) 0) :
    ∫ x, ψ' x ∂volume = 0 := by
  rcases D with _ | n
  · exact Fin.elim0 i
  · let e : ℝ × (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm.trans
        (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))
    have he : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm.trans
        (PiLp.volume_preserving_toLp (Fin (n + 1)))
    have hψ_prod := (he.integrable_comp_emb e.measurableEmbedding).mpr hψ
    have hψ'_prod := (he.integrable_comp_emb e.measurableEmbedding).mpr hψ'
    have hshift : ∀ (r h : ℝ) (y : Fin n → ℝ),
        e (r + h, y) = e (r, y) + h • EuclideanSpace.single i (1 : ℝ) := fun r h y ↦ by
      ext j; simp only [e, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp,
        MeasurableEquiv.piFinSuccAbove_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply]
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩ <;> simp [Fin.succAbove_ne]
    rw [← he.integral_comp', show ∫ p, ψ' (e p) ∂(volume.prod volume) =
        ∫ y, (∫ r, ψ' (e (r, y))) from integral_prod_symm _ hψ'_prod]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hψ_prod.prod_left_ae, hψ'_prod.prod_left_ae] with y hy hy'
    refine integral_eq_zero_of_hasDerivAt_of_integrable (fun r ↦ ?_) hy' hy
    rw [show (fun x : ℝ ↦ (ψ ∘ e) (x, y)) =
        (fun u : ℝ ↦ ψ (e (r, y) + u • EuclideanSpace.single i (1 : ℝ))) ∘ (fun s ↦ s - r) from
      funext fun s ↦ by dsimp only [Function.comp_def]; rw [← hshift r (s - r) y, add_sub_cancel]]
    exact ((hderiv (e (r, y))).comp_of_eq r
      ((hasDerivAt_id' r).sub_const r) (sub_self r).symm).congr_deriv (by ring)

private lemma neg_grad_growth {D : ℕ} {K : ℝ≥0} {W : EuclideanSpace ℝ (Fin D) → ℝ}
    (hW_lip : LipschitzWith K (-gradient W)) (x : EuclideanSpace ℝ (Fin D)) :
    ‖gradient W x‖ ≤ ‖gradient W 0‖ + (K : ℝ) * ‖x‖ := by
  have h1 : ‖gradient W x - gradient W 0‖ ≤ (K : ℝ) * ‖x‖ := by
    have h0 := hW_lip.dist_le_mul x 0
    rwa [Pi.neg_apply, Pi.neg_apply, dist_eq_norm,
      show -gradient W x - -gradient W 0 = -(gradient W x - gradient W 0) by abel,
      norm_neg, dist_zero_right] at h0
  linarith [norm_sub_norm_le (gradient W x) (gradient W 0)]

private lemma integral_kolmogorovOperator_mul_exp_neg_eq_zero {D : ℕ} {α M_g C₁ C₂ : ℝ}
    (hα : 0 < α) {W : EuclideanSpace ℝ (Fin D) → ℝ} (hW_c1 : ContDiff ℝ 1 W)
    {K : ℝ≥0} (hW_lip : LipschitzWith K (-gradient W))
    (hW_quad : ∀ x, |W x - (α / 2) * ‖x‖ ^ 2| ≤ M_g)
    {u : EuclideanSpace ℝ (Fin D) → ℝ} (hu_c2 : ContDiff ℝ 2 u)
    (hu_d1 : ∀ x, ‖gradient u x‖ ≤ C₁) (hu_d2 : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C₂) (s : ℝ) :
    ∫ x, kolmogorovOperator (1 : Matrix (Fin D) (Fin D) ℝ) (-gradient W) s x (u x)
      (gradient u x) (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ u) s x) *
        Real.exp (-W x) = 0 := by
  let e_i (i : Fin D) : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single i (1 : ℝ)
  let ψ (i : Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ := (fderiv ℝ u x (e_i i)) * Real.exp (-W x)
  let ψ' (i : Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
    (fderiv ℝ (fderiv ℝ u) x (e_i i) (e_i i) - gradient u x i * gradient W x i) * Real.exp (-W x)
  have hnorm_ei : ∀ i : Fin D, ‖e_i i‖ = 1 := fun i ↦ by dsimp [e_i]; rw [PiLp.norm_single]; simp
  have hexp_m : Continuous (fun x ↦ Real.exp (-W x)) :=
    Real.continuous_exp.comp hW_c1.continuous.neg
  have hψ_int : ∀ i : Fin D, Integrable (ψ i) volume := fun i ↦
    (integrable_affine_mul_exp_quad hα hW_c1.continuous.measurable hW_quad (max C₁ 0) 0).mono'
      ((((hu_c2.of_le one_le_two).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).mul hexp_m).measurable.aestronglyMeasurable
      (.of_forall fun x ↦ by
        dsimp only [ψ]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), zero_mul,
          add_zero]
        refine mul_le_mul_of_nonneg_right ((fderiv ℝ u x).le_opNorm (e_i i) |>.trans ?_)
          (Real.exp_pos _).le
        rw [← TauCeti.norm_gradient_eq_norm_fderiv, hnorm_ei i, mul_one]
        exact (hu_d1 x).trans (le_max_left _ _))
  have hψ'_int : ∀ i : Fin D, Integrable (ψ' i) volume := fun i ↦
    (integrable_affine_mul_exp_quad hα hW_c1.continuous.measurable hW_quad
      (max C₂ 0 + max C₁ 0 * ‖gradient W 0‖) (max C₁ 0 * (K : ℝ))).mono'
      ((((((hu_c2.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).clm_apply continuous_const).sub
        (((PiLp.continuous_apply 2 _ i).comp ((hu_c2.of_le one_le_two).continuous_gradient
          one_ne_zero)).mul ((PiLp.continuous_apply 2 _ i).comp
          (hW_c1.continuous_gradient one_ne_zero)))).mul hexp_m).measurable.aestronglyMeasurable
      (.of_forall fun x ↦ by
        dsimp only [ψ']; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hd2_le : |fderiv ℝ (fderiv ℝ u) x (e_i i) (e_i i)| ≤ max C₂ 0 := by
          rw [← Real.norm_eq_abs]
          exact ((((fderiv ℝ (fderiv ℝ u) x (e_i i)).le_opNorm (e_i i)).trans_eq
            (by rw [hnorm_ei, mul_one])).trans (((fderiv ℝ (fderiv ℝ u) x).le_opNorm
              (e_i i)).trans_eq (by rw [hnorm_ei, mul_one]))).trans
            ((hu_d2 x).trans (le_max_left _ _))
        have hd1_le : |gradient u x i * gradient W x i| ≤
            max C₁ 0 * (‖gradient W 0‖ + (K : ℝ) * ‖x‖) := by
          rw [abs_mul]; exact mul_le_mul
            ((PiLp.norm_apply_le (gradient u x) i).trans ((hu_d1 x).trans (le_max_left _ _)))
            ((PiLp.norm_apply_le (gradient W x) i).trans (neg_grad_growth hW_lip x))
            (abs_nonneg _) (le_max_right _ _)
        linarith [abs_sub (fderiv ℝ (fderiv ℝ u) x (e_i i) (e_i i))
          (gradient u x i * gradient W x i)])
  have hpoint : ∀ x, kolmogorovOperator (1 : Matrix (Fin D) (Fin D) ℝ) (-gradient W) s x (u x)
      (gradient u x) (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ u) s x) * Real.exp (-W x) =
        ∑ i : Fin D, ψ' i x := fun x ↦ by
    simp only [kolmogorovOperator_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, TauCeti.PDE.spatialHessianMatrix_apply,
      Pi.neg_apply, inner_neg_right, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ψ', e_i]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hpoint]; rw [integral_finsetSum _ fun i _ ↦ hψ'_int i]
  refine Finset.sum_eq_zero fun i _ ↦
    integral_directional_deriv_eq_zero i (hψ_int i) (hψ'_int i) fun x ↦ ?_
  have hzero : x + (0 : ℝ) • e_i i = x := by simp
  have hlin : HasDerivAt (fun r : ℝ ↦ x + r • e_i i) (e_i i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e_i i)).const_add x
  have hgrad_ei : ∀ {f : EuclideanSpace ℝ (Fin D) → ℝ}, DifferentiableAt ℝ f x →
      fderiv ℝ f x (e_i i) = gradient f x i := fun {f} hf ↦ by
    rw [(hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).fderiv,
      InnerProductSpace.toDual_apply_apply]
    simpa [e_i] using EuclideanSpace.inner_single_right i (1 : ℝ) (gradient f x)
  have hd_u1 : HasDerivAt (fun r : ℝ ↦ fderiv ℝ u (x + r • e_i i) (e_i i))
      (fderiv ℝ (fderiv ℝ u) x (e_i i) (e_i i)) 0 := by
    have hfd2 := ((hu_c2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, hzero,
      ContinuousLinearMap.comp_apply] using
      ((ContinuousLinearMap.apply ℝ ℝ (e_i i)).hasFDerivAt.comp (x + (0 : ℝ) • e_i i)
        (by simpa only [hzero] using hfd2)).comp_hasDerivAt (0 : ℝ) hlin
  have hd_exp : HasDerivAt (fun r : ℝ ↦ Real.exp (-W (x + r • e_i i)))
      (-(gradient W x i) * Real.exp (-W x)) 0 := by
    have hfd : HasDerivAt (fun r : ℝ ↦ W (x + r • e_i i)) (gradient W x i) 0 := by
      simpa only [Function.comp_def, hzero, hgrad_ei (hW_c1.differentiable one_ne_zero x)] using
        ((by simpa only [hzero] using (hW_c1.differentiable one_ne_zero x).hasFDerivAt) :
          HasFDerivAt W (fderiv ℝ W x) (x + (0 : ℝ) • e_i i)).comp_hasDerivAt (0 : ℝ) hlin
    exact hfd.neg.exp.congr_deriv (by simp [mul_comm])
  refine (hd_u1.mul hd_exp).congr_deriv ?_
  rw [hzero, hgrad_ei (hu_c2.differentiable (by norm_num) x)]; dsimp only [ψ']; ring

private lemma integral_pathwiseFlow_mul_exp_neg_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : ℕ} {B : ℝ → Ω → EuclideanSpace ℝ (Fin D)}
    (hB : IsStandardBrownianVec B P) {φ₀ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hφ₀_c2 : ContDiff ℝ 2 φ₀) {M₀ M₁ M₂ : ℝ} (hφ₀_bd : ∀ y, |φ₀ y| ≤ M₀)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hφ₀_d1 : ∀ y, ‖fderiv ℝ φ₀ y‖ ≤ M₁)
    (hφ₀_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 φ₀ y‖ ≤ M₂)
    {α M_g L₂ : ℝ} (hα : 0 < α) {W : EuclideanSpace ℝ (Fin D) → ℝ} (hW_c1 : ContDiff ℝ 1 W)
    {K : ℝ≥0} (hW_lip : LipschitzWith K (-gradient W)) (hW_c2 : ContDiff ℝ 2 (-gradient W))
    (hL₂ : 0 ≤ L₂) (hW_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 (-gradient W) y‖ ≤ L₂)
    (hW_quad : ∀ x, |W x - (α / 2) * ‖x‖ ^ 2| ≤ M_g) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, (∫ a, φ₀ (pathwiseFlow (-gradient W)
        (fun r ↦ Matrix.toEuclideanLin (Real.sqrt 2 • (1 : Matrix (Fin D) (Fin D) ℝ)) (B r a))
        x t) ∂P) * Real.exp (-W x) =
      ∫ x, φ₀ x * Real.exp (-W x) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  rcases eq_or_lt_of_le ht with rfl | ht_pos; · simp [pathwiseFlow_zero]
  let A : Matrix (Fin D) (Fin D) ℝ := 1
  let v : ℝ → EuclideanSpace ℝ (Fin D) → ℝ := fun s x ↦
    ∫ a, φ₀ (pathwiseFlow (-gradient W) (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (B r a)) x s) ∂P
  let F : ℝ → ℝ := fun s ↦ ∫ x, v s x * Real.exp (-W x)
  have hv_bd : ∀ s x, |v s x| ≤ max M₀ 0 := fun _ _ ↦ abs_integral_le_max_of_bd fun _ ↦ hφ₀_bd _
  have hexp_m : Continuous (fun x ↦ Real.exp (-W x)) :=
    Real.continuous_exp.comp hW_c1.continuous.neg
  have hexp_int : Integrable (fun x ↦ Real.exp (-W x)) volume := by
    simpa [one_mul] using integrable_affine_mul_exp_quad hα hW_c1.continuous.measurable hW_quad 1 0
  have hv_meas : ∀ s ≥ 0, Measurable (v s) := fun s hs ↦
    ((hB.continuous_uncurry_integral_pathwiseFlow hφ₀_c2.continuous hφ₀_bd hW_lip
      (diffSqrt A)).comp_continuous (continuous_const.prodMk continuous_id)
      fun x ↦ ⟨hs, mem_univ x⟩).measurable
  have hF_cont : ContinuousOn F (Icc 0 t) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_of_dominated (bound := fun x ↦ max M₀ 0 * Real.exp (-W x))
      (fun s ↦ ((hv_meas s.1 s.2.1).mul hexp_m.measurable).aestronglyMeasurable)
      (fun s ↦ .of_forall fun x ↦ by
        change ‖v s.1 x * Real.exp (-W x)‖ ≤ max M₀ 0 * Real.exp (-W x)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (hv_bd s.1 x) (Real.exp_pos _).le)
      (hexp_int.const_mul _) (.of_forall fun x ↦
        ((hB.continuous_uncurry_integral_pathwiseFlow hφ₀_c2.continuous hφ₀_bd hW_lip
          (diffSqrt A)).comp_continuous (continuous_subtype_val.prodMk continuous_const)
          fun s ↦ ⟨s.2.1, mem_univ x⟩).mul continuous_const)
  have hF_deriv : ∀ s₀ ∈ Ioo 0 t, HasDerivAt F 0 s₀ := fun s₀ hs₀ ↦ by
    let U_nbhd : Set ℝ := Metric.ball s₀ (s₀ / 2)
    have hU_mem : U_nbhd ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ (half_pos hs₀.1)
    have hU_bds : ∀ s ∈ U_nbhd, 0 < s ∧ s ≤ 2 * s₀ := fun s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; constructor <;> linarith
    let G₁ : ℝ := M₁ * Real.exp ((K : ℝ) * (2 * s₀))
    let G₂ : ℝ := M₂ * Real.exp (2 * (K : ℝ) * (2 * s₀)) +
      M₁ * (L₂ * (2 * s₀) * Real.exp (3 * (K : ℝ) * (2 * s₀)))
    let Lop : ℝ → EuclideanSpace ℝ (Fin D) → ℝ := fun s x ↦ kolmogorovOperator A (-gradient W)
      s x (v s x) (gradient (v s) x) (TauCeti.PDE.spatialHessianMatrix v s x)
    let a_bd : ℝ := G₁ * ‖gradient W 0‖ + (D : ℝ) * G₂; let b_bd : ℝ := G₁ * (K : ℝ)
    have hv_reg : ∀ s ≥ 0, ContDiff ℝ 2 (v s) ∧
        (∀ x, ‖gradient (v s) x‖ ≤ M₁ * Real.exp ((K : ℝ) * s)) ∧
        (∀ x, ‖fderiv ℝ (fderiv ℝ (v s)) x‖ ≤
          M₂ * Real.exp (2 * (K : ℝ) * s) + M₁ * (L₂ * s * Real.exp (3 * (K : ℝ) * s))) :=
      fun s hs ↦
        have hr := hB.hasFDerivAt_fderiv_and_contDiff_two_integral_pathwiseFlow hφ₀_c2 hφ₀_bd hM₁
          hM₂ hφ₀_d1 hφ₀_d2 hW_lip hW_c2 hL₂ hW_d2 (diffSqrt A) hs
        ⟨hr.2.1, fun x ↦ hB.norm_gradient_integral_pathwiseFlow_le (hφ₀_c2.of_le one_le_two)
          hφ₀_bd hM₁ hφ₀_d1 hW_lip (hW_c2.of_le one_le_two) (diffSqrt A) hs x, fun x ↦ by
          have hd2 : ‖iteratedFDeriv ℝ (1 + 1) (v s) x‖ ≤
              M₂ * Real.exp (2 * (K : ℝ) * s) + M₁ * (L₂ * s * Real.exp (3 * (K : ℝ) * s)) :=
            hr.2.2 x
          exact (le_of_eq ((norm_iteratedFDeriv_one (f := fderiv ℝ (v s)) (x := x)).symm.trans
            (norm_iteratedFDeriv_fderiv (n := 1)))).trans hd2⟩
    have hLop_meas : Measurable (fun x ↦ Lop s₀ x * Real.exp (-W x)) := by
      have hc := (hv_reg s₀ hs₀.1.le).1; dsimp only [Lop]; simp_rw [kolmogorovOperator_apply]
      refine (((hc.continuous_gradient two_ne_zero).inner
        (hW_c1.continuous_gradient one_ne_zero).neg).add (continuous_finsetSum _ fun i _ ↦
        continuous_finsetSum _ fun j _ ↦ continuous_const.mul <| by
          simp only [TauCeti.PDE.spatialHessianMatrix_apply]
          exact (((hc.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero).clm_apply
            continuous_const).clm_apply continuous_const)).measurable.mul hexp_m.measurable
    have hdom_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun s x ↦ v s x * Real.exp (-W x)) (F' := fun s x ↦ Lop s x * Real.exp (-W x))
      (bound := fun x ↦ (a_bd + b_bd * ‖x‖) * Real.exp (-W x)) hU_mem
      (Filter.eventually_of_mem hU_mem fun s hs ↦
        ((hv_meas s (hU_bds s hs).1.le).mul hexp_m.measurable).aestronglyMeasurable)
      ((hexp_int.const_mul (max M₀ 0)).mono'
        ((hv_meas s₀ hs₀.1.le).mul hexp_m.measurable).aestronglyMeasurable (.of_forall fun x ↦ by
          change ‖v s₀ x * Real.exp (-W x)‖ ≤ max M₀ 0 * Real.exp (-W x)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (hv_bd s₀ x) (Real.exp_pos _).le))
      hLop_meas.aestronglyMeasurable (.of_forall fun x s hs ↦ by
        obtain ⟨hs_pos, hs_le⟩ := hU_bds s hs; obtain ⟨_, hg1, hg2⟩ := hv_reg s hs_pos.le
        have h2s : 0 ≤ 2 * s₀ := by linarith [hs₀.1]
        have hg1' : ‖gradient (v s) x‖ ≤ G₁ := (hg1 x).trans (by dsimp only [G₁]; gcongr)
        have hg2' : ‖fderiv ℝ (fderiv ℝ (v s)) x‖ ≤ G₂ := (hg2 x).trans (by dsimp only [G₂]; gcongr)
        have h_grad : ‖(-gradient W) x‖ ≤ ‖gradient W 0‖ + (K : ℝ) * ‖x‖ := by
          rw [Pi.neg_apply, norm_neg]; exact neg_grad_growth hW_lip x
        have h_in : |⟪gradient (v s) x, (-gradient W) x⟫_ℝ| ≤
            G₁ * ‖gradient W 0‖ + G₁ * (K : ℝ) * ‖x‖ := by
          have h0 := (abs_real_inner_le_norm _ _).trans
            (mul_le_mul hg1' h_grad (norm_nonneg _) (by positivity))
          rwa [mul_add, ← mul_assoc] at h0
        have h_hs : |∑ i : Fin D, fderiv ℝ (fderiv ℝ (v s)) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1)| ≤ (D : ℝ) * G₂ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
          rw [← Real.norm_eq_abs]
          have he1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by rw [PiLp.norm_single]; simp
          exact ((((fderiv ℝ (fderiv ℝ (v s)) x (EuclideanSpace.single i 1)).le_opNorm _).trans_eq
            (by rw [he1, mul_one])).trans (((fderiv ℝ (fderiv ℝ (v s)) x).le_opNorm _).trans_eq
              (by rw [he1, mul_one]))).trans hg2'
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        change |Lop s x| ≤ a_bd + b_bd * ‖x‖; dsimp only [Lop, A]; rw [kolmogorovOperator_apply]
        simp_rw [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, TauCeti.PDE.spatialHessianMatrix_apply]
        dsimp only [a_bd, b_bd]; linarith [abs_add_le (⟪gradient (v s) x, (-gradient W) x⟫_ℝ)
          (∑ i : Fin D, fderiv ℝ (fderiv ℝ (v s)) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1))])
      (integrable_affine_mul_exp_quad hα hW_c1.continuous.measurable hW_quad a_bd b_bd)
      (.of_forall fun x s hs ↦
        (hB.hasDerivAt_integral_pathwiseFlow Matrix.PosSemidef.one hφ₀_c2 hφ₀_bd hM₁ hM₂ hφ₀_d1
          hφ₀_d2 hW_lip hW_c2 hL₂ hW_d2 (hU_bds s hs).1 x).mul_const (Real.exp (-W x)))
    have hzero : ∫ x, Lop s₀ x * Real.exp (-W x) = 0 := by
      obtain ⟨hc2, hg1, hg2⟩ := hv_reg s₀ hs₀.1.le
      have heq_hes : TauCeti.PDE.spatialHessianMatrix v s₀ =
          TauCeti.PDE.spatialHessianMatrix (fun _ ↦ v s₀) s₀ := by
        ext x i j; simp [TauCeti.PDE.spatialHessianMatrix_apply]
      dsimp only [Lop, A]; rw [heq_hes]
      exact integral_kolmogorovOperator_mul_exp_neg_eq_zero hα hW_c1 hW_lip hW_quad hc2 hg1 hg2 s₀
    have hderiv := hdom_deriv.2; rwa [hzero] at hderiv
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) ht_pos hF_cont hF_deriv
  have hF0 : F t = F 0 :=
    sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr ht_pos.ne'))
  dsimp only [F, v, A] at hF0
  simpa only [diffSqrt_one, pathwiseFlow_zero, integral_const, probReal_univ, one_smul] using hF0

private lemma lipschitzWith_of_locallyLipschitz_of_zero_outside {D : ℕ}
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} (hf : LocallyLipschitz f) {S : ℝ}
    (hzero : ∀ x, S < ‖x‖ → f x = 0) : ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨L, hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin D)) (S + 1))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin D)) S)
    |>.exists_bound_of_continuousOn hf.continuous.continuousOn
  let K : ℝ≥0 := L + Real.toNNReal (max M 0)
  have hMK : max M 0 ≤ (K : ℝ) := by dsimp [K]; linarith [le_max_left (max M 0) 0, L.coe_nonneg]
  have h_bd : ∀ a b, ‖a‖ ≤ S → S + 1 < ‖b‖ → ‖f a‖ ≤ (K : ℝ) * dist a b := fun a b ha hb ↦ by
    have hdist : 1 ≤ dist a b := by
      rw [dist_eq_norm]; linarith [norm_sub_norm_le b a, norm_sub_rev a b]
    exact ((hM a (mem_closedBall_zero_iff.mpr ha)).trans (le_max_left _ _)).trans
      ((mul_one _).symm.trans_le (mul_le_mul hMK hdist zero_le_one K.coe_nonneg))
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  by_cases hx1 : ‖x‖ ≤ S + 1 <;> by_cases hy1 : ‖y‖ ≤ S + 1
  · exact (hL.dist_le_mul x (mem_closedBall_zero_iff.mpr hx1) y
      (mem_closedBall_zero_iff.mpr hy1)).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr le_self_add) dist_nonneg)
  · rw [dist_eq_norm, hzero y (by linarith [lt_of_not_ge hy1]), sub_zero]
    by_cases hx0 : ‖x‖ ≤ S; · exact h_bd x y hx0 (lt_of_not_ge hy1)
    · rw [hzero x (lt_of_not_ge hx0), norm_zero]; positivity
  · rw [dist_eq_norm, hzero x (by linarith [lt_of_not_ge hx1]), zero_sub, norm_neg]
    by_cases hy0 : ‖y‖ ≤ S; · simpa only [dist_comm] using h_bd y x hy0 (lt_of_not_ge hx1)
    · rw [hzero y (lt_of_not_ge hy0), norm_zero]; positivity
  · rw [dist_eq_norm, hzero x (by linarith [lt_of_not_ge hx1]),
      hzero y (by linarith [lt_of_not_ge hy1]), sub_self, norm_zero]; positivity

private lemma locallyLipschitz_add_fun {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F]
    {f g : E → F} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x + g x) := fun x ↦ by
  obtain ⟨Kf, Uf, hUf, hLf⟩ := hf x; obtain ⟨Kg, Ug, hUg, hLg⟩ := hg x
  refine ⟨Kf + Kg, Uf ∩ Ug, Filter.inter_mem hUf hUg,
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  have h1 : ‖f a - f b‖ ≤ Kf * dist a b := by
    simpa [dist_eq_norm] using hLf.dist_le_mul a ha.1 b hb.1
  have h2 : ‖g a - g b‖ ≤ Kg * dist a b := by
    simpa [dist_eq_norm] using hLg.dist_le_mul a ha.2 b hb.2
  rw [dist_eq_norm, show (f a + g a) - (f b + g b) = (f a - f b) + (g a - g b) by abel,
    NNReal.coe_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma locallyLipschitz_smul_fun {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} {g : E → F}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x • g x) := fun x ↦ by
  have hcp : IsCompact (Metric.closedBall x 1) := isCompact_closedBall x 1
  obtain ⟨Lf, hLf⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hcp
  obtain ⟨Lg, hLg⟩ := hg.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hcp
  obtain ⟨Mf, hMf⟩ := hcp.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨Mg, hMg⟩ := hcp.exists_bound_of_continuousOn hg.continuous.continuousOn
  let C : ℝ := (Lf : ℝ) * max Mg 0 + max Mf 0 * (Lg : ℝ)
  refine ⟨Real.toNNReal C, Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  have haB := Metric.ball_subset_closedBall ha; have hbB := Metric.ball_subset_closedBall hb
  rw [Real.coe_toNNReal C (by dsimp [C]; positivity), dist_eq_norm,
    show f a • g a - f b • g b = (f a - f b) • g a + f b • (g a - g b) by simp [sub_smul, smul_sub]]
  have h1 : ‖(f a - f b) • g a‖ ≤ (Lf : ℝ) * max Mg 0 * dist a b := by
    rw [norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
    exact (mul_le_mul (hLf.dist_le_mul a haB b hbB) ((hMg a haB).trans (le_max_left _ _))
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h2 : ‖f b • (g a - g b)‖ ≤ max Mf 0 * (Lg : ℝ) * dist a b := by
    rw [norm_smul, ← dist_eq_norm]
    exact (mul_le_mul ((hMf b hbB).trans (le_max_left _ _)) (hLg.dist_le_mul a haB b hbB)
      dist_nonneg (le_max_right _ _)).trans_eq (by ring)
  exact (norm_add_le _ _).trans (by dsimp [C]; linarith)

private lemma locallyLipschitz_gradient_bump_sub_quad {D : ℕ} {V : EuclideanSpace ℝ (Fin D) → ℝ}
    {α : ℝ} (hV_c1 : ContDiff ℝ 1 V) (hV_lip : LocallyLipschitz (gradient V))
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin D))) :
    LocallyLipschitz (gradient (fun x ↦ χ x * (V x - (α / 2) * ‖x‖ ^ 2))) := by
  let q_fn : EuclideanSpace ℝ (Fin D) → ℝ := fun x ↦ (α / 2) * ‖x‖ ^ 2
  let g_R : EuclideanSpace ℝ (Fin D) → ℝ := fun x ↦ χ x * (V x - q_fn x)
  let gw : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) := fun z ↦ gradient V z - α • z
  have hq_c1 : ContDiff ℝ 1 q_fn := (contDiff_const.mul (contDiff_norm_sq ℝ)).of_le le_top
  have hχ_c2 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin D) ↦ χ x) := χ.contDiff (n := 2)
  have hχ_c1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin D) ↦ χ x) := χ.contDiff (n := 1)
  have hg_eq : gradient g_R = fun x ↦ (V x - q_fn x) • gradient χ x + χ x • gw x :=
    funext fun x ↦ by
      have hdχ := (hχ_c1.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt
      have hdq : HasGradientAt q_fn (α • x) x := by
        simpa only [q_fn, add_zero] using
          TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin D)) α 0 x
      have hdw : HasGradientAt (fun z ↦ V z - q_fn z) (gw x) x := by
        rw [hasGradientAt_iff_hasFDerivAt, show (fun z ↦ V z - q_fn z) = V - q_fn from rfl]
        refine ((hV_c1.differentiable one_ne_zero x).hasFDerivAt.sub hdq.hasFDerivAt).congr_fderiv
          ?_
        rw [← toDual_gradient, ← map_sub]
      refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
      refine (hdχ.mul hdw.hasFDerivAt).congr_fderiv ?_; ext v
      simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
        inner_add_left, real_inner_smul_left]; ring
  have hgw_lip : LocallyLipschitz gw := by
    have hneg : LocallyLipschitz (fun z : EuclideanSpace ℝ (Fin D) ↦ (-α) • z) := fun x ↦
      ⟨Real.toNNReal |α|, Set.univ, Filter.univ_mem, LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg,
          Real.coe_toNNReal _ (abs_nonneg _)]⟩
    simpa only [gw, sub_eq_add_neg, neg_smul] using locallyLipschitz_add_fun hV_lip hneg
  change LocallyLipschitz (gradient g_R); rw [hg_eq]
  exact locallyLipschitz_add_fun
    (locallyLipschitz_smul_fun (hV_c1.sub hq_c1).locallyLipschitz
      (hχ_c2.gradient_right (m := 1) le_rfl).locallyLipschitz)
    (locallyLipschitz_smul_fun hχ_c1.locallyLipschitz hgw_lip)

private lemma exists_smooth_quad_approx {D : ℕ} {V : EuclideanSpace ℝ (Fin D) → ℝ} {α : ℝ}
    (hV_c1 : ContDiff ℝ 1 V) (hV_lip : LocallyLipschitz (gradient V))
    (hα : 0 < α) {R : ℝ} (hR : 1 ≤ R) :
    ∃ (U_R : EuclideanSpace ℝ (Fin D) → ℝ) (K_R : ℝ≥0) (M_R : ℝ)
      (W_seq : ℕ → EuclideanSpace ℝ (Fin D) → ℝ),
      ContDiff ℝ 1 U_R ∧ LipschitzWith K_R (-gradient U_R) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) R,
        U_R x = V x ∧ gradient U_R x = gradient V x) ∧
      (∀ x, min (V x) ((α / 2) * ‖x‖ ^ 2) ≤ U_R x) ∧
      (∀ x, |U_R x - (α / 2) * ‖x‖ ^ 2| ≤ M_R) ∧
      (∀ k : ℕ, ContDiff ℝ 1 (W_seq k) ∧ LipschitzWith K_R (-gradient (W_seq k)) ∧
        ContDiff ℝ 2 (-gradient (W_seq k)) ∧
        (∃ L₂ ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (-gradient (W_seq k)) y‖ ≤ L₂) ∧
        (∀ x, |W_seq k x - (α / 2) * ‖x‖ ^ 2| ≤ M_R + (K_R : ℝ) + 1) ∧
        (∀ x, |W_seq k x - U_R x| ≤ ((K_R : ℝ) + M_R + 1) / ((k : ℝ) + 1)) ∧
        (∀ x, ‖(-gradient (W_seq k) x) - (-gradient U_R x)‖ ≤ (K_R : ℝ) / ((k : ℝ) + 1))) := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin D)) := ⟨R, 2 * R, by linarith, by linarith⟩
  let q_fn : EuclideanSpace ℝ (Fin D) → ℝ := fun x ↦ (α / 2) * ‖x‖ ^ 2
  have hq_smooth : ContDiff ℝ (⊤ : ℕ∞) q_fn := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hq_c1 : ContDiff ℝ 1 q_fn := hq_smooth.of_le (by simp)
  have hq_grad : ∀ x, gradient q_fn x = α • x := fun x ↦ by
    simpa [q_fn] using TauCeti.gradient_mul_norm_sq_add α 0 x
  let g_R : EuclideanSpace ℝ (Fin D) → ℝ := fun x ↦ χ x * (V x - q_fn x)
  have hgR_c1 : ContDiff ℝ 1 g_R := (χ.contDiff (n := 1)).mul (hV_c1.sub hq_c1)
  have hgR_cpt : HasCompactSupport g_R := χ.hasCompactSupport.mul_right
  have hgR_zero : ∀ x, 2 * R < ‖x‖ → g_R x = 0 := fun x hx ↦ by
    simp [g_R, χ.zero_of_le_dist (by simpa [dist_zero_right] using hx.le)]
  have hgR_grad_zero : ∀ x, 2 * R < ‖x‖ → gradient g_R x = 0 := fun x hx ↦ by
    have hev : g_R =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := Filter.eventually_of_mem
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hx) fun y hy ↦ hgR_zero y hy
    simp [gradient, hev.fderiv_eq]
  obtain ⟨K_g1, hK_g1⟩ := lipschitzWith_of_locallyLipschitz_of_zero_outside
    (locallyLipschitz_gradient_bump_sub_quad hV_c1 hV_lip χ) hgR_grad_zero
  obtain ⟨M_gR, hM_gR⟩ := hgR_cpt.exists_bound_of_continuous hgR_c1.continuous
  obtain ⟨M_dgR, hM_dgR⟩ := hgR_cpt.gradient.exists_bound_of_continuous
    (hgR_c1.continuous_gradient one_ne_zero)
  let K_g0 : ℝ≥0 := Real.toNNReal (max M_dgR 0)
  have hK_g0 : LipschitzWith K_g0 g_R := lipschitzWith_of_nnNorm_fderiv_le
    (hgR_c1.differentiable one_ne_zero) fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, ← TauCeti.norm_gradient_eq_norm_fderiv,
        Real.coe_toNNReal _ (le_max_right _ _)]
      exact (hM_dgR x).trans (le_max_left _ _)
  let U_R : EuclideanSpace ℝ (Fin D) → ℝ := fun x ↦ g_R x + q_fn x
  have hUR_grad : ∀ x, gradient U_R x = gradient g_R x + α • x := fun x ↦ by
    rw [show U_R = g_R + q_fn from rfl, TauCeti.gradient_add
      (hgR_c1.differentiable one_ne_zero x) (hq_c1.differentiable one_ne_zero x), hq_grad x]
  let K_R : ℝ≥0 := K_g1 + Real.toNNReal α
  have h_add_lip : ∀ {h : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)},
      LipschitzWith K_g1 h → LipschitzWith K_R (fun x ↦ -(h x + α • x)) := fun {h} hh ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [dist_eq_norm, K_R, NNReal.coe_add, Real.coe_toNNReal α hα.le]
      rw [show -(h x + α • x) - -(h y + α • y) = -((h x - h y) + α • (x - y)) by
        rw [smul_sub]; abel, norm_neg]
      linarith [norm_add_le (h x - h y) (α • (x - y)),
        (by simpa [dist_eq_norm] using hh.dist_le_mul x y : ‖h x - h y‖ ≤ (K_g1 : ℝ) * ‖x - y‖),
        (by rw [norm_smul, Real.norm_of_nonneg hα.le] : ‖α • (x - y)‖ = α * ‖x - y‖)]
  let M_R : ℝ := max M_gR 0 + (K_g0 : ℝ); let δ_fn : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let b_seq : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin D)) := fun k ↦
    ⟨δ_fn k / 2, δ_fn k, by dsimp [δ_fn]; positivity, half_lt_self (by dsimp [δ_fn]; positivity)⟩
  let g_seq := fun k ↦ (b_seq k).normed (volume : Measure (EuclideanSpace ℝ (Fin D))) ⋆[
    ContinuousLinearMap.lsmul ℝ ℝ, volume] g_R
  let W_seq : ℕ → EuclideanSpace ℝ (Fin D) → ℝ := fun k x ↦ g_seq k x + q_fn x
  refine ⟨U_R, K_R, M_R, W_seq, hgR_c1.add hq_c1, ?_, ?_, ?_, ?_, fun k ↦ ?_⟩
  · rw [show -gradient U_R = fun x ↦ -(gradient g_R x + α • x) from
      funext fun x ↦ by rw [Pi.neg_apply, hUR_grad x]]
    exact h_add_lip hK_g1
  · intro x hx
    have heq : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) R, U_R y = V y := fun y hy ↦ by
      dsimp only [U_R, g_R]; rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]; ring
    have hev : U_R =ᶠ[𝓝 x] V := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) heq
    exact ⟨heq x hx, by simp only [gradient, hev.fderiv_eq]⟩
  · intro x
    have hm1 := mul_le_mul_of_nonneg_left (min_le_left (V x) (q_fn x)) (χ.nonneg' x)
    have hm2 := mul_le_mul_of_nonneg_left (min_le_right (V x) (q_fn x))
      (sub_nonneg.mpr (χ.le_one (x := x)))
    rw [show U_R x = χ x * V x + (1 - χ x) * q_fn x by dsimp [U_R, g_R]; ring]
    dsimp only [q_fn] at hm1 hm2 ⊢; linarith
  · intro x
    rw [show U_R x - (α / 2) * ‖x‖ ^ 2 = g_R x by dsimp [U_R, q_fn]; ring, ← Real.norm_eq_abs]
    exact (hM_gR x).trans ((le_max_left _ _).trans (le_add_of_nonneg_right K_g0.coe_nonneg))
  · set b := b_seq k; set ρ := b.normed (volume : Measure (EuclideanSpace ℝ (Fin D)))
    have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) (g_seq k) :=
      b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed
        hgR_c1.continuous.locallyIntegrable
    have hg_cpt : HasCompactSupport (g_seq k) :=
      b.hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hgR_cpt
    have hconv_int : ∀ z, Integrable (fun t ↦ ρ t • gradient g_R (z - t)) volume := fun z ↦
      (b.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (b.contDiff_normed (n := 0)).continuous
        (hgR_c1.continuous_gradient one_ne_zero).locallyIntegrable z).integrable
    have hg_grad_conv : gradient (g_seq k) =
        ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gradient g_R := by
      ext x₀ i; suffices gradient (g_seq k) x₀ =
          (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gradient g_R) x₀ by rw [this]
      refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr
        ((hgR_cpt.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
          b.integrable_normed.locallyIntegrable hgR_c1 x₀).congr_fderiv (by
          ext v; rw [convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ)
            b.integrable_normed.locallyIntegrable (hgR_cpt.fderiv ℝ)
            (hgR_c1.continuous_fderiv one_ne_zero) x₀ v, InnerProductSpace.toDual_apply_apply]
          dsimp only [convolution_def, ContinuousLinearMap.lsmul_apply]
          rw [show ⟪∫ t, ρ t • gradient g_R (x₀ - t), v⟫_ℝ =
              ∫ t, ⟪ρ t • gradient g_R (x₀ - t), v⟫_ℝ by
            simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm v] using
              ((InnerProductSpace.toDual ℝ _ v).integral_comp_comm (hconv_int x₀)).symm]
          exact integral_congr_ae (.of_forall fun t ↦ by
            change ρ t * fderiv ℝ g_R (x₀ - t) v = ⟪ρ t • gradient g_R (x₀ - t), v⟫_ℝ
            rw [real_inner_smul_left, (hasGradientAt_iff_hasFDerivAt.mp
              (hgR_c1.differentiable one_ne_zero (x₀ - t)).hasGradientAt).fderiv,
              InnerProductSpace.toDual_apply_apply]))))
    have hW_smooth : ContDiff ℝ (⊤ : ℕ∞) (W_seq k) := hg_smooth.add hq_smooth
    have hW_grad : ∀ x, gradient (W_seq k) x = gradient (g_seq k) x + α • x := fun x ↦ by
      rw [show W_seq k = g_seq k + q_fn from rfl, TauCeti.gradient_add
        ((hg_smooth.of_le (by simp)).differentiable one_ne_zero x)
        (hq_c1.differentiable one_ne_zero x), hq_grad x]
    have hg_grad_lip : LipschitzWith K_g1 (gradient (g_seq k)) := by
      rw [hg_grad_conv]; refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_; rw [dist_eq_norm]
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
      change ‖(∫ t, ρ t • gradient g_R (x - t)) - ∫ t, ρ t • gradient g_R (y - t)‖ ≤
        (K_g1 : ℝ) * dist x y
      rw [← integral_sub (hconv_int x) (hconv_int y)]
      have hnb : ∀ t, ‖ρ t • gradient g_R (x - t) - ρ t • gradient g_R (y - t)‖ ≤
          ρ t * ((K_g1 : ℝ) * dist x y) := fun t ↦ by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (b.nonneg_normed t)]
        have hdist : ‖gradient g_R (x - t) - gradient g_R (y - t)‖ ≤ (K_g1 : ℝ) * dist x y := by
          have h0 := hK_g1.dist_le_mul (x - t) (y - t)
          dsimp [g_R, q_fn] at h0 ⊢
          rwa [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm] at h0
        exact mul_le_mul_of_nonneg_left hdist (b.nonneg_normed t)
      exact (norm_integral_le_of_norm_le (b.integrable_normed.mul_const ((K_g1 : ℝ) * dist x y))
        (.of_forall hnb)).trans_eq (by rw [integral_mul_const, b.integral_normed, one_mul])
    have hW_d2 : ∃ L₂ ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (-gradient (W_seq k)) y‖ ≤ L₂ := by
      let ng : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) := -gradient (g_seq k)
      have hng_smooth : ContDiff ℝ (⊤ : ℕ∞) ng :=
        (hg_smooth.gradient_right (m := (⊤ : ℕ∞)) (by simp)).neg
      obtain ⟨L₂, hL₂⟩ := (hg_cpt.gradient.neg.fderiv ℝ |>.fderiv ℝ).exists_bound_of_continuous
        (((hng_smooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).fderiv_right
          (m := 1) le_rfl).continuous_fderiv one_ne_zero)
      refine ⟨max L₂ 0, le_max_right _ _, fun y ↦ ?_⟩
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      let L_lin := (-α) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))
      rw [show fderiv ℝ (-gradient (W_seq k)) = fun z ↦ fderiv ℝ ng z + L_lin by
        ext z v; rw [show -gradient (W_seq k) = ng + L_lin by
            ext w i; simp [ng, L_lin, hW_grad w]; ring,
          fderiv_add ((hng_smooth.of_le (by simp)).differentiable one_ne_zero z)
            L_lin.differentiableAt, L_lin.fderiv, FunLike.coe_add, Pi.add_apply], fderiv_add_const]
      exact (hL₂ y).trans (le_max_left _ _)
    have hg_diff : ∀ x, |g_seq k x - g_R x| ≤ (K_g0 : ℝ) * δ_fn k := fun x ↦ by
      simpa only [Real.dist_eq] using b.dist_normed_convolution_le (μ := volume) (x₀ := x)
        (ε := (K_g0 : ℝ) * δ_fn k) hgR_c1.continuous.aestronglyMeasurable fun y hy ↦
        (hK_g0.dist_le_mul y x).trans
          (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le K_g0.coe_nonneg)
    have hgrad_diff : ∀ x, ‖gradient (g_seq k) x - gradient g_R x‖ ≤ (K_g1 : ℝ) * δ_fn k :=
      fun x ↦ by
        rw [hg_grad_conv]; simpa only [dist_eq_norm] using b.dist_normed_convolution_le
          (μ := volume) (x₀ := x) (ε := (K_g1 : ℝ) * δ_fn k)
          (hgR_c1.continuous_gradient one_ne_zero).aestronglyMeasurable fun y hy ↦
          (hK_g1.dist_le_mul y x).trans
            (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le K_g1.coe_nonneg)
    refine ⟨hW_smooth.of_le (by simp), ?_, (hW_smooth.gradient_right (m := 2) (by simp)).neg,
      hW_d2, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [show -gradient (W_seq k) = fun x ↦ -(gradient (g_seq k) x + α • x) from
        funext fun x ↦ by rw [Pi.neg_apply, hW_grad x]]; exact h_add_lip hg_grad_lip
    · rw [show W_seq k x - (α / 2) * ‖x‖ ^ 2 = (g_seq k x - g_R x) + g_R x by
        dsimp [W_seq, q_fn]; ring]
      have h1 := abs_add_le (g_seq k x - g_R x) (g_R x)
      have h3 : |g_R x| ≤ max M_gR 0 := by
        rw [← Real.norm_eq_abs]; exact (hM_gR x).trans (le_max_left _ _)
      have h4 : (K_g0 : ℝ) * δ_fn k ≤ K_g0 := mul_le_of_le_one_right K_g0.coe_nonneg
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
      have hKR : (0 : ℝ) ≤ K_R := K_R.coe_nonneg; dsimp only [M_R]; linarith [hg_diff x]
    · rw [show W_seq k x - U_R x = g_seq k x - g_R x by dsimp [W_seq, U_R]; ring]
      refine (hg_diff x).trans ?_; dsimp only [δ_fn]; rw [mul_one_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      dsimp only [M_R]; linarith [K_R.coe_nonneg, le_max_right M_gR 0]
    · rw [show (-gradient (W_seq k) x) - (-gradient U_R x) =
          -(gradient (g_seq k) x - gradient g_R x) by simp [hW_grad, hUR_grad]; abel, norm_neg]
      refine (hgrad_diff x).trans ?_; dsimp only [δ_fn, K_R]; rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by push_cast; linarith [Real.coe_toNNReal α hα.le])
        (by positivity)

private lemma integral_pathwiseFlow_mul_exp_neg_trunc_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : ℕ} {B : ℝ → Ω → EuclideanSpace ℝ (Fin D)}
    (hB : IsStandardBrownianVec B P) {φ₀ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hφ₀_c2 : ContDiff ℝ 2 φ₀) {M₀ M₁ M₂ : ℝ} (hφ₀_bd : ∀ y, |φ₀ y| ≤ M₀)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hφ₀_d1 : ∀ y, ‖fderiv ℝ φ₀ y‖ ≤ M₁)
    (hφ₀_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 φ₀ y‖ ≤ M₂)
    {α M_R : ℝ} (hα : 0 < α) {U_R : EuclideanSpace ℝ (Fin D) → ℝ}
    {K_R : ℝ≥0} (hUR_lip : LipschitzWith K_R (-gradient U_R))
    {W_seq : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hW_spec : ∀ k : ℕ, ContDiff ℝ 1 (W_seq k) ∧ LipschitzWith K_R (-gradient (W_seq k)) ∧
      ContDiff ℝ 2 (-gradient (W_seq k)) ∧
      (∃ L₂ ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (-gradient (W_seq k)) y‖ ≤ L₂) ∧
      (∀ x, |W_seq k x - (α / 2) * ‖x‖ ^ 2| ≤ M_R + (K_R : ℝ) + 1) ∧
      (∀ x, |W_seq k x - U_R x| ≤ ((K_R : ℝ) + M_R + 1) / ((k : ℝ) + 1)) ∧
      (∀ x, ‖(-gradient (W_seq k) x) - (-gradient U_R x)‖ ≤ (K_R : ℝ) / ((k : ℝ) + 1)))
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, (∫ a, φ₀ (pathwiseFlow (-gradient U_R)
        (fun r ↦ Matrix.toEuclideanLin (Real.sqrt 2 • (1 : Matrix (Fin D) (Fin D) ℝ)) (B r a))
        x t) ∂P) * Real.exp (-U_R x) =
      ∫ x, φ₀ x * Real.exp (-U_R x) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let σ : Matrix (Fin D) (Fin D) ℝ := Real.sqrt 2 • 1
  have h_step : ∀ k : ℕ, ∫ x, (∫ a, φ₀ (pathwiseFlow (-gradient (W_seq k))
      (fun r ↦ Matrix.toEuclideanLin σ (B r a)) x t) ∂P) * Real.exp (-W_seq k x) =
        ∫ x, φ₀ x * Real.exp (-W_seq k x) := fun k ↦
    integral_pathwiseFlow_mul_exp_neg_eq hB hφ₀_c2 hφ₀_bd hM₁ hM₂ hφ₀_d1 hφ₀_d2 hα (hW_spec k).1
      (hW_spec k).2.1 (hW_spec k).2.2.1 (hW_spec k).2.2.2.1.choose_spec.1
      (hW_spec k).2.2.2.1.choose_spec.2 (hW_spec k).2.2.2.2.1 ht
  let M_tot : ℝ := M_R + (K_R : ℝ) + 1
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦
      max M₀ 0 * (Real.exp M_tot * Real.exp (-(α / 2) * ‖x‖ ^ 2))) volume := by
    have hq : StrongConvexOn Set.univ α (fun x : EuclideanSpace ℝ (Fin D) ↦ (α / 2) * ‖x‖ ^ 2) := by
      rw [strongConvexOn_iff_convex]; simpa [sub_self] using convexOn_const (0 : ℝ) convex_univ
    simpa only [neg_mul] using ((MeasureTheory.Measure.integrable_exp_neg_of_strongConvexOn hq
      hα).const_mul (Real.exp M_tot)).const_mul (max M₀ 0)
  have hexp_le : ∀ k x, Real.exp (-W_seq k x) ≤ Real.exp M_tot * Real.exp (-(α / 2) * ‖x‖ ^ 2) :=
    fun k x ↦ (Real.exp_le_exp.mpr (by
      have hq := (abs_le.mp ((hW_spec k).2.2.2.2.1 x)).1; dsimp [M_tot] at hq ⊢; linarith)).trans_eq
      (Real.exp_add _ _)
  have hWk_tend : ∀ x, Tendsto (fun k : ℕ ↦ W_seq k x) atTop (𝓝 (U_R x)) := fun x ↦
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [Real.norm_eq_abs]; exact (hW_spec k).2.2.2.2.2.1 x)
      ((tendsto_const_nhds (x := (K_R : ℝ) + M_R + 1)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))))
  have hv_tend : ∀ x, Tendsto (fun k : ℕ ↦ ∫ a, φ₀ (pathwiseFlow (-gradient (W_seq k))
      (fun r ↦ Matrix.toEuclideanLin σ (B r a)) x t) ∂P) atTop (𝓝 (∫ a, φ₀
        (pathwiseFlow (-gradient U_R) (fun r ↦ Matrix.toEuclideanLin σ (B r a)) x t) ∂P)) :=
    fun x ↦ tendsto_integral_of_dominated_convergence (fun _ ↦ max M₀ 0)
      (fun k ↦ (hφ₀_c2.continuous.measurable.comp
        (IsStandardBrownianVec.measurable_pathwiseFlow hB (hW_spec k).2.1 σ x
          ht)).aestronglyMeasurable) (integrable_const _) (fun _ ↦ .of_forall fun _ ↦ by
        rw [Real.norm_eq_abs]; exact (hφ₀_bd _).trans (le_max_left _ _))
      (.of_forall fun a ↦ (hφ₀_c2.continuous.tendsto _).comp (tendsto_iff_norm_sub_tendsto_zero.mpr
        (by
          have hbw : Continuous (fun r ↦ Matrix.toEuclideanLin σ (B r a)) :=
            (Matrix.toEuclideanLin σ).continuous_of_finiteDimensional.comp (hB.continuous_path a)
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using
            ((((tendsto_const_nhds (x := (K_R : ℝ))).div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add
                (tendsto_const_nhds (x := (1 : ℝ))))).mul_const t).mul_const
              (Real.exp ((K_R : ℝ) * t))))
          have hfl := norm_pathwiseFlow_sub_le (T := t) (δ_w := 0)
            (div_nonneg K_R.coe_nonneg (by positivity)) (hW_spec k).2.1 hUR_lip
            (hW_spec k).2.2.2.2.2.2 hbw hbw (fun _ _ ↦ by simp) x x ⟨ht, le_rfl⟩
          simpa only [sub_self, norm_zero, zero_mul, zero_add, add_zero] using hfl)))
  have hbd_mul : ∀ {f : EuclideanSpace ℝ (Fin D) → ℝ} (_ : ∀ x, |f x| ≤ max M₀ 0) k x,
      ‖f x * Real.exp (-W_seq k x)‖ ≤ max M₀ 0 * (Real.exp M_tot * Real.exp (-(α / 2) * ‖x‖ ^ 2)) :=
    fun hf k x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hf x) (hexp_le k x) (Real.exp_pos _).le (le_max_right _ _)
  have hlhs : Tendsto (fun k : ℕ ↦ ∫ x, (∫ a, φ₀ (pathwiseFlow (-gradient (W_seq k))
      (fun r ↦ Matrix.toEuclideanLin σ (B r a)) x t) ∂P) * Real.exp (-W_seq k x)) atTop
      (𝓝 (∫ x, (∫ a, φ₀ (pathwiseFlow (-gradient U_R)
        (fun r ↦ Matrix.toEuclideanLin σ (B r a)) x t) ∂P) * Real.exp (-U_R x))) :=
    tendsto_integral_of_dominated_convergence _
      (fun k ↦ (((hB.continuous_uncurry_integral_pathwiseFlow hφ₀_c2.continuous hφ₀_bd
        (hW_spec k).2.1 σ).comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨ht, mem_univ x⟩).measurable.mul
        (Real.continuous_exp.comp (hW_spec k).1.continuous.neg).measurable).aestronglyMeasurable)
      hdom (fun k ↦ .of_forall (hbd_mul (fun _ ↦ abs_integral_le_max_of_bd fun _ ↦ hφ₀_bd _) k))
      (.of_forall fun x ↦ (hv_tend x).mul ((Real.continuous_exp.tendsto _).comp (hWk_tend x).neg))
  have hrhs : Tendsto (fun k : ℕ ↦ ∫ x, φ₀ x * Real.exp (-W_seq k x)) atTop
      (𝓝 (∫ x, φ₀ x * Real.exp (-U_R x))) :=
    tendsto_integral_of_dominated_convergence _
      (fun k ↦ (hφ₀_c2.continuous.measurable.mul
        (Real.continuous_exp.comp (hW_spec k).1.continuous.neg).measurable).aestronglyMeasurable)
      hdom (fun k ↦ .of_forall (hbd_mul (fun x ↦ (hφ₀_bd x).trans (le_max_left _ _)) k))
      (.of_forall fun x ↦ ((Real.continuous_exp.tendsto _).comp (hWk_tend x).neg).const_mul (φ₀ x))
  simp_rw [h_step] at hlhs; exact tendsto_nhds_unique hlhs hrhs

end SmoothStationarity

/-! ### Part 3: Overdamped Langevin stationarity and uniqueness on `EuclideanSpace ℝ (Fin D)` -/

section LangevinStationarityAndUniqueness

private def linHat (h : ℝ) (k : ℕ) (s : ℝ) : ℝ := max 0 (1 - |s / h - k|)

private def linInterpPath {D : ℕ} (n : ℕ) (t : ℝ)
    (v : Fin (n + 2) → EuclideanSpace ℝ (Fin D)) (s : ℝ) : EuclideanSpace ℝ (Fin D) :=
  ∑ k : Fin (n + 2), linHat (t / ((n : ℝ) + 1)) k.1 s • v k

private lemma linHat_nonneg_le_one (h : ℝ) (k : ℕ) (s : ℝ) : 0 ≤ linHat h k s ∧ linHat h k s ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self 1 (abs_nonneg _))⟩

private lemma linInterpPath_continuous {D : ℕ} (n : ℕ) (t : ℝ)
    (v : Fin (n + 2) → EuclideanSpace ℝ (Fin D)) : Continuous (linInterpPath n t v) :=
  continuous_finsetSum _ fun _ _ ↦ (continuous_const.max (continuous_const.sub
    ((continuous_id.div_const _).sub continuous_const).abs)).smul continuous_const

private lemma linInterpPath_zero {D : ℕ} (n : ℕ) {t : ℝ} (ht : 0 < t)
    (v : Fin (n + 2) → EuclideanSpace ℝ (Fin D)) : linInterpPath n t v 0 = v 0 := by
  have hh : 0 < t / ((n : ℝ) + 1) := by positivity
  simp only [linInterpPath, linHat, zero_div, zero_sub, abs_neg]
  refine (Finset.sum_eq_single (0 : Fin (n + 2)) (fun k _ hk0 ↦ ?_) (fun h0 ↦ absurd
    (Finset.mem_univ 0) h0)).trans (by simp)
  have hk1 : (1 : ℝ) ≤ k.1 := by exact_mod_cast Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk0)
  rw [abs_of_nonneg (by positivity), max_eq_left (by linarith), zero_smul]

private lemma linHat_sum_eq_one {n : ℕ} {h : ℝ} (hh : 0 < h) {s : ℝ} (hs0 : 0 ≤ s)
    (hst : s ≤ ((n : ℝ) + 1) * h) : ∑ k : Fin (n + 2), linHat h k.1 s = 1 := by
  set u : ℝ := s / h; have hu0 : 0 ≤ u := div_nonneg hs0 hh.le
  rcases eq_or_lt_of_le ((div_le_iff₀ hh).mpr hst) with hu_eq | hu_lt
  · refine (Finset.sum_eq_single (Fin.last (n + 1)) (fun k _ hkl ↦ ?_) (fun hl ↦ absurd
      (Finset.mem_univ _) hl)).trans (by simp [linHat, hu_eq])
    have hkn : (k.1 : ℝ) ≤ n := by
      exact_mod_cast Nat.lt_succ_iff.mp (lt_of_le_of_ne (Fin.is_le k) (Fin.val_ne_of_ne hkl))
    dsimp [linHat]; rw [hu_eq, abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
  · set m : ℕ := ⌊u⌋₊; have hm_lt : m < n + 1 := (Nat.floor_lt hu0).mpr (by exact_mod_cast hu_lt)
    have hmu : (m : ℝ) ≤ u := Nat.floor_le hu0; have hum : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
    let k₀ : Fin (n + 2) := ⟨m, by omega⟩; let k₁ : Fin (n + 2) := ⟨m + 1, by omega⟩
    have hsum : ∑ k : Fin (n + 2), linHat h k.1 s = linHat h k₀.1 s + linHat h k₁.1 s := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [k₀, k₁]), Finset.mem_univ k₁⟩),
        Finset.sum_eq_zero fun k hk ↦ ?_, add_zero]
      have h1 := Finset.mem_erase.mp hk
      have hk_ne₀ : k.1 ≠ m := fun h0 ↦ (Finset.mem_erase.mp h1.2).1 (Fin.ext h0)
      have hk_ne₁ : k.1 ≠ m + 1 := fun h0 ↦ h1.1 (Fin.ext h0)
      change max 0 (1 - |u - k.1|) = 0; refine max_eq_left ?_
      rcases Nat.lt_or_gt_of_ne hk_ne₀ with hlt | hgt
      · have hle : (k.1 : ℝ) + 1 ≤ m := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hge : (m : ℝ) + 2 ≤ k.1 := by exact_mod_cast Nat.lt_of_le_of_ne hgt hk_ne₁.symm
        rw [abs_of_nonpos (by linarith)]; linarith
    have hA : linHat h k₀.1 s = 1 - (u - m) := by
      change max 0 (1 - |u - m|) = _; rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    have hB : linHat h k₁.1 s = u - m := by
      change max 0 (1 - |u - (m + 1 : ℕ)|) = _; push_cast
      rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
    rw [hsum, hA, hB]; ring

private lemma continuous_pathwiseFlow_linInterpPath {D : ℕ}
    {ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {K' : ℝ≥0}
    (hψ : LipschitzWith K' ψ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Continuous (fun p : EuclideanSpace ℝ (Fin D) × (Fin (n + 2) → EuclideanSpace ℝ (Fin D)) ↦
      pathwiseFlow ψ (linInterpPath n s p.2) p.1 s) := by
  rw [Metric.continuous_iff]; intro ⟨x₁, v₁⟩ ε hε
  let C : ℝ := (1 + 2 * ((n : ℝ) + 2)) * Real.exp ((K' : ℝ) * s) + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun ⟨x₂, v₂⟩ hp ↦ ?_⟩
  have hlin_sub : ∀ r, ‖linInterpPath n s v₁ r - linInterpPath n s v₂ r‖ ≤
      ((n : ℝ) + 2) * dist v₁ v₂ := fun r ↦ by
    rw [show linInterpPath n s v₁ r - linInterpPath n s v₂ r =
        ∑ k : Fin (n + 2), linHat (s / ((n : ℝ) + 1)) k.1 r • (v₁ k - v₂ k) by
      simp [linInterpPath, Finset.sum_sub_distrib, smul_sub]]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_ofNat]))
    have hb := linHat_nonneg_le_one (s / ((n : ℝ) + 1)) k.1 r
    rw [norm_smul, Real.norm_of_nonneg hb.1, ← dist_eq_norm]
    exact (mul_le_mul hb.2 (dist_le_pi_dist v₁ v₂ k) dist_nonneg zero_le_one).trans_eq (one_mul _)
  have hw_sub : ∀ r ∈ Icc 0 s, ‖(linInterpPath n s v₁ r - linInterpPath n s v₁ 0) -
      (linInterpPath n s v₂ r - linInterpPath n s v₂ 0)‖ ≤ 2 * ((n : ℝ) + 2) * dist v₁ v₂ :=
    fun r _ ↦ by
      rw [show (linInterpPath n s v₁ r - linInterpPath n s v₁ 0) -
          (linInterpPath n s v₂ r - linInterpPath n s v₂ 0) =
          (linInterpPath n s v₁ r - linInterpPath n s v₂ r) -
            (linInterpPath n s v₁ 0 - linInterpPath n s v₂ 0) by abel]
      linarith [norm_sub_le (linInterpPath n s v₁ r - linInterpPath n s v₂ r)
        (linInterpPath n s v₁ 0 - linInterpPath n s v₂ 0), hlin_sub r, hlin_sub 0]
  have hfl := norm_pathwiseFlow_sub_le (T := s) le_rfl hψ hψ (fun _ ↦ by simp)
    (linInterpPath_continuous n s v₁) (linInterpPath_continuous n s v₂) hw_sub x₁ x₂ ⟨hs, le_rfl⟩
  rw [Prod.dist_eq] at hp; rw [dist_comm, dist_eq_norm]
  have hlt1 : ‖x₁ - x₂‖ < ε / C := by
    rw [← dist_eq_norm, dist_comm]; exact (le_max_left _ _).trans_lt hp
  have hlt2 : dist v₁ v₂ < ε / C := by rw [dist_comm]; exact (le_max_right _ _).trans_lt hp
  have hsum_lt : (‖x₁ - x₂‖ + 2 * ((n : ℝ) + 2) * dist v₁ v₂) * Real.exp ((K' : ℝ) * s) <
      ((1 + 2 * ((n : ℝ) + 2)) * (ε / C)) * Real.exp ((K' : ℝ) * s) :=
    mul_lt_mul_of_pos_right (by linarith [mul_le_mul_of_nonneg_left hlt2.le (by positivity :
      (0 : ℝ) ≤ 2 * ((n : ℝ) + 2))]) (Real.exp_pos _)
  refine (by simpa using hfl : ‖pathwiseFlow ψ (linInterpPath n s v₁) x₁ s -
      pathwiseFlow ψ (linInterpPath n s v₂) x₂ s‖ ≤ _).trans_lt (hsum_lt.trans_le ?_)
  rw [show (1 + 2 * ((n : ℝ) + 2)) * (ε / C) * Real.exp ((K' : ℝ) * s) =
      ε * (((1 + 2 * ((n : ℝ) + 2)) * Real.exp ((K' : ℝ) * s)) / C) by ring]
  exact mul_le_of_le_one_right hε.le ((div_le_one hC).mpr (by dsimp [C]; linarith))

private lemma tendsto_pathwiseFlow_linInterpPath {D : ℕ}
    {ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {K' : ℝ≥0}
    (hψ : LipschitzWith K' ψ) {w : ℝ → EuclideanSpace ℝ (Fin D)} (hw0 : w 0 = 0)
    (hw : Continuous w) (x : EuclideanSpace ℝ (Fin D)) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦
        pathwiseFlow ψ (linInterpPath n s fun k ↦ w (k.1 * (s / ((n : ℝ) + 1)))) x s)
      atTop (𝓝 (pathwiseFlow ψ w x s)) := by
  rw [Metric.tendsto_atTop]; intro ε hε; let C_s : ℝ := Real.exp ((K' : ℝ) * s) + 1
  obtain ⟨δ, hδ, hδ_u⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := 0) (b := s)).uniformContinuousOn_of_continuous hw.continuousOn)
    (ε / C_s) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < δ / s by positivity); refine ⟨N, fun n hn ↦ ?_⟩
  set h : ℝ := s / ((n : ℝ) + 1); have hh : 0 < h := by positivity
  have hsh : ((n : ℝ) + 1) * h = s := mul_div_cancel₀ s (by positivity)
  have hhδ : h < δ := by
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / (N + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    simpa [h, div_eq_mul_inv, mul_comm] using (lt_div_iff₀ hs).mp (h1.trans_lt hN)
  have hw_bd : ∀ r ∈ Icc 0 s, ‖(linInterpPath n s (fun k ↦ w (k.1 * h)) r -
      linInterpPath n s (fun k ↦ w (k.1 * h)) 0) - (w r - w 0)‖ ≤ ε / C_s := fun r hr ↦ by
    rw [linInterpPath_zero n hs]; simp only [Fin.val_zero, Nat.cast_zero, zero_mul, hw0, sub_zero]
    rw [show linInterpPath n s (fun k ↦ w (k.1 * h)) r - w r =
        ∑ k : Fin (n + 2), linHat h k.1 r • (w (k.1 * h) - w r) by
      simp only [linInterpPath, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [linHat_sum_eq_one hh hr.1 (hr.2.trans_eq hsh.symm), one_smul]]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (by
      rw [← Finset.sum_mul, linHat_sum_eq_one hh hr.1 (hr.2.trans_eq hsh.symm), one_mul]))
    have hnn := (linHat_nonneg_le_one h k.1 r).1; rw [norm_smul, Real.norm_of_nonneg hnn]
    by_cases hz : linHat h k.1 r = 0; · simp [hz]
    · have hlt_one : |r / h - k.1| < 1 := by
        have hpos : 0 < linHat h k.1 r := lt_of_le_of_ne hnn (Ne.symm hz)
        dsimp only [linHat] at hpos; linarith [(lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)]
      have hr_dist : dist ((k.1 : ℝ) * h) r < δ := by
        rw [Real.dist_eq, abs_sub_comm, show r - k.1 * h = h * (r / h - k.1) by
          rw [mul_sub, mul_div_cancel₀ _ hh.ne', mul_comm], abs_mul, abs_of_pos hh]
        exact ((mul_lt_mul_of_pos_left hlt_one hh).trans_eq (mul_one h)).trans hhδ
      have hle_s : (k.1 : ℝ) * h ≤ s :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp k.2) hh.le).trans_eq hsh
      exact mul_le_mul_of_nonneg_left
        (by simpa [dist_eq_norm] using (hδ_u _ ⟨by positivity, hle_s⟩ _ hr hr_dist).le) hnn
  have hfl := norm_pathwiseFlow_sub_le (T := s) le_rfl hψ hψ (fun _ ↦ by simp)
    (linInterpPath_continuous n s _) hw hw_bd x x ⟨hs.le, le_rfl⟩
  rw [dist_eq_norm]; refine hfl.trans_lt ?_
  simp only [sub_self, norm_zero, zero_mul, add_zero, zero_add]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.exp_pos ((K' : ℝ) * s)]

private lemma integral_pathwiseFlow_indep_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℕ} {B : ℝ → Ω → EuclideanSpace ℝ (Fin D)} (hB : IsStandardBrownianVec B P)
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ_meas : Measurable ξ)
    (hξB : IndepFun ξ (fun a (s : ℝ) ↦ B s a) P)
    {φ₀ : EuclideanSpace ℝ (Fin D) → ℝ} (hφ₀ : Continuous φ₀)
    {M₀ : ℝ} (hφ₀_bd : ∀ y, |φ₀ y| ≤ M₀)
    {ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {K' : ℝ≥0}
    (hψ : LipschitzWith K' ψ) (σ : Matrix (Fin D) (Fin D) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ a, φ₀ (pathwiseFlow ψ (fun r ↦ Matrix.toEuclideanLin σ (B r a)) (ξ a) t) ∂P =
      ∫ x, (∫ a, φ₀ (pathwiseFlow ψ (fun r ↦ Matrix.toEuclideanLin σ (B r a)) x t) ∂P)
        ∂(P.map ξ) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [pathwiseFlow_zero, integral_const, probReal_univ, one_smul]
    exact (integral_map hξ_meas.aemeasurable hφ₀.aestronglyMeasurable).symm
  let μ_ξ := P.map ξ; let P_prod := μ_ξ.prod P
  let v_n (n : ℕ) (a : Ω) (k : Fin (n + 2)) :=
    Matrix.toEuclideanLin σ (B (k.1 * (t / ((n : ℝ) + 1))) a)
  have hv_meas : ∀ n : ℕ, Measurable (v_n n) := fun n ↦ measurable_pi_iff.mpr fun _ ↦
    (Matrix.toEuclideanLin σ).continuous_of_finiteDimensional.measurable.comp (hB.measurable_eval _)
  have heq_step : ∀ n : ℕ, ∫ a, φ₀ (pathwiseFlow ψ (linInterpPath n t (v_n n a)) (ξ a) t) ∂P =
      ∫ p : EuclideanSpace ℝ (Fin D) × Ω,
        φ₀ (pathwiseFlow ψ (linInterpPath n t (v_n n p.2)) p.1 t) ∂P_prod := fun n ↦ by
    let Φ_n : EuclideanSpace ℝ (Fin D) × (Fin (n + 2) → EuclideanSpace ℝ (Fin D)) → ℝ :=
      fun q ↦ φ₀ (pathwiseFlow ψ (linInterpPath n t q.2) q.1 t)
    have hΦ_meas : Measurable Φ_n :=
      (hφ₀.comp (continuous_pathwiseFlow_linInterpPath hψ n ht)).measurable
    have hξv : IndepFun ξ (v_n n) P := hξB.comp measurable_id (measurable_pi_iff.mpr fun _ ↦
      (Matrix.toEuclideanLin σ).continuous_of_finiteDimensional.measurable.comp
        (measurable_pi_apply _))
    have hlaw1 := hξv.map_prod_eq_prod_map_map hξ_meas.aemeasurable (hv_meas n).aemeasurable
    have hm1 : Measurable (fun a ↦ (ξ a, v_n n a)) := hξ_meas.prodMk (hv_meas n)
    have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin D) × Ω ↦ (p.1, v_n n p.2)) :=
      measurable_fst.prodMk ((hv_meas n).comp measurable_snd)
    have hlaw2 : P_prod.map (fun p ↦ (p.1, v_n n p.2)) = μ_ξ.prod (P.map (v_n n)) := by
      rw [show (fun p : EuclideanSpace ℝ (Fin D) × Ω ↦ (p.1, v_n n p.2)) = Prod.map id (v_n n)
        from rfl, ← Measure.map_prod_map μ_ξ P measurable_id (hv_meas n), Measure.map_id]
    change ∫ a, Φ_n (ξ a, v_n n a) ∂P = ∫ p, Φ_n (p.1, v_n n p.2) ∂P_prod
    rw [← integral_map hm1.aemeasurable hΦ_meas.aestronglyMeasurable,
      show P.map (fun a ↦ (ξ a, v_n n a)) = μ_ξ.prod (P.map (v_n n)) from hlaw1,
      ← hlaw2, integral_map hm2.aemeasurable hΦ_meas.aestronglyMeasurable]
  have hbw : ∀ a, Continuous (fun r ↦ Matrix.toEuclideanLin σ (B r a)) := fun a ↦
    (Matrix.toEuclideanLin σ).continuous_of_finiteDimensional.comp (hB.continuous_path a)
  have hbw0 : ∀ a, Matrix.toEuclideanLin σ (B 0 a) = 0 := fun a ↦ by simp [hB.init_zero a]
  have hlim1 := tendsto_integral_of_dominated_convergence (μ := P) (fun _ ↦ max M₀ 0)
    (fun n ↦ ((hφ₀.comp (continuous_pathwiseFlow_linInterpPath hψ n ht)).measurable.comp
      (hξ_meas.prodMk (hv_meas n))).aestronglyMeasurable) (integrable_const _)
    (fun _ ↦ .of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact (hφ₀_bd _).trans (le_max_left _ _))
    (.of_forall fun a ↦ (hφ₀.tendsto _).comp
      (tendsto_pathwiseFlow_linInterpPath hψ (hbw0 a) (hbw a) (ξ a) ht_pos))
  have hlim2 := tendsto_integral_of_dominated_convergence (μ := P_prod) (fun _ ↦ max M₀ 0)
    (fun n ↦ ((hφ₀.comp (continuous_pathwiseFlow_linInterpPath hψ n ht)).measurable.comp
      (measurable_fst.prodMk ((hv_meas n).comp measurable_snd))).aestronglyMeasurable)
    (integrable_const _) (fun _ ↦ .of_forall fun _ ↦ by
      rw [Real.norm_eq_abs]; exact (hφ₀_bd _).trans (le_max_left _ _))
    (.of_forall fun p ↦ (hφ₀.tendsto _).comp
      (tendsto_pathwiseFlow_linInterpPath hψ (hbw0 p.2) (hbw p.2) p.1 ht_pos))
  rw [tendsto_nhds_unique hlim1 (by simpa only [Function.comp_def, heq_step] using hlim2)]
  exact integral_prod _ (Integrable.of_bound (hφ₀.measurable.comp
    (hB.measurable_uncurry_pathwiseFlow hψ σ ht)).aestronglyMeasurable (max M₀ 0)
    (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact (hφ₀_bd _).trans (le_max_left _ _)))

private lemma contDiff_two_comp_clm_bounds {D : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hg0 : ∀ r, |g r| ≤ 1) (hg1 : ∀ r, |deriv g r| ≤ 1) (hg2 : ∀ r, |deriv (deriv g) r| ≤ 1)
    (L : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) :
    ContDiff ℝ 2 (fun x ↦ g (L x)) ∧ (∀ y, |g (L y)| ≤ 1) ∧
      (∀ y, ‖fderiv ℝ (fun x ↦ g (L x)) y‖ ≤ ‖L‖) ∧
      (∀ y, ‖iteratedFDeriv ℝ 2 (fun x ↦ g (L x)) y‖ ≤ ‖L‖ ^ 2) := by
  have hfd1 : ∀ y, fderiv ℝ (fun x ↦ g (L x)) y = deriv g (L y) • L := fun y ↦
    HasFDerivAt.fderiv (((((hg.of_le one_le_two).differentiable one_ne_zero
      (L y)).hasDerivAt.hasFDerivAt.comp y L.hasFDerivAt)).congr_fderiv (by ext v; simp [mul_comm]))
  refine ⟨hg.comp L.contDiff, fun y ↦ hg0 (L y), fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [hfd1 y, norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg L) (hg1 _)
  · rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    have hfd2 : HasFDerivAt (fderiv ℝ (fun x ↦ g (L x))) ((deriv (deriv g) (L y) • L).smulRight L)
        y := by
      rw [funext hfd1]; have hg1d : ContDiff ℝ 1 (deriv g) := by simpa using hg.iterate_deriv' 1 1
      exact (((hg1d.differentiable one_ne_zero (L y)).hasDerivAt.hasFDerivAt.comp y
        L.hasFDerivAt).smul_const L).congr_fderiv (by ext v w; simp [mul_comm])
    rw [hfd2.fderiv]; refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖L‖) fun v ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, norm_smul,
      Real.norm_eq_abs, abs_mul]
    have hv := L.le_opNorm v; rw [Real.norm_eq_abs] at hv; rw [pow_two, mul_assoc]
    refine (mul_le_mul (hg2 (L y)) (mul_le_mul_of_nonneg_right hv (norm_nonneg L))
      (by positivity) zero_le_one).trans_eq ?_; ring

private lemma integral_test_eq_tilted_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℕ} {V : EuclideanSpace ℝ (Fin D) → ℝ} {α : ℝ} (hV_c1 : ContDiff ℝ 1 V)
    (hV_lip : LocallyLipschitz (gradient V)) (hV_sc : StrongConvexOn Set.univ α V) (hα : 0 < α)
    {B : ℝ → Ω → EuclideanSpace ℝ (Fin D)} (hB : IsStandardBrownianVec B P)
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ_meas : Measurable ξ)
    (hξ_law : P.map ξ = (volume : Measure (EuclideanSpace ℝ (Fin D))).tilted (fun x ↦ -V x))
    (hξB : IndepFun ξ (fun a (s : ℝ) ↦ B s a) P)
    {Y : ℝ → Ω → EuclideanSpace ℝ (Fin D)}
    (hY : SolvesAdditiveSDE ξ (-gradient V)
      (Real.sqrt 2 • (1 : Matrix (Fin D) (Fin D) ℝ)) B P Y)
    {φ₀ : EuclideanSpace ℝ (Fin D) → ℝ} (hφ₀_c2 : ContDiff ℝ 2 φ₀)
    {M₀ M₁ M₂ : ℝ} (hφ₀_bd : ∀ y, |φ₀ y| ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hφ₀_d1 : ∀ y, ‖fderiv ℝ φ₀ y‖ ≤ M₁) (hφ₀_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 φ₀ y‖ ≤ M₂)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ a, φ₀ (Y t a) ∂P =
      ∫ x, φ₀ x ∂((volume : Measure (EuclideanSpace ℝ (Fin D))).tilted (fun x ↦ -V x)) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let σ : Matrix (Fin D) (Fin D) ℝ := Real.sqrt 2 • 1
  have happrox : ∀ m : ℕ, ∃ (U_m : EuclideanSpace ℝ (Fin D) → ℝ) (K_m : ℝ≥0),
      ContDiff ℝ 1 U_m ∧ LipschitzWith K_m (-gradient U_m) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) ((m : ℝ) + 1),
        U_m x = V x ∧ gradient U_m x = gradient V x) ∧
      (∀ x, min (V x) ((α / 2) * ‖x‖ ^ 2) ≤ U_m x) ∧
      ∫ x, (∫ a, φ₀ (pathwiseFlow (-gradient U_m)
          (fun r ↦ Matrix.toEuclideanLin σ (B r a)) x t) ∂P) * Real.exp (-U_m x) =
        ∫ x, φ₀ x * Real.exp (-U_m x) := fun m ↦ by
    obtain ⟨U_m, K_m, _, _, hc1, hlip, hball, hlb, _, hW⟩ :=
      exists_smooth_quad_approx hV_c1 hV_lip hα (R := (m : ℝ) + 1) (by linarith)
    exact ⟨U_m, K_m, hc1, hlip, hball, hlb, integral_pathwiseFlow_mul_exp_neg_trunc_eq hB hφ₀_c2
      hφ₀_bd hM₁ hM₂ hφ₀_d1 hφ₀_d2 hα hlip hW ht⟩
  choose U_m K_m hUm_c1 hUm_lip hUm_ball hUm_lb hUm_stat using happrox
  obtain ⟨A_v, B_v, hquad_v⟩ := MeasureTheory.Measure.exists_quadratic_le_of_strongConvexOn hV_sc
  have hV_lb : ∀ x, (α / 2) * ‖x‖ ^ 2 - |A_v| * ‖x‖ - |B_v| ≤ V x := fun x ↦ by
    have := mul_le_mul_of_nonneg_right (le_abs_self A_v) (norm_nonneg x)
    linarith [hquad_v x, le_abs_self B_v]
  let q_maj : EuclideanSpace ℝ (Fin D) → ℝ := fun x ↦ (α / 2) * ‖x‖ ^ 2 - |A_v| * ‖x‖ - |B_v|
  obtain ⟨K_maj, _, hK_maj⟩ := integrable_exp_sub_linear_majorant (W := q_maj) hα (fun _ ↦ le_rfl)
  have hUm_exp_le : ∀ m x, Real.exp (-U_m m x) ≤ K_maj * Real.exp (-(1 * ‖x‖)) := fun m x ↦
    (Real.exp_le_exp.mpr (neg_le_neg ((le_min (hV_lb x) (by
      change q_maj x ≤ _; have : 0 ≤ |A_v| * ‖x‖ + |B_v| := by positivity
      dsimp [q_maj]; linarith)).trans (hUm_lb m x)))).trans (hK_maj x)
  have hV_exp_le : ∀ x, Real.exp (-V x) ≤ K_maj * Real.exp (-(1 * ‖x‖)) := fun x ↦
    (Real.exp_le_exp.mpr (neg_le_neg (hV_lb x))).trans (hK_maj x)
  have hmaj_int := (TauCeti.integrable_exp_neg_mul_norm
    (volume : Measure (EuclideanSpace ℝ (Fin D))) zero_lt_one).const_mul K_maj
  have hUm_tend_x : ∀ x, Tendsto (fun m : ℕ ↦ U_m m x) atTop (𝓝 (V x)) := fun x ↦ by
    obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
    refine tendsto_atTop_of_eventually_const (i₀ := M) fun m hm ↦ (hUm_ball m x ?_).1
    rw [mem_ball_zero_iff]; exact hM.trans_le (by exact_mod_cast le_trans hm (Nat.le_succ m))
  let Z_V : ℝ := ∫ x, Real.exp (-V x)
  have hrhs_tend : Tendsto (fun m : ℕ ↦ ∫ x, φ₀ x * Real.exp (-U_m m x)) atTop
      (𝓝 (∫ x, φ₀ x * Real.exp (-V x))) :=
    tendsto_integral_of_dominated_convergence (F := fun m x ↦ φ₀ x * Real.exp (-U_m m x))
      (fun x ↦ max M₀ 0 * (K_maj * Real.exp (-(1 * ‖x‖))))
      (fun m ↦ (hφ₀_c2.continuous.measurable.mul
        (Real.continuous_exp.comp (hUm_c1 m).continuous.neg).measurable).aestronglyMeasurable)
      (hmaj_int.const_mul _) (fun m ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul ((hφ₀_bd x).trans (le_max_left _ _)) (hUm_exp_le m x)
          (Real.exp_pos _).le (le_max_right _ _))
      (.of_forall fun x ↦
        ((Real.continuous_exp.tendsto _).comp (hUm_tend_x x).neg).const_mul (φ₀ x))
  let u_m (m : ℕ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
    ∫ a, φ₀ (pathwiseFlow (-gradient (U_m m)) (fun r ↦ Matrix.toEuclideanLin σ (B r a)) x t) ∂P
  have hu_bd : ∀ m x, |u_m m x| ≤ max M₀ 0 := fun _ _ ↦ abs_integral_le_max_of_bd fun _ ↦ hφ₀_bd _
  have hexp_diff_le : ∀ m x, |Real.exp (-U_m m x) - Real.exp (-V x)| ≤
      2 * (K_maj * Real.exp (-(1 * ‖x‖))) := fun m x ↦ (abs_sub _ _).trans (by
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    linarith [hUm_exp_le m x, hV_exp_le x])
  have hu_int_V : ∀ m, ∫ x, u_m m x * Real.exp (-V x) = (∫ x, φ₀ x * Real.exp (-U_m m x)) -
      ∫ x, u_m m x * (Real.exp (-U_m m x) - Real.exp (-V x)) := fun m ↦ by
    have hu_meas := ((hB.continuous_uncurry_integral_pathwiseFlow hφ₀_c2.continuous hφ₀_bd
      (hUm_lip m) σ).comp_continuous (continuous_const.prodMk continuous_id)
      fun x ↦ ⟨ht, mem_univ x⟩).measurable
    have hm1 : Integrable (fun x ↦ u_m m x * Real.exp (-U_m m x)) volume :=
      (hmaj_int.const_mul (max M₀ 0)).mono' (hu_meas.mul (Real.continuous_exp.comp
        (hUm_c1 m).continuous.neg).measurable).aestronglyMeasurable (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (hu_bd m x) (hUm_exp_le m x) (Real.exp_pos _).le (le_max_right _ _))
    have hm2 : Integrable (fun x ↦ u_m m x * (Real.exp (-U_m m x) - Real.exp (-V x))) volume :=
      ((hmaj_int.const_mul 2).const_mul (max M₀ 0)).mono' (hu_meas.mul ((Real.continuous_exp.comp
        (hUm_c1 m).continuous.neg).measurable.sub (Real.continuous_exp.comp
        hV_c1.continuous.neg).measurable)).aestronglyMeasurable (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hu_bd m x) (hexp_diff_le m x) (abs_nonneg _) (le_max_right _ _))
    rw [show (fun x ↦ u_m m x * Real.exp (-V x)) =
        fun x ↦ u_m m x * Real.exp (-U_m m x) - u_m m x * (Real.exp (-U_m m x) - Real.exp (-V x))
      from funext fun x ↦ by ring, integral_sub hm1 hm2, hUm_stat m]
  have hdiff_tend : Tendsto (fun m : ℕ ↦
      ∫ x, u_m m x * (Real.exp (-U_m m x) - Real.exp (-V x))) atTop (𝓝 0) := by
    have hme : ∀ m, AEStronglyMeasurable (fun x ↦ u_m m x * (Real.exp (-U_m m x) -
        Real.exp (-V x))) volume := fun m ↦ (((((hB.continuous_uncurry_integral_pathwiseFlow
      hφ₀_c2.continuous hφ₀_bd (hUm_lip m) σ).comp_continuous
      (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩).measurable).mul
      ((Real.continuous_exp.comp (hUm_c1 m).continuous.neg).measurable.sub
        (Real.continuous_exp.comp hV_c1.continuous.neg).measurable)).aestronglyMeasurable)
    rw [← integral_zero (μ := volume) (EuclideanSpace ℝ (Fin D)) ℝ]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ max M₀ 0 * (2 * (K_maj *
        Real.exp (-(1 * ‖x‖))))) hme ((hmaj_int.const_mul 2).const_mul (max M₀ 0)) (fun m ↦
      .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hu_bd m x) (hexp_diff_le m x) (abs_nonneg _) (le_max_right _ _))
      (.of_forall fun x ↦ tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
        (g := fun m : ℕ ↦ max M₀ 0 * |Real.exp (-U_m m x) - Real.exp (-V x)|)
        (fun _ ↦ norm_nonneg _) (fun m ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hu_bd m x) (abs_nonneg _)) (by
          simpa using (((Real.continuous_exp.tendsto (-V x)).comp (hUm_tend_x x).neg).sub
            (tendsto_const_nhds (x := Real.exp (-V x)))).abs.const_mul (max M₀ 0))))
  have huV_tend : Tendsto (fun m : ℕ ↦ ∫ x, u_m m x * Real.exp (-V x)) atTop
      (𝓝 (∫ x, φ₀ x * Real.exp (-V x))) := by
    simp_rw [hu_int_V]; simpa only [sub_zero] using hrhs_tend.sub hdiff_tend
  have hae_path_tend : ∀ᵐ a ∂P, Tendsto (fun m : ℕ ↦ φ₀ (pathwiseFlow (-gradient (U_m m))
      (fun r ↦ Matrix.toEuclideanLin σ (B r a)) (ξ a) t)) atTop (𝓝 (φ₀ (Y t a))) := by
    filter_upwards [hY.2] with a ⟨hYc, hYeq⟩
    have hbw : Continuous (fun r ↦ Matrix.toEuclideanLin σ (B r a)) :=
      (Matrix.toEuclideanLin σ).continuous_of_finiteDimensional.comp (hB.continuous_path a)
    have hbw0 : Matrix.toEuclideanLin σ (B 0 a) = 0 := by rw [hB.init_zero a, map_zero]
    obtain ⟨M_a, hM_a⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn
      (continuous_norm.comp_continuousOn (hYc.mono Icc_subset_Ici_self))
    obtain ⟨N_a, hN_a⟩ := exists_nat_gt (max M_a 0); refine tendsto_atTop_of_eventually_const
      (i₀ := N_a) fun m hm ↦ congrArg φ₀ ((eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn
      (hUm_lip m) hbw (solvesAdditiveIntegralEqOn_iff.mpr ⟨hYc.mono (fun _ hr ↦ hr.1),
      fun s hs ↦ ?_⟩) ⟨ht, le_rfl⟩).symm)
    rw [hYeq s hs.1, hbw0, sub_zero]; congr 2
    refine intervalIntegral.integral_congr fun r hr ↦ ?_; rw [uIcc_of_le hs.1] at hr
    have hlt : ‖Y r a‖ < (m : ℝ) + 1 :=
      (by simpa using hM_a r ⟨hr.1, hr.2.trans hs.2⟩ : ‖Y r a‖ ≤ M_a).trans_lt
        ((le_max_left _ _).trans_lt (hN_a.trans_le (by exact_mod_cast le_trans hm (Nat.le_succ m))))
    exact congrArg Neg.neg ((hUm_ball m (Y r a) (mem_ball_zero_iff.mpr hlt)).2).symm
  have hlhs_tend : Tendsto (fun m : ℕ ↦ ∫ a, φ₀ (pathwiseFlow (-gradient (U_m m))
      (fun r ↦ Matrix.toEuclideanLin σ (B r a)) (ξ a) t) ∂P) atTop (𝓝 (∫ a, φ₀ (Y t a) ∂P)) :=
    tendsto_integral_of_dominated_convergence (μ := P) (fun _ ↦ max M₀ 0)
      (fun m ↦ (hφ₀_c2.continuous.measurable.comp
        ((hB.measurable_uncurry_pathwiseFlow (hUm_lip m) σ ht).comp
          (hξ_meas.prodMk measurable_id))).aestronglyMeasurable)
      (integrable_const _) (fun _ ↦ .of_forall fun _ ↦ by
        rw [Real.norm_eq_abs]; exact (hφ₀_bd _).trans (le_max_left _ _)) hae_path_tend
  have hbridge : ∀ m : ℕ, ∫ a, φ₀ (pathwiseFlow (-gradient (U_m m))
      (fun r ↦ Matrix.toEuclideanLin σ (B r a)) (ξ a) t) ∂P =
      (∫ x, u_m m x * Real.exp (-V x)) / Z_V := fun m ↦ by
    rw [integral_pathwiseFlow_indep_eq hB hξ_meas hξB hφ₀_c2.continuous hφ₀_bd (hUm_lip m) σ ht,
      hξ_law, integral_tilted]
    simp_rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm (Real.exp (-V _)), integral_div]; rfl
  rw [tendsto_nhds_unique hlhs_tend (by simpa only [← hbridge] using huV_tend.div_const Z_V),
    integral_tilted]; simp_rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm (Real.exp (-V _)),
      integral_div]; rfl

/-- **Overdamped Langevin Gibbs stationarity**: for any `α`-strongly convex `C¹` potential
`V : EuclideanSpace ℝ (Fin D) → ℝ` (`0 < α`) with locally Lipschitz gradient and any mobility
`c > 0`, if `ξ` is distributed as `π_V = volume.tilted (-V)` and independent of the standard
`D`-dimensional Brownian motion `W`, then any strong solution `X` of
`dX_t = -c ∇V(X_t) dt + √(2 c) dW_t` with initial data `ξ` satisfies `P.map (X t) = π_V` for all
`t ≥ 0`. -/
theorem map_eq_tilted_of_solvesAdditiveSDE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℕ} {V : EuclideanSpace ℝ (Fin D) → ℝ} {α c : ℝ} (hV_c1 : ContDiff ℝ 1 V)
    (hV_lip : LocallyLipschitz (gradient V)) (hV_sc : StrongConvexOn Set.univ α V) (hα : 0 < α)
    (hc : 0 < c) {W : ℝ → Ω → EuclideanSpace ℝ (Fin D)} (hW : IsStandardBrownianVec W P)
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ_meas : Measurable ξ)
    (hξ_law : P.map ξ = (volume : Measure (EuclideanSpace ℝ (Fin D))).tilted (fun x ↦ -V x))
    (hξW : IndepFun ξ (fun a (s : ℝ) ↦ W s a) P) {X : ℝ → Ω → EuclideanSpace ℝ (Fin D)}
    (hX : SolvesAdditiveSDE ξ (-c • gradient V)
      (Real.sqrt (2 * c) • (1 : Matrix (Fin D) (Fin D) ℝ)) W P X)
    {t : ℝ} (ht : 0 ≤ t) :
    P.map (X t) = (volume : Measure (EuclideanSpace ℝ (Fin D))).tilted (fun x ↦ -V x) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let π_V : Measure (EuclideanSpace ℝ (Fin D)) := volume.tilted (fun x ↦ -V x)
  have : IsProbabilityMeasure π_V :=
    MeasureTheory.Measure.isProbabilityMeasure_tilted_neg_of_strongConvexOn hV_sc hα
  let B : ℝ → Ω → EuclideanSpace ℝ (Fin D) := fun s a ↦ Real.sqrt c • W (c⁻¹ * s) a
  let Y : ℝ → Ω → EuclideanSpace ℝ (Fin D) := fun s a ↦ X (c⁻¹ * s) a
  have hB : IsStandardBrownianVec B P := by
    have hB0 := isStandardBrownianVec_finScaledBM (inv_pos.mpr hc) hW
    rwa [show (fun s a ↦ (Real.sqrt c⁻¹)⁻¹ • W (c⁻¹ * s) a) = B from
      by ext s a i; simp [B, Real.sqrt_inv]] at hB0
  have hξB : IndepFun ξ (fun a (s : ℝ) ↦ B s a) P := hξW.comp measurable_id
    (.of_eval fun s ↦ (measurable_pi_apply (c⁻¹ * s)).const_smul (Real.sqrt c))
  have hY : SolvesAdditiveSDE ξ (-gradient V)
      (Real.sqrt 2 • (1 : Matrix (Fin D) (Fin D) ℝ)) B P Y := by
    refine solvesAdditiveSDE_iff.mpr ⟨fun s ↦ hX.measurable_eval (c⁻¹ * s), ?_⟩
    filter_upwards [hX.2] with a ⟨hXc, hXeq⟩
    refine ⟨hXc.comp (continuous_const.mul continuous_id).continuousOn
      (fun _ hs ↦ mul_nonneg (inv_nonneg.mpr hc.le) hs), fun s hs ↦ ?_⟩
    have hdrift : (∫ u in (0 : ℝ)..(c⁻¹ * s), (-c • gradient V) (X u a)) =
        ∫ u in (0 : ℝ)..s, (-gradient V) (Y u a) := by
      simp_rw [show ∀ u, (-c • gradient V) (X u a) = c • ((-gradient V) (X u a)) from fun u ↦ by
        simp [neg_smul, smul_neg], intervalIntegral.integral_smul]
      simpa only [mul_zero, inv_inv] using (intervalIntegral.integral_comp_mul_left
        (f := fun u ↦ (-gradient V) (X u a)) (inv_ne_zero hc.ne') (a := 0) (b := s)).symm
    have hnoise : Matrix.toEuclideanLin (Real.sqrt (2 * c) • (1 : Matrix (Fin D) (Fin D) ℝ))
        (W (c⁻¹ * s) a) =
        Matrix.toEuclideanLin (Real.sqrt 2 • (1 : Matrix (Fin D) (Fin D) ℝ)) (B s a) := by
      simp only [B, map_smul, LinearMap.smul_apply, smul_smul, Real.sqrt_mul zero_le_two,
        mul_comm (Real.sqrt 2) (Real.sqrt c)]
    dsimp only [Y]; rw [hXeq (c⁻¹ * s) (mul_nonneg (inv_nonneg.mpr hc.le) hs), hdrift, hnoise]
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  let L : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ := innerSL ℝ u
  have hcos_bd := contDiff_two_comp_clm_bounds Real.contDiff_cos Real.abs_cos_le_one
    (fun r ↦ by rw [Real.deriv_cos, abs_neg]; exact Real.abs_sin_le_one r) (fun r ↦ by
      rw [Real.deriv_cos', show deriv (fun x ↦ -Real.sin x) r = -Real.cos r by
        simp [Real.deriv_sin], abs_neg]; exact Real.abs_cos_le_one r) L
  have hsin_bd := contDiff_two_comp_clm_bounds Real.contDiff_sin Real.abs_sin_le_one
    (fun r ↦ by rw [Real.deriv_sin]; exact Real.abs_cos_le_one r)
    (fun r ↦ by rw [Real.deriv_sin, Real.deriv_cos, abs_neg]; exact Real.abs_sin_le_one r) L
  have hYt : ∀ a, Y (c * t) a = X t a := fun a ↦ by dsimp [Y]; rw [inv_mul_cancel_left₀ hc.ne']
  have hcos_eq := integral_test_eq_tilted_unit hV_c1 hV_lip hV_sc hα hB hξ_meas hξ_law hξB hY
    hcos_bd.1 hcos_bd.2.1 (norm_nonneg L) (sq_nonneg _) hcos_bd.2.2.1 hcos_bd.2.2.2
    (mul_nonneg hc.le ht)
  have hsin_eq := integral_test_eq_tilted_unit hV_c1 hV_lip hV_sc hα hB hξ_meas hξ_law hξB hY
    hsin_bd.1 hsin_bd.2.1 (norm_nonneg L) (sq_nonneg _) hsin_bd.2.2.1 hsin_bd.2.2.2
    (mul_nonneg hc.le ht)
  simp_rw [hYt] at hcos_eq hsin_eq; rw [charFun_apply, charFun_apply]
  have hexp_split : ∀ (μ : Measure (EuclideanSpace ℝ (Fin D))) [IsProbabilityMeasure μ],
      ∫ x, Complex.exp (⟪x, u⟫_ℝ * Complex.I) ∂μ =
        ((∫ x, Real.cos (L x) ∂μ : ℝ) : ℂ) + ((∫ x, Real.sin (L x) ∂μ : ℝ) : ℂ) * Complex.I :=
    fun μ _ ↦ by
      have hc_i : Integrable (fun x ↦ (Real.cos (L x) : ℂ)) μ := Integrable.of_bound (by fun_prop)
        1 (.of_forall fun x ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      have hs_i : Integrable (fun x ↦ (Real.sin (L x) : ℂ) * Complex.I) μ := Integrable.of_bound
        (by fun_prop) 1 (.of_forall fun x ↦ by
          rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
          exact Real.abs_sin_le_one _)
      simp_rw [show ∀ x, ⟪x, u⟫_ℝ = L x from fun x ↦ by simp [L, real_inner_comm],
        Complex.exp_ofReal_mul_I]
      rw [integral_add hc_i hs_i, integral_mul_const]; simp only [integral_complex_ofReal]
  rw [hexp_split (P.map (X t)), integral_map (hX.measurable_eval t).aemeasurable (by fun_prop),
    integral_map (hX.measurable_eval t).aemeasurable (by fun_prop), hcos_eq, hsin_eq,
    ← hexp_split π_V]

/-- **Uniqueness of invariant measure for a fixed strong solution** (no initial-independence or
`L²` assumption on `ξ_ν` required): if `X_ν` solves `dX_t = -c ∇V(X_t) dt + √(2 c) dW_t` with
constant time-marginal probability law `P.map (X_ν t) = ν` for all `t ≥ 0`, then
`ν = volume.tilted (fun x ↦ -V x)`. -/
theorem eq_tilted_of_forall_map_eq_of_solvesAdditiveSDE {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : ℕ} {V : EuclideanSpace ℝ (Fin D) → ℝ} {α c : ℝ}
    (hV_c1 : ContDiff ℝ 1 V) (hV_lip : LocallyLipschitz (gradient V))
    (hV_sc : StrongConvexOn Set.univ α V) (hα : 0 < α) (hc : 0 < c)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin D)} (hW : IsStandardBrownianVec W P)
    {ξ_ν : Ω → EuclideanSpace ℝ (Fin D)} {X_ν : ℝ → Ω → EuclideanSpace ℝ (Fin D)}
    (hX_ν : SolvesAdditiveSDE ξ_ν (-c • gradient V)
      (Real.sqrt (2 * c) • (1 : Matrix (Fin D) (Fin D) ℝ)) W P X_ν)
    {ν : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure ν]
    (hν : ∀ t ≥ 0, P.map (X_ν t) = ν) :
    ν = (volume : Measure (EuclideanSpace ℝ (Fin D))).tilted (fun x ↦ -V x) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let π_V : Measure (EuclideanSpace ℝ (Fin D)) := volume.tilted (fun x ↦ -V x)
  have : IsProbabilityMeasure π_V :=
    MeasureTheory.Measure.isProbabilityMeasure_tilted_neg_of_strongConvexOn hV_sc hα
  let P' : Measure (Ω × EuclideanSpace ℝ (Fin D)) := P.prod π_V
  let W' : ℝ → Ω × EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) := fun t p ↦ W t p.1
  let X_ν' : ℝ → Ω × EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) := fun t p ↦ X_ν t p.1
  have hW' : IsStandardBrownianVec W' P' := isStandardBrownianVec_comp_measurePreserving hW
    (MeasureTheory.measurePreserving_fst (μ := P) (ν := π_V))
  have hX_ν' : SolvesAdditiveSDE (fun p ↦ ξ_ν p.1) (-c • gradient V)
      (Real.sqrt (2 * c) • (1 : Matrix (Fin D) (Fin D) ℝ)) W' P' X_ν' :=
    solvesAdditiveSDE_iff.mpr ⟨fun t ↦ (hX_ν.measurable_eval t).comp measurable_fst,
      (MeasureTheory.measurePreserving_fst (μ := P) (ν := π_V)).quasiMeasurePreserving.ae hX_ν.2⟩
  have hξπ_law : P'.map Prod.snd = π_V := MeasureTheory.measurePreserving_snd.map_eq
  have hξπ_L2 : MemLp Prod.snd 2 P' := (memLp_id_two_tilted_neg_of_strongConvexOn hV_sc hα)
    |>.comp_measurePreserving MeasureTheory.measurePreserving_snd
  have hξπ_W' : IndepFun (Prod.snd : Ω × EuclideanSpace ℝ (Fin D) → _) (fun p (t : ℝ) ↦ W' t p)
      P' := (indepFun_prod (measurable_pi_iff.mpr hW.measurable_eval) measurable_id).symm
  have hgrad_mono : ∀ u v : EuclideanSpace ℝ (Fin D),
      ⟪(-c • gradient V) u - (-c • gradient V) v, u - v⟫_ℝ ≤ -(c * α) * ‖u - v‖ ^ 2 := by
    have hsc_in := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun x _ ↦ (hV_c1.differentiable one_ne_zero x).hasGradientAt)).mp hV_sc
    intro u v; have h1 := hsc_in v (mem_univ v) u (mem_univ u)
    rw [show ⟪(-c • gradient V) u - (-c • gradient V) v, u - v⟫_ℝ =
        -c * ⟪gradient V u - gradient V v, u - v⟫_ℝ by
      simp only [Pi.smul_apply, neg_smul, sub_neg_eq_add, inner_add_left, inner_neg_left,
        inner_smul_left, inner_sub_left, starRingEnd_apply, star_trivial]; ring]
    nlinarith
  obtain ⟨X_π, hX_π⟩ := exists_solvesAdditiveSDE_of_monotone measurable_snd hξπ_L2 hξπ_W'
    ((lipschitzWith_smul (-c)).locallyLipschitz.comp hV_lip) (mul_pos hc hα)
    (fun u ↦ hgrad_mono u 0) (Real.sqrt (2 * c) • (1 : Matrix (Fin D) (Fin D) ℝ)) hW'
  have hcontract := norm_sub_le_exp_of_solvesAdditiveSDE
    ((hV_c1.continuous_gradient one_ne_zero).const_smul (-c)) hgrad_mono hX_π hX_ν'
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  have hcexp_m : Measurable (fun x : EuclideanSpace ℝ (Fin D) ↦
      Complex.exp ((⟪x, u⟫_ℝ : ℂ) * Complex.I)) := by fun_prop
  have hI_int : ∀ {Z : Ω × EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}, Measurable Z →
      Integrable (fun p ↦ Complex.exp ((⟪Z p, u⟫_ℝ : ℂ) * Complex.I)) P' := fun hZ ↦
    Integrable.of_bound (hcexp_m.comp hZ).aestronglyMeasurable 1
      (.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hch_eq : ∀ n : ℕ, charFun ν u - charFun π_V u =
      ∫ p, (Complex.exp ((⟪X_ν' (n : ℝ) p, u⟫_ℝ : ℂ) * Complex.I) -
        Complex.exp ((⟪X_π (n : ℝ) p, u⟫_ℝ : ℂ) * Complex.I)) ∂P' := fun n ↦ by
    have hν_map : P'.map (X_ν' (n : ℝ)) = ν := by
      rw [show X_ν' (n : ℝ) = (X_ν (n : ℝ)) ∘ Prod.fst from rfl, ← Measure.map_map
        (hX_ν.measurable_eval (n : ℝ)) measurable_fst, MeasureTheory.measurePreserving_fst.map_eq,
        hν (n : ℝ) (Nat.cast_nonneg n)]
    have hπ_map : P'.map (X_π (n : ℝ)) = π_V := map_eq_tilted_of_solvesAdditiveSDE hV_c1 hV_lip
      hV_sc hα hc hW' measurable_snd hξπ_law hξπ_W' hX_π (Nat.cast_nonneg n)
    rw [← hν_map, ← hπ_map, charFun_apply, charFun_apply,
      integral_map (hX_ν'.measurable_eval _).aemeasurable hcexp_m.aestronglyMeasurable,
      integral_map (hX_π.measurable_eval _).aemeasurable hcexp_m.aestronglyMeasurable]
    exact (integral_sub (hI_int (hX_ν'.measurable_eval _)) (hI_int (hX_π.measurable_eval _))).symm
  have htend : Tendsto (fun n : ℕ ↦
      ∫ p, (Complex.exp ((⟪X_ν' (n : ℝ) p, u⟫_ℝ : ℂ) * Complex.I) -
        Complex.exp ((⟪X_π (n : ℝ) p, u⟫_ℝ : ℂ) * Complex.I)) ∂P') atTop (𝓝 0) := by
    rw [← integral_zero (μ := P') (Ω × EuclideanSpace ℝ (Fin D)) ℂ]
    refine tendsto_integral_of_dominated_convergence (μ := P') (fun _ ↦ (2 : ℝ))
      (fun n ↦ ((hcexp_m.comp (hX_ν'.measurable_eval (n : ℝ))).sub
        (hcexp_m.comp (hX_π.measurable_eval (n : ℝ)))).aestronglyMeasurable) (integrable_const 2)
      (fun _ ↦ .of_forall fun _ ↦ (norm_sub_le _ _).trans (by
        change ‖Complex.exp _‖ + ‖Complex.exp _‖ ≤ 2
        rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num)) ?_
    filter_upwards [hcontract] with p hp
    have hnorm0 : Tendsto (fun n : ℕ ↦ ‖X_π (n : ℝ) p - X_ν' (n : ℝ) p‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hp (n : ℝ) (Nat.cast_nonneg n))
        (by simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hc hα)))).mul_const
            ‖p.2 - ξ_ν p.1‖))
    have hdiff0 : Tendsto (fun n : ℕ ↦ ⟪X_ν' (n : ℝ) p, u⟫_ℝ - ⟪X_π (n : ℝ) p, u⟫_ℝ) atTop
        (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hnorm0.mul_const ‖u‖)
      rw [sub_zero, Real.norm_eq_abs, ← inner_sub_left]
      exact (abs_real_inner_le_norm _ u).trans_eq (by rw [norm_sub_rev])
    have h1 : Tendsto (fun n : ℕ ↦ Complex.exp (((⟪X_ν' (n : ℝ) p, u⟫_ℝ -
        ⟪X_π (n : ℝ) p, u⟫_ℝ : ℝ) : ℂ) * Complex.I)) atTop (𝓝 1) := by
      rw [show (1 : ℂ) = Complex.exp (((0 : ℝ) : ℂ) * Complex.I) by simp]
      exact ((by fun_prop : Continuous fun r : ℝ ↦
        Complex.exp ((r : ℂ) * Complex.I)).continuousAt.tendsto).comp hdiff0
    have hid : ∀ n : ℕ, Complex.exp ((⟪X_ν' (n : ℝ) p, u⟫_ℝ : ℂ) * Complex.I) -
        Complex.exp ((⟪X_π (n : ℝ) p, u⟫_ℝ : ℂ) * Complex.I) =
        Complex.exp ((⟪X_π (n : ℝ) p, u⟫_ℝ : ℂ) * Complex.I) *
          (Complex.exp ((⟪X_ν' (n : ℝ) p, u⟫_ℝ - ⟪X_π (n : ℝ) p, u⟫_ℝ : ℝ) * Complex.I) - 1) :=
      fun n ↦ by rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, mul_sub, mul_one,
        mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp_rw [hid, sub_zero, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, ← tendsto_iff_norm_sub_tendsto_zero]; exact h1
  exact sub_eq_zero.mp
    (tendsto_nhds_unique tendsto_const_nhds (by simpa only [← hch_eq] using htend))

/-- **Uniqueness of invariant measure for the overdamped Langevin semigroup**: if a probability
measure `ν` on `EuclideanSpace ℝ (Fin D)` is invariant for the additive-noise Langevin SDE
`dX_t = -c ∇V(X_t) dt + √(2 c) dW_t` (`c > 0`, `V` `C¹` with locally Lipschitz gradient and
`α`-strong convexity, `α > 0`), then `ν = volume.tilted (fun x ↦ -V x)`. -/
theorem eq_tilted_of_invariant_solvesAdditiveSDE {D : ℕ}
    {V : EuclideanSpace ℝ (Fin D) → ℝ} {α c : ℝ} (hV_c1 : ContDiff ℝ 1 V)
    (hV_lip : LocallyLipschitz (gradient V)) (hV_sc : StrongConvexOn Set.univ α V) (hα : 0 < α)
    (hc : 0 < c) (ν : Measure (EuclideanSpace ℝ (Fin D))) [IsProbabilityMeasure ν]
    (hinv : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (W : ℝ → Ω → EuclideanSpace ℝ (Fin D)), IsStandardBrownianVec W P →
      ∀ (ξ : Ω → EuclideanSpace ℝ (Fin D)), Measurable ξ → P.map ξ = ν →
      IndepFun ξ (fun a (s : ℝ) ↦ W s a) P → ∃ X : ℝ → Ω → EuclideanSpace ℝ (Fin D),
        SolvesAdditiveSDE ξ (-c • gradient V)
          (Real.sqrt (2 * c) • (1 : Matrix (Fin D) (Fin D) ℝ)) W P X ∧
        ∀ t ≥ 0, P.map (X t) = ν) :
    ν = (volume : Measure (EuclideanSpace ℝ (Fin D))).tilted (fun x ↦ -V x) := by
  obtain ⟨Ω₀, _, P₀, W₀, hW₀⟩ := exists_isStandardBrownianVec D
  have : IsProbabilityMeasure P₀ := hW₀.isProbabilityMeasure
  let P : Measure (Ω₀ × EuclideanSpace ℝ (Fin D)) := P₀.prod ν
  have hW : IsStandardBrownianVec (fun t p ↦ W₀ t p.1) P :=
    isStandardBrownianVec_comp_measurePreserving hW₀
      (MeasureTheory.measurePreserving_fst (μ := P₀) (ν := ν))
  obtain ⟨X, hX, hX_inv⟩ := hinv _ P _ hW Prod.snd measurable_snd
    (MeasureTheory.measurePreserving_snd (μ := P₀) (ν := ν)).map_eq
    ((indepFun_prod (measurable_pi_iff.mpr hW₀.measurable_eval) measurable_id).symm)
  exact eq_tilted_of_forall_map_eq_of_solvesAdditiveSDE hV_c1 hV_lip hV_sc hα hc hW hX hX_inv

end LangevinStationarityAndUniqueness
end Papers.arxiv_2403_19587
end
end
