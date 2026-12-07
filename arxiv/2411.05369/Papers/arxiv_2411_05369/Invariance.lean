module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andras Balogh, Tamer Oraby, "Stochastic
   games of parental vaccination decision making and bounded rationality", arXiv:2411.05369,
   https://arxiv.org/abs/2411.05369v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import Papers.arxiv_2411_05369.Defs

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.MultiBrownianSDE
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Positive Invariance, Pathwise Uniqueness, and Global Existence (`arXiv:2411.05369`)

Formalization under standard Lean axioms of Appendix Lemma `\ref{invar}` from Balogh and Oraby
(`arXiv:2411.05369`, `main_2.tex:1047-1072`):

1. Pathwise exponential upper and lower bounds `ae_S_add_I_exp_bounds` on `S(t) + I(t)`.
2. Pathwise uniqueness `pathwise_uniqueness_coupledSIRSolution` on `invariantSimplex`.
3. Global strong existence, positive invariance, and uniqueness `exists_unique_coupledSIRSolution`
   from any `ℱ 0`-measurable initial state in `invariantSimplex`.
4. Non-vacuous interior solution witness `exists_coupledSIRSolution_interior_witness` on the
   canonical two-dimensional glued Wiener space.

## Main declarations

* `Papers.arxiv_2411_05369.ae_S_add_I_exp_bounds`
* `Papers.arxiv_2411_05369.pathwise_uniqueness_coupledSIRSolution`
* `Papers.arxiv_2411_05369.exists_unique_coupledSIRSolution`
* `Papers.arxiv_2411_05369.witnessModelParams`,
  `Papers.arxiv_2411_05369.exists_coupledSIRSolution_interior_witness`

## Source correspondence

* `main_2.tex` (`arXiv:2411.05369`): Appendix Lemma `\ref{invar}`
  (`main_2.tex:1047-1072`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology intervalIntegral
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal

namespace Papers.arxiv_2411_05369

/-! ### Appendix Lemma `\ref{invar}`: Positive Invariance, Uniqueness, and Global Existence -/

section InvarianceAndExistence

private lemma IsItoProcess.congr_coeffs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ₁ σ₁ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ₁ σ₁) (hμ₂_pred : IsStronglyPredictable ℱ μ₂)
    (hμ_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, μ₁ t ω = μ₂ t ω) (hσ₂_pred : IsStronglyPredictable ℱ σ₂)
    (hσ_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, σ₁ t ω = σ₂ t ω) :
    IsItoProcess ℱ W P X μ₂ σ₂ := by
  have hW := hX.isFilteredPreBrownian
  have hσ₂_loc : LocallyBrownianIntegrable ℱ P σ₂ := ⟨hσ₂_pred, by
    filter_upwards [hX.locallyBrownianIntegrable_diff.ae_memLp, hσ_ae] with ω hm hσ T
    have hcongr : (fun s : ℝ≥0 ↦ σ₁ s ω) = (fun s : ℝ≥0 ↦ σ₂ s ω) := funext fun s ↦ hσ s
    exact hcongr ▸ hm T⟩
  have hloc_eq := hW.localItoIntegral_congr_indist hX.ae_continuous_W
    hX.locallyBrownianIntegrable_diff hσ₂_pred fun _ ↦ hσ_ae.mono fun _ hσ ↦ .of_forall hσ
  refine ⟨hW, hX.ae_continuous_W, hX.isStronglyPredictable_X, hX.ae_continuous_X, hμ₂_pred, ?_,
    hσ₂_loc, ?_⟩
  · filter_upwards [hX.ae_integrableOn_drift, hμ_ae] with ω hi hμ T
    exact (hi T).congr_fun (fun s _ ↦ hμ s) measurableSet_Ioc
  · filter_upwards [hX.eq_indist, hμ_ae, hloc_eq] with ω hx hμ hσ t
    rw [hx t, hσ t]
    exact congrArg (· + _) (congrArg (X 0 ω + ·)
      (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hμ s))

private lemma integral_Ioc_nnvolume_eq_intervalIntegral (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in Ioc 0 t, f s ∂nnvolume = ∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal := by
  have hsub : Ioc (0 : ℝ) (t : ℝ) ⊆ range ((↑) : ℝ≥0 → ℝ) := fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
  have hmap : (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
      Measure.restrict_restrict NNReal.isClosedEmbedding_coe.isClosed_range.measurableSet,
      inter_eq_right.mpr hsub]
  have h1 := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Ioc 0 t)) (g := fun s : ℝ ↦ f s.toNNReal)
  rw [hmap, ← intervalIntegral.integral_of_le t.coe_nonneg] at h1
  exact (MeasureTheory.integral_congr_ae (.of_forall fun s ↦ by simp)).trans h1.symm

private lemma ae_sum_S_I_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, S t ω + I t ω = S 0 ω + I 0 ω +
      ∫ s in (0 : ℝ)..(t : ℝ),
        (p.μ * (1 - x s.toNNReal ω) - p.μ * (S s.toNNReal ω + I s.toNNReal ω) -
          p.γ * I s.toNNReal ω) := by
  have hSI := hsol.hS_ito.add hsol.hI_ito
  have hdiff0 : ((fun t ω ↦ p.sirDiffS (S t ω) (I t ω) (x t ω)) +
      fun t ω ↦ p.sirDiffI (S t ω) (I t ω) (x t ω)) = 0 := by
    ext t ω; simp [ModelParams.sirDiffS_def, ModelParams.sirDiffI_def]
  filter_upwards [hSI.eq_indist, hSI.isFilteredPreBrownian.localItoIntegral_zero_indist
    hsol.hW₁_cont] with ω hω hz t
  have ht := hω t; simp only [Pi.add_apply] at ht
  have hzt : hSI.isFilteredPreBrownian.localItoIntegral
      ((fun t ω ↦ p.sirDiffS (S t ω) (I t ω) (x t ω)) +
        fun t ω ↦ p.sirDiffI (S t ω) (I t ω) (x t ω)) t ω = 0 :=
    (congrArg (fun g ↦ hSI.isFilteredPreBrownian.localItoIntegral g t ω) hdiff0).trans (hz t)
  rw [hzt, add_zero, integral_Ioc_nnvolume_eq_intervalIntegral] at ht
  refine ht.trans (congrArg (S 0 ω + I 0 ω + ·) (intervalIntegral.integral_congr fun s _ ↦ ?_))
  rw [ModelParams.sirDriftS_def, ModelParams.sirDriftI_def]; ring

/-- **Pathwise exponential bounds on `S(t) + I(t)` (`main_2.tex:1058-1071`)**:
for any coupled SIR-replicator solution `(S, I, x)`, almost surely for all `t : ℝ≥0`,
$$(S(0) + I(0)) e^{-(\mu + \gamma) t} \le S(t) + I(t)
  \le (S(0) + I(0)) e^{-\mu t} + 1 - e^{-\mu t}.$$ -/
theorem ae_S_add_I_exp_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (S 0 ω + I 0 ω) * Real.exp (-(p.μ + p.γ) * (t : ℝ)) ≤ S t ω + I t ω ∧
        S t ω + I t ω ≤
          (S 0 ω + I 0 ω) * Real.exp (-p.μ * (t : ℝ)) + 1 - Real.exp (-p.μ * (t : ℝ)) := by
  filter_upwards [ae_sum_S_I_eq hsol, hsol.hS_ito.ae_continuous_X, hsol.hI_ito.ae_continuous_X,
    hsol.hx_ito.ae_continuous_X, hsol.ae_in_simplex] with ω hSI hcS hcI hcx hsim t
  let y : ℝ → ℝ := fun u ↦ S u.toNNReal ω + I u.toNNReal ω
  let f : ℝ → ℝ := fun s ↦ p.μ * (1 - x s.toNNReal ω) - p.μ * y s - p.γ * I s.toNNReal ω
  let z : ℝ → ℝ := fun u ↦ y 0 + ∫ s in (0 : ℝ)..u, f s
  have hf_cont : Continuous f :=
    ((continuous_const.mul (continuous_const.sub (hcx.comp continuous_real_toNNReal))).sub
      (continuous_const.mul ((hcS.comp continuous_real_toNNReal).add
        (hcI.comp continuous_real_toNNReal)))).sub
      (continuous_const.mul (hcI.comp continuous_real_toNNReal))
  have hz_deriv (u : ℝ) : HasDerivAt z (f u) u := by
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hf_cont.intervalIntegrable (μ := volume) 0 u)
      (hf_cont.stronglyMeasurableAtFilter (μ := volume) (𝓝 u)) hf_cont.continuousAt
    simpa only [z, zero_add] using hd.const_add (y 0)
  have hz_eq_y (u : ℝ) (hu : 0 ≤ u) : z u = y u := by
    have h1 := hSI u.toNNReal; rw [Real.coe_toNNReal u hu] at h1
    dsimp [z, f, y]; rw [Real.toNNReal_zero]; exact h1.symm
  have hexp_cancel (c A : ℝ) : Real.exp (c * (t : ℝ)) * A * Real.exp (-c * (t : ℝ)) = A := by
    rw [mul_right_comm, ← Real.exp_add, show c * (t : ℝ) + -c * (t : ℝ) = 0 by ring,
      Real.exp_zero, one_mul]
  have hz0 : z 0 = S 0 ω + I 0 ω := by rw [hz_eq_y 0 le_rfl]; dsimp [y]; simp
  have hzt : z (t : ℝ) = S t ω + I t ω := by rw [hz_eq_y (t : ℝ) t.coe_nonneg]; dsimp [y]; simp
  refine ⟨?_, ?_⟩
  · let g₂ : ℝ → ℝ := fun u ↦ Real.exp ((p.μ + p.γ) * u) * z u
    have hg₂_deriv (u : ℝ) :
        HasDerivAt g₂ (Real.exp ((p.μ + p.γ) * u) * ((p.μ + p.γ) * z u + f u)) u := by
      have he : HasDerivAt (fun v : ℝ ↦ Real.exp ((p.μ + p.γ) * v))
          (Real.exp ((p.μ + p.γ) * u) * (p.μ + p.γ)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul (p.μ + p.γ)).exp
      exact (he.mul (hz_deriv u)).congr_deriv (by ring)
    have hg₂_mono : MonotoneOn g₂ (Set.Icc (0 : ℝ) (t : ℝ)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (t : ℝ))
        (fun u _ ↦ (hg₂_deriv u).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hg₂_deriv u).hasDerivWithinAt) fun u hu ↦ ?_
      rw [hz_eq_y u (interior_Icc (a := (0 : ℝ)) (b := (t : ℝ)) ▸ hu).1.le]
      obtain ⟨hs_nn, _, _, _, hx_le⟩ := (mem_invariantSimplex_iff).mp (hsim u.toNNReal)
      rw [show (p.μ + p.γ) * y u + f u = p.μ * (1 - x u.toNNReal ω) + p.γ * S u.toNNReal ω by
        dsimp [y, f]; ring]
      exact mul_nonneg (Real.exp_pos _).le
        (add_nonneg (mul_nonneg p.hμ.le (by linarith)) (mul_nonneg p.hγ hs_nn))
    have hle := hg₂_mono ⟨le_rfl, t.coe_nonneg⟩ ⟨t.coe_nonneg, le_rfl⟩ t.coe_nonneg
    dsimp only [g₂] at hle; rw [mul_zero, Real.exp_zero, one_mul, hz0, hzt] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(p.μ + p.γ) * (t : ℝ))).le
    rwa [hexp_cancel (p.μ + p.γ)] at hmul
  · let g₁ : ℝ → ℝ := fun u ↦ Real.exp (p.μ * u) * (z u - 1)
    have hg₁_deriv (u : ℝ) :
        HasDerivAt g₁ (Real.exp (p.μ * u) * (p.μ * (z u - 1) + f u)) u := by
      have he : HasDerivAt (fun v : ℝ ↦ Real.exp (p.μ * v)) (Real.exp (p.μ * u) * p.μ) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul p.μ).exp
      exact (he.mul ((hz_deriv u).sub_const 1)).congr_deriv (by ring)
    have hg₁_anti : AntitoneOn g₁ (Set.Icc (0 : ℝ) (t : ℝ)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (t : ℝ))
        (fun u _ ↦ (hg₁_deriv u).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hg₁_deriv u).hasDerivWithinAt) fun u hu ↦ ?_
      rw [hz_eq_y u (interior_Icc (a := (0 : ℝ)) (b := (t : ℝ)) ▸ hu).1.le]
      obtain ⟨_, hi_nn, _, hx_nn, _⟩ := (mem_invariantSimplex_iff).mp (hsim u.toNNReal)
      rw [show p.μ * (y u - 1) + f u = -(p.μ * x u.toNNReal ω + p.γ * I u.toNNReal ω) by
        dsimp [y, f]; ring]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (neg_nonpos.mpr (add_nonneg (mul_nonneg p.hμ.le hx_nn) (mul_nonneg p.hγ hi_nn)))
    have hle := hg₁_anti ⟨le_rfl, t.coe_nonneg⟩ ⟨t.coe_nonneg, le_rfl⟩ t.coe_nonneg
    dsimp only [g₁] at hle; rw [mul_zero, Real.exp_zero, one_mul, hz0, hzt] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-p.μ * (t : ℝ))).le
    rw [hexp_cancel p.μ] at hmul; linarith

private def clamp01 (z : ℝ) : ℝ := max 0 (min 1 z)

private lemma clamp01_mem_Icc (z : ℝ) : clamp01 z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 z)⟩

private lemma clamp01_eq_of_mem_Icc {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) : clamp01 z = z := by
  dsimp [clamp01]; rw [min_eq_right hz.2, max_eq_right hz.1]

private lemma clamp01_eq_zero_of_nonpos {z : ℝ} (hz : z ≤ 0) : clamp01 z = 0 := by
  dsimp [clamp01]; rw [min_eq_right (hz.trans zero_le_one), max_eq_left hz]

private lemma clamp01_eq_one_of_one_le {z : ℝ} (hz : 1 ≤ z) : clamp01 z = 1 := by
  dsimp [clamp01]; rw [min_eq_left hz, max_eq_right zero_le_one]

private lemma clamp01_clamp01 (z : ℝ) : clamp01 (clamp01 z) = clamp01 z :=
  clamp01_eq_of_mem_Icc (clamp01_mem_Icc z)

private lemma abs_clamp01_sub_le (z w : ℝ) : |clamp01 z - clamp01 w| ≤ |z - w| := by
  have hmin (a b : ℝ) : min 1 a - min 1 b ≤ |a - b| := by
    have : min 1 a ≤ min (1 + |a - b|) (b + |a - b|) :=
      min_le_min (by linarith [abs_nonneg (a - b)]) (by linarith [le_abs_self (a - b)])
    rw [min_add_add_right] at this; linarith
  have hmax (a b : ℝ) : max 0 a - max 0 b ≤ |a - b| := by
    have : max 0 a ≤ max (0 + |a - b|) (b + |a - b|) :=
      max_le_max (by linarith [abs_nonneg (a - b)]) (by linarith [le_abs_self (a - b)])
    rw [max_add_add_right] at this; linarith
  have h1 : |min 1 z - min 1 w| ≤ |z - w| :=
    abs_le.mpr ⟨by linarith [hmin w z, abs_sub_comm w z], hmin z w⟩
  exact (abs_le.mpr ⟨by linarith [hmax (min 1 w) (min 1 z), abs_sub_comm (min 1 w) (min 1 z)],
    hmax (min 1 z) (min 1 w)⟩).trans h1

private def clampedDrift (p : ModelParams) : Fin 3 → (Fin 3 → ℝ) → ℝ :=
  ![fun v ↦ p.sirDriftS (clamp01 (v 0)) (clamp01 (v 1)) (clamp01 (v 2)),
    fun v ↦ p.sirDriftI (clamp01 (v 0)) (clamp01 (v 1)) (clamp01 (v 2)),
    fun v ↦ p.sirDriftX (clamp01 (v 0)) (clamp01 (v 1)) (clamp01 (v 2))]

private def clampedDiff (p : ModelParams) : Fin 3 → Fin 2 → (Fin 3 → ℝ) → ℝ :=
  ![![fun v ↦ p.sirDiffS (clamp01 (v 0)) (clamp01 (v 1)) (clamp01 (v 2)), 0],
    ![fun v ↦ p.sirDiffI (clamp01 (v 0)) (clamp01 (v 1)) (clamp01 (v 2)), 0],
    ![0, fun v ↦ p.sirDiffX (clamp01 (v 0)) (clamp01 (v 1)) (clamp01 (v 2))]]

private def sirDriver : Fin 3 → Fin 2 := ![0, 0, 1]

private lemma clampedDiff_zero (p : ModelParams) (i : Fin 3) (j : Fin 2)
    (hj : j ≠ sirDriver i) : clampedDiff p i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [clampedDiff, sirDriver]

private lemma abs_mul_sub_mul_Icc {a b a' b' : ℝ}
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (ha' : a' ∈ Set.Icc (0 : ℝ) 1) :
    |a * b - a' * b'| ≤ |a - a'| + |b - b'| := by
  rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg ha'.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb.2)
    (mul_le_of_le_one_left (abs_nonneg _) ha'.2)

private lemma abs_prod1m_sub_Icc {x x' : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx' : x' ∈ Set.Icc (0 : ℝ) 1) :
    |x * (1 - x) - x' * (1 - x')| ≤ |x - x'| := by
  rw [show x * (1 - x) - x' * (1 - x') = (x - x') * (1 - x - x') by ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (abs_le.mpr ⟨by linarith [hx.2, hx'.2], by linarith [hx.1, hx'.1]⟩)

private lemma clampedInner_bdd (p : ModelParams) (z : Fin 3 → ℝ) :
    |-p.ω + clamp01 (z 1) + p.δ * (2 * clamp01 (z 2) - 1) +
      p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * clamp01 (z 2))| ≤
      |p.ω| + 1 + |p.δ| + p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2) := by
  obtain ⟨h10, _⟩ := clamp01_mem_Icc (z 1)
  obtain ⟨h20, h21⟩ := clamp01_mem_Icc (z 2)
  have h2x : |2 * clamp01 (z 2) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsig : |p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * clamp01 (z 2)| ≤ p.σ₂ ^ 2 + p.σ₃ ^ 2 := by
    rw [abs_le]
    have := mul_le_of_le_one_right (show 0 ≤ p.σ₂ ^ 2 + p.σ₃ ^ 2 by positivity) h21
    have := mul_nonneg (show 0 ≤ p.σ₂ ^ 2 + p.σ₃ ^ 2 by positivity) h20
    constructor <;> linarith [sq_nonneg p.σ₂, sq_nonneg p.σ₃]
  have h1 : |-p.ω + clamp01 (z 1) + p.δ * (2 * clamp01 (z 2) - 1) +
      p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * clamp01 (z 2))| ≤
      |-p.ω| + |clamp01 (z 1)| + |p.δ * (2 * clamp01 (z 2) - 1)| +
        |p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * clamp01 (z 2))| := by
    linarith [abs_add_le (-p.ω + clamp01 (z 1) + p.δ * (2 * clamp01 (z 2) - 1))
        (p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * clamp01 (z 2))),
      abs_add_le (-p.ω + clamp01 (z 1)) (p.δ * (2 * clamp01 (z 2) - 1)),
      abs_add_le (-p.ω) (clamp01 (z 1))]
  rw [abs_neg, abs_of_nonneg h10, abs_mul, abs_mul, abs_of_pos p.hκ] at h1
  have := mul_le_of_le_one_right (abs_nonneg p.δ) h2x
  have := mul_le_mul_of_nonneg_left hsig p.hκ.le
  linarith

private lemma sq_add_add_le_three_mul_sq (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma clampedDriftX_lip (p : ModelParams) (v w : Fin 3 → ℝ) :
    |clampedDrift p 2 v - clampedDrift p 2 w| ≤
      p.κ * ((|p.ω| + 1 + |p.δ| + p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2)) + 1 +
        2 * |p.δ| + p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2)) *
        (|v 0 - w 0| + |v 1 - w 1| + |v 2 - w 2|) := by
  dsimp [clampedDrift]
  rw [ModelParams.sirDriftX_def, ModelParams.sirDriftX_def]
  set g : (Fin 3 → ℝ) → ℝ := fun z ↦ clamp01 (z 2) * (1 - clamp01 (z 2))
  set A : (Fin 3 → ℝ) → ℝ := fun z ↦ -p.ω + clamp01 (z 1) + p.δ * (2 * clamp01 (z 2) - 1) +
    p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * clamp01 (z 2))
  set D : ℝ := |v 0 - w 0| + |v 1 - w 1| + |v 2 - w 2|
  have hd1 : |v 1 - w 1| ≤ D := by
    dsimp [D]; linarith [abs_nonneg (v 0 - w 0), abs_nonneg (v 2 - w 2)]
  have hd2 : |v 2 - w 2| ≤ D := by
    dsimp [D]; linarith [abs_nonneg (v 0 - w 0), abs_nonneg (v 1 - w 1)]
  have hg_lip : |g v - g w| ≤ D :=
    ((abs_prod1m_sub_Icc (clamp01_mem_Icc (v 2)) (clamp01_mem_Icc (w 2))).trans
      (abs_clamp01_sub_le (v 2) (w 2))).trans hd2
  have hgw : g w ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨h0, h1⟩ := clamp01_mem_Icc (w 2)
    exact ⟨mul_nonneg h0 (sub_nonneg.mpr h1),
      (mul_le_of_le_one_left (sub_nonneg.mpr h1) h1).trans (by linarith)⟩
  have hA_lip : |A v - A w| ≤ (1 + 2 * |p.δ| + p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2)) * D := by
    rw [show A v - A w = (clamp01 (v 1) - clamp01 (w 1)) +
        (2 * p.δ - p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2)) * (clamp01 (v 2) - clamp01 (w 2)) by
      dsimp [A]; ring]
    have hc : |2 * p.δ - p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2)| ≤
        2 * |p.δ| + p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2) := by
      have h2 := abs_sub (2 * p.δ) (p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (mul_nonneg p.hκ.le (by positivity))] at h2; exact h2
    have h1 := abs_add_le (clamp01 (v 1) - clamp01 (w 1))
      ((2 * p.δ - p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2)) * (clamp01 (v 2) - clamp01 (w 2)))
    have h2 : |clamp01 (v 1) - clamp01 (w 1)| ≤ D := (abs_clamp01_sub_le (v 1) (w 1)).trans hd1
    have h3 : |(2 * p.δ - p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2)) * (clamp01 (v 2) - clamp01 (w 2))| ≤
        (2 * |p.δ| + p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2)) * D := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left ((abs_clamp01_sub_le (v 2) (w 2)).trans hd2)
        (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right hc (by positivity))
    linarith
  rw [show p.κ * clamp01 (v 2) * (1 - clamp01 (v 2)) * A v -
      p.κ * clamp01 (w 2) * (1 - clamp01 (w 2)) * A w =
      p.κ * ((g v - g w) * A v + g w * (A v - A w)) by dsimp [g]; ring,
    abs_mul, abs_of_pos p.hκ, mul_assoc p.κ]
  refine mul_le_mul_of_nonneg_left ?_ p.hκ.le
  have h1 := abs_add_le ((g v - g w) * A v) (g w * (A v - A w))
  have hA0 : 0 ≤ |p.ω| + 1 + |p.δ| + p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2) :=
    add_nonneg (by positivity) (mul_nonneg p.hκ.le (by positivity))
  have h2 : |(g v - g w) * A v| ≤ (|p.ω| + 1 + |p.δ| + p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2)) * D := by
    rw [abs_mul]; exact ((mul_le_mul_of_nonneg_left (clampedInner_bdd p v) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hg_lip hA0)).trans_eq (mul_comm _ _)
  have h3 : |g w * (A v - A w)| ≤ (1 + 2 * |p.δ| + p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2)) * D := by
    rw [abs_mul, abs_of_nonneg hgw.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hgw.2).trans hA_lip
  linarith

private lemma clamped_lipschitz (p : ModelParams) :
    ∃ L : ℝ≥0, ∀ v w : Fin 3 → ℝ,
      (∀ i : Fin 3, |clampedDrift p i v - clampedDrift p i w| ^ 2 ≤
        (L : ℝ) * ∑ k : Fin 3, (v k - w k) ^ 2) ∧
      (∀ (i : Fin 3) (j : Fin 2), |clampedDiff p i j v - clampedDiff p i j w| ^ 2 ≤
        (L : ℝ) * ∑ k : Fin 3, (v k - w k) ^ 2) := by
  have hμ := p.hμ; have hβ := p.hβ; have hγ := p.hγ; have hκ := p.hκ; have hσ₁ := p.hσ₁
  set A_max : ℝ := |p.ω| + 1 + |p.δ| + p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2)
  have hA_nn : 0 ≤ A_max := by dsimp [A_max]; positivity
  set R : ℝ := p.κ * (A_max + 1 + 2 * |p.δ| + p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2) +
    Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2))
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  set C : ℝ := 2 * p.μ + p.β + p.γ + p.σ₁ + R + 1
  have hC : 0 ≤ C := by positivity
  have hC_ge {x : ℝ} (hx : x ≤ 2 * p.μ + p.β + p.γ + p.σ₁ + R) : x ≤ C := by dsimp [C]; linarith
  refine ⟨⟨3 * C ^ 2, by positivity⟩, fun v w ↦ ?_⟩
  set D : ℝ := |v 0 - w 0| + |v 1 - w 1| + |v 2 - w 2|
  have hD_nn : 0 ≤ D := by positivity
  have hd (k : Fin 3) : |clamp01 (v k) - clamp01 (w k)| ≤ D :=
    (abs_clamp01_sub_le (v k) (w k)).trans (by
      fin_cases k <;> dsimp [D] <;>
        linarith [abs_nonneg (v 0 - w 0), abs_nonneg (v 1 - w 1), abs_nonneg (v 2 - w 2)])
  have hsi : |clamp01 (v 0) * clamp01 (v 1) - clamp01 (w 0) * clamp01 (w 1)| ≤ D :=
    ((abs_mul_sub_mul_Icc (clamp01_mem_Icc (v 1)) (clamp01_mem_Icc (w 0))).trans
      (add_le_add (abs_clamp01_sub_le (v 0) (w 0)) (abs_clamp01_sub_le (v 1) (w 1)))).trans
      (by dsimp [D]; linarith [abs_nonneg (v 2 - w 2)])
  have hxx : |clamp01 (v 2) * (1 - clamp01 (v 2)) - clamp01 (w 2) * (1 - clamp01 (w 2))| ≤ D :=
    ((abs_prod1m_sub_Icc (clamp01_mem_Icc (v 2)) (clamp01_mem_Icc (w 2))).trans
      (abs_clamp01_sub_le (v 2) (w 2))).trans
      (by dsimp [D]; linarith [abs_nonneg (v 0 - w 0), abs_nonneg (v 1 - w 1)])
  have h_l1_to_l2 {z : ℝ} (hz : |z| ≤ C * D) :
      |z| ^ 2 ≤ (3 * C ^ 2) * ∑ k : Fin 3, (v k - w k) ^ 2 := by
    have hsq : |z| ^ 2 ≤ C ^ 2 * D ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    have hcs : D ^ 2 ≤ 3 * ((v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 + (v 2 - w 2) ^ 2) := by
      dsimp [D]; rw [← sq_abs (v 0 - w 0), ← sq_abs (v 1 - w 1), ← sq_abs (v 2 - w 2)]
      exact sq_add_add_le_three_mul_sq _ _ _
    simp only [Fin.sum_univ_three]
    exact hsq.trans ((mul_le_mul_of_nonneg_left hcs (sq_nonneg C)).trans_eq (by ring))
  have h1_le {c : ℝ} (hc : 0 ≤ c) (hle : c ≤ C) {a : ℝ} (ha : a ≤ D) : c * a ≤ C * D :=
    (mul_le_mul_of_nonneg_left ha hc).trans (mul_le_mul_of_nonneg_right hle hD_nn)
  refine ⟨fun i ↦ h_l1_to_l2 ?_, fun i j ↦ h_l1_to_l2 ?_⟩
  · fin_cases i <;> dsimp [clampedDrift]
    · rw [ModelParams.sirDriftS_def, ModelParams.sirDriftS_def]
      rw [show (p.μ * (1 - clamp01 (v 2)) - p.β * clamp01 (v 0) * clamp01 (v 1) -
            p.μ * clamp01 (v 0)) -
          (p.μ * (1 - clamp01 (w 2)) - p.β * clamp01 (w 0) * clamp01 (w 1) -
            p.μ * clamp01 (w 0)) =
          (-p.μ) * (clamp01 (v 2) - clamp01 (w 2)) +
          (-p.β) * (clamp01 (v 0) * clamp01 (v 1) - clamp01 (w 0) * clamp01 (w 1)) +
          (-p.μ) * (clamp01 (v 0) - clamp01 (w 0)) by ring]
      have htri : |(-p.μ) * (clamp01 (v 2) - clamp01 (w 2)) +
          (-p.β) * (clamp01 (v 0) * clamp01 (v 1) - clamp01 (w 0) * clamp01 (w 1)) +
          (-p.μ) * (clamp01 (v 0) - clamp01 (w 0))| ≤
          p.μ * |clamp01 (v 2) - clamp01 (w 2)| +
          p.β * |clamp01 (v 0) * clamp01 (v 1) - clamp01 (w 0) * clamp01 (w 1)| +
          p.μ * |clamp01 (v 0) - clamp01 (w 0)| := by
        have h1 := abs_add_le ((-p.μ) * (clamp01 (v 2) - clamp01 (w 2)) +
            (-p.β) * (clamp01 (v 0) * clamp01 (v 1) - clamp01 (w 0) * clamp01 (w 1)))
            ((-p.μ) * (clamp01 (v 0) - clamp01 (w 0)))
        have h2 := abs_add_le ((-p.μ) * (clamp01 (v 2) - clamp01 (w 2)))
            ((-p.β) * (clamp01 (v 0) * clamp01 (v 1) - clamp01 (w 0) * clamp01 (w 1)))
        simp only [abs_mul, abs_neg, abs_of_pos p.hμ, abs_of_pos p.hβ] at h1 h2; linarith
      have hle : p.μ + p.β + p.μ ≤ C := hC_ge (by linarith [hR_nn])
      exact htri.trans (by
        have := mul_le_mul_of_nonneg_left (hd 2) p.hμ.le
        have := mul_le_mul_of_nonneg_left hsi p.hβ.le
        have := mul_le_mul_of_nonneg_left (hd 0) p.hμ.le
        have := mul_le_mul_of_nonneg_right hle hD_nn
        linarith [show (p.μ + p.β + p.μ) * D = p.μ * D + p.β * D + p.μ * D by ring])
    · rw [ModelParams.sirDriftI_def, ModelParams.sirDriftI_def]
      rw [show (p.β * clamp01 (v 0) * clamp01 (v 1) - (p.μ + p.γ) * clamp01 (v 1)) -
          (p.β * clamp01 (w 0) * clamp01 (w 1) - (p.μ + p.γ) * clamp01 (w 1)) =
          p.β * (clamp01 (v 0) * clamp01 (v 1) - clamp01 (w 0) * clamp01 (w 1)) +
          (-(p.μ + p.γ)) * (clamp01 (v 1) - clamp01 (w 1)) by ring]
      have htri := abs_add_le
        (p.β * (clamp01 (v 0) * clamp01 (v 1) - clamp01 (w 0) * clamp01 (w 1)))
        ((-(p.μ + p.γ)) * (clamp01 (v 1) - clamp01 (w 1)))
      simp only [abs_mul, abs_neg, abs_of_pos p.hβ,
        abs_of_pos (add_pos_of_pos_of_nonneg p.hμ p.hγ)] at htri
      have hle : p.β + (p.μ + p.γ) ≤ C := hC_ge (by linarith [hR_nn])
      exact htri.trans (by
        have := mul_le_mul_of_nonneg_left hsi p.hβ.le
        have := mul_le_mul_of_nonneg_left (hd 1) (add_pos_of_pos_of_nonneg p.hμ p.hγ).le
        have := mul_le_mul_of_nonneg_right hle hD_nn
        linarith [show (p.β + (p.μ + p.γ)) * D = p.β * D + (p.μ + p.γ) * D by ring])
    · have hle : p.κ * (A_max + 1 + 2 * |p.δ| + p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2)) ≤ C := hC_ge (by
        dsimp [R]; linarith [show 0 ≤ p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) by positivity])
      exact (clampedDriftX_lip p v w).trans (mul_le_mul_of_nonneg_right hle hD_nn)
  · have hle_σ₁ : p.σ₁ ≤ C := hC_ge (by linarith [hR_nn])
    fin_cases i <;> fin_cases j <;> dsimp [clampedDiff]
    · rw [ModelParams.sirDiffS_def, ModelParams.sirDiffS_def]
      rw [show (-p.σ₁ * clamp01 (v 0) * clamp01 (v 1)) - (-p.σ₁ * clamp01 (w 0) * clamp01 (w 1)) =
          (-p.σ₁) * (clamp01 (v 0) * clamp01 (v 1) - clamp01 (w 0) * clamp01 (w 1)) by ring,
        abs_mul, abs_neg, abs_of_nonneg p.hσ₁]
      exact h1_le p.hσ₁ hle_σ₁ hsi
    · simpa using mul_nonneg hC hD_nn
    · rw [ModelParams.sirDiffI_def, ModelParams.sirDiffI_def]
      rw [show (p.σ₁ * clamp01 (v 0) * clamp01 (v 1)) - (p.σ₁ * clamp01 (w 0) * clamp01 (w 1)) =
          p.σ₁ * (clamp01 (v 0) * clamp01 (v 1) - clamp01 (w 0) * clamp01 (w 1)) by ring,
        abs_mul, abs_of_nonneg p.hσ₁]
      exact h1_le p.hσ₁ hle_σ₁ hsi
    · simpa using mul_nonneg hC hD_nn
    · simpa using mul_nonneg hC hD_nn
    · simp only [Matrix.cons_val_fin_one, Matrix.cons_val_one]
      rw [ModelParams.sirDiffX_def, ModelParams.sirDiffX_def]
      rw [show p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) * clamp01 (v 2) * (1 - clamp01 (v 2)) -
          p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) * clamp01 (w 2) * (1 - clamp01 (w 2)) =
          (p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2)) *
            (clamp01 (v 2) * (1 - clamp01 (v 2)) - clamp01 (w 2) * (1 - clamp01 (w 2))) by ring,
        abs_mul, abs_of_nonneg (mul_nonneg p.hκ.le (Real.sqrt_nonneg _))]
      exact h1_le (mul_nonneg p.hκ.le (Real.sqrt_nonneg _)) (hC_ge (by
        dsimp [R]; linarith [show 0 ≤ p.κ * (A_max + 1 + 2 * |p.δ| +
          p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2)) by positivity])) hxx

private lemma clamped_bdd (p : ModelParams) :
    ∃ M : ℝ≥0, ∀ v : Fin 3 → ℝ,
      (∀ i : Fin 3, |clampedDrift p i v| ≤ M) ∧
      (∀ (i : Fin 3) (j : Fin 2), |clampedDiff p i j v| ≤ M) := by
  obtain ⟨L, hL⟩ := clamped_lipschitz p
  let M₀ : ℝ := p.μ + 1
  let B : ℝ := Real.sqrt (2 * (L : ℝ) * 3 + 2 * M₀ ^ 2)
  have h0_bdd (i : Fin 3) (j : Fin 2) :
      |clampedDrift p i 0| ≤ M₀ ∧ |clampedDiff p i j 0| ≤ M₀ := by
    have hc0 : clamp01 0 = 0 := clamp01_eq_zero_of_nonpos le_rfl
    have hμ0 : 0 ≤ p.μ + 1 := by linarith [p.hμ]
    refine ⟨?_, ?_⟩
    · fin_cases i <;> simp [M₀, clampedDrift, ModelParams.sirDriftS_def, ModelParams.sirDriftI_def,
        ModelParams.sirDriftX_def, hc0, abs_of_pos p.hμ, hμ0]
    · fin_cases i <;> fin_cases j <;> simp [M₀, clampedDiff, ModelParams.sirDiffS_def,
        ModelParams.sirDiffI_def, ModelParams.sirDiffX_def, hc0, hμ0]
  have hsq_le {z z₀ : ℝ} (h1 : |z - z₀| ^ 2 ≤ (L : ℝ) * 3) (h2 : |z₀| ≤ M₀) : |z| ≤ B := by
    rw [← Real.sqrt_sq (abs_nonneg z)]; refine Real.sqrt_le_sqrt ?_
    have htri : |z| ≤ |z - z₀| + |z₀| := by simpa using abs_sub_le z z₀ 0
    have hz : |z| ^ 2 ≤ 2 * |z - z₀| ^ 2 + 2 * |z₀| ^ 2 := by
      nlinarith [htri, sq_nonneg (|z - z₀| - |z₀|),
        abs_nonneg z, abs_nonneg z₀, abs_nonneg (z - z₀)]
    have hz0 : |z₀| ^ 2 ≤ M₀ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith
  refine ⟨⟨B, Real.sqrt_nonneg _⟩, fun v ↦ ?_⟩
  let w : Fin 3 → ℝ := fun k ↦ clamp01 (v k)
  have hw_sum : ∑ k : Fin 3, (w k - 0) ^ 2 ≤ 3 := by
    simp only [Fin.sum_univ_three, sub_zero]
    have h0 := clamp01_mem_Icc (v 0); have h1 := clamp01_mem_Icc (v 1)
    have h2 := clamp01_mem_Icc (v 2); nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [show clampedDrift p i v = clampedDrift p i w by
      fin_cases i <;> simp [w, clampedDrift, clamp01_clamp01]]
    exact hsq_le (((hL w 0).1 i).trans (mul_le_mul_of_nonneg_left hw_sum L.coe_nonneg))
      (h0_bdd i 0).1
  · rw [show clampedDiff p i j v = clampedDiff p i j w by
      fin_cases i <;> fin_cases j <;> simp [w, clampedDiff, clamp01_clamp01]]
    exact hsq_le (((hL w 0).2 i j).trans (mul_le_mul_of_nonneg_left hw_sum L.coe_nonneg))
      (h0_bdd i j).2

private lemma isStronglyPredictable_sirCoeffs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (p : ModelParams) {A B C : ℝ≥0 → Ω → ℝ}
    (hA : IsStronglyPredictable ℱ A) (hB : IsStronglyPredictable ℱ B)
    (hC : IsStronglyPredictable ℱ C) :
    IsStronglyPredictable ℱ (fun t ω ↦ p.sirDriftS (A t ω) (B t ω) (C t ω)) ∧
    IsStronglyPredictable ℱ (fun t ω ↦ p.sirDiffS (A t ω) (B t ω) (C t ω)) ∧
    IsStronglyPredictable ℱ (fun t ω ↦ p.sirDriftI (A t ω) (B t ω) (C t ω)) ∧
    IsStronglyPredictable ℱ (fun t ω ↦ p.sirDiffI (A t ω) (B t ω) (C t ω)) ∧
    IsStronglyPredictable ℱ (fun t ω ↦ p.sirDriftX (A t ω) (B t ω) (C t ω)) ∧
    IsStronglyPredictable ℱ (fun t ω ↦ p.sirDiffX (A t ω) (B t ω) (C t ω)) := by
  have hconst (c : ℝ) : IsStronglyPredictable ℱ (fun _ _ ↦ c) := stronglyMeasurable_const
  have hadd {X Y : ℝ≥0 → Ω → ℝ} (hX : IsStronglyPredictable ℱ X) (hY : IsStronglyPredictable ℱ Y) :
      IsStronglyPredictable ℱ (fun t ω ↦ X t ω + Y t ω) := hX.add hY
  have hsub {X Y : ℝ≥0 → Ω → ℝ} (hX : IsStronglyPredictable ℱ X) (hY : IsStronglyPredictable ℱ Y) :
      IsStronglyPredictable ℱ (fun t ω ↦ X t ω - Y t ω) := hX.sub hY
  have hmul {X Y : ℝ≥0 → Ω → ℝ} (hX : IsStronglyPredictable ℱ X) (hY : IsStronglyPredictable ℱ Y) :
      IsStronglyPredictable ℱ (fun t ω ↦ X t ω * Y t ω) := hX.mul hY
  have hcmul (c : ℝ) {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyPredictable ℱ X) :
      IsStronglyPredictable ℱ (fun t ω ↦ c * X t ω) := hmul (hconst c) hX
  have hcmul₂ (c : ℝ) {X Y : ℝ≥0 → Ω → ℝ} (hX : IsStronglyPredictable ℱ X)
      (hY : IsStronglyPredictable ℱ Y) :
      IsStronglyPredictable ℱ (fun t ω ↦ c * X t ω * Y t ω) := hmul (hcmul c hX) hY
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ModelParams.sirDriftS_def]
    exact hsub (hsub (hcmul p.μ (hsub (hconst 1) hC)) (hcmul₂ p.β hA hB)) (hcmul p.μ hA)
  · simp only [ModelParams.sirDiffS_def]; exact hcmul₂ (-p.σ₁) hA hB
  · simp only [ModelParams.sirDriftI_def]; exact hsub (hcmul₂ p.β hA hB) (hcmul (p.μ + p.γ) hB)
  · simp only [ModelParams.sirDiffI_def]; exact hcmul₂ p.σ₁ hA hB
  · simp only [ModelParams.sirDriftX_def]
    exact hmul (hcmul₂ p.κ hC (hsub (hconst 1) hC)) (hadd (hadd (hadd (hconst (-p.ω)) hB)
      (hcmul p.δ (hsub (hcmul 2 hC) (hconst 1))))
      (hcmul p.κ (hsub (hconst (p.σ₃ ^ 2)) (hcmul (p.σ₂ ^ 2 + p.σ₃ ^ 2) hC))))
  · simp only [ModelParams.sirDiffX_def]
    exact hcmul₂ (p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2)) hC (hsub (hconst 1) hC)

private lemma ae_clamp01_eq_of_simplex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {S I x : ℝ≥0 → Ω → ℝ}
    (hsim : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, x t ω) ∈ invariantSimplex) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      clamp01 (S t ω) = S t ω ∧ clamp01 (I t ω) = I t ω ∧ clamp01 (x t ω) = x t ω := by
  refine hsim.mono fun ω hω t ↦ ?_
  obtain ⟨hs0, hi0, hsi1, hx0, hx1⟩ := (mem_invariantSimplex_iff).mp (hω t)
  exact ⟨clamp01_eq_of_mem_Icc ⟨hs0, by linarith⟩,
    clamp01_eq_of_mem_Icc ⟨hi0, by linarith⟩, clamp01_eq_of_mem_Icc ⟨hx0, hx1⟩⟩

private lemma isItoProcess_sir_of_clamped {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hS : IsItoProcess ℱ W₁ P S
      (fun t ω ↦ p.sirDriftS (clamp01 (S t ω)) (clamp01 (I t ω)) (clamp01 (x t ω)))
      (fun t ω ↦ p.sirDiffS (clamp01 (S t ω)) (clamp01 (I t ω)) (clamp01 (x t ω))))
    (hI : IsItoProcess ℱ W₁ P I
      (fun t ω ↦ p.sirDriftI (clamp01 (S t ω)) (clamp01 (I t ω)) (clamp01 (x t ω)))
      (fun t ω ↦ p.sirDiffI (clamp01 (S t ω)) (clamp01 (I t ω)) (clamp01 (x t ω))))
    (hx : IsItoProcess ℱ W₂ P x
      (fun t ω ↦ p.sirDriftX (clamp01 (S t ω)) (clamp01 (I t ω)) (clamp01 (x t ω)))
      (fun t ω ↦ p.sirDiffX (clamp01 (S t ω)) (clamp01 (I t ω)) (clamp01 (x t ω))))
    (hsim : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, x t ω) ∈ invariantSimplex) :
    IsItoProcess ℱ W₁ P S
      (fun t ω ↦ p.sirDriftS (S t ω) (I t ω) (x t ω))
      (fun t ω ↦ p.sirDiffS (S t ω) (I t ω) (x t ω)) ∧
    IsItoProcess ℱ W₁ P I
      (fun t ω ↦ p.sirDriftI (S t ω) (I t ω) (x t ω))
      (fun t ω ↦ p.sirDiffI (S t ω) (I t ω) (x t ω)) ∧
    IsItoProcess ℱ W₂ P x
      (fun t ω ↦ p.sirDriftX (S t ω) (I t ω) (x t ω))
      (fun t ω ↦ p.sirDiffX (S t ω) (I t ω) (x t ω)) := by
  have hrew := ae_clamp01_eq_of_simplex hsim
  have hcongr (g : ℝ → ℝ → ℝ → ℝ) :
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        g (clamp01 (S t ω)) (clamp01 (I t ω)) (clamp01 (x t ω)) = g (S t ω) (I t ω) (x t ω) :=
    hrew.mono fun ω hω t ↦ by rw [(hω t).1, (hω t).2.1, (hω t).2.2]
  obtain ⟨hm1, hm2, hm3, hm4, hm5, hm6⟩ := isStronglyPredictable_sirCoeffs p
    hS.isStronglyPredictable_X hI.isStronglyPredictable_X hx.isStronglyPredictable_X
  exact ⟨IsItoProcess.congr_coeffs hS hm1 (hcongr _) hm2 (hcongr _),
    IsItoProcess.congr_coeffs hI hm3 (hcongr _) hm4 (hcongr _),
    IsItoProcess.congr_coeffs hx hm5 (hcongr _) hm6 (hcongr _)⟩

private lemma isMultiBrownianItoProcess_of_isCoupledSIRSolution {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x) :
    let W : Fin 2 → ℝ≥0 → Ω → ℝ := ![W₁, W₂]
    let X : Fin 3 → ℝ≥0 → Ω → ℝ := ![S, I, x]
    IsMultiBrownianItoProcess ℱ W P X
      (fun i t ω ↦ clampedDrift p i (fun k ↦ X k t ω))
      (fun i j t ω ↦ clampedDiff p i j (fun k ↦ X k t ω)) := by
  intro W X
  have hrew := ae_clamp01_eq_of_simplex hsol.ae_in_simplex
  have hcont_c : Continuous clamp01 := continuous_const.max (continuous_const.min continuous_id)
  have hclamp {Y : ℝ≥0 → Ω → ℝ} (hY : IsStronglyPredictable ℱ Y) :
      IsStronglyPredictable ℱ (fun t ω ↦ clamp01 (Y t ω)) := hcont_c.comp_stronglyMeasurable hY
  obtain ⟨hm1, hm2, hm3, hm4, hm5, hm6⟩ := isStronglyPredictable_sirCoeffs p
    (hclamp hsol.hS_ito.isStronglyPredictable_X)
    (hclamp hsol.hI_ito.isStronglyPredictable_X)
    (hclamp hsol.hx_ito.isStronglyPredictable_X)
  refine IsMultiBrownianItoProcess.of_unique_driver
    (fun j ↦ by fin_cases j <;> simp [W, hsol.hW₁, hsol.hW₂])
    (fun j ↦ by fin_cases j <;> simp [W, hsol.hW₁_cont, hsol.hW₂_cont])
    sirDriver ?_ (fun i j hj ↦ by ext t ω; simp [clampedDiff_zero p i j hj])
  intro i; fin_cases i
  · exact IsItoProcess.congr_coeffs hsol.hS_ito hm1
      (hrew.mono fun ω hω t ↦ by simp [X, clampedDrift, (hω t).1, (hω t).2.1, (hω t).2.2]) hm2
      (hrew.mono fun ω hω t ↦ by simp [X, clampedDiff, sirDriver, (hω t).1, (hω t).2.1, (hω t).2.2])
  · exact IsItoProcess.congr_coeffs hsol.hI_ito hm3
      (hrew.mono fun ω hω t ↦ by simp [X, clampedDrift, (hω t).1, (hω t).2.1, (hω t).2.2]) hm4
      (hrew.mono fun ω hω t ↦ by simp [X, clampedDiff, sirDriver, (hω t).1, (hω t).2.1, (hω t).2.2])
  · exact IsItoProcess.congr_coeffs hsol.hx_ito hm5
      (hrew.mono fun ω hω t ↦ by simp [X, clampedDrift, (hω t).1, (hω t).2.1, (hω t).2.2]) hm6
      (hrew.mono fun ω hω t ↦ by simp [X, clampedDiff, sirDriver, (hω t).1, (hω t).2.1, (hω t).2.2])

/-- **Pathwise uniqueness for `\eqref{SIR}` on `invariantSimplex` (Appendix Lemma `\ref{invar}`,
`main_2.tex:1047-1050`)**: any two `IsCoupledSIRSolution` triples `(S, I, x)` and `(S', I', x')`
sharing the same filtered Brownian drivers `(W₁, W₂)` and agreeing `P`-almost surely at `t = 0`
are `P`-indistinguishable. -/
theorem pathwise_uniqueness_coupledSIRSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x S' I' x' : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hsol' : IsCoupledSIRSolution ℱ P W₁ W₂ p S' I' x')
    (hinit : ∀ᵐ ω ∂P, S 0 ω = S' 0 ω ∧ I 0 ω = I' 0 ω ∧ x 0 ω = x' 0 ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, S t ω = S' t ω ∧ I t ω = I' t ω ∧ x t ω = x' t ω := by
  have : IsProbabilityMeasure P := (hsol.hW₁.hasLaw_eval 0).isProbabilityMeasure
  let W : Fin 2 → ℝ≥0 → Ω → ℝ := ![W₁, W₂]
  let box : Set (Fin 3 → ℝ) := {v | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1}
  have hmem_box {A B C : ℝ≥0 → Ω → ℝ}
      (hsim : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (A t ω, B t ω, C t ω) ∈ invariantSimplex) :
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (fun i : Fin 3 ↦ (![A, B, C] : Fin 3 → ℝ≥0 → Ω → ℝ) i t ω) ∈ box := by
    refine hsim.mono fun ω hω t i ↦ ?_
    obtain ⟨hs0, hi0, hsi1, hx0, hx1⟩ := (mem_invariantSimplex_iff).mp (hω t)
    fin_cases i <;> simp <;> constructor <;> linarith
  obtain ⟨L, hL⟩ := clamped_lipschitz p
  have huniq := ProbabilityTheory.pathwise_uniqueness_of_lipschitzOn
    (ℱ := ℱ) (W := W) (P := P) (b := clampedDrift p) (σ := clampedDiff p)
    sirDriver (clampedDiff_zero p) (S := box)
    ⟨1, fun v hv i ↦ abs_le.mpr
      ⟨by simp only [NNReal.coe_one]; linarith [(hv i).1],
       by simp only [NNReal.coe_one]; exact (hv i).2⟩⟩
    ⟨L, fun v _ w _ ↦ hL v w⟩
    (isMultiBrownianItoProcess_of_isCoupledSIRSolution hsol)
    (isMultiBrownianItoProcess_of_isCoupledSIRSolution hsol')
    (hinit.mono fun ω ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> simp [h0, h1, h2])
    (by filter_upwards [hmem_box hsol.ae_in_simplex, hmem_box hsol'.ae_in_simplex] with ω h1 h2 t
        exact ⟨h1 t, h2 t⟩)
  exact huniq.mono fun ω hω t ↦ ⟨hω t 0, hω t 1, hω t 2⟩

private def negCubeBarrier (z : ℝ) : ℝ := if z ≤ 0 then (-z) ^ 3 else 0
private def negCubeBarrierDeriv (z : ℝ) : ℝ := if z ≤ 0 then -3 * z ^ 2 else 0
private def negCubeBarrierDeriv2 (z : ℝ) : ℝ := if z ≤ 0 then -6 * z else 0

private lemma continuous_negCubeBarrierDeriv2 : Continuous negCubeBarrierDeriv2 :=
  continuous_if_le continuous_id continuous_const (by fun_prop) continuousOn_const
    fun _ h ↦ by simp [h]

private lemma hasDerivAt_zero_of_abs_le_sq {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (C : ℝ) (hC : 0 < C) (hbdd : ∀ w : ℝ, |w| ≤ 1 → |f w| ≤ C * w ^ 2) : HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  refine fun ε hε ↦ ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC), fun w hw0 hw ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hw
  rw [zero_add, Real.dist_eq, sub_zero, hf0, sub_zero, smul_eq_mul, abs_mul, abs_inv]
  have hw1 : |w| ≤ 1 := (lt_of_lt_of_le hw (min_le_left _ _)).le
  have h1 : |w|⁻¹ * |f w| ≤ C * |w| := by
    calc |w|⁻¹ * |f w| ≤ |w|⁻¹ * (C * (|w| * |w|)) :=
          mul_le_mul_of_nonneg_left ((hbdd w hw1).trans_eq (by rw [← sq_abs, sq])) (by positivity)
      _ = C * (|w|⁻¹ * |w| * |w|) := by ring
      _ = C * |w| := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr hw0), one_mul]
  linarith [(lt_div_iff₀ hC).mp (lt_of_lt_of_le hw (min_le_right _ _))]

private lemma hasDerivAt_negCubeBarrierDeriv (z : ℝ) :
    HasDerivAt negCubeBarrierDeriv (negCubeBarrierDeriv2 z) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hd : HasDerivAt (fun w : ℝ ↦ -3 * w ^ 2) (-6 * z) z :=
      (((hasDerivAt_id z).pow 2).const_mul (-3 : ℝ)).congr_deriv (by
        simp only [id_eq]; ring)
    simpa [negCubeBarrierDeriv2, hz.le] using hd.congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds hz) fun w hw ↦ by
        simp [negCubeBarrierDeriv, le_of_lt hw])
  · simpa [negCubeBarrierDeriv2] using hasDerivAt_zero_of_abs_le_sq (by simp [negCubeBarrierDeriv])
      3 (by norm_num) fun w _ ↦ by
        dsimp only [negCubeBarrierDeriv]; split_ifs
        · rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_pow, sq_abs]
        · rw [abs_zero]; positivity
  · simpa [negCubeBarrierDeriv2, not_le.mpr hz] using
      (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioi_mem_nhds hz) fun w hw ↦ by
          simp [negCubeBarrierDeriv, not_le.mpr hw])

private lemma hasDerivAt_negCubeBarrier (z : ℝ) :
    HasDerivAt negCubeBarrier (negCubeBarrierDeriv z) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hd : HasDerivAt (fun w : ℝ ↦ (-w) ^ 3) (-3 * z ^ 2) z :=
      (((hasDerivAt_id z).neg).pow 3).congr_deriv (by
        simp only [Pi.neg_apply, id_eq]; norm_num)
    simpa [negCubeBarrierDeriv, hz.le] using hd.congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds hz) fun w hw ↦ by simp [negCubeBarrier, le_of_lt hw])
  · simpa [negCubeBarrierDeriv] using hasDerivAt_zero_of_abs_le_sq (by simp [negCubeBarrier])
      1 zero_lt_one fun w hw1 ↦ by
        dsimp only [negCubeBarrier]; split_ifs
        · rw [one_mul, abs_pow, abs_neg, show |w| ^ 3 = |w| * w ^ 2 by rw [← sq_abs]; ring]
          exact mul_le_of_le_one_left (sq_nonneg w) hw1
        · rw [abs_zero]; positivity
  · simpa [negCubeBarrierDeriv, not_le.mpr hz] using
      (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioi_mem_nhds hz) fun w hw ↦ by
          simp [negCubeBarrier, not_le.mpr hw])

private lemma contDiff_negCubeBarrier : ContDiff ℝ 2 negCubeBarrier := by
  have hd1 : deriv negCubeBarrier = negCubeBarrierDeriv :=
    funext fun z ↦ (hasDerivAt_negCubeBarrier z).deriv
  have hd2 : deriv negCubeBarrierDeriv = negCubeBarrierDeriv2 :=
    funext fun z ↦ (hasDerivAt_negCubeBarrierDeriv z).deriv
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_negCubeBarrier z).differentiableAt, by simp, ?_⟩
  rw [hd1, show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
  exact ⟨fun z ↦ (hasDerivAt_negCubeBarrierDeriv z).differentiableAt, by simp,
    by rw [hd2, contDiff_zero]; exact continuous_negCubeBarrierDeriv2⟩

private lemma nonneg_of_negCubeBarrier_le_zero {z : ℝ} (hz : negCubeBarrier z ≤ 0) : 0 ≤ z := by
  by_contra hlt; push Not at hlt
  have hpos : 0 < (-z) ^ 3 := pow_pos (neg_pos.mpr hlt) 3
  simp only [negCubeBarrier, hlt.le, ↓reduceIte] at hz; linarith

private lemma negCubeBarrier_eq_zero_of_nonneg {z : ℝ} (hz : 0 ≤ z) : negCubeBarrier z = 0 := by
  rcases eq_or_lt_of_le hz with rfl | hpos
  · simp [negCubeBarrier]
  · simp [negCubeBarrier, not_le.mpr hpos]

private lemma ae_nonneg_of_ito_barrier {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {Z μZ σZ : ℝ≥0 → Ω → ℝ}
    (hZ : IsItoProcess ℱ W P Z μZ σZ) (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z 0 ω)
    (hbarrier : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, Z s ω ≤ 0 → 0 ≤ μZ s ω ∧ σZ s ω = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ Z t ω := by
  have hd1 : deriv negCubeBarrier = negCubeBarrierDeriv :=
    funext fun z ↦ (hasDerivAt_negCubeBarrier z).deriv
  have hd2 : deriv negCubeBarrierDeriv = negCubeBarrierDeriv2 :=
    funext fun z ↦ (hasDerivAt_negCubeBarrierDeriv z).deriv
  have hcomp := hZ.comp_contDiff contDiff_negCubeBarrier
  have hσ_ae : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, deriv negCubeBarrier (Z s ω) * σZ s ω = 0 := by
    refine hbarrier.mono fun ω hb s ↦ ?_; rw [hd1]
    by_cases hs : Z s ω ≤ 0
    · rw [(hb s hs).2, mul_zero]
    · simp [negCubeBarrierDeriv, hs]
  have hzero_pred : IsStronglyPredictable ℱ (0 : ℝ≥0 → Ω → ℝ) := stronglyMeasurable_const
  have hloc0 := hZ.isFilteredPreBrownian.localItoIntegral_congr_indist hZ.ae_continuous_W
    hcomp.locallyBrownianIntegrable_diff hzero_pred
    fun _ ↦ hσ_ae.mono fun _ hω ↦ .of_forall fun s ↦ hω s
  filter_upwards [hcomp.eq_indist, hloc0, hZ.isFilteredPreBrownian.localItoIntegral_zero_indist
    hZ.ae_continuous_W, hZ0, hbarrier] with ω hc hl hz h0 hb t
  have hct := hc t
  rw [hl t, hz t, Pi.zero_apply, Pi.zero_apply, add_zero,
    negCubeBarrier_eq_zero_of_nonneg h0, zero_add] at hct
  have hint_le : ∫ s in Ioc 0 t,
      (deriv negCubeBarrier (Z s ω) * μZ s ω +
        (1 / 2) * deriv (deriv negCubeBarrier) (Z s ω) * (σZ s ω) ^ 2) ∂nnvolume ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioc fun s _ ↦ ?_; rw [hd1, hd2]
    by_cases hs : Z s ω ≤ 0
    · obtain ⟨hμ_nn, hσ_eq⟩ := hb s hs
      rw [hσ_eq, sq, mul_zero, mul_zero, add_zero]
      have hd_np : negCubeBarrierDeriv (Z s ω) ≤ 0 := by
        simp only [negCubeBarrierDeriv, hs, ↓reduceIte]; nlinarith [sq_nonneg (Z s ω)]
      exact mul_nonpos_of_nonpos_of_nonneg hd_np hμ_nn
    · simp [negCubeBarrierDeriv, negCubeBarrierDeriv2, hs]
  exact nonneg_of_negCubeBarrier_le_zero (hct.le.trans hint_le)

private lemma IsItoProcess.sub_process {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X₁ μ₁ σ₁ X₂ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoProcess ℱ W P X₁ μ₁ σ₁) (h₂ : IsItoProcess ℱ W P X₂ μ₂ σ₂) :
    IsItoProcess ℱ W P (X₁ - X₂) (μ₁ - μ₂) (σ₁ - σ₂) := by
  have hW := h₁.isFilteredPreBrownian
  refine ⟨hW, h₁.ae_continuous_W, h₁.isStronglyPredictable_X.sub h₂.isStronglyPredictable_X,
    h₁.ae_continuous_X.and h₂.ae_continuous_X |>.mono fun _ h ↦ h.1.sub h.2,
    h₁.stronglyPredictable_drift.sub h₂.stronglyPredictable_drift,
    h₁.ae_integrableOn_drift.and h₂.ae_integrableOn_drift |>.mono fun _ h T ↦ (h.1 T).sub (h.2 T),
    ⟨h₁.locallyBrownianIntegrable_diff.isStronglyPredictable.sub
      h₂.locallyBrownianIntegrable_diff.isStronglyPredictable, by
      filter_upwards [h₁.locallyBrownianIntegrable_diff.ae_memLp,
        h₂.locallyBrownianIntegrable_diff.ae_memLp] with ω m1 m2 T; exact (m1 T).sub (m2 T)⟩, ?_⟩
  filter_upwards [h₁.eq_indist, h₂.eq_indist, h₁.ae_integrableOn_drift, h₂.ae_integrableOn_drift,
    hW.localItoIntegral_sub_indist h₁.ae_continuous_W h₁.locallyBrownianIntegrable_diff
      h₂.locallyBrownianIntegrable_diff] with ω e1 e2 i1 i2 hsub t
  simp only [Pi.sub_apply] at e1 e2 hsub ⊢
  rw [e1 t, e2 t, integral_sub (i1 t) (i2 t), hsub t]; ring

/-- **Global strong existence, positive invariance, and uniqueness on `invariantSimplex`
(Appendix Lemma `\ref{invar}`, `main_2.tex:1047-1050`)**:
given continuous filtered Brownian motions `W₁, W₂` on `(Ω, ℱ, P)` and an `ℱ 0`-strongly
measurable initial state `(S₀, I₀, x₀)` taking values in `invariantSimplex`, there exists a
`P`-indistinguishability-unique strong solution `(S, I, x)` satisfying `IsCoupledSIRSolution`
with `(S 0, I 0, x 0) = (S₀, I₀, x₀)` almost surely. -/
theorem exists_unique_coupledSIRSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsFilteredPreBrownianReal ℱ W₁ P) (hW₂ : IsFilteredPreBrownianReal ℱ W₂ P)
    (hW₁_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W₁ t ω))
    (hW₂_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W₂ t ω))
    (p : ModelParams) (S₀ I₀ x₀ : Ω → ℝ)
    (hS₀_meas : StronglyMeasurable[ℱ 0] S₀)
    (hI₀_meas : StronglyMeasurable[ℱ 0] I₀)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀)
    (hinit_mem : ∀ ω, (S₀ ω, I₀ ω, x₀ ω) ∈ invariantSimplex) :
    ∃ (S I x : ℝ≥0 → Ω → ℝ),
      IsCoupledSIRSolution ℱ P W₁ W₂ p S I x ∧
      (∀ᵐ ω ∂P, S 0 ω = S₀ ω ∧ I 0 ω = I₀ ω ∧ x 0 ω = x₀ ω) ∧
      ∀ (S' I' x' : ℝ≥0 → Ω → ℝ),
        IsCoupledSIRSolution ℱ P W₁ W₂ p S' I' x' →
        (∀ᵐ ω ∂P, S' 0 ω = S₀ ω ∧ I' 0 ω = I₀ ω ∧ x' 0 ω = x₀ ω) →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, S t ω = S' t ω ∧ I t ω = I' t ω ∧ x t ω = x' t ω := by
  let W : Fin 2 → ℝ≥0 → Ω → ℝ := ![W₁, W₂]; let X₀ : Fin 3 → Ω → ℝ := ![S₀, I₀, x₀]
  have hX₀_meas : ∀ i : Fin 3, StronglyMeasurable[ℱ 0] (X₀ i) := fun i ↦ by
    fin_cases i <;> simp [X₀, hS₀_meas, hI₀_meas, hx₀_meas]
  have hX₀_lp : ∀ i : Fin 3, MemLp (X₀ i) 2 P := fun i ↦ by
    refine (memLp_const (1 : ℝ)).mono ((hX₀_meas i).mono (ℱ.le 0)).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    obtain ⟨hs0, hi0, hsi1, hx0, hx1⟩ := (mem_invariantSimplex_iff).mp (hinit_mem ω)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one]
    fin_cases i <;> simp [X₀, abs_le] <;> constructor <;> linarith
  obtain ⟨X, hX_multi, hX_init⟩ := ProbabilityTheory.exists_strong_solution_of_lipschitz
    (ℱ := ℱ) (W := W) (P := P) (b := clampedDrift p) (σ := clampedDiff p)
    sirDriver (clampedDiff_zero p) (clamped_bdd p) (clamped_lipschitz p)
    (fun j ↦ by fin_cases j <;> simp [W, hW₁, hW₂])
    (fun j ↦ by fin_cases j <;> simp [W, hW₁_cont, hW₂_cont]) X₀ hX₀_meas hX₀_lp
  let S : ℝ≥0 → Ω → ℝ := X 0; let I : ℝ≥0 → Ω → ℝ := X 1; let x : ℝ≥0 → Ω → ℝ := X 2
  have hS_ito_c : IsItoProcess ℱ W₁ P S
      (fun t ω ↦ p.sirDriftS (clamp01 (S t ω)) (clamp01 (I t ω)) (clamp01 (x t ω)))
      (fun t ω ↦ p.sirDiffS (clamp01 (S t ω)) (clamp01 (I t ω)) (clamp01 (x t ω))) := by
    simpa [W, S, I, x, clampedDrift, clampedDiff, sirDriver] using
      hX_multi.isItoProcess_of_unique_driver 0 0 (fun j hj ↦ by
        ext t ω; simp [clampedDiff_zero p 0 j hj])
  have hI_ito_c : IsItoProcess ℱ W₁ P I
      (fun t ω ↦ p.sirDriftI (clamp01 (S t ω)) (clamp01 (I t ω)) (clamp01 (x t ω)))
      (fun t ω ↦ p.sirDiffI (clamp01 (S t ω)) (clamp01 (I t ω)) (clamp01 (x t ω))) := by
    simpa [W, S, I, x, clampedDrift, clampedDiff, sirDriver] using
      hX_multi.isItoProcess_of_unique_driver 1 0 (fun j hj ↦ by
        ext t ω; simp [clampedDiff_zero p 1 j hj])
  have hx_ito_c : IsItoProcess ℱ W₂ P x
      (fun t ω ↦ p.sirDriftX (clamp01 (S t ω)) (clamp01 (I t ω)) (clamp01 (x t ω)))
      (fun t ω ↦ p.sirDiffX (clamp01 (S t ω)) (clamp01 (I t ω)) (clamp01 (x t ω))) := by
    simpa [W, S, I, x, clampedDrift, clampedDiff, sirDriver] using
      hX_multi.isItoProcess_of_unique_driver 2 1 (fun j hj ↦ by
        ext t ω; simp [clampedDiff_zero p 2 j hj])
  have hx_nn : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ x t ω := ae_nonneg_of_ito_barrier hx_ito_c
    (hX_init.mono fun ω h0 ↦ by
      rw [show x 0 ω = x₀ ω from h0 2]; exact ((mem_invariantSimplex_iff).mp (hinit_mem ω)).2.2.2.1)
    (.of_forall fun ω s hs ↦ by
      simp [ModelParams.sirDriftX_def, ModelParams.sirDiffX_def, clamp01_eq_zero_of_nonpos hs])
  have hx_le1 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, x t ω ≤ 1 := by
    have h1x_nn := ae_nonneg_of_ito_barrier
      (IsItoProcess.sub_process
        (IsItoProcess.const hW₂ hW₂_cont (stronglyMeasurable_const (b := (1 : ℝ)))) hx_ito_c)
      (hX_init.mono fun ω h0 ↦ by
        have hx0 : x 0 ω = x₀ ω := h0 2
        simp only [Pi.sub_apply]
        linarith [((mem_invariantSimplex_iff).mp (hinit_mem ω)).2.2.2.2])
      (.of_forall fun ω s hs ↦ by
        simp only [Pi.sub_apply, Pi.zero_apply, zero_sub] at hs ⊢
        have hx1 : clamp01 (x s ω) = 1 := clamp01_eq_one_of_one_le (by linarith)
        simp [ModelParams.sirDriftX_def, ModelParams.sirDiffX_def, hx1])
    exact h1x_nn.mono fun ω hω t ↦ by have := hω t; simp only [Pi.sub_apply] at this; linarith
  have hI_nn : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ I t ω := ae_nonneg_of_ito_barrier hI_ito_c
    (hX_init.mono fun ω h0 ↦ by
      rw [show I 0 ω = I₀ ω from h0 1]; exact ((mem_invariantSimplex_iff).mp (hinit_mem ω)).2.1)
    (.of_forall fun ω s hs ↦ by
      simp [ModelParams.sirDriftI_def, ModelParams.sirDiffI_def, clamp01_eq_zero_of_nonpos hs])
  have hS_nn : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ S t ω := ae_nonneg_of_ito_barrier hS_ito_c
    (hX_init.mono fun ω h0 ↦ by
      rw [show S 0 ω = S₀ ω from h0 0]; exact ((mem_invariantSimplex_iff).mp (hinit_mem ω)).1)
    (.of_forall fun ω s hs ↦ by
      simp only [ModelParams.sirDriftS_def, ModelParams.sirDiffS_def,
        clamp01_eq_zero_of_nonpos hs, mul_zero, zero_mul, sub_zero, and_true]
      exact mul_nonneg p.hμ.le (by linarith [(clamp01_mem_Icc (x s ω)).2]))
  have hSI_le1 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, S t ω + I t ω ≤ 1 := by
    have hU_nn := ae_nonneg_of_ito_barrier
      (IsItoProcess.sub_process
        (IsItoProcess.const hW₁ hW₁_cont (stronglyMeasurable_const (b := (1 : ℝ))))
        (hS_ito_c.add hI_ito_c))
      (hX_init.mono fun ω h0 ↦ by
        have hs0 : S 0 ω = S₀ ω := h0 0; have hi0 : I 0 ω = I₀ ω := h0 1
        simp only [Pi.sub_apply, Pi.add_apply]
        linarith [((mem_invariantSimplex_iff).mp (hinit_mem ω)).2.2.1])
      (by
        filter_upwards [hS_nn, hI_nn] with ω hSω hIω s hs
        simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, zero_sub] at hs ⊢
        have hsum_ge1 : 1 ≤ clamp01 (S s ω) + clamp01 (I s ω) := by
          rcases le_total 1 (S s ω) with hS1 | hS1
          · rw [clamp01_eq_one_of_one_le hS1]; linarith [(clamp01_mem_Icc (I s ω)).1]
          · rw [clamp01_eq_of_mem_Icc ⟨hSω s, hS1⟩, show clamp01 (I s ω) = min 1 (I s ω) by
              dsimp [clamp01]; exact max_eq_right (le_min zero_le_one (hIω s))]
            have := le_min (by linarith [hSω s] : 1 - S s ω ≤ 1) (by linarith : 1 - S s ω ≤ I s ω)
            linarith
        refine ⟨?_, by simp [ModelParams.sirDiffS_def, ModelParams.sirDiffI_def]⟩
        rw [show -(p.sirDriftS (clamp01 (S s ω)) (clamp01 (I s ω)) (clamp01 (x s ω)) +
              p.sirDriftI (clamp01 (S s ω)) (clamp01 (I s ω)) (clamp01 (x s ω))) =
            p.μ * (clamp01 (S s ω) + clamp01 (I s ω) - 1) + p.μ * clamp01 (x s ω) +
              p.γ * clamp01 (I s ω) by
          simp only [ModelParams.sirDriftS_def, ModelParams.sirDriftI_def]; ring]
        have := mul_nonneg p.hμ.le (show 0 ≤ clamp01 (S s ω) + clamp01 (I s ω) - 1 by linarith)
        have := mul_nonneg p.hμ.le (clamp01_mem_Icc (x s ω)).1
        have := mul_nonneg p.hγ (clamp01_mem_Icc (I s ω)).1
        linarith)
    exact hU_nn.mono fun ω hω t ↦ by
      have := hω t; simp only [Pi.sub_apply, Pi.add_apply] at this; linarith
  have hae_sim : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, x t ω) ∈ invariantSimplex := by
    filter_upwards [hS_nn, hI_nn, hSI_le1, hx_nn, hx_le1] with ω h1 h2 h3 h4 h5 t
    exact ⟨h1 t, h2 t, h3 t, h4 t, h5 t⟩
  obtain ⟨hS_ito, hI_ito, hx_ito⟩ := isItoProcess_sir_of_clamped hS_ito_c hI_ito_c hx_ito_c hae_sim
  have hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x :=
    ⟨hW₁, hW₂, hW₁_cont, hW₂_cont, hS_ito, hI_ito, hx_ito, hae_sim⟩
  have hinit_eq : ∀ᵐ ω ∂P, S 0 ω = S₀ ω ∧ I 0 ω = I₀ ω ∧ x 0 ω = x₀ ω :=
    hX_init.mono fun ω hω ↦ ⟨hω 0, hω 1, hω 2⟩
  refine ⟨S, I, x, hsol, hinit_eq, fun S' I' x' hsol' hinit' ↦ ?_⟩
  refine pathwise_uniqueness_coupledSIRSolution hsol hsol' ?_
  filter_upwards [hinit_eq, hinit'] with ω h1 h2
  exact ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm, h1.2.2.trans h2.2.2.symm⟩

/-- Concrete parameter witness for strong existence of interior-started coupled SIR-replicator
solutions. -/
@[expose] def witnessModelParams : ModelParams :=
  ⟨1 / 50, 100, 16, 1, 1 / 10, 1 / 2, 1 / 2, 1 / 2, 1 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Non-vacuous interior solution witness**: on the canonical two-dimensional glued Wiener
probability space `(Fin 2 → ℕ → C(unitInterval, ℝ), piGluedWienerMeasure (Fin 2))`, there exists
a coupled SIR-replicator solution `(S, I, x)` for `witnessModelParams` starting almost surely at
`(1 / 2, 1 / 4, 1 / 2) ∈ interiorSimplex`. -/
theorem exists_coupledSIRSolution_interior_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W₁ W₂ : ℝ≥0 → Ω → ℝ) (S I x : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
      ((1 / 2 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)) ∈ interiorSimplex ∧
      IsCoupledSIRSolution ℱ P W₁ W₂ witnessModelParams S I x ∧
      ∀ᵐ ω ∂P, S 0 ω = 1 / 2 ∧ I 0 ω = 1 / 4 ∧ x 0 ω = 1 / 2 := by
  have hB := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hB_cont := (isIndepBrownian_piGluedWienerProcess (Fin 2)).ae_continuous
  have : IsProbabilityMeasure (piGluedWienerMeasure (Fin 2)) := hB.isProbabilityMeasure
  have hint_mem : ((1 / 2 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)) ∈ interiorSimplex := by
    simp only [mem_interiorSimplex_iff, mem_invariantSimplex_iff]; norm_num
  obtain ⟨S, I, x, hsol, hinit, -⟩ := exists_unique_coupledSIRSolution
    (hB.coord_isFilteredPreBrownianReal 0) (hB.coord_isFilteredPreBrownianReal 1)
    (hB_cont 0) (hB_cont 1) witnessModelParams
    (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 2)
    stronglyMeasurable_const stronglyMeasurable_const stronglyMeasurable_const
    fun _ ↦ hint_mem.1
  refine ⟨Fin 2 → ℕ → C(unitInterval, ℝ), inferInstance, piGluedWienerMeasure (Fin 2),
    inferInstance, _, piGluedWienerProcess (Fin 2) 0, piGluedWienerProcess (Fin 2) 1,
    S, I, x, ?_, hint_mem, hsol, hinit⟩
  refine ⟨fun _ _ ↦ ContinuousMap.const unitInterval 0,
    fun _ _ ↦ ContinuousMap.const unitInterval 1, fun h ↦ ?_⟩
  exact zero_ne_one (congrArg (fun f : Fin 2 → ℕ → C(unitInterval, ℝ) ↦ f 0 0 0) h)

end InvarianceAndExistence

end Papers.arxiv_2411_05369

end
end
