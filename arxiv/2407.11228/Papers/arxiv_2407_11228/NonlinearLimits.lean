module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Jan-Frederik
   Pietschmann, Markus Schmidtchen, "Existence of weak solutions for a volume-filling model of
   cell invasion into extracellular matrix", arXiv:2407.11228v3, https://arxiv.org/abs/2407.11228v3,
   DOI: https://doi.org/10.1016/j.jde.2025.02.023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2407_11228.Compactness
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Space-Time Bochner Nemytskii Limits and Gradient Integral Helpers

Provides `[0, 1]`-clamped space-time Bochner Nemytskii operators `boxProdLpT` (`m * u`) and
`boxReacLpT` (`u * (1 - u - m)`), strong `L²(0, T; L²(Ω))` continuity for Section 2.3 limit
passage, `L²` gradient norm integral identities, and weak-limit uniqueness for `arXiv:2407.11228`.

## Main declarations

* `Papers.«arxiv-2407.11228».norm_sq_compLp_gradientL_eq_integral`: integral representation of
  `‖W1p.gradientL.compLp v‖ ^ 2`.
* `Papers.«arxiv-2407.11228».norm_compLp_w1p_valueL_le`,
  `Papers.«arxiv-2407.11228».norm_compLp_w1p_gradientL_le`: `L²(0, T; L²)` bounds for `W1p.valueL`
  and `W1p.gradientL` composed into Bochner `L²`.
* `Papers.«arxiv-2407.11228».eq_of_tendsto_toWeakSpace_seq`: uniqueness of weak limits.
* `Papers.«arxiv-2407.11228».clamp01`, `Papers.«arxiv-2407.11228».clamp01_eq_of_mem`,
  `Papers.«arxiv-2407.11228».boxProdLp`, `Papers.«arxiv-2407.11228».boxProdLpT`,
  `Papers.«arxiv-2407.11228».tendsto_boxProdLpT`, `Papers.«arxiv-2407.11228».boxReacLp`,
  `Papers.«arxiv-2407.11228».boxReacLpT`, `Papers.«arxiv-2407.11228».tendsto_boxReacLpT`:
  continuous `[0, 1]`-clamped Nemytskii operators for the ECM degradation and logistic reaction
  terms.
* `Papers.«arxiv-2407.11228».integrable_space_inner_smul`,
  `Papers.«arxiv-2407.11228».integrable_time_inner_smul`: Bochner integrability of bounded
  scalar-modulated `L²` inner products.

## Source correspondence

* `arxiv-update.tex` (`arXiv:2407.11228`), Section 2.3
  (`\label{sec:exist-weak-sol}`, strong `L²` limit passage in the reaction and ODE terms of
  `\label{thm:main}`).

## Formalization notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2407_11228

section GradientIntegral

/-- Integral identity for the squared `L²(0, T; L²(Ω; E))` norm of `W1p.gradientL.compLp v`. -/
theorem norm_sq_compLp_gradientL_eq_integral {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (Ω : Opens E) (T : ℝ) (v : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))) :
    ‖(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp v‖ ^ 2 =
      ∫ t in Ioo 0 T, ‖W1p.gradient (v t)‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).coeFn_compLp v] with t ht
  rw [ht, W1p.gradientL_apply]

/-- Contraction bound `‖W1p.valueL.compLp v‖ ≤ ‖v‖` in `L²(0, T; H¹(Ω))`. -/
theorem norm_compLp_w1p_valueL_le {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (Ω : Opens E) {T : ℝ}
    (v : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))) :
    ‖(W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp v‖ ≤ ‖v‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [(W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).coeFn_compLp v] with t ht
  rw [ht, W1p.valueL_apply]
  exact W1p.norm_value_le (v t)

/-- Contraction bound `‖W1p.gradientL.compLp v‖ ≤ ‖v‖` in `L²(0, T; H¹(Ω))`. -/
theorem norm_compLp_w1p_gradientL_le {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (Ω : Opens E) {T : ℝ}
    (v : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))) :
    ‖(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp v‖ ≤ ‖v‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).coeFn_compLp v] with t ht
  rw [ht, W1p.gradientL_apply]
  exact W1p.norm_gradient_le (v t)

/-- Uniqueness of weak sequential limits in normed real vector spaces. -/
theorem eq_of_tendsto_toWeakSpace_seq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℕ → X} {y z : X}
    (hy : Tendsto (fun k ↦ toWeakSpace ℝ X (u k)) atTop (𝓝 (toWeakSpace ℝ X y)))
    (hz : Tendsto (fun k ↦ toWeakSpace ℝ X (u k)) atTop (𝓝 (toWeakSpace ℝ X z))) : y = z := by
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector'' ℝ (y - z)
  have h0 : ℓ (y - z) = 0 := map_sub ℓ y z ▸ sub_eq_zero.mpr (tendsto_nhds_unique
    (tendsto_apply_of_tendsto_toWeakSpace hy ℓ) (tendsto_apply_of_tendsto_toWeakSpace hz ℓ))
  exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa using hℓ.symm.trans h0))

end GradientIntegral

section NonlinearLimits

/-- Clamping onto `[0, 1]`. -/
def clamp01 (r : ℝ) : ℝ := max 0 (min r 1)

theorem clamp01_nonneg (r : ℝ) : 0 ≤ clamp01 r := le_max_left 0 _

theorem clamp01_le_one (r : ℝ) : clamp01 r ≤ 1 := max_le zero_le_one (min_le_right _ _)

theorem clamp01_eq_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : clamp01 r = r := by
  rw [clamp01, min_eq_left h1, max_eq_right h0]

private lemma clamp01_sub_le_abs (x y : ℝ) : clamp01 x - clamp01 y ≤ |x - y| := by
  have h1 : clamp01 x ≤ clamp01 y + |x - y| := by
    refine max_le (add_nonneg (clamp01_nonneg y) (abs_nonneg _)) ?_
    rcases le_or_gt 1 y with hy | hy
    · have hcy : clamp01 y = 1 := by rw [clamp01, min_eq_right hy, max_eq_right zero_le_one]
      exact (min_le_right x 1).trans (by linarith [abs_nonneg (x - y)])
    · have hy_le : y ≤ clamp01 y := by rw [clamp01, min_eq_left hy.le]; exact le_max_right 0 y
      exact (min_le_left x 1).trans (by linarith [le_abs_self (x - y)])
  linarith

theorem abs_clamp01_sub_le (x y : ℝ) : |clamp01 x - clamp01 y| ≤ |x - y| :=
  abs_sub_le_iff.mpr ⟨clamp01_sub_le_abs x y, by rw [abs_sub_comm]; exact clamp01_sub_le_abs y x⟩

theorem abs_clamp01_mul_sub_le (u₁ m₁ u₂ m₂ : ℝ) :
    |clamp01 u₁ * clamp01 m₁ - clamp01 u₂ * clamp01 m₂| ≤ |u₁ - u₂| + |m₁ - m₂| := by
  rw [show clamp01 u₁ * clamp01 m₁ - clamp01 u₂ * clamp01 m₂ =
    (clamp01 u₁ - clamp01 u₂) * clamp01 m₂ + clamp01 u₁ * (clamp01 m₁ - clamp01 m₂) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (clamp01_nonneg m₂), abs_of_nonneg (clamp01_nonneg u₁)]
  exact add_le_add
    ((mul_le_of_le_one_right (abs_nonneg _) (clamp01_le_one m₂)).trans (abs_clamp01_sub_le u₁ u₂))
    ((mul_le_of_le_one_left (abs_nonneg _) (clamp01_le_one u₁)).trans (abs_clamp01_sub_le m₁ m₂))

theorem abs_clampReac_sub_le (u₁ m₁ u₂ m₂ : ℝ) :
    |clamp01 u₁ * clamp01 (1 - u₁ - m₁) - clamp01 u₂ * clamp01 (1 - u₂ - m₂)| ≤
      2 * |u₁ - u₂| + |m₁ - m₂| := by
  have h := abs_clamp01_mul_sub_le u₁ (1 - u₁ - m₁) u₂ (1 - u₂ - m₂)
  have hsub : |(1 - u₁ - m₁) - (1 - u₂ - m₂)| ≤ |u₁ - u₂| + |m₁ - m₂| := by
    rw [show (1 - u₁ - m₁) - (1 - u₂ - m₂) = -(u₁ - u₂) + -(m₁ - m₂) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_neg])
  linarith

section SpaceTimeMaps

variable {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsFiniteMeasure ν]

private lemma memLp_boxProd (p : Lp ℝ 2 ν × Lp ℝ 2 ν) :
    MemLp (fun x ↦ clamp01 (p.1 x) * clamp01 (p.2 x)) 2 ν :=
  MemLp.of_bound
    (((continuous_const.max (continuous_id.min continuous_const)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable p.1)).mul
      ((continuous_const.max (continuous_id.min continuous_const)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable p.2)))
    1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (clamp01_nonneg _) (clamp01_nonneg _))]
      exact (mul_le_of_le_one_left (clamp01_nonneg _) (clamp01_le_one _)).trans
        (clamp01_le_one _))

/-- Clamped `L²(ν)` product `(u, m) ↦ clamp01 u * clamp01 m`. -/
def boxProdLp (p : Lp ℝ 2 ν × Lp ℝ 2 ν) : Lp ℝ 2 ν :=
  (memLp_boxProd p).toLp _

theorem coeFn_boxProdLp (p : Lp ℝ 2 ν × Lp ℝ 2 ν) :
    (boxProdLp p : β → ℝ) =ᵐ[ν] fun x ↦ clamp01 (p.1 x) * clamp01 (p.2 x) :=
  (memLp_boxProd p).coeFn_toLp

theorem boxProdLp_sub_norm_le (p q : Lp ℝ 2 ν × Lp ℝ 2 ν) :
    ‖boxProdLp p - boxProdLp q‖ ≤ ‖p.1 - q.1‖ + ‖p.2 - q.2‖ := by
  simpa only [one_mul] using Lp.norm_le_add_of_ae_norm_le (f := boxProdLp p - boxProdLp q)
    (g := p.1 - q.1) (h := p.2 - q.2) zero_le_one zero_le_one <| by
      filter_upwards [Lp.coeFn_sub (boxProdLp p) (boxProdLp q), coeFn_boxProdLp p,
        coeFn_boxProdLp q, Lp.coeFn_sub p.1 q.1, Lp.coeFn_sub p.2 q.2]
        with x hsub hp hq h1 h2
      simp only [Pi.sub_apply, Real.norm_eq_abs, one_mul] at hsub h1 h2 ⊢
      rw [hsub, hp, hq, h1, h2]
      exact abs_clamp01_mul_sub_le _ _ _ _

theorem continuous_boxProdLp : Continuous (boxProdLp (ν := ν)) :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun p q ↦ by
    simp only [NNReal.coe_ofNat, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    exact (boxProdLp_sub_norm_le p q).trans (by
      linarith [le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖,
        le_max_right ‖p.1 - q.1‖ ‖p.2 - q.2‖])).continuous

theorem norm_boxProdLp_le (p : Lp ℝ 2 ν × Lp ℝ 2 ν) :
    ‖boxProdLp p‖ ≤ Real.sqrt (ν.real univ) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [boxProdLp, (memLp_boxProd p).norm_toLp_sq]
  exact (integral_mono (memLp_boxProd p).norm.integrable_sq (integrable_const 1) fun x ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (clamp01_nonneg _) (clamp01_nonneg _))]
    have h01 : clamp01 (p.1 x) * clamp01 (p.2 x) ≤ 1 :=
      (mul_le_of_le_one_left (clamp01_nonneg _) (clamp01_le_one _)).trans (clamp01_le_one _)
    exact pow_le_one₀ (mul_nonneg (clamp01_nonneg _) (clamp01_nonneg _)) h01).trans_eq
    (by rw [integral_const, smul_eq_mul, mul_one])

private lemma memLp_boxReac (p : Lp ℝ 2 ν × Lp ℝ 2 ν) :
    MemLp (fun x ↦ clamp01 (p.1 x) * clamp01 (1 - p.1 x - p.2 x)) 2 ν :=
  MemLp.of_bound
    (((continuous_const.max (continuous_id.min continuous_const)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable p.1)).mul
      ((continuous_const.max (continuous_id.min continuous_const)).comp_aestronglyMeasurable
        ((aestronglyMeasurable_const.sub (Lp.aestronglyMeasurable p.1)).sub
          (Lp.aestronglyMeasurable p.2))))
    1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (clamp01_nonneg _) (clamp01_nonneg _))]
      exact (mul_le_of_le_one_left (clamp01_nonneg _) (clamp01_le_one _)).trans
        (clamp01_le_one _))

/-- Clamped `L²(ν)` reaction `(u, m) ↦ clamp01 u * clamp01 (1 - u - m)`. -/
def boxReacLp (p : Lp ℝ 2 ν × Lp ℝ 2 ν) : Lp ℝ 2 ν :=
  (memLp_boxReac p).toLp _

theorem coeFn_boxReacLp (p : Lp ℝ 2 ν × Lp ℝ 2 ν) :
    (boxReacLp p : β → ℝ) =ᵐ[ν] fun x ↦ clamp01 (p.1 x) * clamp01 (1 - p.1 x - p.2 x) :=
  (memLp_boxReac p).coeFn_toLp

theorem boxReacLp_sub_norm_le (p q : Lp ℝ 2 ν × Lp ℝ 2 ν) :
    ‖boxReacLp p - boxReacLp q‖ ≤ 2 * ‖p.1 - q.1‖ + ‖p.2 - q.2‖ := by
  simpa only [one_mul] using Lp.norm_le_add_of_ae_norm_le (f := boxReacLp p - boxReacLp q)
    (g := p.1 - q.1) (h := p.2 - q.2) zero_le_two zero_le_one <| by
      filter_upwards [Lp.coeFn_sub (boxReacLp p) (boxReacLp q), coeFn_boxReacLp p,
        coeFn_boxReacLp q, Lp.coeFn_sub p.1 q.1, Lp.coeFn_sub p.2 q.2]
        with x hsub hp hq h1 h2
      simp only [Pi.sub_apply, Real.norm_eq_abs, one_mul] at hsub h1 h2 ⊢
      rw [hsub, hp, hq, h1, h2]
      exact abs_clampReac_sub_le _ _ _ _

theorem continuous_boxReacLp : Continuous (boxReacLp (ν := ν)) :=
  (LipschitzWith.of_dist_le_mul (K := 3) fun p q ↦ by
    simp only [NNReal.coe_ofNat, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    exact (boxReacLp_sub_norm_le p q).trans (by
      linarith [le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖,
        le_max_right ‖p.1 - q.1‖ ‖p.2 - q.2‖])).continuous

theorem norm_boxReacLp_le (p : Lp ℝ 2 ν × Lp ℝ 2 ν) :
    ‖boxReacLp p‖ ≤ Real.sqrt (ν.real univ) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [boxReacLp, (memLp_boxReac p).norm_toLp_sq]
  exact (integral_mono (memLp_boxReac p).norm.integrable_sq (integrable_const 1) fun x ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (clamp01_nonneg _) (clamp01_nonneg _))]
    have h01 : clamp01 (p.1 x) * clamp01 (1 - p.1 x - p.2 x) ≤ 1 :=
      (mul_le_of_le_one_left (clamp01_nonneg _) (clamp01_le_one _)).trans (clamp01_le_one _)
    exact pow_le_one₀ (mul_nonneg (clamp01_nonneg _) (clamp01_nonneg _)) h01).trans_eq
    (by rw [integral_const, smul_eq_mul, mul_one])

section TimeLifts

variable {α : Type*} [MeasurableSpace α] {νT : Measure α} [IsFiniteMeasure νT]

private lemma memLp_boxProdT (p : Lp (Lp ℝ 2 ν) 2 νT × Lp (Lp ℝ 2 ν) 2 νT) :
    MemLp (fun t ↦ boxProdLp (p.1 t, p.2 t)) 2 νT :=
  MemLp.of_bound
    (continuous_boxProdLp.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable p.1).prodMk (Lp.aestronglyMeasurable p.2)))
    (Real.sqrt (ν.real univ)) (Eventually.of_forall fun t ↦ norm_boxProdLp_le (p.1 t, p.2 t))

/-- Space-time `L²(νT; L²(ν))` clamped product `(u, m) ↦ boxProdLp (u t, m t)`. -/
def boxProdLpT (p : Lp (Lp ℝ 2 ν) 2 νT × Lp (Lp ℝ 2 ν) 2 νT) : Lp (Lp ℝ 2 ν) 2 νT :=
  (memLp_boxProdT p).toLp _

theorem coeFn_boxProdLpT (p : Lp (Lp ℝ 2 ν) 2 νT × Lp (Lp ℝ 2 ν) 2 νT) :
    (boxProdLpT p : α → Lp ℝ 2 ν) =ᵐ[νT] fun t ↦ boxProdLp (p.1 t, p.2 t) :=
  (memLp_boxProdT p).coeFn_toLp

theorem tendsto_boxProdLpT {a b : ℕ → Lp (Lp ℝ 2 ν) 2 νT} {a₀ b₀ : Lp (Lp ℝ 2 ν) 2 νT}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun n ↦ boxProdLpT (a n, b n)) atTop (𝓝 (boxProdLpT (a₀, b₀))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at ha hb ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using ha.add hb)
  simpa only [one_mul] using Lp.norm_le_add_of_ae_norm_le
    (f := boxProdLpT (a n, b n) - boxProdLpT (a₀, b₀)) (g := a n - a₀) (h := b n - b₀)
    zero_le_one zero_le_one <| by
      filter_upwards [Lp.coeFn_sub (boxProdLpT (a n, b n)) (boxProdLpT (a₀, b₀)),
        coeFn_boxProdLpT (a n, b n), coeFn_boxProdLpT (a₀, b₀),
        Lp.coeFn_sub (a n) a₀, Lp.coeFn_sub (b n) b₀] with t hsub hn h0 h1 h2
      simp only [Pi.sub_apply, one_mul] at hsub h1 h2 ⊢
      rw [hsub, hn, h0, h1, h2]
      exact boxProdLp_sub_norm_le (a n t, b n t) (a₀ t, b₀ t)

private lemma memLp_boxReacT (p : Lp (Lp ℝ 2 ν) 2 νT × Lp (Lp ℝ 2 ν) 2 νT) :
    MemLp (fun t ↦ boxReacLp (p.1 t, p.2 t)) 2 νT :=
  MemLp.of_bound
    (continuous_boxReacLp.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable p.1).prodMk (Lp.aestronglyMeasurable p.2)))
    (Real.sqrt (ν.real univ)) (Eventually.of_forall fun t ↦ norm_boxReacLp_le (p.1 t, p.2 t))

/-- Space-time `L²(νT; L²(ν))` clamped reaction `(u, m) ↦ boxReacLp (u t, m t)`. -/
def boxReacLpT (p : Lp (Lp ℝ 2 ν) 2 νT × Lp (Lp ℝ 2 ν) 2 νT) : Lp (Lp ℝ 2 ν) 2 νT :=
  (memLp_boxReacT p).toLp _

theorem coeFn_boxReacLpT (p : Lp (Lp ℝ 2 ν) 2 νT × Lp (Lp ℝ 2 ν) 2 νT) :
    (boxReacLpT p : α → Lp ℝ 2 ν) =ᵐ[νT] fun t ↦ boxReacLp (p.1 t, p.2 t) :=
  (memLp_boxReacT p).coeFn_toLp

theorem tendsto_boxReacLpT {u m : ℕ → Lp (Lp ℝ 2 ν) 2 νT} {u₀ m₀ : Lp (Lp ℝ 2 ν) 2 νT}
    (hu : Tendsto u atTop (𝓝 u₀)) (hm : Tendsto m atTop (𝓝 m₀)) :
    Tendsto (fun n ↦ boxReacLpT (u n, m n)) atTop (𝓝 (boxReacLpT (u₀, m₀))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hu hm ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using (hu.const_mul 2).add hm)
  simpa only [one_mul] using Lp.norm_le_add_of_ae_norm_le
    (f := boxReacLpT (u n, m n) - boxReacLpT (u₀, m₀)) (g := u n - u₀) (h := m n - m₀)
    zero_le_two zero_le_one <| by
      filter_upwards [Lp.coeFn_sub (boxReacLpT (u n, m n)) (boxReacLpT (u₀, m₀)),
        coeFn_boxReacLpT (u n, m n), coeFn_boxReacLpT (u₀, m₀),
        Lp.coeFn_sub (u n) u₀, Lp.coeFn_sub (m n) m₀] with t hsub hn h0 h1 h2
      simp only [Pi.sub_apply, one_mul] at hsub h1 h2 ⊢
      rw [hsub, hn, h0, h1, h2]
      exact boxReacLp_sub_norm_le (u n t, m n t) (u₀ t, m₀ t)

end TimeLifts

end SpaceTimeMaps

section InnerSmulHelpers

private lemma tendsto_lp_of_tendsto_ae_of_le {α G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup G] {g : ℕ → Lp G 2 μ} {g₀ : Lp G 2 μ} {B : α → ℝ}
    (hB : Integrable (fun x ↦ B x ^ 2) μ) (hb : ∀ k, ∀ᵐ x ∂μ, ‖g k x - g₀ x‖ ≤ B x)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ g k x) atTop (𝓝 (g₀ x))) : Tendsto g atTop (𝓝 g₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun k ↦ ‖g k - g₀‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine (integral_zero α ℝ) ▸ tendsto_integral_of_dominated_convergence (fun x ↦ B x ^ 2)
      (fun k ↦ (continuous_pow 2).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (g k - g₀)).norm) hB
      (fun k ↦ by
        filter_upwards [Lp.coeFn_sub (g k) g₀, hb k] with x hsub hbk
        rw [Real.norm_of_nonneg (sq_nonneg _), hsub, Pi.sub_apply]
        exact pow_le_pow_left₀ (norm_nonneg _) hbk 2)
      (by
        filter_upwards [ae_all_iff.mpr fun k ↦ Lp.coeFn_sub (g k) g₀, hae] with x hsub hx
        simpa only [Function.comp_def, hsub, Pi.sub_apply, sub_self, norm_zero,
          zero_pow two_ne_zero] using (hx.sub_const (g₀ x)).norm.pow 2)
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

section ClampSmul

variable {β F : Type*} [MeasurableSpace β] {ν : Measure β} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

private def clampTo (C r : ℝ) : ℝ := max (-C) (min r C)

private lemma abs_clampTo_le {C : ℝ} (hC : 0 ≤ C) (r : ℝ) : |clampTo C r| ≤ C :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hC) (min_le_right _ _)⟩

private lemma memLp_clampTo_smul {C : ℝ} (hC : 0 ≤ C) (f : Lp ℝ 2 ν) (ψ : Lp F 2 ν) :
    MemLp (fun x ↦ clampTo C (f x) • ψ x) 2 ν :=
  MemLp.of_le_mul (Lp.memLp ψ) (((continuous_const.max (continuous_id.min
    continuous_const)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)).smul
      (Lp.aestronglyMeasurable ψ)) (Eventually.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs]; gcongr; exact abs_clampTo_le hC _)

private def clampSmulLp {C : ℝ} (hC : 0 ≤ C) (p : Lp ℝ 2 ν × Lp F 2 ν) : Lp F 2 ν :=
  (memLp_clampTo_smul hC p.1 p.2).toLp _

private lemma coeFn_clampSmulLp {C : ℝ} (hC : 0 ≤ C) (f : Lp ℝ 2 ν) (ψ : Lp F 2 ν) :
    (clampSmulLp hC (f, ψ) : β → F) =ᵐ[ν] fun x ↦ clampTo C (f x) • ψ x :=
  (memLp_clampTo_smul hC f ψ).coeFn_toLp

private lemma norm_clampSmulLp_le {C : ℝ} (hC : 0 ≤ C) (f : Lp ℝ 2 ν) (ψ : Lp F 2 ν) :
    ‖clampSmulLp hC (f, ψ)‖ ≤ C * ‖ψ‖ := by
  simpa only [zero_mul, zero_add] using Lp.norm_le_add_of_ae_norm_le (g := ψ) (h := ψ) le_rfl hC <|
    (coeFn_clampSmulLp hC f ψ).mono fun x hx ↦ by
      rw [hx, norm_smul, Real.norm_eq_abs, zero_mul, zero_add]; gcongr; exact abs_clampTo_le hC _

private lemma continuous_clampSmulLp_left {C : ℝ} (hC : 0 ≤ C) (ψ : Lp F 2 ν) :
    Continuous (fun f : Lp ℝ 2 ν ↦ clampSmulLp hC (f, ψ)) := by
  refine SeqContinuous.continuous fun f f₀ hf ↦ tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp (hf.comp hns)).exists_seq_tendsto_ae
  refine ⟨ms, tendsto_lp_of_tendsto_ae_of_le (B := fun x ↦ (2 * C) * ‖ψ x‖)
    (by convert (Lp.memLp ψ).norm.integrable_sq.const_mul ((2 * C) ^ 2) using 2; ring)
    (fun k ↦ ?_) ?_⟩
  · filter_upwards [coeFn_clampSmulLp hC (f (ns (ms k))) ψ, coeFn_clampSmulLp hC f₀ ψ] with x h1 h2
    dsimp only [Function.comp_def]; rw [h1, h2, ← sub_smul, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (norm_nonneg _)
    linarith [abs_clampTo_le hC (f (ns (ms k)) x), abs_clampTo_le hC (f₀ x)]
  · filter_upwards [ae_all_iff.mpr fun k ↦ coeFn_clampSmulLp hC (f (ns (ms k))) ψ,
      coeFn_clampSmulLp hC f₀ ψ, hae] with x h1 h2 hx
    have hc : Continuous (clampTo C) := continuous_const.max (continuous_id.min continuous_const)
    simpa only [Function.comp_def, h1, h2] using ((hc.tendsto (f₀ x)).comp hx).smul_const (ψ x)

private lemma continuous_clampSmulLp {C : ℝ} (hC : 0 ≤ C) :
    Continuous (clampSmulLp (ν := ν) (F := F) hC) :=
  SeqContinuous.continuous fun p p₀ hp ↦ tendsto_iff_norm_sub_tendsto_zero.mpr <| by
    have h1 : Tendsto (fun n ↦ C * ‖(p n).2 - p₀.2‖) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using (tendsto_iff_norm_sub_tendsto_zero.mp
        ((continuous_snd.tendsto p₀).comp hp)).const_mul C
    have h2 := tendsto_iff_norm_sub_tendsto_zero.mp
      (((continuous_clampSmulLp_left hC p₀.2).tendsto p₀.1).comp
        ((continuous_fst.tendsto p₀).comp hp))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (norm_sub_le_norm_sub_add_norm_sub _
      (clampSmulLp hC ((p n).1, p₀.2)) _).trans (add_le_add ?_ le_rfl)) (by simpa using h1.add h2)
    simpa only [zero_mul, zero_add] using Lp.norm_le_add_of_ae_norm_le (g := (p n).2)
      (h := (p n).2 - p₀.2) le_rfl hC <| by
        filter_upwards [Lp.coeFn_sub (clampSmulLp hC (p n)) (clampSmulLp hC ((p n).1, p₀.2)),
          coeFn_clampSmulLp hC (p n).1 (p n).2, coeFn_clampSmulLp hC (p n).1 p₀.2,
          Lp.coeFn_sub (p n).2 p₀.2] with x hsub h1 h2 hsubψ
        dsimp only [Function.comp_def]
        rw [hsub, Pi.sub_apply, h1, h2, ← smul_sub, ← Pi.sub_apply, ← hsubψ, norm_smul,
          Real.norm_eq_abs, zero_mul, zero_add]
        exact mul_le_mul_of_nonneg_right (abs_clampTo_le hC ((p n).1 x)) (norm_nonneg _)

end ClampSmul

/-- Spatial `L¹` integrability of `⟪a • g, ψ⟫` when `a ∈ L²` is a.e. bounded. -/
theorem integrable_space_inner_smul {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : Measure E} {a : Lp ℝ 2 ν} {g ψ : Lp E 2 ν} {C : ℝ}
    (ha : ∀ᵐ x ∂ν, |a x| ≤ C) : Integrable (fun x ↦ ⟪a x • g x, ψ x⟫_ℝ) ν := by
  have hm : MemLp (fun x ↦ a x • g x) 2 ν := MemLp.of_le_mul (Lp.memLp g)
    ((Lp.aestronglyMeasurable a).smul (Lp.aestronglyMeasurable g)) (ha.mono fun x hx ↦ by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  exact (L2.integrable_inner (hm.toLp _) ψ).congr
    (hm.coeFn_toLp.mono fun x hx ↦ congrArg (⟪·, ψ x⟫_ℝ) hx)

/-- Space-time `L¹((0, T))` integrability of `∫_Ω ⟪a t x • G t x, Ψ t x⟫` for bounded `a`. -/
theorem integrable_time_inner_smul {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (Ω : Opens E) {T : ℝ}
    {a : Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T))}
    {G Ψ : Lp (Lp E 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T))}
    {C : ℝ} (ha : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω : Set E), |a t x| ≤ C) :
    Integrable (fun t ↦ ∫ x in (Ω : Set E), ⟪a t x • G t x, Ψ t x⟫_ℝ)
      (volume.restrict (Ioo 0 T)) := by
  let μ_T := volume.restrict (Ioo 0 T)
  have hC' : 0 ≤ max C 0 := le_max_right C 0
  have hmem : MemLp (fun t ↦ clampSmulLp hC' (a t, Ψ t)) 2 μ_T :=
    MemLp.of_le_mul (Lp.memLp Ψ) ((continuous_clampSmulLp hC').comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable a).prodMk (Lp.aestronglyMeasurable Ψ)))
      (Eventually.of_forall fun t ↦ norm_clampSmulLp_le hC' (a t) (Ψ t))
  refine (L2.integrable_inner (𝕜 := ℝ) G (hmem.toLp _)).congr ?_
  filter_upwards [hmem.coeFn_toLp, ha] with t hΦt hat
  rw [hΦt, L2.inner_def (𝕜 := ℝ)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_clampSmulLp hC' (a t) (Ψ t), hat] with x hcx hax
  obtain ⟨h1, h2⟩ := abs_le.mp (hax.trans (le_max_left C 0))
  rw [hcx, clampTo, min_eq_left h2, max_eq_right h1, real_inner_smul_left, real_inner_smul_right]

end InnerSmulHelpers

end NonlinearLimits

end Papers.arxiv_2407_11228
end
