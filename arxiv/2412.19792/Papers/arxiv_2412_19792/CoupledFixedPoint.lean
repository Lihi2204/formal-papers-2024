module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananth Balashankar, Ziteng Sun, Jonathan
   Berant, Jacob Eisenstein, Michael Collins, Adrian Hutter, Jong Lee, Chirag Nagpal, Flavien
   Prost, Aradhana Sinha, Ananda Theertha Suresh, Ahmad Beirami, "InfAlign: Inference-aware
   language model alignment", arXiv:2412.19792 (v5), https://arxiv.org/abs/2412.19792. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_19792.Defs

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coupled Fixed-Point Equations for Best-of-N and Worst-of-N & Exponential Tilting

Formalizes the variational coupled fixed-point characterization for Best-of-N (`BoN-opt`) and
Worst-of-N (`WoN-opt`) reward transformations (`cor:coupled_won`) together with properties of the
exponential tilting reward transformation (`Φ_t(u) = sign(t) * exp(t * u)`) from Balashankar et
al., *InfAlign: Inference-aware language model alignment* (`arXiv:2412.19792v5`), using only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2412_19792.IsContPosDensity`, `densityCDF`, `bonFunctional`, `wonFunctional`,
  `densityKL`, `bonOptTransform`, `wonOptTransform`: continuous positive probability densities on
  `[0, 1]`, their cumulative distribution functions, Best-of-N / Worst-of-N win-rate functionals,
  differential KL functional, and coupled optimal reward transforms.
- `Papers.arxiv_2412_19792.hasDerivAt_bonFunctional`, `hasDerivAt_wonFunctional`,
  `hasDerivAt_densityKL`, `continuousOn_eq_integral_of_integral_mul_eq_zero`: first-variation
  derivatives on `[0, 1]` and the fundamental lemma of calculus of variations.
- `Papers.arxiv_2412_19792.cor_coupled_bon`, `cor_coupled_won`, `bonOptTransform_monoOn`,
  `wonOptTransform_monoOn`, `nonvacuity_cor_coupled_bon`, `nonvacuity_cor_coupled_won`:
  coupled fixed-point equations (`cor:coupled_won`), monotonicity of the optimal transformations on
  `[0, 1]`, and explicit exponential-density non-vacuity witnesses.
- `Papers.arxiv_2412_19792.expTiltTransform_zero`, `strictMono_expTiltTransform`,
  `continuous_expTiltTransform`: normalization, strict monotonicity for `t ≠ 0`, and continuity of
  the exponential tilting reward transformation.
-/

public section

namespace Papers.arxiv_2412_19792

open Filter MeasureTheory
open scoped Topology

section DensitiesAndFunctionals

/-- A continuous strictly positive probability density `f` on `[0, 1]`. -/
def IsContPosDensity (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Icc 0 1) ∧ (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < f u) ∧ ∫ u in (0 : ℝ)..1, f u = 1

theorem isContPosDensity_iff (f : ℝ → ℝ) :
    IsContPosDensity f ↔
      ContinuousOn f (Set.Icc 0 1) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < f u) ∧ ∫ u in (0 : ℝ)..1, f u = 1 :=
  Iff.rfl

/-- The cumulative distribution function `F(u) = ∫₀ᵘ f(t) dt` associated with a density `f`. -/
noncomputable def densityCDF (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, f t

theorem densityCDF_def (f : ℝ → ℝ) (u : ℝ) :
    densityCDF f u = ∫ t in (0 : ℝ)..u, f t := by
  rfl

/-- Best-of-N win-rate functional `1 - N ∫₀¹ F(u)^N u^(N - 1) du` on `[0, 1]`. -/
noncomputable def bonFunctional (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  1 - (N : ℝ) * ∫ u in (0 : ℝ)..1, densityCDF f u ^ N * u ^ (N - 1)

theorem bonFunctional_def (N : ℕ) (f : ℝ → ℝ) :
    bonFunctional N f = 1 - (N : ℝ) * ∫ u in (0 : ℝ)..1, densityCDF f u ^ N * u ^ (N - 1) := by
  rfl

/-- Worst-of-N win-rate functional `N ∫₀¹ (1 - F(u))^N (1 - u)^(N - 1) du` on `[0, 1]`. -/
noncomputable def wonFunctional (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  (N : ℝ) * ∫ u in (0 : ℝ)..1, (1 - densityCDF f u) ^ N * (1 - u) ^ (N - 1)

theorem wonFunctional_def (N : ℕ) (f : ℝ → ℝ) :
    wonFunctional N f =
      (N : ℝ) * ∫ u in (0 : ℝ)..1, (1 - densityCDF f u) ^ N * (1 - u) ^ (N - 1) := by
  rfl

/-- KL divergence `∫₀¹ f(u) log(f(u)) du` of a density `f` with respect to `Unif([0, 1])`. -/
noncomputable def densityKL (f : ℝ → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, f u * Real.log (f u)

theorem densityKL_def (f : ℝ → ℝ) :
    densityKL f = ∫ u in (0 : ℝ)..1, f u * Real.log (f u) := by
  rfl

/-- Optimal Best-of-N reward transformation `Φ_{BoN}(u) = -N² ∫ᵤ¹ F(v)^(N - 1) v^(N - 1) dv`. -/
noncomputable def bonOptTransform (N : ℕ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  -((N : ℝ) ^ 2) * ∫ v in u..1, densityCDF f v ^ (N - 1) * v ^ (N - 1)

theorem bonOptTransform_def (N : ℕ) (f : ℝ → ℝ) (u : ℝ) :
    bonOptTransform N f u =
      -((N : ℝ) ^ 2) * ∫ v in u..1, densityCDF f v ^ (N - 1) * v ^ (N - 1) := by
  rfl

/-- Optimal Worst-of-N reward transformation
`Φ_{WoN}(u) = -N² ∫ᵤ¹ (1 - v)^(N - 1) (1 - F(v))^(N - 1) dv`. -/
noncomputable def wonOptTransform (N : ℕ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  -((N : ℝ) ^ 2) * ∫ v in u..1, (1 - v) ^ (N - 1) * (1 - densityCDF f v) ^ (N - 1)

theorem wonOptTransform_def (N : ℕ) (f : ℝ → ℝ) (u : ℝ) :
    wonOptTransform N f u =
      -((N : ℝ) ^ 2) * ∫ v in u..1, (1 - v) ^ (N - 1) * (1 - densityCDF f v) ^ (N - 1) := by
  rfl

/-- The uniform density `f ≡ 1` on `[0, 1]` is a continuous strictly positive probability
density. -/
theorem isContPosDensity_const_one : IsContPosDensity (fun _ ↦ 1) := by
  refine ⟨continuousOn_const, fun _ _ ↦ zero_lt_one, ?_⟩
  simp

private lemma intervalIntegrable_of_continuousOn_Icc {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (0 : ℝ) 1)) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable φ volume a b :=
  (hφ.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

/-- The CDF `densityCDF f` of a function continuous on `[0, 1]` is continuous on `[0, 1]`. -/
theorem continuousOn_densityCDF {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (densityCDF f) (Set.Icc (0 : ℝ) 1) := by
  have hint : IntegrableOn f (Set.uIcc (0 : ℝ) 1) volume := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hf.integrableOn_Icc
  have hfn : densityCDF f = fun u ↦ ∫ t in (0 : ℝ)..u, f t := funext (densityCDF_def f)
  rw [hfn]
  simpa only [Set.uIcc_of_le zero_le_one] using
    intervalIntegral.continuousOn_primitive_interval hint

theorem densityCDF_nonneg {f : ℝ → ℝ} (hf_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f u)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ densityCDF f u := by
  rw [densityCDF_def]
  exact intervalIntegral.integral_nonneg hu.1 fun t ht ↦
    hf_nonneg t ⟨ht.1, ht.2.trans hu.2⟩

theorem densityCDF_le_one {f : ℝ → ℝ} (hf : IsContPosDensity f)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : densityCDF f u ≤ 1 := by
  have h01 : IntervalIntegrable f volume 0 u :=
    intervalIntegrable_of_continuousOn_Icc hf.1 (Set.left_mem_Icc.mpr zero_le_one) hu
  have hu1 : IntervalIntegrable f volume u 1 :=
    intervalIntegrable_of_continuousOn_Icc hf.1 hu (Set.right_mem_Icc.mpr zero_le_one)
  have hadd : (∫ t in (0 : ℝ)..u, f t) + ∫ t in u..1, f t = ∫ t in (0 : ℝ)..1, f t :=
    intervalIntegral.integral_add_adjacent_intervals h01 hu1
  have hnn : 0 ≤ ∫ t in u..1, f t :=
    intervalIntegral.integral_nonneg hu.2 fun t ht ↦ (hf.2.1 t ⟨hu.1.trans ht.1, ht.2⟩).le
  rw [densityCDF_def]
  linarith [hf.2.2]

/-- Continuity of `bonOptTransform N f` on `[0, 1]`. -/
theorem continuousOn_bonOptTransform (N : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (bonOptTransform N f) (Set.Icc (0 : ℝ) 1) := by
  have hF : ContinuousOn (densityCDF f) (Set.Icc (0 : ℝ) 1) := continuousOn_densityCDF hf
  have hφ : ContinuousOn (fun v : ℝ ↦ densityCDF f v ^ (N - 1) * v ^ (N - 1)) (Set.Icc 0 1) :=
    (hF.pow (N - 1)).mul (continuousOn_id.pow (N - 1))
  have hint : IntegrableOn (fun v : ℝ ↦ densityCDF f v ^ (N - 1) * v ^ (N - 1))
      (Set.uIcc (0 : ℝ) 1) volume := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hφ.integrableOn_Icc
  have hprim : ContinuousOn
      (fun u ↦ ∫ v in u..1, densityCDF f v ^ (N - 1) * v ^ (N - 1)) (Set.Icc 0 1) := by
    simpa only [Set.uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval_left hint
  have hfn : bonOptTransform N f =
      fun u ↦ -((N : ℝ) ^ 2) * ∫ v in u..1, densityCDF f v ^ (N - 1) * v ^ (N - 1) :=
    funext (bonOptTransform_def N f)
  rw [hfn]
  exact continuousOn_const.mul hprim

/-- Continuity of `wonOptTransform N f` on `[0, 1]`. -/
theorem continuousOn_wonOptTransform (N : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (wonOptTransform N f) (Set.Icc (0 : ℝ) 1) := by
  have hF : ContinuousOn (densityCDF f) (Set.Icc (0 : ℝ) 1) := continuousOn_densityCDF hf
  have hφ : ContinuousOn
      (fun v : ℝ ↦ (1 - v) ^ (N - 1) * (1 - densityCDF f v) ^ (N - 1)) (Set.Icc 0 1) :=
    ((continuousOn_const.sub continuousOn_id).pow (N - 1)).mul
      ((continuousOn_const.sub hF).pow (N - 1))
  have hint : IntegrableOn
      (fun v : ℝ ↦ (1 - v) ^ (N - 1) * (1 - densityCDF f v) ^ (N - 1))
      (Set.uIcc (0 : ℝ) 1) volume := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hφ.integrableOn_Icc
  have hprim : ContinuousOn
      (fun u ↦ ∫ v in u..1, (1 - v) ^ (N - 1) * (1 - densityCDF f v) ^ (N - 1))
      (Set.Icc 0 1) := by
    simpa only [Set.uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval_left hint
  have hfn : wonOptTransform N f =
      fun u ↦ -((N : ℝ) ^ 2) * ∫ v in u..1, (1 - v) ^ (N - 1) * (1 - densityCDF f v) ^ (N - 1) :=
    funext (wonOptTransform_def N f)
  rw [hfn]
  exact continuousOn_const.mul hprim

end DensitiesAndFunctionals

section FirstVariation

private lemma exists_pos_margin_add_mul {f h : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hf_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < f u)
    (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) :
    ∃ δ > 0, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, |ε| ≤ δ → 0 < f u + ε * h u := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr zero_le_one
  obtain ⟨u_min, hu_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf_cont
  obtain ⟨u_max, hu_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hh_cont.abs
  have hc : 0 < f u_min := hf_pos u_min hu_min
  refine ⟨f u_min / (2 * (|h u_max| + 1)), by positivity, fun u hu ε hε ↦ ?_⟩
  have hle_min : f u_min ≤ f u := isMinOn_iff.mp hmin u hu
  have hle_max : |h u| ≤ |h u_max| := isMaxOn_iff.mp hmax u hu
  have hbound : |ε * h u| ≤ f u_min / 2 := by
    rw [abs_mul]
    calc
      |ε| * |h u| ≤ (f u_min / (2 * (|h u_max| + 1))) * |h u_max| :=
        mul_le_mul hε hle_max (abs_nonneg _) (by positivity)
      _ ≤ (f u_min / (2 * (|h u_max| + 1))) * (|h u_max| + 1) := by
        gcongr; linarith
      _ = f u_min / 2 := by field_simp
  have hlow : -(f u_min / 2) ≤ ε * h u := neg_le_of_abs_le hbound
  linarith [hle_min, hc, hlow]

/-- Small zero-mean continuous perturbations of a continuous positive probability density remain
continuous positive probability densities on `[0, 1]`. -/
theorem isContPosDensity_add_mul {f h : ℝ → ℝ}
    (hf : IsContPosDensity f) (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1))
    (hh_int : ∫ u in (0 : ℝ)..1, h u = 0) :
    ∃ δ > 0, ∀ ε : ℝ, |ε| < δ → IsContPosDensity (fun u ↦ f u + ε * h u) := by
  obtain ⟨δ, hδ, hpos⟩ := exists_pos_margin_add_mul hf.1 hf.2.1 hh_cont
  refine ⟨δ, hδ, fun ε hε ↦ ⟨hf.1.add (continuousOn_const.mul hh_cont),
    fun u hu ↦ hpos u hu ε hε.le, ?_⟩⟩
  have hf_int : IntervalIntegrable f volume 0 1 :=
    hf.1.intervalIntegrable_of_Icc zero_le_one
  have hh_i : IntervalIntegrable (fun u ↦ ε * h u) volume 0 1 :=
    (continuousOn_const.mul hh_cont).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_add hf_int hh_i, intervalIntegral.integral_const_mul,
    hf.2.2, hh_int, mul_zero, add_zero]

private lemma triangle_fubini {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hh : ContinuousOn h (Set.Icc (0 : ℝ) 1)) :
    ∫ v in (0 : ℝ)..1, g v * (∫ u in (0 : ℝ)..v, h u) =
      ∫ u in (0 : ℝ)..1, h u * (∫ v in u..1, g v) := by
  let F : ℝ → ℝ → ℝ := fun v u ↦ if u < v then g v * h u else 0
  have hg1 : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    hg.comp continuousOn_fst Set.mapsTo_fst_prod
  have hh2 : ContinuousOn (fun p : ℝ × ℝ ↦ h p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    hh.comp continuousOn_snd Set.mapsTo_snd_prod
  have hprod_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 * h p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := hg1.mul hh2
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 * h p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    hprod_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hF_eq : Function.uncurry F =
      Set.indicator {p : ℝ × ℝ | p.2 < p.1} (fun p : ℝ × ℝ ↦ g p.1 * h p.2) := by
    ext ⟨v, u⟩
    simp [F, Set.indicator]
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have hF_int_Icc : IntegrableOn (Function.uncurry F)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    rw [hF_eq]
    exact hprod_int.indicator hm
  have hsub : Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1 ⊆
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap (hF_int_Icc.mono_set hsub)
  have hlhs : ∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, F v u =
      ∫ v in (0 : ℝ)..1, g v * ∫ u in (0 : ℝ)..v, h u := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hind : (fun u ↦ F v u) = Set.indicator (Set.Iio v) (fun u ↦ g v * h u) := by
      ext u; simp [F, Set.indicator]
    have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Iio v = Set.Ioo (0 : ℝ) v := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le.trans hv.2⟩, h.2⟩⟩
    rw [hind, setIntegral_indicator measurableSet_Iio, hinter,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hv.1.le,
      intervalIntegral.integral_const_mul]
  have hrhs : ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, F v u =
      ∫ u in (0 : ℝ)..1, h u * ∫ v in u..1, g v := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hind : (fun v ↦ F v u) = Set.indicator (Set.Ioi u) (fun v ↦ g v * h u) := by
      ext v; simp [F, Set.indicator]
    have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioi u = Set.Ioc u 1 := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hu.1.trans h.1, h.2⟩, h.1⟩⟩
    rw [hind, setIntegral_indicator measurableSet_Ioi, hinter,
      ← intervalIntegral.integral_of_le hu.2, intervalIntegral.integral_mul_const, mul_comm]
  linarith [hswap, hlhs, hrhs]

private lemma densityCDF_add_mul {f h : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hh : ContinuousOn h (Set.Icc (0 : ℝ) 1))
    (ε : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    densityCDF (fun t ↦ f t + ε * h t) u = densityCDF f u + ε * densityCDF h u := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have hf_int : IntervalIntegrable f volume 0 u :=
    intervalIntegrable_of_continuousOn_Icc hf h0 hu
  have hh_int : IntervalIntegrable (fun t ↦ ε * h t) volume 0 u :=
    intervalIntegrable_of_continuousOn_Icc (continuousOn_const.mul hh) h0 hu
  rw [densityCDF_def, intervalIntegral.integral_add hf_int hh_int,
    intervalIntegral.integral_const_mul, densityCDF_def, densityCDF_def]

private lemma hasDerivAt_sum_pow_zero {N : ℕ} (hN : 0 < N) (c : ℕ → ℝ) :
    HasDerivAt (fun ε : ℝ ↦ ∑ k ∈ Finset.range (N + 1), ε ^ k * c k) (c 1) 0 := by
  have hterm : ∀ k ∈ Finset.range (N + 1),
      HasDerivAt (fun ε : ℝ ↦ ε ^ k * c k) ((k : ℝ) * (0 : ℝ) ^ (k - 1) * c k) 0 :=
    fun k _ ↦ (hasDerivAt_pow k (0 : ℝ)).mul_const (c k)
  have hsum : HasDerivAt (fun ε : ℝ ↦ ∑ k ∈ Finset.range (N + 1), ε ^ k * c k)
      (∑ k ∈ Finset.range (N + 1), (k : ℝ) * (0 : ℝ) ^ (k - 1) * c k) 0 :=
    HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  rw [Finset.sum_eq_single 1]
  · simp
  · intro k _ hk1
    rcases k with _ | _ | k
    · simp
    · exact absurd rfl hk1
    · simp
  · intro hmem
    exfalso
    exact hmem (Finset.mem_range.mpr (by omega))

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b ∧
      ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hih := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    refine ⟨?_, ?_⟩
    · simpa [Finset.sum_insert hi] using hfi.add hih.1
    · simp_rw [Finset.sum_insert hi]
      rw [intervalIntegral.integral_add hfi hih.1, hih.2]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x :=
  (intervalIntegral_finset_sum_aux s hf).2

/-- First variation of `bonFunctional` at `ε = 0` along a continuous perturbation `h`
for `N > 0`. -/
theorem hasDerivAt_bonFunctional {N : ℕ} (hN : 0 < N) {f h : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hh : ContinuousOn h (Set.Icc (0 : ℝ) 1)) :
    HasDerivAt (fun ε ↦ bonFunctional N (fun u ↦ f u + ε * h u))
      (∫ u in (0 : ℝ)..1, h u * bonOptTransform N f u) 0 := by
  let F := densityCDF f
  let H := densityCDF h
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := continuousOn_densityCDF hf
  have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1) := continuousOn_densityCDF hh
  let c : ℕ → ℝ := fun k ↦
    (N.choose k : ℝ) * ∫ v in (0 : ℝ)..1, H v ^ k * F v ^ (N - k) * v ^ (N - 1)
  have hpoly : ∀ ε : ℝ,
      bonFunctional N (fun u ↦ f u + ε * h u) =
        1 - (N : ℝ) * ∑ k ∈ Finset.range (N + 1), ε ^ k * c k := by
    intro ε
    rw [bonFunctional_def]
    have hcongr : ∫ v in (0 : ℝ)..1, densityCDF (fun u ↦ f u + ε * h u) v ^ N * v ^ (N - 1) =
        ∫ v in (0 : ℝ)..1, (ε * H v + F v) ^ N * v ^ (N - 1) := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hv
      rw [densityCDF_add_mul hf hh ε hv, add_comm]
    have hexpand : ∀ v : ℝ, (ε * H v + F v) ^ N * v ^ (N - 1) =
        ∑ k ∈ Finset.range (N + 1),
          ε ^ k * ((N.choose k : ℝ) * (H v ^ k * F v ^ (N - k) * v ^ (N - 1))) := by
      intro v
      rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow]
      ring
    have hint_term : ∀ k ∈ Finset.range (N + 1),
        IntervalIntegrable
          (fun v : ℝ ↦ ε ^ k * ((N.choose k : ℝ) * (H v ^ k * F v ^ (N - k) * v ^ (N - 1))))
          volume 0 1 := by
      intro k _
      have hcont : ContinuousOn
          (fun v : ℝ ↦ ε ^ k * ((N.choose k : ℝ) * (H v ^ k * F v ^ (N - k) * v ^ (N - 1))))
          (Set.Icc (0 : ℝ) 1) :=
        continuousOn_const.mul (continuousOn_const.mul
          (((hH_cont.pow k).mul (hF_cont.pow (N - k))).mul (continuousOn_id.pow (N - 1))))
      exact hcont.intervalIntegrable_of_Icc zero_le_one
    rw [hcongr]
    simp_rw [hexpand]
    rw [intervalIntegral_finset_sum (Finset.range (N + 1)) hint_term]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hfn : (fun ε ↦ bonFunctional N (fun u ↦ f u + ε * h u)) =
      fun ε ↦ 1 - (N : ℝ) * ∑ k ∈ Finset.range (N + 1), ε ^ k * c k :=
    funext hpoly
  rw [hfn]
  have hderiv := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    ((hasDerivAt_sum_pow_zero hN c).const_mul (N : ℝ))
  refine hderiv.congr_deriv ?_
  have hc1 : 0 - (N : ℝ) * c 1 =
      -((N : ℝ) ^ 2) * ∫ v in (0 : ℝ)..1, (F v ^ (N - 1) * v ^ (N - 1)) * H v := by
    simp only [c, Nat.choose_one_right, pow_one]
    have hcongr2 : ∫ v in (0 : ℝ)..1, H v * F v ^ (N - 1) * v ^ (N - 1) =
        ∫ v in (0 : ℝ)..1, (F v ^ (N - 1) * v ^ (N - 1)) * H v :=
      intervalIntegral.integral_congr fun v _ ↦ by ring
    rw [hcongr2]
    ring
  have hg_cont : ContinuousOn (fun v : ℝ ↦ F v ^ (N - 1) * v ^ (N - 1)) (Set.Icc 0 1) :=
    (hF_cont.pow (N - 1)).mul (continuousOn_id.pow (N - 1))
  have hfub := triangle_fubini hg_cont hh
  simp only [H, densityCDF_def] at hc1
  rw [hc1, hfub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [bonOptTransform_def]
  ring

/-- First variation of `wonFunctional` at `ε = 0` along a continuous perturbation `h`
for `N > 0`. -/
theorem hasDerivAt_wonFunctional {N : ℕ} (hN : 0 < N) {f h : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hh : ContinuousOn h (Set.Icc (0 : ℝ) 1)) :
    HasDerivAt (fun ε ↦ wonFunctional N (fun u ↦ f u + ε * h u))
      (∫ u in (0 : ℝ)..1, h u * wonOptTransform N f u) 0 := by
  let F := densityCDF f
  let H := densityCDF h
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := continuousOn_densityCDF hf
  have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1) := continuousOn_densityCDF hh
  let c : ℕ → ℝ := fun k ↦
    (N.choose k : ℝ) *
      ∫ v in (0 : ℝ)..1, (-H v) ^ k * (1 - F v) ^ (N - k) * (1 - v) ^ (N - 1)
  have hpoly : ∀ ε : ℝ,
      wonFunctional N (fun u ↦ f u + ε * h u) =
        (N : ℝ) * ∑ k ∈ Finset.range (N + 1), ε ^ k * c k := by
    intro ε
    rw [wonFunctional_def]
    have hcongr :
        ∫ v in (0 : ℝ)..1, (1 - densityCDF (fun u ↦ f u + ε * h u) v) ^ N * (1 - v) ^ (N - 1) =
          ∫ v in (0 : ℝ)..1, (ε * (-H v) + (1 - F v)) ^ N * (1 - v) ^ (N - 1) := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hv
      rw [densityCDF_add_mul hf hh ε hv]
      ring
    have hexpand : ∀ v : ℝ, (ε * (-H v) + (1 - F v)) ^ N * (1 - v) ^ (N - 1) =
        ∑ k ∈ Finset.range (N + 1),
          ε ^ k *
            ((N.choose k : ℝ) * ((-H v) ^ k * (1 - F v) ^ (N - k) * (1 - v) ^ (N - 1))) := by
      intro v
      rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow]
      ring
    have hint_term : ∀ k ∈ Finset.range (N + 1),
        IntervalIntegrable
          (fun v : ℝ ↦
            ε ^ k *
              ((N.choose k : ℝ) * ((-H v) ^ k * (1 - F v) ^ (N - k) * (1 - v) ^ (N - 1))))
          volume 0 1 := by
      intro k _
      have hcont : ContinuousOn
          (fun v : ℝ ↦
            ε ^ k *
              ((N.choose k : ℝ) * ((-H v) ^ k * (1 - F v) ^ (N - k) * (1 - v) ^ (N - 1))))
          (Set.Icc (0 : ℝ) 1) :=
        continuousOn_const.mul (continuousOn_const.mul
          (((hH_cont.neg.pow k).mul ((continuousOn_const.sub hF_cont).pow (N - k))).mul
            ((continuousOn_const.sub continuousOn_id).pow (N - 1))))
      exact hcont.intervalIntegrable_of_Icc zero_le_one
    rw [hcongr]
    simp_rw [hexpand]
    rw [intervalIntegral_finset_sum (Finset.range (N + 1)) hint_term]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hfn : (fun ε ↦ wonFunctional N (fun u ↦ f u + ε * h u)) =
      fun ε ↦ (N : ℝ) * ∑ k ∈ Finset.range (N + 1), ε ^ k * c k :=
    funext hpoly
  rw [hfn]
  have hderiv := (hasDerivAt_sum_pow_zero hN c).const_mul (N : ℝ)
  refine hderiv.congr_deriv ?_
  have hc1 : (N : ℝ) * c 1 =
      -((N : ℝ) ^ 2) *
        ∫ v in (0 : ℝ)..1, ((1 - v) ^ (N - 1) * (1 - F v) ^ (N - 1)) * H v := by
    simp only [c, Nat.choose_one_right, pow_one]
    have hcongr2 : ∫ v in (0 : ℝ)..1, (-H v) * (1 - F v) ^ (N - 1) * (1 - v) ^ (N - 1) =
        -(∫ v in (0 : ℝ)..1, ((1 - v) ^ (N - 1) * (1 - F v) ^ (N - 1)) * H v) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun v _ ↦ by ring
    rw [hcongr2]
    ring
  have hg_cont : ContinuousOn
      (fun v : ℝ ↦ (1 - v) ^ (N - 1) * (1 - F v) ^ (N - 1)) (Set.Icc 0 1) :=
    ((continuousOn_const.sub continuousOn_id).pow (N - 1)).mul
      ((continuousOn_const.sub hF_cont).pow (N - 1))
  have hfub := triangle_fubini hg_cont hh
  simp only [H, densityCDF_def] at hc1
  rw [hc1, hfub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [wonOptTransform_def]
  ring

/-- First variation of `densityKL` at `ε = 0` along a continuous perturbation `h`. -/
theorem hasDerivAt_densityKL {f h : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hf_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < f u)
    (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) :
    HasDerivAt (fun ε ↦ densityKL (fun u ↦ f u + ε * h u))
      (∫ u in (0 : ℝ)..1, h u * (Real.log (f u) + 1)) 0 := by
  obtain ⟨δ, hδ, hpos⟩ := exists_pos_margin_add_mul hf_cont hf_pos hh_cont
  let F : ℝ → ℝ → ℝ := fun u ε ↦ (f u + ε * h u) * Real.log (f u + ε * h u)
  let Ft : ℝ → ℝ → ℝ := fun u ε ↦ h u * (Real.log (f u + ε * h u) + 1)
  have hf1 : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 - δ) (0 + δ)) :=
    hf_cont.comp continuousOn_fst Set.mapsTo_fst_prod
  have hh1 : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 - δ) (0 + δ)) :=
    hh_cont.comp continuousOn_fst Set.mapsTo_fst_prod
  have hbase_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 + p.2 * h p.1)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 - δ) (0 + δ)) :=
    hf1.add (continuousOn_snd.mul hh1)
  have hbase_ne : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 - δ) (0 + δ),
      f p.1 + p.2 * h p.1 ≠ 0 := by
    intro p hp
    have hε : |p.2| ≤ δ := abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    exact (hpos p.1 hp.1 p.2 hε).ne'
  have hlog_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (f p.1 + p.2 * h p.1))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 - δ) (0 + δ)) :=
    hbase_cont.log hbase_ne
  have hF_cont : ContinuousOn (Function.uncurry F)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 - δ) (0 + δ)) :=
    hbase_cont.mul hlog_cont
  have hFt_cont : ContinuousOn (Function.uncurry Ft)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 - δ) (0 + δ)) :=
    hh1.mul (hlog_cont.add continuousOn_const)
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ ε ∈ Set.Icc (0 - δ) (0 + δ),
      HasDerivAt (fun τ ↦ F u τ) (Ft u ε) ε := by
    intro u hu ε hε
    have hne : f u + ε * h u ≠ 0 := hbase_ne (u, ε) ⟨hu, hε⟩
    have hg : HasDerivAt (fun τ ↦ f u + τ * h u) (h u) ε :=
      (((hasDerivAt_id ε).mul_const (h u)).const_add (f u)).congr_deriv (one_mul _)
    have hlog_d : HasDerivAt (fun τ ↦ Real.log (f u + τ * h u)) (h u / (f u + ε * h u)) ε :=
      hg.log hne
    have hmul_d := hg.mul hlog_d
    refine hmul_d.congr_deriv ?_
    have hcancel : (f u + ε * h u) * (h u / (f u + ε * h u)) = h u :=
      mul_div_cancel₀ _ hne
    simp only [Ft]
    rw [hcancel]
    ring
  have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn hδ hF_cont hFt_cont
    hderiv (Set.left_mem_Icc.mpr zero_le_one) (Eventually.of_forall fun _ ↦
      Set.right_mem_Icc.mpr zero_le_one) (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  have hfn : (fun ε ↦ densityKL (fun u ↦ f u + ε * h u)) = fun ε ↦ ∫ u in (0 : ℝ)..1, F u ε := by
    ext ε
    rw [densityKL_def]
  rw [hfn]
  refine hleib.congr_deriv ?_
  simp only [Ft, mul_zero, zero_mul, add_zero, zero_add]

private lemma eq_zero_on_Icc_of_nonneg_integral_eq_zero {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1))
    (hφ_nn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ u)
    (hφ_int : ∫ u in (0 : ℝ)..1, φ u = 0) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, φ u = 0 := by
  intro u₀ hu₀
  by_contra hne
  have hpos : 0 < φ u₀ := lt_of_le_of_ne (hφ_nn u₀ hu₀) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousWithinAt_iff.mp (hφ_cont u₀ hu₀) (φ u₀ / 2) (half_pos hpos)
  let a : ℝ := max 0 (u₀ - δ / 2)
  let b : ℝ := min 1 (u₀ + δ / 2)
  have ha0 : 0 ≤ a := le_max_left 0 (u₀ - δ / 2)
  have hb1 : b ≤ 1 := min_le_left 1 (u₀ + δ / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    refine ⟨⟨zero_lt_one, by linarith [hu₀.2, hδ]⟩, ⟨by linarith [hu₀.1, hδ], by linarith [hδ]⟩⟩
  have hlow : ∀ u ∈ Set.Icc a b, φ u₀ / 2 ≤ φ u := by
    intro u hu
    have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans hu.1, hu.2.trans hb1⟩
    have hdist : dist u u₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : u₀ - δ / 2 ≤ u := (le_max_right 0 (u₀ - δ / 2)).trans hu.1
      have h2 : u ≤ u₀ + δ / 2 := hu.2.trans (min_le_right 1 (u₀ + δ / 2))
      constructor <;> linarith
    have hdiff := hball hu_Icc hdist
    rw [Real.dist_eq, abs_lt] at hdiff
    linarith
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ φ u₀ / 2) volume a b :=
    intervalIntegrable_const
  have hint_ab : IntervalIntegrable φ volume a b :=
    intervalIntegrable_of_continuousOn_Icc hφ_cont ⟨ha0, hab.le.trans hb1⟩
      ⟨ha0.trans hab.le, hb1⟩
  have hmono1 : ∫ _ in a..b, φ u₀ / 2 ≤ ∫ u in a..b, φ u :=
    intervalIntegral.integral_mono_on hab.le hint_const hint_ab hlow
  have hint_01 : IntervalIntegrable φ volume 0 1 :=
    hφ_cont.intervalIntegrable_of_Icc zero_le_one
  have hmono2 : ∫ u in a..b, φ u ≤ ∫ u in (0 : ℝ)..1, φ u :=
    intervalIntegral.integral_mono_interval ha0 hab.le hb1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
        hφ_nn u ⟨hu.1.le, hu.2⟩) hint_01
  have hconst_val : ∫ _ in a..b, φ u₀ / 2 = (b - a) * (φ u₀ / 2) := by
    simp [smul_eq_mul]
    ring
  have hpos_int : 0 < (b - a) * (φ u₀ / 2) := mul_pos (sub_pos.mpr hab) (half_pos hpos)
  linarith [hconst_val, hmono1, hmono2, hφ_int]

/-- **Fundamental Lemma of Calculus of Variations on `[0, 1]`**: if `ψ` is continuous on
`[0, 1]` and orthogonal to every continuous mean-zero test function on `[0, 1]`, then `ψ` is
constant on `[0, 1]`. -/
theorem continuousOn_eq_integral_of_integral_mul_eq_zero {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc (0 : ℝ) 1))
    (hzero : ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc (0 : ℝ) 1) →
      (∫ u in (0 : ℝ)..1, h u = 0) → ∫ u in (0 : ℝ)..1, h u * ψ u = 0) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, ψ u = ∫ s in (0 : ℝ)..1, ψ s := by
  let c : ℝ := ∫ s in (0 : ℝ)..1, ψ s
  let h : ℝ → ℝ := fun u ↦ ψ u - c
  have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1) := hψ.sub continuousOn_const
  have hh_int0 : ∫ u in (0 : ℝ)..1, h u = 0 := by
    rw [intervalIntegral.integral_sub (hψ.intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const]
    simp [c]
  have h1 : ∫ u in (0 : ℝ)..1, h u * ψ u = 0 := hzero h hh_cont hh_int0
  have h2 : ∫ u in (0 : ℝ)..1, h u * c = 0 := by
    rw [intervalIntegral.integral_mul_const, hh_int0, zero_mul]
  have hsq : ∫ u in (0 : ℝ)..1, h u ^ 2 = 0 := by
    have heq : (fun u ↦ h u ^ 2) = fun u ↦ h u * ψ u - h u * c := by
      ext u; simp only [h]; ring
    rw [heq, intervalIntegral.integral_sub (f := fun u ↦ h u * ψ u) (g := fun u ↦ h u * c)
      ((hh_cont.mul hψ).intervalIntegrable_of_Icc zero_le_one)
      ((hh_cont.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one), h1, h2, sub_zero]
  have hzero_on := eq_zero_on_Icc_of_nonneg_integral_eq_zero (hh_cont.pow 2)
    (fun u _ ↦ sq_nonneg (h u)) hsq
  intro u hu
  have hhu : h u = 0 := sq_eq_zero_iff.mp (hzero_on u hu)
  exact sub_eq_zero.mp hhu

end FirstVariation

section CoupledFixedPoint

private lemma coupled_fixed_point_of_hasDerivAt
    {obj : (ℝ → ℝ) → ℝ} {optT : (ℝ → ℝ) → ℝ → ℝ}
    {f : ℝ → ℝ} {β : ℝ} (hβ : 0 < β) (hf : IsContPosDensity f)
    (hmax : ∀ g, IsContPosDensity g → obj g - β * densityKL g ≤ obj f - β * densityKL f)
    (hopt_cont : ContinuousOn (optT f) (Set.Icc (0 : ℝ) 1))
    (hderiv_obj : ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc (0 : ℝ) 1) →
      HasDerivAt (fun ε ↦ obj (fun u ↦ f u + ε * h u))
        (∫ u in (0 : ℝ)..1, h u * optT f u) 0) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1,
      f u = Real.exp (optT f u / β) / ∫ s in (0 : ℝ)..1, Real.exp (optT f s / β) := by
  let ψ : ℝ → ℝ := fun u ↦ optT f u - β * (Real.log (f u) + 1)
  have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) :=
    hopt_cont.sub (continuousOn_const.mul
      ((hf.1.log fun u hu ↦ (hf.2.1 u hu).ne').add continuousOn_const))
  have hψ_orth : ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc (0 : ℝ) 1) →
      (∫ u in (0 : ℝ)..1, h u = 0) → ∫ u in (0 : ℝ)..1, h u * ψ u = 0 := by
    intro h hh_cont hh_int0
    obtain ⟨δ, hδ, hpert⟩ := isContPosDensity_add_mul hf hh_cont hh_int0
    have hlmax : IsLocalMax
        (fun ε ↦ obj (fun u ↦ f u + ε * h u) - β * densityKL (fun u ↦ f u + ε * h u)) 0 := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hδ) fun ε hε ↦ ?_
      rw [Metric.mem_ball, dist_zero_right] at hε
      simpa using hmax (fun u ↦ f u + ε * h u) (hpert ε hε)
    have hderiv_J : HasDerivAt
        (fun ε ↦ obj (fun u ↦ f u + ε * h u) - β * densityKL (fun u ↦ f u + ε * h u))
        (∫ u in (0 : ℝ)..1, h u * ψ u) 0 := by
      have hd := (hderiv_obj h hh_cont).sub
        ((hasDerivAt_densityKL hf.1 hf.2.1 hh_cont).const_mul β)
      refine hd.congr_deriv ?_
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (f := fun u ↦ h u * optT f u)
          (g := fun u ↦ β * (h u * (Real.log (f u) + 1)))]
      · refine intervalIntegral.integral_congr fun u _ ↦ ?_
        simp only [ψ]; ring
      · exact (hh_cont.mul hopt_cont).intervalIntegrable_of_Icc zero_le_one
      · exact (continuousOn_const.mul (hh_cont.mul ((hf.1.log fun u hu ↦
          (hf.2.1 u hu).ne').add continuousOn_const))).intervalIntegrable_of_Icc zero_le_one
    exact hlmax.hasDerivAt_eq_zero hderiv_J
  have hconst := continuousOn_eq_integral_of_integral_mul_eq_zero hψ_cont hψ_orth
  let c : ℝ := ∫ s in (0 : ℝ)..1, ψ s
  let K : ℝ := Real.exp (-(c + β) / β)
  have hf_eq_K : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u = K * Real.exp (optT f u / β) := by
    intro u hu
    have hcu : optT f u - β * (Real.log (f u) + 1) = c := hconst u hu
    have hlog_eq : Real.log (f u) = -(c + β) / β + optT f u / β := by
      have hβ0 : β ≠ 0 := hβ.ne'
      field_simp
      linarith
    rw [← Real.exp_log (hf.2.1 u hu), hlog_eq, Real.exp_add]
  let Z : ℝ := ∫ s in (0 : ℝ)..1, Real.exp (optT f s / β)
  have hKZ : K * Z = 1 := by
    have hcongr : ∫ u in (0 : ℝ)..1, f u = ∫ u in (0 : ℝ)..1, K * Real.exp (optT f u / β) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hu
        exact hf_eq_K u hu
    rw [hf.2.2, intervalIntegral.integral_const_mul] at hcongr
    exact hcongr.symm
  have hK_eq : K = Z⁻¹ := eq_inv_of_mul_eq_one_left hKZ
  intro u hu
  rw [hf_eq_K u hu, hK_eq, inv_mul_eq_div]

/-- **Coupled Fixed-Point Characterization (`cor:coupled_won`, Best-of-N)**: any continuous
positive density `f` on `[0, 1]` maximizing `bonFunctional N g - β * densityKL g` satisfies the
coupled fixed-point equation
`f(u) = exp(bonOptTransform N f u / β) / ∫₀¹ exp(bonOptTransform N f s / β) ds`. -/
theorem cor_coupled_bon {N : ℕ} {β : ℝ} (hN : 0 < N) (hβ : 0 < β) {f : ℝ → ℝ}
    (hf : IsContPosDensity f)
    (hmax : ∀ g, IsContPosDensity g →
      bonFunctional N g - β * densityKL g ≤ bonFunctional N f - β * densityKL f) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1,
      f u = Real.exp (bonOptTransform N f u / β) /
        ∫ s in (0 : ℝ)..1, Real.exp (bonOptTransform N f s / β) :=
  coupled_fixed_point_of_hasDerivAt hβ hf hmax (continuousOn_bonOptTransform N hf.1)
    (fun _ hh ↦ hasDerivAt_bonFunctional hN hf.1 hh)

/-- **Coupled Fixed-Point Characterization (`cor:coupled_won`, Worst-of-N)**: any continuous
positive density `f` on `[0, 1]` maximizing `wonFunctional N g - β * densityKL g` satisfies the
coupled fixed-point equation
`f(u) = exp(wonOptTransform N f u / β) / ∫₀¹ exp(wonOptTransform N f s / β) ds`. -/
theorem cor_coupled_won {N : ℕ} {β : ℝ} (hN : 0 < N) (hβ : 0 < β) {f : ℝ → ℝ}
    (hf : IsContPosDensity f)
    (hmax : ∀ g, IsContPosDensity g →
      wonFunctional N g - β * densityKL g ≤ wonFunctional N f - β * densityKL f) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1,
      f u = Real.exp (wonOptTransform N f u / β) /
        ∫ s in (0 : ℝ)..1, Real.exp (wonOptTransform N f s / β) :=
  coupled_fixed_point_of_hasDerivAt hβ hf hmax (continuousOn_wonOptTransform N hf.1)
    (fun _ hh ↦ hasDerivAt_wonFunctional hN hf.1 hh)

/-- For any continuous positive probability density `f` on `[0, 1]`, the optimal Best-of-N
transform `bonOptTransform N f` is monotone increasing on `[0, 1]`. -/
theorem bonOptTransform_monoOn (N : ℕ) {f : ℝ → ℝ} (hf : IsContPosDensity f) :
    MonotoneOn (bonOptTransform N f) (Set.Icc (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ hu
  rw [bonOptTransform_def, bonOptTransform_def]
  let φ : ℝ → ℝ := fun v ↦ densityCDF f v ^ (N - 1) * v ^ (N - 1)
  have hF : ContinuousOn (densityCDF f) (Set.Icc (0 : ℝ) 1) := continuousOn_densityCDF hf.1
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
    (hF.pow (N - 1)).mul (continuousOn_id.pow (N - 1))
  have hφ_nn : ∀ v ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ v := fun v hv ↦
    mul_nonneg (pow_nonneg (densityCDF_nonneg (fun t ht ↦ (hf.2.1 t ht).le) hv) _)
      (pow_nonneg hv.1 _)
  have hu12 : IntervalIntegrable φ volume u₁ u₂ :=
    intervalIntegrable_of_continuousOn_Icc hφ_cont hu₁ hu₂
  have hu21 : IntervalIntegrable φ volume u₂ 1 :=
    intervalIntegrable_of_continuousOn_Icc hφ_cont hu₂ (Set.right_mem_Icc.mpr zero_le_one)
  have hadd : (∫ v in u₁..u₂, φ v) + ∫ v in u₂..1, φ v = ∫ v in u₁..1, φ v :=
    intervalIntegral.integral_add_adjacent_intervals hu12 hu21
  have hnn : 0 ≤ ∫ v in u₁..u₂, φ v :=
    intervalIntegral.integral_nonneg hu fun v hv ↦ hφ_nn v ⟨hu₁.1.trans hv.1, hv.2.trans hu₂.2⟩
  have hle : ∫ v in u₂..1, φ v ≤ ∫ v in u₁..1, φ v := by linarith
  exact mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr (sq_nonneg (N : ℝ)))

/-- For any continuous positive probability density `f` on `[0, 1]`, the optimal Worst-of-N
transform `wonOptTransform N f` is monotone increasing on `[0, 1]`. -/
theorem wonOptTransform_monoOn (N : ℕ) {f : ℝ → ℝ} (hf : IsContPosDensity f) :
    MonotoneOn (wonOptTransform N f) (Set.Icc (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ hu
  rw [wonOptTransform_def, wonOptTransform_def]
  let φ : ℝ → ℝ := fun v ↦ (1 - v) ^ (N - 1) * (1 - densityCDF f v) ^ (N - 1)
  have hF : ContinuousOn (densityCDF f) (Set.Icc (0 : ℝ) 1) := continuousOn_densityCDF hf.1
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
    ((continuousOn_const.sub continuousOn_id).pow (N - 1)).mul
      ((continuousOn_const.sub hF).pow (N - 1))
  have hφ_nn : ∀ v ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ v := fun v hv ↦
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hv.2) _)
      (pow_nonneg (sub_nonneg.mpr (densityCDF_le_one hf hv)) _)
  have hu12 : IntervalIntegrable φ volume u₁ u₂ :=
    intervalIntegrable_of_continuousOn_Icc hφ_cont hu₁ hu₂
  have hu21 : IntervalIntegrable φ volume u₂ 1 :=
    intervalIntegrable_of_continuousOn_Icc hφ_cont hu₂ (Set.right_mem_Icc.mpr zero_le_one)
  have hadd : (∫ v in u₁..u₂, φ v) + ∫ v in u₂..1, φ v = ∫ v in u₁..1, φ v :=
    intervalIntegral.integral_add_adjacent_intervals hu12 hu21
  have hnn : 0 ≤ ∫ v in u₁..u₂, φ v :=
    intervalIntegral.integral_nonneg hu fun v hv ↦ hφ_nn v ⟨hu₁.1.trans hv.1, hv.2.trans hu₂.2⟩
  have hle : ∫ v in u₂..1, φ v ≤ ∫ v in u₁..1, φ v := by linarith
  exact mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr (sq_nonneg (N : ℝ)))

private lemma bonFunctional_one_eq {g : ℝ → ℝ} (hg : IsContPosDensity g) :
    bonFunctional 1 g = ∫ u in (0 : ℝ)..1, u * g u := by
  rw [bonFunctional_def]
  have hfub := triangle_fubini (g := fun _ ↦ (1 : ℝ)) (h := g) continuousOn_const hg.1
  have h1 : ∫ v in (0 : ℝ)..1, (1 : ℝ) * ∫ u in (0 : ℝ)..v, g u =
      ∫ u in (0 : ℝ)..1, g u * (1 - u) := by
    rw [hfub]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp [smul_eq_mul]
  have h2 : ∫ u in (0 : ℝ)..1, g u * (1 - u) =
      (∫ u in (0 : ℝ)..1, g u) - ∫ u in (0 : ℝ)..1, u * g u := by
    have heq : (fun u ↦ g u * (1 - u)) = fun u ↦ g u - u * g u := by ext u; ring
    rw [heq, intervalIntegral.integral_sub (f := g) (g := fun u ↦ u * g u)
      (hg.1.intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_id.mul hg.1).intervalIntegrable_of_Icc zero_le_one)]
  have hpow : ∫ u in (0 : ℝ)..1, densityCDF g u ^ 1 * u ^ (1 - 1) =
      ∫ v in (0 : ℝ)..1, (1 : ℝ) * ∫ u in (0 : ℝ)..v, g u := by
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [densityCDF_def]
    simp
  rw [hpow, h1, h2, hg.2.2]
  simp

private lemma wonFunctional_one_eq_bonFunctional_one {g : ℝ → ℝ} (hg : IsContPosDensity g) :
    wonFunctional 1 g = bonFunctional 1 g := by
  rw [wonFunctional_def, bonFunctional_def]
  have hf_int : IntervalIntegrable (fun u ↦ densityCDF g u) volume 0 1 :=
    (continuousOn_densityCDF hg.1).intervalIntegrable_of_Icc zero_le_one
  have heq1 : (fun u ↦ (1 - densityCDF g u) ^ 1 * (1 - u) ^ (1 - 1)) =
      fun u ↦ (1 : ℝ) - densityCDF g u := by ext u; simp
  have heq2 : (fun u ↦ densityCDF g u ^ 1 * u ^ (1 - 1)) = densityCDF g := by ext u; simp
  rw [heq1, heq2, intervalIntegral.integral_sub intervalIntegrable_const hf_int]
  simp

private lemma nonvacuity_exp_density_maximizer :
    let fStar : ℝ → ℝ := fun u ↦ Real.exp u / (Real.exp 1 - 1)
    IsContPosDensity fStar ∧
      ∀ g, IsContPosDensity g →
        bonFunctional 1 g - 1 * densityKL g ≤ bonFunctional 1 fStar - 1 * densityKL fStar := by
  intro fStar
  have hZpos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hexp_int : ∫ u in (0 : ℝ)..1, Real.exp u = Real.exp 1 - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_exp x)
      (Real.continuous_exp.intervalIntegrable 0 1), Real.exp_zero]
  have hfStar : IsContPosDensity fStar := by
    refine ⟨(Real.continuous_exp.div_const _).continuousOn,
      fun u _ ↦ div_pos (Real.exp_pos u) hZpos, ?_⟩
    rw [show (∫ u in (0 : ℝ)..1, fStar u) = (∫ u in (0 : ℝ)..1, Real.exp u) / (Real.exp 1 - 1) by
      exact intervalIntegral.integral_div _ _]
    rw [hexp_int, div_self hZpos.ne']
  refine ⟨hfStar, fun g hg ↦ ?_⟩
  have hobj_eq : ∀ q : ℝ → ℝ, IsContPosDensity q →
      bonFunctional 1 q - 1 * densityKL q =
        ∫ u in (0 : ℝ)..1, q u * (u - Real.log (q u)) := by
    intro q hq
    rw [one_mul, bonFunctional_one_eq hq, densityKL_def]
    have hi1 : IntervalIntegrable (fun u ↦ u * q u) volume 0 1 :=
      (continuousOn_id.mul hq.1).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun u ↦ q u * Real.log (q u)) volume 0 1 :=
      (hq.1.mul (hq.1.log fun u hu ↦ (hq.2.1 u hu).ne')).intervalIntegrable_of_Icc zero_le_one
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring
  rw [hobj_eq g hg, hobj_eq fStar hfStar]
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      g u * (u - Real.log (g u)) ≤
        g u * Real.log (Real.exp 1 - 1) + (fStar u - g u) := by
    intro u hu
    have hgu : 0 < g u := hg.2.1 u hu
    have hgibbs := Real.log_le_sub_one_of_pos (div_pos (hfStar.2.1 u hu) hgu)
    have hlog_div : Real.log (fStar u / g u) =
        u - Real.log (Real.exp 1 - 1) - Real.log (g u) := by
      rw [Real.log_div (hfStar.2.1 u hu).ne' hgu.ne']
      simp only [fStar]
      rw [Real.log_div (Real.exp_pos u).ne' hZpos.ne', Real.log_exp]
    rw [hlog_div] at hgibbs
    have hmul := mul_le_mul_of_nonneg_left hgibbs hgu.le
    rw [mul_sub, mul_sub, mul_sub, mul_div_cancel₀ _ hgu.ne', mul_one] at hmul
    linarith
  have hi_lhs : IntervalIntegrable (fun u ↦ g u * (u - Real.log (g u))) volume 0 1 :=
    (hg.1.mul (continuousOn_id.sub (hg.1.log fun u hu ↦
      (hg.2.1 u hu).ne'))).intervalIntegrable_of_Icc zero_le_one
  have hi_rhs : IntervalIntegrable
      (fun u ↦ g u * Real.log (Real.exp 1 - 1) + (fStar u - g u)) volume 0 1 :=
    ((hg.1.mul continuousOn_const).add (hfStar.1.sub hg.1)).intervalIntegrable_of_Icc
      zero_le_one
  have hmono := intervalIntegral.integral_mono_on zero_le_one hi_lhs hi_rhs hpt
  have hrhs_val : ∫ u in (0 : ℝ)..1, (g u * Real.log (Real.exp 1 - 1) + (fStar u - g u)) =
      Real.log (Real.exp 1 - 1) := by
    rw [intervalIntegral.integral_add (f := fun u ↦ g u * Real.log (Real.exp 1 - 1))
      (g := fun u ↦ fStar u - g u)
      ((hg.1.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
      ((hfStar.1.sub hg.1).intervalIntegrable_of_Icc zero_le_one),
      intervalIntegral.integral_mul_const, hg.2.2, one_mul,
      intervalIntegral.integral_sub (hfStar.1.intervalIntegrable_of_Icc zero_le_one)
        (hg.1.intervalIntegrable_of_Icc zero_le_one), hfStar.2.2, hg.2.2, sub_self, add_zero]
  have hfStar_val : ∫ u in (0 : ℝ)..1, fStar u * (u - Real.log (fStar u)) =
      Real.log (Real.exp 1 - 1) := by
    have hcongr : ∫ u in (0 : ℝ)..1, fStar u * (u - Real.log (fStar u)) =
        ∫ u in (0 : ℝ)..1, fStar u * Real.log (Real.exp 1 - 1) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp only [fStar]
      rw [Real.log_div (Real.exp_pos u).ne' hZpos.ne', Real.log_exp]
      ring
    rw [hcongr, intervalIntegral.integral_mul_const, hfStar.2.2, one_mul]
  linarith

/-- Non-vacuity witness for `cor_coupled_bon`: at `N = 1`, `β = 1`, the truncated exponential
density `f*(u) = exp(u) / (exp 1 - 1)` is a continuous positive probability density on `[0, 1]`
globally maximizing `bonFunctional 1 g - β * densityKL g`. -/
theorem nonvacuity_cor_coupled_bon :
    ∃ (N : ℕ) (β : ℝ) (f : ℝ → ℝ),
      0 < N ∧ 0 < β ∧ IsContPosDensity f ∧
        ∀ g, IsContPosDensity g →
          bonFunctional N g - β * densityKL g ≤ bonFunctional N f - β * densityKL f :=
  ⟨1, 1, fun u ↦ Real.exp u / (Real.exp 1 - 1), zero_lt_one, zero_lt_one,
    nonvacuity_exp_density_maximizer⟩

/-- Non-vacuity witness for `cor_coupled_won`: at `N = 1`, `β = 1`, the truncated exponential
density `f*(u) = exp(u) / (exp 1 - 1)` is a continuous positive probability density on `[0, 1]`
globally maximizing `wonFunctional 1 g - β * densityKL g`. -/
theorem nonvacuity_cor_coupled_won :
    ∃ (N : ℕ) (β : ℝ) (f : ℝ → ℝ),
      0 < N ∧ 0 < β ∧ IsContPosDensity f ∧
        ∀ g, IsContPosDensity g →
          wonFunctional N g - β * densityKL g ≤ wonFunctional N f - β * densityKL f := by
  refine ⟨1, 1, fun u ↦ Real.exp u / (Real.exp 1 - 1), zero_lt_one, zero_lt_one,
    nonvacuity_exp_density_maximizer.1, fun g hg ↦ ?_⟩
  rw [wonFunctional_one_eq_bonFunctional_one hg,
    wonFunctional_one_eq_bonFunctional_one nonvacuity_exp_density_maximizer.1]
  exact nonvacuity_exp_density_maximizer.2 g hg

end CoupledFixedPoint

section ExponentialTilting

/-- At `t = 0`, the exponential tilting reward transformation is identically `1`. -/
theorem expTiltTransform_zero (u : ℝ) : expTiltTransform 0 u = 1 := by
  simp [expTiltTransform_def]

/-- For every `t ≠ 0`, the exponential tilting transformation `u ↦ sign(t) * exp(t * u)` is
strictly monotone increasing on `ℝ`. -/
theorem strictMono_expTiltTransform {t : ℝ} (ht : t ≠ 0) : StrictMono (expTiltTransform t) := by
  intro u₁ u₂ hu
  rw [expTiltTransform_def, expTiltTransform_def]
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hnot : ¬ (0 ≤ t) := not_le.mpr hlt
    simp only [hnot, ↓reduceIte, neg_mul, one_mul, neg_lt_neg_iff]
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hu hlt)
  · simp only [hgt.le, ↓reduceIte, one_mul]
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hu hgt)

/-- For every `t : ℝ`, the exponential tilting transformation `expTiltTransform t` is
continuous on `ℝ`. -/
theorem continuous_expTiltTransform (t : ℝ) : Continuous (expTiltTransform t) := by
  have hfn : expTiltTransform t =
      fun u ↦ (if 0 ≤ t then (1 : ℝ) else -1) * Real.exp (t * u) :=
    funext (expTiltTransform_def t)
  rw [hfn]
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

end ExponentialTilting

end Papers.arxiv_2412_19792

end
