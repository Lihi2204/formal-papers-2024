module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Pedro Pérez-Aros,
   Emilio Vilches, "A Newton-Like Dynamical System for Nonsmooth and Nonconvex Optimization",
   arXiv:2412.05952, https://arxiv.org/abs/2412.05952. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05952.Envelope
public import Papers.arxiv_2412_05952.WellPosednessPrep
public import PaperLib.Analysis.Convolution.HolderMollifier
public import PaperLib.Analysis.Variational.WeakStarCompactness

import PaperLib.Analysis.ODE.LebesgueGronwall
import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Energetic Solutions and Weak `L²` Subdifferential Limits (`arXiv:2412.05952`)

Monotone and antitone almost-everywhere differentiation with fundamental-theorem inequalities,
energetic descent for conservative Newton-like solutions (`energetic_of_conservative`), and the
weak `L²` subdifferential closedness lemmas for primal lower regular functions
(`[MR2252239, Lemma 1.9]`) and radial Clarke mollifications.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2412_05952

section MonotoneDifferentiation

private noncomputable def clampOn (f : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  f (max a (min t b))

private lemma clampOn_monotone {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : MonotoneOn f (Icc a b)) : Monotone (clampOn f a b) := fun _ _ hst ↦
  hf ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩ (max_le_max_left a (min_le_min_right b hst))

private lemma clampOn_eqOn_Icc {f : ℝ → ℝ} {a b : ℝ} : EqOn (clampOn f a b) f (Icc a b) :=
  fun _ ht ↦ by simp [clampOn, min_eq_left ht.2, max_eq_right ht.1]

private lemma clampOn_ae_hasDerivAt_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : MonotoneOn f (Icc a b)) :
    ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      HasDerivAt f (((clampOn_monotone hab hf).stieltjesFunction.measure.rnDeriv
        volume t).toReal) t ∧
      (clampOn_monotone hab hf).stieltjesFunction.measure.rnDeriv volume t < ⊤ := by
  have hg := clampOn_monotone hab hf
  filter_upwards [ae_restrict_of_ae hg.ae_hasDerivAt,
    ae_restrict_of_ae (Measure.rnDeriv_lt_top hg.stieltjesFunction.measure volume),
    ae_restrict_mem measurableSet_Ioo] with t hdt htop ht
  refine ⟨hdt.congr_of_eventuallyEq ?_, htop⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact (clampOn_eqOn_Icc (Ioo_subset_Icc_self hs)).symm

private lemma clampOn_stieltjes_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : MonotoneOn f (Icc a b)) :
    (clampOn_monotone hab hf).stieltjesFunction b -
      (clampOn_monotone hab hf).stieltjesFunction a ≤ f b - f a := by
  have hg := clampOn_monotone hab hf
  have h_b : hg.stieltjesFunction b = f b := by
    rw [Monotone.stieltjesFunction_eq]
    refine tendsto_nhds_unique_of_eventuallyEq (hg.tendsto_rightLim b) tendsto_const_nhds
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : b < t) ↦ ?_)
    simp [clampOn, min_eq_right ht.le, max_eq_right hab]
  have h_a : f a ≤ hg.stieltjesFunction a := by
    rw [Monotone.stieltjesFunction_eq]
    exact (le_of_eq (by simp [clampOn, min_eq_left hab])).trans (hg.le_rightLim le_rfl)
  linarith

private lemma clampOn_deriv_bound {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : MonotoneOn f (Icc a b)) :
    AEStronglyMeasurable (deriv f) (volume.restrict (Ioc a b)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc a b)), 0 ≤ deriv f t) ∧
      ∫⁻ t in Ioc a b, ENNReal.ofReal (deriv f t) ∂volume ≤ ENNReal.ofReal (f b - f a) := by
  have hg := clampOn_monotone hab hf
  set μ : Measure ℝ := hg.stieltjesFunction.measure
  have h_ae : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      deriv f t = (μ.rnDeriv volume t).toReal ∧ μ.rnDeriv volume t < ⊤ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [clampOn_ae_hasDerivAt_Ioo hab hf] with t ⟨hdt, htop⟩
    exact ⟨hdt.deriv, htop⟩
  refine ⟨((Measure.measurable_rnDeriv μ volume).ennreal_toReal.aestronglyMeasurable).congr
      (h_ae.mono fun _ h ↦ h.1.symm), h_ae.mono fun _ h ↦ h.1 ▸ ENNReal.toReal_nonneg, ?_⟩
  have h_eq : ∫⁻ t in Ioc a b, ENNReal.ofReal (deriv f t) = ∫⁻ t in Ioc a b, μ.rnDeriv volume t :=
    lintegral_congr_ae (h_ae.mono fun t ⟨hder, htop⟩ ↦ by
      dsimp only; rw [hder, ENNReal.ofReal_toReal htop.ne])
  rw [h_eq, ← withDensity_apply (μ.rnDeriv volume) measurableSet_Ioc]
  exact (Measure.withDensity_rnDeriv_le μ volume (Ioc a b)).trans
    ((hg.stieltjesFunction.measure_Ioc a b).symm ▸
      ENNReal.ofReal_le_ofReal (clampOn_stieltjes_le hab hf))

/-- A function monotone on `[a, b]` (`a ≤ b`) is differentiable a.e. on `[a, b]` with
nonnegative derivative. -/
theorem monotoneOn_ae_hasDerivAt {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : MonotoneOn f (Icc a b)) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), HasDerivAt f (deriv f t) t ∧ 0 ≤ deriv f t := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [clampOn_ae_hasDerivAt_Ioo hab hf] with t ⟨hdt, _⟩
  exact ⟨hdt.deriv ▸ hdt, hdt.deriv ▸ ENNReal.toReal_nonneg⟩

/-- The derivative of a function monotone on `[a, b]` (`a ≤ b`) is interval integrable on
`a..b`. -/
theorem monotoneOn_intervalIntegrable_deriv {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : MonotoneOn f (Icc a b)) : IntervalIntegrable (deriv f) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  obtain ⟨h_aem, h_nn, h_lint⟩ := clampOn_deriv_bound hab hf
  have h_eq : ∫⁻ t in Ioc a b, ‖deriv f t‖ₑ ∂volume =
      ∫⁻ t in Ioc a b, ENNReal.ofReal (deriv f t) ∂volume :=
    lintegral_congr_ae (h_nn.mono fun t ht ↦ by
      dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ht])
  exact ⟨h_aem, show ∫⁻ t in Ioc a b, ‖deriv f t‖ₑ ∂volume < ⊤ from
    h_eq ▸ h_lint.trans_lt ENNReal.ofReal_lt_top⟩

/-- Fundamental-theorem inequality for a function monotone on `[a, b]`:
`∫ s in a..b, deriv f s ≤ f b - f a`. -/
theorem monotoneOn_integral_deriv_le_sub {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : MonotoneOn f (Icc a b)) : ∫ s in a..b, deriv f s ≤ f b - f a := by
  obtain ⟨_, h_nn, h_lint⟩ := clampOn_deriv_bound hab hf
  have h_int := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
    (monotoneOn_intervalIntegrable_deriv hab hf)
  have h_ofReal : ENNReal.ofReal (∫ s in a..b, deriv f s) ≤ ENNReal.ofReal (f b - f a) := by
    rwa [intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal h_int h_nn]
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2
    (hf (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab))).1 h_ofReal

/-- A function antitone on `[a, b]` (`a ≤ b`) is differentiable a.e. on `[a, b]` with
nonpositive derivative. -/
theorem antitoneOn_ae_hasDerivAt {V : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hV : AntitoneOn V (Icc a b)) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), HasDerivAt V (deriv V t) t ∧ deriv V t ≤ 0 := by
  have hneg : MonotoneOn (-V) (Icc a b) := fun _ hx _ hy h ↦ neg_le_neg (hV hx hy h)
  filter_upwards [monotoneOn_ae_hasDerivAt hab hneg] with t ⟨hdt, hnn⟩
  have hVt : HasDerivAt V (-deriv (-V) t) t := by simpa [Function.comp_def] using hdt.neg
  exact ⟨hVt.deriv ▸ hVt, by linarith [hVt.deriv]⟩

/-- The derivative of a function antitone on `[a, b]` (`a ≤ b`) is interval integrable on
`a..b`. -/
theorem antitoneOn_intervalIntegrable_deriv {V : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hV : AntitoneOn V (Icc a b)) : IntervalIntegrable (deriv V) volume a b := by
  have hneg : MonotoneOn (-V) (Icc a b) := fun _ hx _ hy h ↦ neg_le_neg (hV hx hy h)
  have h_eq : deriv V = fun t ↦ -deriv (-V) t := funext fun t ↦ by
    change deriv V t = -deriv (fun s ↦ -V s) t
    rw [show (fun s ↦ -V s) = -V from rfl, deriv.neg, neg_neg]
  exact h_eq ▸ (monotoneOn_intervalIntegrable_deriv hab hneg).neg

/-- Fundamental-theorem inequality for a function antitone on `[a, b]`:
`∫ s in a..b, (-deriv V s) ≤ V a - V b`. -/
theorem antitoneOn_integral_neg_deriv_le_sub {V : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hV : AntitoneOn V (Icc a b)) : ∫ s in a..b, (-deriv V s) ≤ V a - V b := by
  have hneg : MonotoneOn (-V) (Icc a b) := fun _ hx _ hy h ↦ neg_le_neg (hV hx hy h)
  have h_eq : (fun s ↦ -deriv V s) = deriv (-V) := funext fun t ↦ by
    change -deriv V t = deriv (fun s ↦ -V s) t
    rw [show (fun s ↦ -V s) = -V from rfl, deriv.neg]
  have hle := monotoneOn_integral_deriv_le_sub hab hneg
  rw [← h_eq] at hle; change ∫ s in a..b, -deriv V s ≤ -V b - -V a at hle; linarith

/-- A function antitone on `[T, ∞)` is differentiable a.e. on `(T, ∞)` with nonpositive
derivative. -/
theorem antitoneOn_Ici_ae_hasDerivAt {T : ℝ} {V : ℝ → ℝ} (hV : AntitoneOn V (Ici T)) :
    ∀ᵐ t ∂(volume.restrict (Ioi T)), HasDerivAt V (deriv V t) t ∧ deriv V t ≤ 0 := by
  have hIoi : Ioi T = ⋃ n : ℕ, Ioo T (T + (n : ℝ) + 1) := by
    ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_gt (t - T); ⟨n, ht, by linarith⟩,
      fun ⟨_, ht, _⟩ ↦ ht⟩
  rw [hIoi, ae_restrict_iUnion_iff]
  exact fun n ↦ ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
    (antitoneOn_ae_hasDerivAt (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (hV.mono fun _ hs ↦ hs.1))

section EnergeticDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Along a `ρ`-energetic solution, `t ↦ (objFun φ₁ φ₂ (x t)).toReal` is nonincreasing on
`[0, ∞)`. -/
theorem IsEnergeticWith.antitoneOn_toReal_objFun {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {ρ : ℝ} {x : ℝ → E}
    (hbot : ∀ z, φ₁ z ≠ ⊥) (htop : objFun φ₁ φ₂ x₀ ≠ ⊤)
    (h_en : IsEnergeticWith φ₁ φ₂ F x₀ ρ x) :
    AntitoneOn (fun t ↦ (objFun φ₁ φ₂ (x t)).toReal) (Ici 0) := fun s hs t _ hst ↦ by
  have hρ := (isEnergeticWith_iff.1 h_en).2.1
  have hnn : 0 ≤ ρ * ∫ τ in s..t, ‖deriv x τ‖ ^ 2 :=
    mul_nonneg hρ.le (intervalIntegral.integral_nonneg hst fun _ _ ↦ sq_nonneg _)
  linarith [h_en.integral_le_sub_toReal hbot htop hs hst]

/-- Almost everywhere on `(0, ∞)`, a `ρ`-energetic solution satisfies
`ρ * ‖ẋ(t)‖² ≤ -d/dt (φ ∘ x)(t)`. -/
theorem IsEnergeticWith.ae_mul_norm_deriv_sq_le_neg_deriv_objFun
    {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E} {x₀ : E} {ρ : ℝ} {x : ℝ → E}
    (hbot : ∀ z, φ₁ z ≠ ⊥) (htop : objFun φ₁ φ₂ x₀ ≠ ⊤)
    (h_en : IsEnergeticWith φ₁ φ₂ F x₀ ρ x) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ρ * ‖deriv x t‖ ^ 2 ≤ -deriv (fun s ↦ (objFun φ₁ φ₂ (x s)).toReal) t := by
  let V : ℝ → ℝ := fun s ↦ (objFun φ₁ φ₂ (x s)).toReal
  have h_ae_V := antitoneOn_Ici_ae_hasDerivAt (h_en.antitoneOn_toReal_objFun hbot htop)
  have hIoi : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (0 : ℝ) ((n : ℝ) + 1) := by
    ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun ht ↦ ⟨Nat.floor t, ht, Nat.lt_floor_add_one t⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
  rw [hIoi, ae_restrict_iUnion_iff]
  intro n
  have hb : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hf_int : IntegrableOn (fun τ ↦ ρ * ‖deriv x τ‖ ^ 2) (Ioo 0 ((n : ℝ) + 1)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).1
      ((h_en.intervalIntegrable_norm_deriv_sq le_rfl hb).const_mul ρ)
  have h_V_n : ∀ᵐ t ∂(volume.restrict (Ioo 0 ((n : ℝ) + 1))), HasDerivAt V (deriv V t) t :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self (h_ae_V.mono fun _ h ↦ h.1)
  filter_upwards [MeasureTheory.ae_tendsto_inv_mul_setIntegral_Ioo_right hf_int,
    h_V_n, ae_restrict_mem measurableSet_Ioo] with t ht_leb ht_V ht_mem
  have h_add : Tendsto (fun δ : ℝ ↦ t + δ) (𝓝[>] (0 : ℝ)) (𝓝[≠] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((continuous_const_add t).tendsto 0).mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) ↦ ne_of_gt (by linarith))
  have h_rhs_tend : Tendsto (fun δ : ℝ ↦ -(δ⁻¹ * (V (t + δ) - V t))) (𝓝[>] (0 : ℝ))
      (𝓝 (-deriv V t)) :=
    (((hasDerivAt_iff_tendsto_slope.1 ht_V).comp h_add).congr fun δ ↦ by
      simp [slope_def_field, div_eq_inv_mul, add_sub_cancel_left]).neg
  have h_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      δ⁻¹ * ∫ τ in Ioo t (t + δ), ρ * ‖deriv x τ‖ ^ 2 ≤ -(δ⁻¹ * (V (t + δ) - V t)) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hint_eq : ∫ τ in Ioo t (t + δ), ρ * ‖deriv x τ‖ ^ 2 =
        ρ * ∫ τ in t..(t + δ), ‖deriv x τ‖ ^ 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_const_mul]
    rw [hint_eq, show -(δ⁻¹ * (V (t + δ) - V t)) = δ⁻¹ * (V t - V (t + δ)) by ring]
    exact mul_le_mul_of_nonneg_left
      (h_en.integral_le_sub_toReal hbot htop ht_mem.1.le (by linarith)) (inv_nonneg.2 hδ.le)
  exact le_of_tendsto_of_tendsto ht_leb h_rhs_tend h_ev

end EnergeticDerivative

end MonotoneDifferentiation

section ConservativeEnergetic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At a primal lower regular point `z` of `f`, every extended-real Clarke subgradient belongs
to the Fréchet subdifferential. -/
lemma innerFrechetSubdiff_of_mem_innerErealClarkeSubdiff_of_isPlrAt
    {f : E → EReal} {z ζ : E} (hplr : IsPlrAt f z)
    (hζ : ζ ∈ VariationalAnalysis.innerErealClarkeSubdiff f z) :
    ζ ∈ VariationalAnalysis.innerFrechetSubdiff f z := by
  obtain ⟨c, hplrW⟩ := isPlrAt_iff.1 hplr
  obtain ⟨hc, ε, hε, _, _, hineq⟩ := isPlrAtWith_iff.1 hplrW
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨innerErealClarkeSubdiff_ne_bot hζ, innerErealClarkeSubdiff_ne_top hζ, fun eps heps ↦ ?_⟩
  refine ⟨min ε (eps / (c * (1 + ‖ζ‖) + 1)), lt_min hε (div_pos heps (by positivity)),
    fun y hy ↦ ?_⟩
  have hy_ball : y ∈ ball z ε := Metric.mem_ball.2 <| by
    rw [dist_eq_norm]; exact hy.trans_le (min_le_left _ _)
  have hplr_y := hineq z (Metric.mem_ball_self hε) ζ hζ y hy_ball
  have hquad : c * (1 + ‖ζ‖) * ‖y - z‖ ^ 2 ≤ eps * ‖y - z‖ := by
    have hle : ‖y - z‖ ≤ eps / (c * (1 + ‖ζ‖) + 1) := hy.le.trans (min_le_right _ _)
    have h1 : c * (1 + ‖ζ‖) * ‖y - z‖ ≤ eps :=
      (mul_le_mul_of_nonneg_left hle (by positivity)).trans <| by
        rw [← mul_div_assoc, mul_comm (c * (1 + ‖ζ‖)) eps, mul_div_assoc]
        exact mul_le_of_le_one_right heps.le ((div_le_one (by positivity)).2 (by linarith))
    rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  exact (EReal.coe_le_coe_iff.2 (by linarith)).trans hplr_y

variable [FiniteDimensional ℝ E]

private lemma memLp_deriv_of_graphicalDeriv_lowerDefinite {F : E → E} {Ω : Set E} {ρ b : ℝ}
    {x v₁ v₂ : ℝ → E} (hρ : 0 < ρ) (hld : IsLowerDefiniteOn F Ω ρ) (hb : 0 ≤ b)
    (hx_ac : ODE.IsAbsolutelyContinuousOn x 0 b) (hx_mem : ∀ t ∈ Icc (0 : ℝ) b, x t ∈ Ω)
    (hv₁ : MemLp v₁ 2 (volume.restrict (Icc 0 b)))
    (hv₂ : MemLp v₂ 2 (volume.restrict (Icc 0 b)))
    (hgd : ∀ᵐ t ∂(volume.restrict (Icc 0 b)),
      -(v₁ t + v₂ t) ∈ graphicalDerivSingle F (x t) (deriv x t)) :
    MemLp (deriv x) 2 (volume.restrict (Icc 0 b)) := by
  have hdx_aem : AEStronglyMeasurable (deriv x) (volume.restrict (Icc 0 b)) := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).1
      (hx_ac.intervalIntegrable_deriv hb)).aestronglyMeasurable
  refine ((hv₁.add hv₂).const_smul ρ⁻¹).of_le hdx_aem ?_
  filter_upwards [hgd, ae_restrict_mem measurableSet_Icc] with t hgd_t ht_mem
  have hld_t := (isLowerDefiniteOn_iff.1 hld) (x t) (hx_mem t ht_mem) (deriv x t) _ hgd_t
  have hcs : ⟪-(v₁ t + v₂ t), deriv x t⟫_ℝ ≤ ‖v₁ t + v₂ t‖ * ‖deriv x t‖ := by
    rw [← norm_neg (v₁ t + v₂ t)]; exact real_inner_le_norm _ _
  have hineq : ρ * ‖deriv x t‖ ^ 2 ≤ ‖v₁ t + v₂ t‖ * ‖deriv x t‖ := hld_t.trans hcs
  change ‖deriv x t‖ ≤ ‖ρ⁻¹ • (v₁ t + v₂ t)‖
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
  by_cases h0 : deriv x t = 0
  · rw [h0, norm_zero]; positivity
  · exact (le_inv_mul_iff₀ hρ).2 (by nlinarith [norm_pos_iff.2 h0])

private lemma chain_rule_clarke_on_Icc {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : IsLocallyLipschitzOn f Ω) (hcons : IsClarkeConservativeOn f Ω)
    {x : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hx_ac : ODE.IsAbsolutelyContinuousOn x a b)
    (hx_mem : ∀ t ∈ Icc a b, x t ∈ Ω) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)),
      ∀ v ∈ VariationalAnalysis.clarkeGradSubdiff f (x t),
        deriv (f ∘ x) t = ⟪v, deriv x t⟫_ℝ := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [Measure.restrict_eq_zero.2 (measure_singleton a)]
  set L : ℝ := b - a
  have hL : 0 < L := sub_pos.2 hlt
  let y : ℝ → E := fun s ↦ x (a + L * s)
  have hy_ac : ODE.IsAbsolutelyContinuousOn y 0 1 := by
    obtain ⟨vx, hvx_int, hx_rep⟩ := hx_ac
    have h1 : IntervalIntegrable (fun t ↦ vx (a + t)) volume 0 L := by
      simpa [add_zero, show a + L = b by ring] using hvx_int.comp_add_left a
    have h2 : IntervalIntegrable (fun s ↦ vx (a + L * s)) volume 0 1 := by
      simpa [zero_div, div_self hL.ne'] using h1.comp_mul_left (c := L)
    refine ⟨fun s ↦ L • vx (a + L * s), h2.smul L, fun s hs ↦ ?_⟩
    have hmem : a + L * s ∈ Icc a b := ⟨by linarith [mul_nonneg hL.le hs.1], by nlinarith [hs.2]⟩
    have hint_eq : ∫ r in (0 : ℝ)..s, L • vx (a + L * r) = ∫ u in a..(a + L * s), vx u := by
      rw [intervalIntegral.integral_smul,
        intervalIntegral.integral_comp_mul_left (fun t ↦ vx (a + t)) hL.ne', mul_zero,
        ← mul_smul, mul_inv_cancel₀ hL.ne', one_smul,
        intervalIntegral.integral_comp_add_left vx a, add_zero]
    rw [hint_eq]
    simpa [y, mul_zero, add_zero] using hx_rep (a + L * s) hmem
  have hy_mem : ∀ s ∈ Icc (0 : ℝ) 1, y s ∈ Ω := fun s hs ↦
    hx_mem (a + L * s) ⟨by linarith [mul_nonneg hL.le hs.1], by nlinarith [hs.2]⟩
  have h_ae_y := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
    ((chain_rule_clarke_on hΩ hf).1 hcons y hy_ac hy_mem)
  have h_ae_x_Ioo : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      ∀ v ∈ VariationalAnalysis.clarkeGradSubdiff f (x t),
        deriv (f ∘ x) t = ⟪v, deriv x t⟫_ℝ := by
    let P : ℝ → Prop := fun s ↦ ∀ v ∈ VariationalAnalysis.clarkeGradSubdiff f (y s),
      deriv (f ∘ y) s = ⟪v, deriv y s⟫_ℝ
    let N₀ : Set ℝ := {s | ¬ P s} ∩ Ioo 0 1
    have hN₀ : volume N₀ = 0 := by
      rwa [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at h_ae_y
    let N₁ : Set ℝ := (fun t ↦ L⁻¹ * (t - a)) ⁻¹' N₀
    have hN₁_eq : N₁ = {t | ¬ P ((t - a) / L)} ∩ Ioo a b := by
      ext t
      simp only [N₁, N₀, mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_Ioo, div_eq_inv_mul]
      refine and_congr_right fun _ ↦ ?_
      rw [mul_pos_iff_of_pos_left (inv_pos.2 hL), inv_mul_lt_iff₀ hL, mul_one,
        sub_lt_iff_lt_add']
      dsimp [L]
      exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hN₁_vol : volume N₁ = 0 := by
      have hcomp : (fun t : ℝ ↦ L⁻¹ * (t - a)) = (fun u ↦ L⁻¹ * u) ∘ (fun t ↦ (-a) + t) := by
        ext t; simp [sub_eq_add_neg, add_comm]
      rw [show N₁ = (fun t ↦ (-a) + t) ⁻¹' ((fun u ↦ L⁻¹ * u) ⁻¹' N₀) by
          rw [← preimage_comp, ← hcomp],
        measure_preimage_add volume (-a), Real.volume_preimage_mul_left (inv_ne_zero hL.ne'),
        hN₀, mul_zero]
    have h_ae_P : ∀ᵐ t ∂(volume.restrict (Ioo a b)), P ((t - a) / L) := by
      rwa [ae_iff, Measure.restrict_apply' measurableSet_Ioo, ← hN₁_eq]
    have hfx_ac := isAbsolutelyContinuousOn_comp_of_locallyLipschitzOn hf hab hx_ac hx_mem
    filter_upwards [h_ae_P, ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (hx_ac.ae_hasDerivAt_deriv hab),
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (hfx_ac.ae_hasDerivAt_deriv hab)] with t htP hdxt hfx_t v hv
    set s : ℝ := (t - a) / L
    have hts : a + L * s = t := by dsimp [s]; field_simp [hL.ne']; ring
    have haff : HasDerivAt (fun r : ℝ ↦ a + L * r) L s := by
      simpa using ((hasDerivAt_id s).const_mul L).const_add a
    have hdx_s : HasDerivAt x (deriv x t) (a + L * s) := hts ▸ hdxt
    have hfx_s : HasDerivAt (f ∘ x) (deriv (f ∘ x) t) (a + L * s) := hts ▸ hfx_t
    have hdy_s : deriv y s = L • deriv x t := (hdx_s.scomp s haff).deriv
    have hdfy_s : deriv (f ∘ y) s = L * deriv (f ∘ x) t := by
      change deriv ((f ∘ x) ∘ (fun r : ℝ ↦ a + L * r)) s = L * deriv (f ∘ x) t
      rw [(hfx_s.comp s haff).deriv, mul_comm]
    have hvs := htP v (by simpa [y, hts] using hv)
    rw [hdfy_s, hdy_s, real_inner_smul_right] at hvs
    exact mul_left_cancel₀ hL.ne' hvs
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at h_ae_x_Ioo

omit [FiniteDimensional ℝ E] in
private lemma energetic_ineq_of_deriv_le {φ₁ : E → EReal} {φ₂ : E → ℝ} {x : ℝ → E}
    {V : ℝ → ℝ} {ρ b s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hdx_lp : MemLp (deriv x) 2 (volume.restrict (Icc 0 b)))
    (h_deriv_ineq : ∀ᵐ τ ∂(volume.restrict (Icc 0 b)), ρ * ‖deriv x τ‖ ^ 2 ≤ -deriv V τ)
    (hV_int : IntervalIntegrable (deriv V) volume s t)
    (hV_sub : ∫ τ in s..t, (-deriv V τ) ≤ V s - V t)
    (hs_bot : objFun φ₁ φ₂ (x s) ≠ ⊥) (hs_top : objFun φ₁ φ₂ (x s) ≠ ⊤)
    (ht_bot : objFun φ₁ φ₂ (x t) ≠ ⊥) (ht_top : objFun φ₁ φ₂ (x t) ≠ ⊤)
    (hVs : V s = (objFun φ₁ φ₂ (x s)).toReal) (hVt : V t = (objFun φ₁ φ₂ (x t)).toReal) :
    ((ρ * ∫ τ in s..t, ‖deriv x τ‖ ^ 2 : ℝ) : EReal) + objFun φ₁ φ₂ (x t) ≤
      objFun φ₁ φ₂ (x s) := by
  have hint : IntegrableOn (fun τ ↦ ‖deriv x τ‖ ^ 2) (Icc 0 b) volume :=
    (hdx_lp.integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (Eventually.of_forall fun τ ↦ by simp)
  have h_norm_int : IntervalIntegrable (fun τ ↦ ρ * ‖deriv x τ‖ ^ 2) volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    exact (hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs htb))).const_mul ρ
  have h_ae_st : ∀ᵐ τ ∂(volume.restrict (Ioc s t)), ρ * ‖deriv x τ‖ ^ 2 ≤ -deriv V τ :=
    ae_restrict_of_ae_restrict_of_subset
      ((Ioc_subset_Icc_self (a := s) (b := t)).trans (Icc_subset_Icc hs htb)) h_deriv_ineq
  have h1 := MeasureTheory.integral_mono_ae
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 h_norm_int)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 hV_int.neg) h_ae_st
  simp_rw [← intervalIntegral.integral_of_le hst] at h1
  have h_int_le : ρ * ∫ τ in s..t, ‖deriv x τ‖ ^ 2 ≤ V s - V t := by
    rw [← intervalIntegral.integral_const_mul]; exact h1.trans hV_sub
  rw [← EReal.coe_toReal hs_top hs_bot, ← EReal.coe_toReal ht_top ht_bot,
    ← EReal.coe_add, EReal.coe_le_coe_iff, ← hVs, ← hVt]
  linarith

private lemma energetic_on_Icc_of_locallyBddAbove {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {ρ b : ℝ} {x : ℝ → E}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (hρ : 0 < ρ) (hld : IsLowerDefiniteOn F Ω ρ)
    (hsol : IsNewtonSolution φ₁ φ₂ F x₀ x) (hcons : IsClarkeConservativeOn φ₂ Ω)
    (hbdd : ∀ z ∈ Ω, ∃ U ∈ 𝓝 z, ∃ M : ℝ, ∀ y ∈ U, φ₁ y ≤ (M : EReal))
    (hb : 0 ≤ b) (hx_mem : ∀ t ∈ Icc (0 : ℝ) b, x t ∈ Ω) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ (objFun φ₁ φ₂ (x t)).toReal) 0 b ∧
      MemLp (deriv x) 2 (volume.restrict (Icc 0 b)) ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ b →
        ((ρ * ∫ τ in s..t, ‖deriv x τ‖ ^ 2 : ℝ) : EReal) + objFun φ₁ φ₂ (x t) ≤
          objFun φ₁ φ₂ (x s) := by
  obtain ⟨h₁_top, h₁_lip⟩ :=
    isLocallyLipschitzOn_toReal_of_isPlrOn_of_locallyBddAbove hstand.isOpen_Ω hstand.ne_bot
      hstand.plr₁ hbdd
  rcases isNewtonSolution_iff.1 hsol with ⟨_, hx_ac, v₁, v₂, hv_lp, hv_ae⟩
  have h1_ac := isAbsolutelyContinuousOn_comp_of_locallyLipschitzOn h₁_lip hb (hx_ac b hb) hx_mem
  have h2_ac :=
    isAbsolutelyContinuousOn_comp_of_locallyLipschitzOn hstand.lip₂ hb (hx_ac b hb) hx_mem
  have hV_ac : ODE.IsAbsolutelyContinuousOn (fun t ↦ (objFun φ₁ φ₂ (x t)).toReal) 0 b := by
    obtain ⟨w₁, hw₁, hr₁⟩ := h1_ac; obtain ⟨w₂, hw₂, hr₂⟩ := h2_ac
    refine ⟨fun t ↦ w₁ t + w₂ t, hw₁.add hw₂, fun t ht ↦ ?_⟩
    have hsub : uIcc 0 t ⊆ uIcc 0 b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hb]; exact Icc_subset_Icc_right ht.2
    have heq_t := toReal_objFun (φ₂ := φ₂) (hstand.ne_bot (x t)) (h₁_top (x t) (hx_mem t ht))
    have heq_0 := toReal_objFun (φ₂ := φ₂) (hstand.ne_bot (x 0))
      (h₁_top (x 0) (hx_mem 0 (left_mem_Icc.2 hb)))
    change (objFun φ₁ φ₂ (x t)).toReal =
      (objFun φ₁ φ₂ (x 0)).toReal + ∫ s in (0 : ℝ)..t, (w₁ s + w₂ s)
    have h1 := hr₁ t ht; have h2 := hr₂ t ht
    dsimp only [Function.comp_def] at h1 h2
    rw [heq_t, heq_0, h1, h2,
      intervalIntegral.integral_add (hw₁.mono_set hsub) (hw₂.mono_set hsub)]
    ring
  have hv_icc := ae_restrict_of_ae_restrict_of_subset
    (Icc_subset_Ici_self : Icc (0 : ℝ) b ⊆ Ici 0) hv_ae
  have hdx_lp := memLp_deriv_of_graphicalDeriv_lowerDefinite hρ hld hb (hx_ac b hb) hx_mem
    (hv_lp b hb).1 (hv_lp b hb).2 (hv_icc.mono fun _ h ↦ h.2.2)
  refine ⟨hV_ac, hdx_lp, fun s t hs hst htb ↦ ?_⟩
  let V : ℝ → ℝ := fun τ ↦ (objFun φ₁ φ₂ (x τ)).toReal
  have h_chain2 :=
    chain_rule_clarke_on_Icc hstand.isOpen_Ω hstand.lip₂ hcons hb (hx_ac b hb) hx_mem
  have h_deriv_ineq : ∀ᵐ τ ∂(volume.restrict (Icc 0 b)), ρ * ‖deriv x τ‖ ^ 2 ≤ -deriv V τ := by
    filter_upwards [hv_icc, h_chain2, (hx_ac b hb).ae_hasDerivAt_deriv hb,
      h1_ac.ae_hasDerivAt_deriv hb, h2_ac.ae_hasDerivAt_deriv hb,
      hV_ac.ae_hasDerivAt_deriv hb, ae_restrict_mem measurableSet_Icc] with
        τ hτ hcr2 hdx h1d h2d hVd hτ_mem
    have hfin_nhds : ∀ᶠ u in 𝓝 τ, φ₁ (x u) ≠ ⊥ ∧ φ₁ (x u) ≠ ⊤ :=
      (hdx.continuousAt.tendsto.eventually
        (hstand.isOpen_Ω.mem_nhds (hx_mem τ hτ_mem))).mono fun u hu ↦
          ⟨hstand.ne_bot (x u), h₁_top (x u) hu⟩
    have hd1_eq := lemma_chain_rule hfin_nhds hdx h1d
      (innerFrechetSubdiff_of_mem_innerErealClarkeSubdiff_of_isPlrAt
        (isPlrOn_iff.1 hstand.plr₁ (x τ) (hx_mem τ hτ_mem)) hτ.1)
    have hV_ev : V =ᶠ[𝓝 τ] (fun u ↦ (φ₁ (x u)).toReal + φ₂ (x u)) :=
      hfin_nhds.mono fun _ hu ↦ toReal_objFun hu.1 hu.2
    have hdV_eq : deriv V τ = ⟪v₁ τ + v₂ τ, deriv x τ⟫_ℝ := by
      rw [((h1d.add h2d).congr_of_eventuallyEq hV_ev).deriv, hd1_eq, hcr2 (v₂ τ) hτ.2.1,
        inner_add_left]
    have hld_τ := (isLowerDefiniteOn_iff.1 hld) (x τ) (hx_mem τ hτ_mem) (deriv x τ) _ hτ.2.2
    rw [inner_neg_left] at hld_τ
    linarith
  have hV_st := hV_ac.mono hs hst htb
  exact energetic_ineq_of_deriv_le hs hst htb hdx_lp h_deriv_ineq
    (hV_st.intervalIntegrable_deriv hst)
    (by rw [intervalIntegral.integral_neg, hV_st.integral_deriv_eq_sub hst, neg_sub])
    (objFun_ne_bot (hstand.ne_bot (x s)))
    (objFun_ne_top_iff.2 (h₁_top (x s) (hx_mem s ⟨hs, hst.trans htb⟩)))
    (objFun_ne_bot (hstand.ne_bot (x t)))
    (objFun_ne_top_iff.2 (h₁_top (x t) (hx_mem t ⟨hs.trans hst, htb⟩))) rfl rfl

/-- **Proposition (`ex_article.tex`, lines 670–678), case (a)**: If `φ₁` is locally bounded
above on `Ω` and `∂φ₂` is conservative on `Ω`, then any solution `x` remains in `Ω`, is
`ρ`-energetic, and `φ ∘ x` is locally absolutely continuous on `[0, ∞)`. -/
theorem energetic_of_conservative_of_locallyBddAbove {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {ρ : ℝ} {x : ℝ → E}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (hρ : 0 < ρ) (hld : IsLowerDefiniteOn F Ω ρ)
    (hsol : IsNewtonSolution φ₁ φ₂ F x₀ x) (hcons : IsClarkeConservativeOn φ₂ Ω)
    (hbdd : ∀ z ∈ Ω, ∃ U ∈ 𝓝 z, ∃ M : ℝ, ∀ y ∈ U, φ₁ y ≤ (M : EReal)) :
    (∀ t ≥ (0 : ℝ), x t ∈ Ω) ∧ IsEnergeticWith φ₁ φ₂ F x₀ ρ x ∧
      ∀ b ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn (fun t ↦ (objFun φ₁ φ₂ (x t)).toReal) 0 b := by
  have hx₀ := (isNewtonSolution_iff.1 hsol).1
  have hx_ac := (isNewtonSolution_iff.1 hsol).2.1
  have hx_cont : ContinuousOn x (Ici 0) := fun t (ht : 0 ≤ t) ↦
    ((hx_ac (t + 1) (by linarith)).continuousOn (by linarith) |>.continuousWithinAt
      ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.2
        ⟨Iio (t + 1), isOpen_Iio, by simp, fun _ ⟨hu1, hu2⟩ ↦ ⟨hu2, hu1.le⟩⟩)
  have hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ Ω := by
    by_contra! hnot
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ x t ∉ Ω}
    have hS_closed : IsClosed S :=
      hx_cont.preimage_isClosed_of_isClosed isClosed_Ici hstand.isOpen_Ω.isClosed_compl
    set T : ℝ := sInf S
    have hT_mem : T ∈ S := hS_closed.csInf_mem hnot ⟨0, fun _ ht ↦ ht.1⟩
    have hT_pos : 0 < T := hT_mem.1.eq_or_lt.resolve_left fun h0 ↦
      hT_mem.2 (h0 ▸ hx₀ ▸ hstand.x₀_mem)
    have hx_sub : ∀ t ∈ Ico (0 : ℝ) T, x t ∈ Ω := fun t ht ↦ by
      by_contra hnt
      have := csInf_le (s := S) ⟨0, fun _ h ↦ h.1⟩ ⟨ht.1, hnt⟩
      linarith [ht.2]
    have hval_le : ∀ t ∈ Ico (0 : ℝ) T, objFun φ₁ φ₂ (x t) ≤ objFun φ₁ φ₂ x₀ := fun t ht ↦ by
      have hloc := energetic_on_Icc_of_locallyBddAbove hstand hρ hld hsol hcons hbdd ht.1
        (fun u hu ↦ hx_sub u ⟨hu.1, hu.2.trans_lt ht.2⟩)
      have hnn : 0 ≤ ρ * ∫ τ in (0 : ℝ)..t, ‖deriv x τ‖ ^ 2 :=
        mul_nonneg hρ.le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
      exact (le_add_of_nonneg_left (EReal.coe_nonneg.2 hnn)).trans
        (hx₀ ▸ hloc.2.2 0 t le_rfl ht.1 le_rfl)
    have hT_le : objFun φ₁ φ₂ (x T) ≤ objFun φ₁ φ₂ x₀ := by
      by_contra! hlt
      have h_ev := (((hx_cont.continuousWithinAt hT_mem.1).continuousAt
        (Ici_mem_nhds hT_pos)).tendsto.eventually (hstand.lsc_objFun (x T) _ hlt)).filter_mono
          nhdsWithin_le_nhds |>.and (Ico_mem_nhdsLT hT_pos)
      obtain ⟨t, ht_lt, ht_ico⟩ := h_ev.exists
      exact ht_lt.not_ge (hval_le t ht_ico)
    exact hT_mem.2 (hstand.h1 hT_le)
  have hloc (b : ℝ) (hb : 0 ≤ b) := energetic_on_Icc_of_locallyBddAbove hstand hρ hld hsol hcons
    hbdd hb (fun u hu ↦ hx_mem u hu.1)
  exact ⟨hx_mem, isEnergeticWith_iff.2 ⟨hsol, hρ, fun b hb ↦ (hloc b hb).2.1,
    fun s t hs hst ↦ (hloc t (hs.trans hst)).2.2 s t hs hst le_rfl⟩, fun b hb ↦ (hloc b hb).1⟩

/-- **Proposition (`ex_article.tex`, lines 670–678), case (b)**: If `φ ∘ x` is finite and
nonincreasing on `[0, ∞)` and `∂φ₂` is conservative on `Ω`, then `x([0, ∞)) ⊆ Ω` and `x` is
`ρ`-energetic. -/
theorem energetic_of_conservative_of_antitone {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {ρ : ℝ} {x : ℝ → E}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (hρ : 0 < ρ) (hld : IsLowerDefiniteOn F Ω ρ)
    (hsol : IsNewtonSolution φ₁ φ₂ F x₀ x) (hcons : IsClarkeConservativeOn φ₂ Ω)
    (hfin : ∀ t ≥ (0 : ℝ), objFun φ₁ φ₂ (x t) ≠ ⊥ ∧ objFun φ₁ φ₂ (x t) ≠ ⊤)
    (hanti : AntitoneOn (fun t ↦ (objFun φ₁ φ₂ (x t)).toReal) (Ici 0)) :
    (∀ t ≥ (0 : ℝ), x t ∈ Ω) ∧ IsEnergeticWith φ₁ φ₂ F x₀ ρ x := by
  rcases isNewtonSolution_iff.1 hsol with ⟨hx₀, hx_ac, v₁, v₂, hv_lp, hv_ae⟩
  have hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ Ω := fun t ht ↦ hstand.h1 <| by
    change objFun φ₁ φ₂ (x t) ≤ objFun φ₁ φ₂ x₀
    rw [← EReal.coe_toReal (hfin t ht).2 (hfin t ht).1,
      ← EReal.coe_toReal hstand.dom_x₀ (objFun_ne_bot (hstand.ne_bot x₀)),
      EReal.coe_le_coe_iff, ← hx₀]
    exact hanti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  have hdx_lp : ∀ b ≥ (0 : ℝ), MemLp (deriv x) 2 (volume.restrict (Icc 0 b)) := fun b hb ↦
    memLp_deriv_of_graphicalDeriv_lowerDefinite hρ hld hb (hx_ac b hb)
      (fun t ht ↦ hx_mem t ht.1) (hv_lp b hb).1 (hv_lp b hb).2
      ((ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hv_ae).mono fun _ h ↦ h.2.2)
  refine ⟨hx_mem, isEnergeticWith_iff.2 ⟨hsol, hρ, hdx_lp, fun s t hs hst ↦ ?_⟩⟩
  have hb : 0 ≤ t := hs.trans hst
  let V : ℝ → ℝ := fun τ ↦ (objFun φ₁ φ₂ (x τ)).toReal
  have h2_ac := isAbsolutelyContinuousOn_comp_of_locallyLipschitzOn hstand.lip₂ hb (hx_ac t hb)
    (fun u hu ↦ hx_mem u hu.1)
  have h_chain2 := chain_rule_clarke_on_Icc hstand.isOpen_Ω hstand.lip₂ hcons hb (hx_ac t hb)
    (fun u hu ↦ hx_mem u hu.1)
  have h_deriv_ineq : ∀ᵐ τ ∂(volume.restrict (Icc 0 t)), ρ * ‖deriv x τ‖ ^ 2 ≤ -deriv V τ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hv_ae),
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self h_chain2,
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        ((hx_ac t hb).ae_hasDerivAt_deriv hb),
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (h2_ac.ae_hasDerivAt_deriv hb),
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (antitoneOn_ae_hasDerivAt hb (hanti.mono Icc_subset_Ici_self)),
      ae_restrict_mem measurableSet_Ioo] with τ hτ hcr2 hdx h2d hVd hτ_mem
    have hfin_nhds : ∀ᶠ u in 𝓝 τ, φ₁ (x u) ≠ ⊥ ∧ φ₁ (x u) ≠ ⊤ :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hτ_mem.1) fun u hu ↦
        ⟨hstand.ne_bot (x u), objFun_ne_top_iff.1 (hfin u hu.le).2⟩
    have h1_ev : (fun u ↦ (φ₁ (x u)).toReal) =ᶠ[𝓝 τ] (fun u ↦ V u - φ₂ (x u)) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hτ_mem.1) fun u hu ↦ by
        have := toReal_objFun (φ₂ := φ₂) (hstand.ne_bot (x u))
          (objFun_ne_top_iff.1 (hfin u hu.le).2)
        change (φ₁ (x u)).toReal = V u - φ₂ (x u); linarith
    have hd1_eq := lemma_chain_rule hfin_nhds hdx ((hVd.1.sub h2d).congr_of_eventuallyEq h1_ev)
      (innerFrechetSubdiff_of_mem_innerErealClarkeSubdiff_of_isPlrAt
        (isPlrOn_iff.1 hstand.plr₁ (x τ) (hx_mem τ hτ_mem.1.le)) hτ.1)
    have hd2_eq := hcr2 (v₂ τ) hτ.2.1
    have hdV_eq : deriv V τ = ⟪v₁ τ + v₂ τ, deriv x τ⟫_ℝ := by rw [inner_add_left]; linarith
    have hld_τ := (isLowerDefiniteOn_iff.1 hld) (x τ) (hx_mem τ hτ_mem.1.le) (deriv x τ) _ hτ.2.2
    rw [inner_neg_left] at hld_τ
    linarith
  have hanti_st : AntitoneOn V (Icc s t) := hanti.mono (fun _ hu ↦ hs.trans hu.1)
  exact energetic_ineq_of_deriv_le hs hst le_rfl (hdx_lp t hb) h_deriv_ineq
    (antitoneOn_intervalIntegrable_deriv hst hanti_st)
    (antitoneOn_integral_neg_deriv_le_sub hst hanti_st)
    (hfin s hs).1 (hfin s hs).2 (hfin t hb).1 (hfin t hb).2 rfl rfl

/-- **Proposition (`ex_article.tex`, lines 670–678), combined**: If `∂φ₂` is conservative on
`Ω` and either `(a)` `φ₁` is locally bounded above on `Ω` or `(b)` `φ ∘ x` is finite and
nonincreasing on `[0, ∞)`, then any solution `x` remains in `Ω` and is `ρ`-energetic. -/
theorem energetic_of_conservative {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {ρ : ℝ} {x : ℝ → E}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (hρ : 0 < ρ) (hld : IsLowerDefiniteOn F Ω ρ)
    (hsol : IsNewtonSolution φ₁ φ₂ F x₀ x) (hcons : IsClarkeConservativeOn φ₂ Ω)
    (hcond : (∀ z ∈ Ω, ∃ U ∈ 𝓝 z, ∃ M : ℝ, ∀ y ∈ U, φ₁ y ≤ (M : EReal)) ∨
      ((∀ t ≥ (0 : ℝ), objFun φ₁ φ₂ (x t) ≠ ⊥ ∧ objFun φ₁ φ₂ (x t) ≠ ⊤) ∧
        AntitoneOn (fun t ↦ (objFun φ₁ φ₂ (x t)).toReal) (Ici 0))) :
    (∀ t ≥ (0 : ℝ), x t ∈ Ω) ∧ IsEnergeticWith φ₁ φ₂ F x₀ ρ x :=
  hcond.elim
    (fun h ↦ let r := energetic_of_conservative_of_locallyBddAbove hstand hρ hld hsol hcons h
      ⟨r.1, r.2.1⟩)
    (fun h ↦ energetic_of_conservative_of_antitone hstand hρ hld hsol hcons h.1 h.2)

end ConservativeEnergetic

section WeakSubdiffLimits

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma tendsto_setIntegral_inner_of_tendsto_weak_L2
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {a b p q : ℝ} (hp : a ≤ p) (hq : q ≤ b)
    {u_seq : ℕ → ℝ → F} {u φ : ℝ → F}
    (hu_mem : ∀ n, MemLp (u_seq n) 2 (volume.restrict (Icc a b)))
    (hu_lim : MemLp u 2 (volume.restrict (Icc a b)))
    (hφ : MemLp φ 2 (volume.restrict (Icc a b)))
    (hweak : Tendsto
      (fun n ↦ toWeakSpace ℝ (Lp F 2 (volume.restrict (Icc a b))) ((hu_mem n).toLp (u_seq n)))
      atTop
      (𝓝 (toWeakSpace ℝ (Lp F 2 (volume.restrict (Icc a b))) (hu_lim.toLp u)))) :
    Tendsto (fun n ↦ ∫ τ in Ioc p q, ⟪u_seq n τ, φ τ⟫_ℝ ∂volume) atTop
      (𝓝 (∫ τ in Ioc p q, ⟪u τ, φ τ⟫_ℝ ∂volume)) := by
  have : Fact (volume (Icc a b) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let φ_ind : ℝ → F := (Ioc p q).indicator φ
  have hφ_ind : MemLp φ_ind 2 μ := hφ.indicator measurableSet_Ioc.nullMeasurableSet
  have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak)
    (innerSL ℝ (hφ_ind.toLp φ_ind))
  have hsub : Ioc p q ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc hp hq)
  have hrewrite : ∀ (g : ℝ → F) (hg : MemLp g 2 μ),
      innerSL ℝ (hφ_ind.toLp φ_ind) (hg.toLp g) =
        ∫ τ in Ioc p q, ⟪g τ, φ τ⟫_ℝ ∂volume := fun g hg ↦ by
    change ⟪hφ_ind.toLp φ_ind, hg.toLp g⟫_ℝ = _
    rw [MeasureTheory.L2.inner_toLp _ hg]
    have h1 : ∫ τ, ⟪(hφ_ind.toLp φ_ind) τ, g τ⟫_ℝ ∂μ =
        ∫ τ, (Ioc p q).indicator (fun t ↦ ⟪g t, φ t⟫_ℝ) τ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hφ_ind.coeFn_toLp] with τ hτ
      rw [hτ, real_inner_comm]
      by_cases hmem : τ ∈ Ioc p q <;> simp [φ_ind, hmem]
    rw [h1, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 hsub]
  rw [hrewrite u hu_lim] at heval
  exact heval.congr fun n ↦ hrewrite (u_seq n) (hu_mem n)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma continuousOn_memLp_two
    {F : Type*} [NormedAddCommGroup F]
    {a b : ℝ} {f : ℝ → F} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Icc a b)) := by
  have : Fact (volume (Icc a b) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) M
    (ae_restrict_of_forall_mem measurableSet_Icc hM)

omit [FiniteDimensional ℝ E] in
private lemma proximal_min_mem_innerFrechetSubdiff'
    {f : E → EReal} {xBar p w : E} {r₁ lam : ℝ} (hlam : 0 < lam)
    (hp_ball : p ∈ ball xBar r₁) (hfp_bot : f p ≠ ⊥) (hfp_top : f p ≠ ⊤)
    (hmin : ∀ z ∈ closedBall xBar r₁,
      f p + (((1 / (2 * lam)) * ‖p - w‖ ^ 2 : ℝ) : EReal) ≤
        f z + (((1 / (2 * lam)) * ‖z - w‖ ^ 2 : ℝ) : EReal)) :
    lam⁻¹ • (w - p) ∈ VariationalAnalysis.innerFrechetSubdiff f p := by
  let g : E → ℝ := fun z ↦ (1 / (2 * lam)) * ‖z - w‖ ^ 2
  have hg_fd : HasFDerivAt g (innerSL ℝ (lam⁻¹ • (p - w))) p := by
    have h1 := ((hasStrictFDerivAt_norm_sq (p - w)).comp p
      ((hasStrictFDerivAt_id p).sub_const w)).const_mul (1 / (2 * lam))
    refine h1.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hlam.ne']
  have hloc : IsLocalMin (fun z ↦ f z + (g z : EReal)) p :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hp_ball) fun z hz ↦
      hmin z (Metric.ball_subset_closedBall hz)
  have h0 :
      (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.frechetSubdiff (fun z ↦ f z + (g z : EReal)) p :=
    VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
      (EReal.add_ne_bot_iff.2 ⟨hfp_bot, EReal.coe_ne_bot _⟩)
      (EReal.add_ne_top hfp_top (EReal.coe_ne_top _)) hloc
  have hsub := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hg_fd).1 h0
  have heq : (0 : E →L[ℝ] ℝ) - innerSL ℝ (lam⁻¹ • (p - w)) = innerSL ℝ (lam⁻¹ • (w - p)) := by
    ext v
    simp only [sub_apply, zero_apply, innerSL_apply_apply, real_inner_smul_left, ← neg_sub p w,
      inner_neg_left]; ring
  rwa [VariationalAnalysis.mem_innerFrechetSubdiff_iff, ← heq]

omit [FiniteDimensional ℝ E] in
private lemma plr_hypomonotone {f : E → EReal} {U₀ : Set E} {c : ℝ}
    (hc : 0 ≤ c) (hplr : IsPlrOnWith c f U₀)
    {u ξ z ζ : E} (hu : u ∈ U₀) (hξ : ξ ∈ VariationalAnalysis.innerErealClarkeSubdiff f u)
    (hz : z ∈ U₀) (hζ : ζ ∈ VariationalAnalysis.innerErealClarkeSubdiff f z) :
    0 ≤ ⟪ξ - ζ, u - z⟫_ℝ + 2 * c * (1 + ‖ξ‖ + ‖ζ‖) * ‖u - z‖ ^ 2 := by
  have hbot := (isPlrOnWith_iff.1 hplr).2.1
  have hineq := (isPlrOnWith_iff.1 hplr).2.2.2
  have h1 := hineq u hu ξ hξ z hz
  have h2 := hineq z hz ζ hζ u hu
  rw [← EReal.coe_toReal (innerErealClarkeSubdiff_ne_top hζ) (hbot z hz),
    EReal.coe_le_coe_iff] at h1
  rw [← EReal.coe_toReal (innerErealClarkeSubdiff_ne_top hξ) (hbot u hu),
    EReal.coe_le_coe_iff] at h2
  have hlin : ⟪ξ, z - u⟫_ℝ + ⟪ζ, u - z⟫_ℝ = -⟪ξ - ζ, u - z⟫_ℝ := by
    rw [inner_sub_left, ← neg_sub u z, inner_neg_right]; ring
  rw [norm_sub_rev z u] at h1
  have hsum : 0 ≤ ⟪ξ - ζ, u - z⟫_ℝ + c * (2 + ‖ξ‖ + ‖ζ‖) * ‖u - z‖ ^ 2 := by linarith
  have hnn : 0 ≤ c * ‖u - z‖ ^ 2 := mul_nonneg hc (sq_nonneg _)
  nlinarith [norm_nonneg ξ, norm_nonneg ζ]

private lemma innerErealClarkeSubdiff_of_hypo_closure
    {f : E → EReal} {U₀ : Set E} {c : ℝ} {y₀ v₀ : E} {ψ₀ : ℝ}
    (hbot : ∀ z, f z ≠ ⊥) (hlsc : LowerSemicontinuous f)
    (hU₀ : IsOpen U₀) (hc : 0 ≤ c) (hy₀ : y₀ ∈ U₀) (hy_top : f y₀ ≠ ⊤)
    (h_hypo : ∀ z ∈ U₀, ∀ ζ ∈ VariationalAnalysis.innerErealClarkeSubdiff f z,
      0 ≤ ⟪v₀ - ζ, y₀ - z⟫_ℝ + 2 * c * (1 + ψ₀ + ‖ζ‖) * ‖y₀ - z‖ ^ 2) :
    v₀ ∈ VariationalAnalysis.innerErealClarkeSubdiff f y₀ := by
  obtain ⟨r_U, hr_U, hr_U_sub⟩ := Metric.mem_nhds_iff.1 (hU₀.mem_nhds hy₀)
  set r : ℝ := min (r_U / 2) (1 / (8 * (c + 1)))
  have hr : 0 < r := lt_min (half_pos hr_U) (by positivity)
  have hcb_sub : closedBall y₀ r ⊆ U₀ :=
    (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr_U))).trans
      hr_U_sub
  have hr1 : r * (8 * (c + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hcr : 2 * c * r ≤ 1 / 4 := by nlinarith [hr.le]
  obtain ⟨p₀, _, hp₀_min⟩ :=
    (hlsc.lowerSemicontinuousOn (closedBall y₀ r)).exists_isMinOn
      ⟨y₀, Metric.mem_closedBall_self hr.le⟩ (isCompact_closedBall y₀ r)
  have hp₀_top : f p₀ ≠ ⊤ :=
    ne_top_of_le_ne_top hy_top (hp₀_min (Metric.mem_closedBall_self hr.le))
  set m : ℝ := (f p₀).toReal
  set M : ℝ := (f y₀).toReal
  have hm_le : ∀ z ∈ closedBall y₀ r, (m : EReal) ≤ f z := fun z hz ↦ by
    dsimp [m]; rw [EReal.coe_toReal hp₀_top (hbot p₀)]; exact hp₀_min hz
  have hm_le_M : m ≤ M := by
    have h1 := hm_le y₀ (Metric.mem_closedBall_self hr.le)
    rwa [← EReal.coe_toReal hy_top (hbot y₀), EReal.coe_le_coe_iff] at h1
  set lam : ℝ := min ((r / 4) ^ 2 / (4 * (M - m + 1)))
    (min (r / (8 * (‖v₀‖ + 1))) (1 / (8 * (c + 1) * (1 + |ψ₀| + ‖v₀‖))))
  have hlam : 0 < lam := lt_min (div_pos (by positivity) (by linarith)) (lt_min (by positivity)
    (by positivity))
  have hlam1_le : lam * (4 * (M - m + 1)) ≤ (r / 4) ^ 2 :=
    (le_div_iff₀ (by linarith)).1 (min_le_left _ _)
  have hlam1 : 2 * lam * (M - m + 1) < (r / 4) ^ 2 := by
    linarith [sq_pos_of_pos (by positivity : 0 < r / 4)]
  have hlam2_le : lam * (8 * (‖v₀‖ + 1)) ≤ r :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hlam2 : lam * (‖v₀‖ + 1) < r / 4 := by linarith
  have hlam3_le : lam * (8 * (c + 1) * (1 + |ψ₀| + ‖v₀‖)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hpos_v : 0 < lam * (1 + |ψ₀| + ‖v₀‖) := by positivity
  have hlam3 : 2 * c * lam * (1 + |ψ₀| + ‖v₀‖) < 1 / 4 := by nlinarith
  set w : E := y₀ + lam • v₀
  let g : E → EReal := fun z ↦ f z + (((1 / (2 * lam)) * ‖z - w‖ ^ 2 : ℝ) : EReal)
  have hg_lsc : LowerSemicontinuousOn g (closedBall y₀ r) := fun z _ ↦
    (lowerSemicontinuousAt_add_continuousAt_coe (hlsc z)
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).continuousAt
      hbot).lowerSemicontinuousWithinAt (closedBall y₀ r)
  obtain ⟨z_lam, hz_cb, hz_min⟩ :=
    hg_lsc.exists_isMinOn ⟨y₀, Metric.mem_closedBall_self hr.le⟩ (isCompact_closedBall y₀ r)
  have hwy₀ : ‖w - y₀‖ = lam * ‖v₀‖ := by
    rw [show w - y₀ = lam • v₀ by simp [w], norm_smul, Real.norm_of_nonneg hlam.le]
  have hgy₀_top : g y₀ ≠ ⊤ := EReal.add_ne_top hy_top (EReal.coe_ne_top _)
  have hgz_le : g z_lam ≤ g y₀ := hz_min (Metric.mem_closedBall_self hr.le)
  have hfz_top : f z_lam ≠ ⊤ := fun htop ↦ by
    have hgt : g z_lam = ⊤ := by
      dsimp [g]; rw [htop, ← EReal.coe_mul, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact hgy₀_top (top_le_iff.1 (hgt ▸ hgz_le))
  have hfz_coe : f z_lam = ((f z_lam).toReal : EReal) :=
    (EReal.coe_toReal hfz_top (hbot z_lam)).symm
  have hm_fz : m ≤ (f z_lam).toReal := by
    have h1 := hm_le z_lam hz_cb; rwa [hfz_coe, EReal.coe_le_coe_iff] at h1
  have hgz_real : (f z_lam).toReal + (1 / (2 * lam)) * ‖z_lam - w‖ ^ 2 ≤
      M + (1 / (2 * lam)) * ‖y₀ - w‖ ^ 2 := by
    have hfy₀_coe : f y₀ = (M : EReal) := (EReal.coe_toReal hy_top (hbot y₀)).symm
    dsimp [g] at hgz_le; rw [hfz_coe, hfy₀_coe] at hgz_le; exact_mod_cast hgz_le
  have hzw_sq : ‖z_lam - w‖ ^ 2 < (r / 2) ^ 2 := by
    have h2 : 2 * lam * ((1 / (2 * lam)) * ‖z_lam - w‖ ^ 2) ≤
        2 * lam * (M - m + (1 / (2 * lam)) * ‖y₀ - w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : 2 * lam * ((1 / (2 * lam)) * ‖z_lam - w‖ ^ 2) = ‖z_lam - w‖ ^ 2 := by
      field_simp [hlam.ne']
    have h4 : 2 * lam * (M - m + (1 / (2 * lam)) * ‖y₀ - w‖ ^ 2) =
        2 * lam * (M - m) + (lam * ‖v₀‖) ^ 2 := by
      rw [norm_sub_rev y₀ w, hwy₀]; field_simp [hlam.ne']
    have h5 : lam * ‖v₀‖ < r / 4 := by nlinarith [hlam.le, hlam2]
    have h6 : 2 * lam * (M - m) < (r / 4) ^ 2 := by nlinarith [hlam.le, hlam1]
    have h5sq : (lam * ‖v₀‖) ^ 2 < (r / 4) ^ 2 := by
      nlinarith [mul_nonneg hlam.le (norm_nonneg v₀), h5, hr]
    nlinarith [h5sq, hr]
  have hzw_lt : ‖z_lam - w‖ < r / 2 := by nlinarith [norm_nonneg (z_lam - w)]
  have hwy₀_lt : ‖w - y₀‖ < r / 4 := by rw [hwy₀]; nlinarith [hlam.le, hlam2]
  have hz_ball : z_lam ∈ ball y₀ r := Metric.mem_ball.2 <| by
    rw [dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ w _).trans_lt (by linarith)
  set ζ_lam : E := lam⁻¹ • (w - z_lam)
  have hζ_clarke : ζ_lam ∈ VariationalAnalysis.innerErealClarkeSubdiff f z_lam :=
    innerFrechetSubdiff_subset_innerErealClarkeSubdiff f z_lam
      (proximal_min_mem_innerFrechetSubdiff' hlam hz_ball (hbot z_lam) hfz_top hz_min)
  have hhypo := h_hypo z_lam (hcb_sub (Metric.ball_subset_closedBall hz_ball)) ζ_lam hζ_clarke
  have hζ_eq : ζ_lam = v₀ + lam⁻¹ • (y₀ - z_lam) := by
    dsimp [ζ_lam, w]
    rw [add_sub_right_comm, add_comm (y₀ - z_lam) (lam • v₀), smul_add, smul_smul,
      inv_mul_cancel₀ hlam.ne', one_smul]
  have hinner : ⟪v₀ - ζ_lam, y₀ - z_lam⟫_ℝ = -lam⁻¹ * ‖y₀ - z_lam‖ ^ 2 := by
    rw [show v₀ - ζ_lam = -(lam⁻¹ • (y₀ - z_lam)) by rw [hζ_eq]; abel,
      inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have hζ_norm : ‖ζ_lam‖ ≤ ‖v₀‖ + lam⁻¹ * ‖y₀ - z_lam‖ := by
    rw [hζ_eq]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le)]))
  have hyz_r : ‖y₀ - z_lam‖ ≤ r := by
    rw [norm_sub_rev]; exact (dist_eq_norm z_lam y₀).symm.trans_le (Metric.mem_closedBall.1 hz_cb)
  have hineq1 : lam⁻¹ * ‖y₀ - z_lam‖ ^ 2 ≤
      2 * c * (1 + |ψ₀| + ‖v₀‖ + lam⁻¹ * ‖y₀ - z_lam‖) * ‖y₀ - z_lam‖ ^ 2 := by
    have h1 : 1 + ψ₀ + ‖ζ_lam‖ ≤ 1 + |ψ₀| + ‖v₀‖ + lam⁻¹ * ‖y₀ - z_lam‖ := by
      linarith [le_abs_self ψ₀, hζ_norm]
    have hnn : 0 ≤ 2 * c * ‖y₀ - z_lam‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    have h2 : 2 * c * (1 + ψ₀ + ‖ζ_lam‖) * ‖y₀ - z_lam‖ ^ 2 ≤
        2 * c * (1 + |ψ₀| + ‖v₀‖ + lam⁻¹ * ‖y₀ - z_lam‖) * ‖y₀ - z_lam‖ ^ 2 := by nlinarith
    rw [hinner] at hhypo; linarith
  have hineq2 : ‖y₀ - z_lam‖ ^ 2 ≤
      (2 * c * lam * (1 + |ψ₀| + ‖v₀‖) + 2 * c * ‖y₀ - z_lam‖) * ‖y₀ - z_lam‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hineq1 hlam.le
    have hl : lam * (lam⁻¹ * ‖y₀ - z_lam‖ ^ 2) = ‖y₀ - z_lam‖ ^ 2 := by field_simp [hlam.ne']
    have hrhs : lam * (2 * c * (1 + |ψ₀| + ‖v₀‖ + lam⁻¹ * ‖y₀ - z_lam‖) * ‖y₀ - z_lam‖ ^ 2) =
        (2 * c * lam * (1 + |ψ₀| + ‖v₀‖) + 2 * c * ‖y₀ - z_lam‖) * ‖y₀ - z_lam‖ ^ 2 := by
      field_simp [hlam.ne']
    linarith
  have hcoeff : 2 * c * lam * (1 + |ψ₀| + ‖v₀‖) + 2 * c * ‖y₀ - z_lam‖ < 1 / 2 := by
    linarith [mul_le_mul_of_nonneg_left hyz_r (by positivity : 0 ≤ 2 * c), hlam3, hcr]
  have hyz_zero : ‖y₀ - z_lam‖ ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < ‖y₀ - z_lam‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    linarith [mul_lt_mul_of_pos_right hcoeff hpos]
  have hz_eq : z_lam = y₀ := (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hyz_zero))).symm
  subst hz_eq; simpa [hζ_eq] using hζ_clarke

/-- **[MR2252239, Lemma 1.9]**: Weak `L²` closedness of the Clarke subdifferential graph of a
primal lower regular function `f : E → EReal` along uniformly convergent curves `u_seq n → y`
on `[a, b]`. -/
theorem mem_innerErealClarkeSubdiff_ae_of_tendsto_weak_L2
    {f : E → EReal} {U₀ : Set E} {c a b : ℝ} {u_seq : ℕ → ℝ → E} {y : ℝ → E}
    {v_seq : ℕ → ℝ → E} {v : ℝ → E}
    (hbot : ∀ z, f z ≠ ⊥) (hlsc : LowerSemicontinuous f)
    (hU₀ : IsOpen U₀) (hc : 0 ≤ c) (hplr : IsPlrOnWith c f U₀)
    (hu_mem : ∀ n, ∀ t ∈ Icc a b, u_seq n t ∈ U₀)
    (hy_mem : ∀ t ∈ Icc a b, y t ∈ U₀)
    (hy_top : ∀ t ∈ Icc a b, f (y t) ≠ ⊤)
    (hy_cont : ContinuousOn y (Icc a b))
    (hu_unif : ∀ eps > (0 : ℝ), ∃ N, ∀ n ≥ N, ∀ t ∈ Icc a b, ‖u_seq n t - y t‖ < eps)
    (hv_mem : ∀ n, MemLp (v_seq n) 2 (volume.restrict (Icc a b)))
    (hv_lim : MemLp v 2 (volume.restrict (Icc a b)))
    (hv_weak : Tendsto
      (fun n ↦ toWeakSpace ℝ (Lp E 2 (volume.restrict (Icc a b))) ((hv_mem n).toLp (v_seq n)))
      atTop
      (𝓝 (toWeakSpace ℝ (Lp E 2 (volume.restrict (Icc a b))) (hv_lim.toLp v))))
    (hv_sub : ∀ n, ∀ᵐ t ∂(volume.restrict (Icc a b)),
      v_seq n t ∈ VariationalAnalysis.innerErealClarkeSubdiff f (u_seq n t)) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)),
      v t ∈ VariationalAnalysis.innerErealClarkeSubdiff f (y t) := by
  have : Fact (volume (Icc a b) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  let μ : Measure ℝ := volume.restrict (Icc a b)
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 hv_weak.isBounded_range_of_toWeakSpace
  let nv : ℕ → ℝ → ℝ := fun n t ↦ ‖v_seq n t‖
  have hnv_mem : ∀ n, MemLp (nv n) 2 μ := fun n ↦ (hv_mem n).norm
  have hnv_bdd : ∀ n, ‖(hnv_mem n).toLp (nv n)‖ ≤ B := fun n ↦ by
    have hnorm_eq : ‖(hnv_mem n).toLp (nv n)‖ = ‖(hv_mem n).toLp (v_seq n)‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ (hv_mem n).aestronglyMeasurable]
    exact hnorm_eq ▸ hB _ (mem_range_self n)
  obtain ⟨ψ_lp, _, φ, hφ_mono, hψ_weak⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded hnv_bdd
  let ψ : ℝ → ℝ := ψ_lp
  have hψ_mem : MemLp ψ 2 μ := Lp.memLp ψ_lp
  have hψ_weak' : Tendsto
      (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 μ) ((hnv_mem (φ k)).toLp (nv (φ k))))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) (hψ_mem.toLp ψ))) := by
    rwa [Lp.toLp_coeFn ψ_lp hψ_mem]
  have hv_weak_sub : Tendsto
      (fun k ↦ toWeakSpace ℝ (Lp E 2 μ) ((hv_mem (φ k)).toLp (v_seq (φ k))))
      atTop (𝓝 (toWeakSpace ℝ (Lp E 2 μ) (hv_lim.toLp v))) :=
    hv_weak.comp hφ_mono.tendsto_atTop
  let S : Set (E × E) :=
    {p : E × E | p.1 ∈ U₀ ∧ p.2 ∈ VariationalAnalysis.innerErealClarkeSubdiff f p.1}
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense S
  let g_lim (z ζ : E) (t : ℝ) : ℝ :=
    ⟪v t - ζ, y t - z⟫_ℝ + 2 * c * (1 + ψ t + ‖ζ‖) * ‖y t - z‖ ^ 2
  have hg_int : ∀ z ζ : E, Integrable (g_lim z ζ) μ := fun z ζ ↦ by
    have h1 : Integrable (fun t ↦ ⟪v t - ζ, y t - z⟫_ℝ) μ :=
      (hv_lim.sub (memLp_const ζ)).integrable_inner (𝕜 := ℝ)
        (continuousOn_memLp_two (hy_cont.sub continuousOn_const))
    have h2a : MemLp (fun t ↦ 1 + ψ t + ‖ζ‖) 2 μ :=
      ((memLp_const (1 : ℝ)).add hψ_mem).add (memLp_const ‖ζ‖)
    have h2b : MemLp (fun t ↦ 2 * c * ‖y t - z‖ ^ 2) 2 μ := continuousOn_memLp_two
      (continuousOn_const.mul ((hy_cont.sub continuousOn_const).norm.pow 2))
    exact h1.add ((h2a.integrable_inner (𝕜 := ℝ) h2b).congr (Eventually.of_forall fun t ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; ring))
  have h_setInt_nn : ∀ d : D₀, ∀ p q : ℝ, a ≤ p → p ≤ q → q ≤ b →
      0 ≤ ∫ t in Ioc p q, g_lim d.1.1.1 d.1.1.2 t ∂volume := by
    intro d p q hp _ hqb
    set z : E := d.1.1.1
    set ζ : E := d.1.1.2
    have hsub_Icc : Ioc p q ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc hp hqb)
    let rest {f : ℝ → ℝ} (h : Integrable f μ) : IntegrableOn f (Ioc p q) volume :=
      h.mono_measure (Measure.restrict_mono hsub_Icc le_rfl)
    let h₁ (t : ℝ) : ℝ := ψ t + ‖ζ‖ + 4 * c * (1 + ψ t + ‖ζ‖) * ‖y t - z‖
    let h₂ (t : ℝ) : ℝ := 2 * c * (1 + ψ t + ‖ζ‖)
    have hψ_const : MemLp (fun t ↦ 1 + ψ t + ‖ζ‖) 2 μ :=
      ((memLp_const (1 : ℝ)).add hψ_mem).add (memLp_const ‖ζ‖)
    have hh₁_int : Integrable h₁ μ := by
      have h2b' : MemLp (fun t ↦ 4 * c * ‖y t - z‖) 2 μ := continuousOn_memLp_two
        (continuousOn_const.mul (hy_cont.sub continuousOn_const).norm)
      refine ((hψ_mem.add (memLp_const ‖ζ‖)).integrable (by norm_num)).add
        ((hψ_const.integrable_inner (𝕜 := ℝ) h2b').congr (Eventually.of_forall fun t ↦ by
          simp only [RCLike.inner_apply, conj_trivial]; ring))
    have hh₂_int : Integrable h₂ μ := (hψ_const.const_mul (2 * c)).integrable (by norm_num)
    have hyz_mem : MemLp (fun t ↦ y t - z) 2 μ :=
      continuousOn_memLp_two (hy_cont.sub continuousOn_const)
    have h_eps : ∀ eps > (0 : ℝ),
        0 ≤ (∫ t in Ioc p q, g_lim z ζ t ∂volume) +
          eps * (∫ t in Ioc p q, h₁ t ∂volume) +
          eps ^ 2 * (∫ t in Ioc p q, h₂ t ∂volume) := by
      intro eps heps
      obtain ⟨N, hN⟩ := hu_unif eps heps
      let w_eps (t : ℝ) : ℝ := eps + 2 * c * (‖y t - z‖ + eps) ^ 2
      have hw_eps_mem : MemLp w_eps 2 μ := continuousOn_memLp_two
        (continuousOn_const.add (continuousOn_const.mul
          (((hy_cont.sub continuousOn_const).norm.add continuousOn_const).pow 2)))
      let tail_eps (t : ℝ) : ℝ := ‖ζ‖ * eps + 2 * c * (1 + ‖ζ‖) * (‖y t - z‖ + eps) ^ 2
      have htail_int : Integrable tail_eps μ :=
        (continuousOn_memLp_two (continuousOn_const.add (continuousOn_const.mul
          (((hy_cont.sub continuousOn_const).norm.add continuousOn_const).pow 2)))).integrable
          (by norm_num)
      have hζy_int : Integrable (fun t ↦ ⟪ζ, y t - z⟫_ℝ) μ :=
        (memLp_const ζ).integrable_inner (𝕜 := ℝ) hyz_mem
      have h_ineq_k : ∀ k ≥ N, 0 ≤
          (∫ t in Ioc p q, ⟪v_seq (φ k) t, y t - z⟫_ℝ ∂volume) -
          (∫ t in Ioc p q, ⟪ζ, y t - z⟫_ℝ ∂volume) +
          (∫ t in Ioc p q, nv (φ k) t * w_eps t ∂volume) +
          (∫ t in Ioc p q, tail_eps t ∂volume) := fun k hk ↦ by
        have hφk : φ k ≥ N := hk.trans (hφ_mono.id_le k)
        have h_ae_k : ∀ᵐ t ∂(volume.restrict (Ioc p q)),
            0 ≤ (⟪v_seq (φ k) t, y t - z⟫_ℝ - ⟪ζ, y t - z⟫_ℝ) +
              nv (φ k) t * w_eps t + tail_eps t := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Icc (hv_sub (φ k)),
            ae_restrict_mem measurableSet_Ioc] with t hvt ht_ioc
          have ht_icc : t ∈ Icc a b := hsub_Icc ht_ioc
          have hhyp := plr_hypomonotone hc hplr (hu_mem (φ k) t ht_icc) hvt d.1.2.1 d.1.2.2
          have hu_diff : ‖u_seq (φ k) t - y t‖ ≤ eps := (hN (φ k) hφk t ht_icc).le
          have hsplit : ⟪v_seq (φ k) t - ζ, u_seq (φ k) t - z⟫_ℝ =
              ⟪v_seq (φ k) t, y t - z⟫_ℝ - ⟪ζ, y t - z⟫_ℝ +
                ⟪v_seq (φ k) t - ζ, u_seq (φ k) t - y t⟫_ℝ := by
            rw [show u_seq (φ k) t - z = (y t - z) + (u_seq (φ k) t - y t) by abel,
              inner_add_right, inner_sub_left]
          have hcs : ⟪v_seq (φ k) t - ζ, u_seq (φ k) t - y t⟫_ℝ ≤ (nv (φ k) t + ‖ζ‖) * eps :=
            (real_inner_le_norm _ _).trans (mul_le_mul (norm_sub_le (v_seq (φ k) t) ζ) hu_diff
              (norm_nonneg _) (by positivity))
          have hnorm_uz : ‖u_seq (φ k) t - z‖ ^ 2 ≤ (‖y t - z‖ + eps) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (by
              linarith [norm_sub_le_norm_sub_add_norm_sub (u_seq (φ k) t) (y t) z, hu_diff]) 2
          have hquad_le := mul_le_mul_of_nonneg_left hnorm_uz
            (by positivity : 0 ≤ 2 * c * (1 + nv (φ k) t + ‖ζ‖))
          dsimp only [w_eps, tail_eps, nv] at hcs hquad_le ⊢
          linarith
        have h1_int := rest ((hv_mem (φ k)).integrable_inner (𝕜 := ℝ) hyz_mem)
        have h3_int : IntegrableOn (fun t ↦ nv (φ k) t * w_eps t) (Ioc p q) volume :=
          rest (((hnv_mem (φ k)).integrable_inner (𝕜 := ℝ) hw_eps_mem).congr
            (Eventually.of_forall fun t ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring))
        have h12_int : IntegrableOn (fun t ↦ ⟪v_seq (φ k) t, y t - z⟫_ℝ - ⟪ζ, y t - z⟫_ℝ)
            (Ioc p q) volume := h1_int.sub (rest hζy_int)
        have h123_int : IntegrableOn (fun t ↦
            ⟪v_seq (φ k) t, y t - z⟫_ℝ - ⟪ζ, y t - z⟫_ℝ + nv (φ k) t * w_eps t)
            (Ioc p q) volume := h12_int.add h3_int
        have h_nn := integral_nonneg_of_ae h_ae_k
        rwa [integral_add h123_int (rest htail_int), integral_add h12_int h3_int,
          integral_sub h1_int (rest hζy_int)] at h_nn
      have ht1 := tendsto_setIntegral_inner_of_tendsto_weak_L2 hp hqb
        (fun k ↦ hv_mem (φ k)) hv_lim hyz_mem hv_weak_sub
      have ht3 : Tendsto (fun k ↦ ∫ t in Ioc p q, nv (φ k) t * w_eps t ∂volume) atTop
          (𝓝 (∫ t in Ioc p q, ψ t * w_eps t ∂volume)) := by
        simpa [RCLike.inner_apply, conj_trivial, mul_comm] using
          tendsto_setIntegral_inner_of_tendsto_weak_L2 hp hqb
            (fun k ↦ hnv_mem (φ k)) hψ_mem hw_eps_mem hψ_weak'
      have h_passed := ge_of_tendsto (((ht1.sub tendsto_const_nhds).add ht3).add
        tendsto_const_nhds) (eventually_atTop.2 ⟨N, h_ineq_k⟩)
      have hv_int := rest (hv_lim.integrable_inner (𝕜 := ℝ) hyz_mem)
      have hψw_int : IntegrableOn (fun t ↦ ψ t * w_eps t) (Ioc p q) volume :=
        rest ((hψ_mem.integrable_inner (𝕜 := ℝ) hw_eps_mem).congr
          (Eventually.of_forall fun t ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring))
      have h_eq_fn : (fun t ↦ (⟪v t, y t - z⟫_ℝ - ⟪ζ, y t - z⟫_ℝ) + ψ t * w_eps t + tail_eps t) =
          fun t ↦ g_lim z ζ t + (eps * h₁ t + eps ^ 2 * h₂ t) := by
        ext t; dsimp only [g_lim, h₁, h₂, w_eps, tail_eps]; rw [inner_sub_left]; ring
      have hvζ_int : IntegrableOn (fun t ↦ ⟪v t, y t - z⟫_ℝ - ⟪ζ, y t - z⟫_ℝ) (Ioc p q) volume :=
        hv_int.sub (rest hζy_int)
      have hvζψ_int : IntegrableOn
          (fun t ↦ ⟪v t, y t - z⟫_ℝ - ⟪ζ, y t - z⟫_ℝ + ψ t * w_eps t) (Ioc p q) volume :=
        hvζ_int.add hψw_int
      have h_split : ∫ t in Ioc p q, (g_lim z ζ t + (eps * h₁ t + eps ^ 2 * h₂ t)) ∂volume =
          ((∫ t in Ioc p q, ⟪v t, y t - z⟫_ℝ ∂volume) -
            ∫ t in Ioc p q, ⟪ζ, y t - z⟫_ℝ ∂volume) +
          (∫ t in Ioc p q, ψ t * w_eps t ∂volume) + ∫ t in Ioc p q, tail_eps t ∂volume := by
        rw [← h_eq_fn, integral_add hvζψ_int (rest htail_int), integral_add hvζ_int hψw_int,
          integral_sub hv_int (rest hζy_int)]
      have hh12_int : IntegrableOn (fun t ↦ eps * h₁ t + eps ^ 2 * h₂ t) (Ioc p q) volume :=
        ((rest hh₁_int).const_mul eps).add ((rest hh₂_int).const_mul (eps ^ 2))
      rw [integral_add (rest (hg_int z ζ)) hh12_int,
        integral_add ((rest hh₁_int).const_mul eps) ((rest hh₂_int).const_mul (eps ^ 2)),
        integral_const_mul, integral_const_mul] at h_split
      linarith
    have h_lim_eps : Tendsto (fun eps : ℝ ↦ (∫ t in Ioc p q, g_lim z ζ t ∂volume) +
        eps * (∫ t in Ioc p q, h₁ t ∂volume) + eps ^ 2 * (∫ t in Ioc p q, h₂ t ∂volume))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Ioc p q, g_lim z ζ t ∂volume)) := by
      have hcont : Continuous (fun eps : ℝ ↦ (∫ t in Ioc p q, g_lim z ζ t ∂volume) +
          eps * (∫ t in Ioc p q, h₁ t ∂volume) + eps ^ 2 * (∫ t in Ioc p q, h₂ t ∂volume)) := by
        fun_prop
      simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto h_lim_eps (Filter.eventually_of_mem self_mem_nhdsWithin h_eps)
  have : Countable D₀ := hD₀_count.to_subtype
  have h_ae_d : ∀ d : D₀, ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      0 ≤ g_lim d.1.1.1 d.1.1.2 τ := fun d ↦ by
    have h_ldt := MeasureTheory.ae_tendsto_inv_mul_setIntegral_Ioo_right
      ((hg_int d.1.1.1 d.1.1.2).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
    filter_upwards [h_ldt, ae_restrict_mem measurableSet_Ioo] with τ hτ_lim hτ_ioo
    refine ge_of_tendsto hτ_lim (Filter.eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.2 hτ_ioo.2))
      fun δ hδ ↦ ?_)
    rw [← integral_Ioc_eq_integral_Ioo]
    exact mul_nonneg (inv_nonneg.2 hδ.1.le)
      (h_setInt_nn d τ (τ + δ) hτ_ioo.1.le (le_add_of_nonneg_right hδ.1.le) (by linarith [hδ.2]))
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_all_iff.2 h_ae_d, ae_restrict_mem measurableSet_Ioo] with τ hτ_d hτ_ioo
  have hτ_icc : τ ∈ Icc a b := Ioo_subset_Icc_self hτ_ioo
  refine innerErealClarkeSubdiff_of_hypo_closure (ψ₀ := ψ τ) hbot hlsc hU₀ hc
    (hy_mem τ hτ_icc) (hy_top τ hτ_icc) fun z hzU ζ hζ ↦ ?_
  have hcl : (⟨(z, ζ), ⟨hzU, hζ⟩⟩ : S) ∈ closure D₀ := hD₀_dense.closure_eq ▸ mem_univ _
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.1 hcl
  have h_cont : Continuous (fun p : E × E ↦ g_lim p.1 p.2 τ) := by
    dsimp only [g_lim]
    exact ((continuous_const.sub continuous_snd).inner (continuous_const.sub continuous_fst)).add
      ((continuous_const.mul (continuous_const.add continuous_snd.norm)).mul
        ((continuous_const.sub continuous_fst).norm.pow 2))
  exact ge_of_tendsto ((h_cont.tendsto (z, ζ)).comp (continuous_subtype_val.tendsto _ |>.comp
    hseq_lim)) (Eventually.of_forall fun k ↦ hτ_d ⟨seq k, hseq_mem k⟩)

omit [FiniteDimensional ℝ E] in
/-- Local agreement of `clarkeGradSubdiff` for locally eventually equal functions. -/
theorem clarkeGradSubdiff_eq_of_eventuallyEq {f g : E → ℝ} {y : E} (hfg : f =ᶠ[𝓝 y] g) :
    VariationalAnalysis.clarkeGradSubdiff f y = VariationalAnalysis.clarkeGradSubdiff g y := by
  have hdir : ∀ v : E,
      VariationalAnalysis.clarkeDirDeriv f y v = VariationalAnalysis.clarkeDirDeriv g y v := by
    intro v
    rw [VariationalAnalysis.clarkeDirDeriv_def, VariationalAnalysis.clarkeDirDeriv_def]
    refine Filter.limsup_congr ?_
    have h1 : Tendsto (fun p : E × ℝ ↦ p.1) (𝓝 y ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 y) := tendsto_fst
    have h2 : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v) (𝓝 y ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 y) := by
      simpa using (tendsto_fst : Tendsto Prod.fst (𝓝 y ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 y)).add
        (((tendsto_snd : Tendsto Prod.snd (𝓝 y ×ˢ 𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ))).mono_right
          nhdsWithin_le_nhds).smul tendsto_const_nhds)
    filter_upwards [h1.eventually hfg, h2.eventually hfg] with p hp1 hp2; rw [hp1, hp2]
  ext ζ; simp only [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le, hdir]

omit [FiniteDimensional ℝ E] in
/-- Local agreement of `clarkeGradSubdiff` on an open set where two functions coincide. -/
theorem clarkeGradSubdiff_eq_of_eqOn {f g : E → ℝ} {U : Set E} {y : E}
    (hU : IsOpen U) (hfg : EqOn f g U) (hy : y ∈ U) :
    VariationalAnalysis.clarkeGradSubdiff f y = VariationalAnalysis.clarkeGradSubdiff g y :=
  clarkeGradSubdiff_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hy) hfg)

private lemma lipschitzWith_radialMollification [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith L
      (MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump δ g) := by
  have hφ_cont : Continuous (MeasureTheory.normalizedRadialBump : E → ℝ) :=
    (MeasureTheory.contDiff_normalizedRadialBump (n := 0)).continuous
  have hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → MeasureTheory.normalizedRadialBump y = 0 :=
    fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm
  let mr : E → ℝ := MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ
  have hmr_nn : ∀ y : E, 0 ≤ mr y := MeasureTheory.rescaledMollifier_nonneg hδ.le
    MeasureTheory.normalizedRadialBump_nonneg
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, MeasureTheory.radialMollification_apply,
    MeasureTheory.radialMollification_apply,
    ← integral_sub
      (MeasureTheory.integrable_mul_rescaledMollifier_of_locallyIntegrable
        hδ hφ_cont hφ_supp hg.continuous.locallyIntegrable x₁)
      (MeasureTheory.integrable_mul_rescaledMollifier_of_locallyIntegrable
        hδ hφ_cont hφ_supp hg.continuous.locallyIntegrable x₂),
    ← Real.norm_eq_abs]
  have h_int : Integrable (fun y : E ↦ ((L : ℝ) * dist x₁ x₂) * mr y) volume :=
    (MeasureTheory.integrable_rescaledMollifier hδ
      MeasureTheory.integrable_normalizedRadialBump).const_mul _
  refine (norm_integral_le_integral_norm _).trans <| (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _) h_int (Eventually.of_forall fun y ↦ ?_)).trans_eq
    (by rw [integral_const_mul, MeasureTheory.integral_rescaledMollifier hδ,
      MeasureTheory.integral_normalizedRadialBump, mul_one])
  dsimp only
  rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hmr_nn y)]
  have hdist : |g (x₁ - y) - g (x₂ - y)| ≤ (L : ℝ) * dist x₁ x₂ := by
    simpa [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] using
      hg.dist_le_mul (x₁ - y) (x₂ - y)
  exact mul_le_mul_of_nonneg_right hdist (hmr_nn y)

private lemma norm_gradient_radialMollification_le [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) {δ : ℝ} (hδ : 0 < δ) (z : E) :
    ‖gradient (MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump δ g) z‖ ≤
      (L : ℝ) := by
  have hcd : ContDiff ℝ 1
      (MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump δ g) :=
    MeasureTheory.contDiff_radialMollification hδ
      (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
      MeasureTheory.contDiff_normalizedRadialBump hg.continuous.locallyIntegrable
  have hgrad := ((hcd.differentiable one_ne_zero z).hasGradientAt.hasFDerivAt).fderiv
  rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E), ← hgrad]
  exact norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_radialMollification hg hδ)

private lemma eventually_inner_gradient_radialMollification_le [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} {L : ℝ≥0} {a b : ℝ} {x_seq : ℕ → ℝ → E} {x : ℝ → E} {lams : ℕ → ℝ}
    (hg : LipschitzWith L g) (hlams_pos : ∀ n, 0 < lams n)
    (hlams_lim : Tendsto lams atTop (𝓝 0))
    (hx_unif : ∀ eps > (0 : ℝ), ∃ N, ∀ n ≥ N, ∀ t ∈ Icc a b, ‖x_seq n t - x t‖ < eps)
    {τ : ℝ} (hτ : τ ∈ Icc a b) (d : E) {c : ℝ}
    (hc : (VariationalAnalysis.clarkeDirDeriv g (x τ) d).toReal < c) :
    ∀ᶠ n in atTop,
      ⟪gradient (MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump (lams n) g)
        (x_seq n τ), d⟫_ℝ ≤ c := by
  have hK : VariationalAnalysis.IsLocallyLipschitzWithAt (L : ℝ) g (x τ) :=
    ⟨L.coe_nonneg, univ, univ_mem, fun y _ z _ ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using hg.dist_le_mul y z⟩
  have hlt_cd : VariationalAnalysis.clarkeDirDeriv g (x τ) d < (c : EReal) := by
    rwa [← hK.coe_toReal_clarkeDirDeriv d, EReal.coe_lt_coe_iff]
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1
    (eventually_lt_of_limsup_lt (by simpa [VariationalAnalysis.clarkeDirDeriv_def] using hlt_cd))
  obtain ⟨δ, hδ, hP_sub⟩ := Metric.mem_nhds_iff.1 hP
  obtain ⟨h₀, hh₀, hQ_sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hQ
  obtain ⟨N₁, hN₁⟩ := hx_unif (δ / 2) (half_pos hδ)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hlams_lim.eventually (Iio_mem_nhds (half_pos hδ)))
  have hφ_cont : Continuous (MeasureTheory.normalizedRadialBump : E → ℝ) :=
    (MeasureTheory.contDiff_normalizedRadialBump (n := 0)).continuous
  have hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → MeasureTheory.normalizedRadialBump y = 0 :=
    fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm
  refine eventually_atTop.2 ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ := hN₁ n (le_trans (le_max_left _ _) hn) τ hτ
  have hn₂ := hN₂ n (le_trans (le_max_right _ _) hn)
  let gn : E → ℝ :=
    MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump (lams n) g
  have hcd : ContDiff ℝ 1 gn :=
    MeasureTheory.contDiff_radialMollification (hlams_pos n) hφ_supp
      MeasureTheory.contDiff_normalizedRadialBump hg.continuous.locallyIntegrable
  have h1 := (hcd.differentiable one_ne_zero (x_seq n τ)).hasGradientAt.hasFDerivAt
  rw [← show x_seq n τ + (0 : ℝ) • d = x_seq n τ by simp] at h1
  have h2 : HasDerivAt (fun h : ℝ ↦ x_seq n τ + h • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add (x_seq n τ)
  have h_hasD : HasDerivAt (fun h : ℝ ↦ gn (x_seq n τ + h • d))
      ⟪gradient gn (x_seq n τ), d⟫_ℝ 0 := by
    simpa [Function.comp_def] using (h1.comp (0 : ℝ) h2.hasFDerivAt).hasDerivAt
  have h_slope : Tendsto (fun h : ℝ ↦ (gn (x_seq n τ + h • d) - gn (x_seq n τ)) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradient gn (x_seq n τ), d⟫_ℝ) :=
    ((hasDerivAt_iff_tendsto_slope.1 h_hasD).mono_left
      (nhdsWithin_mono 0 fun _ hh ↦ ne_of_gt hh)).congr fun h ↦ by
      simp [slope_def_field, div_eq_inv_mul]
  refine le_of_tendsto h_slope (Filter.eventually_of_mem (Ioo_mem_nhdsGT hh₀) fun h hh ↦ ?_)
  have h_int1 := MeasureTheory.integrable_mul_rescaledMollifier_of_locallyIntegrable
    (hlams_pos n) hφ_cont hφ_supp hg.continuous.locallyIntegrable (x_seq n τ + h • d)
  have h_int2 := MeasureTheory.integrable_mul_rescaledMollifier_of_locallyIntegrable
    (hlams_pos n) hφ_cont hφ_supp hg.continuous.locallyIntegrable (x_seq n τ)
  let mr : E → ℝ := MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump (lams n)
  have hmr_nn : ∀ y : E, 0 ≤ mr y := MeasureTheory.rescaledMollifier_nonneg (hlams_pos n).le
    MeasureTheory.normalizedRadialBump_nonneg
  have h_eq_fn (y : E) : h⁻¹ * (g (x_seq n τ + h • d - y) * mr y - g (x_seq n τ - y) * mr y) =
      ((g ((x_seq n τ - y) + h • d) - g (x_seq n τ - y)) / h) * mr y := by
    rw [show x_seq n τ + h • d - y = (x_seq n τ - y) + h • d by abel]; ring
  have h_eq_int : (gn (x_seq n τ + h • d) - gn (x_seq n τ)) / h =
      ∫ y : E, ((g ((x_seq n τ - y) + h • d) - g (x_seq n τ - y)) / h) * mr y := by
    dsimp only [gn]
    rw [MeasureTheory.radialMollification_apply, MeasureTheory.radialMollification_apply,
      ← integral_sub h_int1 h_int2, div_eq_inv_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall h_eq_fn)
  have h_rhs : Integrable (fun y : E ↦ c * mr y) volume :=
    (MeasureTheory.integrable_rescaledMollifier (hlams_pos n)
      MeasureTheory.integrable_normalizedRadialBump).const_mul c
  rw [h_eq_int]
  refine (integral_mono
    (((h_int1.sub h_int2).const_mul h⁻¹).congr (Eventually.of_forall h_eq_fn)) h_rhs
    fun y ↦ ?_).trans_eq (by rw [integral_const_mul,
      MeasureTheory.integral_rescaledMollifier (hlams_pos n),
      MeasureTheory.integral_normalizedRadialBump, mul_one])
  by_cases hy : lams n ≤ ‖y‖
  · rw [show mr y = 0 from MeasureTheory.rescaledMollifier_eq_zero_of_le_norm (hlams_pos n)
      hφ_supp hy, mul_zero, mul_zero]
  · push Not at hy
    have hy_ball : x_seq n τ - y ∈ ball (x τ) δ := Metric.mem_ball.2 <| by
      rw [dist_eq_norm, show x_seq n τ - y - x τ = (x_seq n τ - x τ) - y by abel]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have h_le_c : (g ((x_seq n τ - y) + h • d) - g (x_seq n τ - y)) / h ≤ c :=
      (EReal.coe_lt_coe_iff.1 (hPQ (hP_sub hy_ball) (hQ_sub ⟨hh.1, hh.2.le⟩))).le
    exact mul_le_mul_of_nonneg_right h_le_c (hmr_nn y)

/-- **Weak `L²` subdifferential limit under radial mollification**: if `g` is globally
`L`-Lipschitz, `x_seq n → x` uniformly on `[a, b]`, `lams n → 0⁺`, and
`gradient (radialMollification normalizedRadialBump (lams n) g) (x_seq n ·) ⇀ w` weakly in
`L²(a, b; E)`, then `w(t) ∈ ∂g(x(t))` for a.e. `t ∈ [a, b]`. -/
theorem mem_clarkeGradSubdiff_ae_of_tendsto_radialMollification_weak_L2
    [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} {L : ℝ≥0} {a b : ℝ} {x_seq : ℕ → ℝ → E} {x : ℝ → E} {lams : ℕ → ℝ} {w : ℝ → E}
    (hg : LipschitzWith L g) (hx_cont : ContinuousOn x (Icc a b))
    (hx_unif : ∀ eps > (0 : ℝ), ∃ N, ∀ n ≥ N, ∀ t ∈ Icc a b, ‖x_seq n t - x t‖ < eps)
    (hlams_pos : ∀ n, 0 < lams n) (hlams_lim : Tendsto lams atTop (𝓝 0))
    (hw_mem : MemLp w 2 (volume.restrict (Icc a b)))
    (hw_lp : ∀ n, MemLp (fun t ↦ gradient
      (MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump (lams n) g)
      (x_seq n t)) 2 (volume.restrict (Icc a b)))
    (hw_weak : Tendsto
      (fun n ↦ toWeakSpace ℝ (Lp E 2 (volume.restrict (Icc a b))) ((hw_lp n).toLp _))
      atTop
      (𝓝 (toWeakSpace ℝ (Lp E 2 (volume.restrict (Icc a b))) (hw_mem.toLp w)))) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), w t ∈ VariationalAnalysis.clarkeGradSubdiff g (x t) := by
  have : Fact (volume (Icc a b) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let w_seq : ℕ → ℝ → E := fun n t ↦ gradient
    (MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump (lams n) g) (x_seq n t)
  have hK : ∀ z : E, VariationalAnalysis.IsLocallyLipschitzWithAt (L : ℝ) g z := fun z ↦
    ⟨L.coe_nonneg, univ, univ_mem, fun y₁ _ y₂ _ ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using hg.dist_le_mul y₁ y₂⟩
  have hG_meas :
      Measurable (fun p : E × E ↦ (VariationalAnalysis.clarkeDirDeriv g p.1 p.2).toReal) :=
    measurable_of_Iio fun c ↦ IsOpen.measurableSet <| isOpen_iff_mem_nhds.2 fun p hp ↦ by
      have h1 := upperSemicontinuousOn_toReal_clarkeDirDeriv isOpen_univ
        (isLocallyLipschitzOn_iff.2 fun _ _ ↦ ⟨L, univ, univ_mem, hg.lipschitzOnWith⟩)
        p ⟨trivial, trivial⟩ c hp
      rwa [univ_prod_univ, nhdsWithin_univ] at h1
  have h_ae_dir : ∀ d : E, ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      ⟪w τ, d⟫_ℝ ≤ (VariationalAnalysis.clarkeDirDeriv g (x τ) d).toReal := fun d ↦ by
    let φ_d : ℝ → ℝ := fun τ ↦ (VariationalAnalysis.clarkeDirDeriv g (x τ) d).toReal
    let M : ℝ := (L : ℝ) * ‖d‖
    have hφ_int : Integrable φ_d μ :=
      (integrable_const M).mono'
        (hG_meas.comp_aemeasurable ((hx_cont.aemeasurable measurableSet_Icc).prodMk
          aemeasurable_const)).aestronglyMeasurable
        (Eventually.of_forall fun τ ↦ by
          rw [Real.norm_eq_abs]; exact (hK (x τ)).abs_toReal_clarkeDirDeriv_le d)
    have h_int_le : ∀ p q : ℝ, a ≤ p → p ≤ q → q ≤ b →
        ∫ τ in Ioc p q, ⟪w τ, d⟫_ℝ ∂volume ≤ ∫ τ in Ioc p q, φ_d τ ∂volume := by
      intro p q hp _ hqb
      have hsub : Ioc p q ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc hp hqb)
      let rest {f : ℝ → ℝ} (h : Integrable f μ) : IntegrableOn f (Ioc p q) volume :=
        h.mono_measure (Measure.restrict_mono hsub le_rfl)
      let ν : Measure ℝ := volume.restrict (Ioc p q)
      have : Fact (ν univ < ⊤) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top⟩
      let f_n (n : ℕ) (τ : ℝ) : ENNReal := ENNReal.ofReal (M - ⟪w_seq n τ, d⟫_ℝ)
      let f_lim (τ : ℝ) : ENNReal := ENNReal.ofReal (M - φ_d τ)
      have hf_aem : ∀ n, AEMeasurable (f_n n) ν := fun n ↦
        ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          ((continuous_const.sub (continuous_id.inner continuous_const)).comp_aestronglyMeasurable
            ((hw_lp n).aestronglyMeasurable.mono_measure
              (Measure.restrict_mono hsub le_rfl))).aemeasurable
      have h_pt_liminf : ∀ᵐ τ ∂ν, f_lim τ ≤ Filter.liminf (fun n ↦ f_n n τ) atTop := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ_ioc
        have h_seq_eps : ∀ k : ℕ, ENNReal.ofReal (M - (φ_d τ + 1 / ((k : ℝ) + 1))) ≤
            Filter.liminf (fun n ↦ f_n n τ) atTop := fun k ↦ by
          have hev := eventually_inner_gradient_radialMollification_le hg hlams_pos hlams_lim
            hx_unif (hsub hτ_ioc) d (c := φ_d τ + 1 / ((k : ℝ) + 1))
            (by linarith [one_div_pos.2 (by positivity : (0 : ℝ) < (k : ℝ) + 1)])
          exact Filter.le_liminf_of_le (by isBoundedDefault)
            (hev.mono fun n hn ↦ ENNReal.ofReal_le_ofReal (by linarith))
        have h_tend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (M - (φ_d τ + 1 / ((k : ℝ) + 1))))
            atTop (𝓝 (f_lim τ)) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp <| by
            simpa using tendsto_const_nhds.sub (tendsto_const_nhds.add
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        exact le_of_tendsto h_tend (Eventually.of_forall h_seq_eps)
      have h_lint_le := (lintegral_mono_ae h_pt_liminf).trans (lintegral_liminf_le' hf_aem)
      have h_lim_eq : ∫⁻ τ, f_lim τ ∂ν = ENNReal.ofReal (∫ τ in Ioc p q, (M - φ_d τ) ∂volume) :=
        (ofReal_integral_eq_lintegral_ofReal (rest ((integrable_const M).sub hφ_int))
          (Eventually.of_forall fun τ ↦ sub_nonneg.2
            ((le_abs_self _).trans ((hK (x τ)).abs_toReal_clarkeDirDeriv_le d)))).symm
      have h_fn_eq : ∀ n, ∫⁻ τ, f_n n τ ∂ν =
          ENNReal.ofReal (∫ τ in Ioc p q, (M - ⟪w_seq n τ, d⟫_ℝ) ∂volume) := fun n ↦
        (ofReal_integral_eq_lintegral_ofReal
          (rest ((integrable_const M).sub
            ((hw_lp n).integrable_inner (𝕜 := ℝ) (memLp_const d))))
          (Eventually.of_forall fun τ ↦ sub_nonneg.2 <| (real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right
              (norm_gradient_radialMollification_le hg (hlams_pos n) (x_seq n τ))
              (norm_nonneg d)))).symm
      have h_int_tend : Tendsto (fun n ↦ ∫ τ in Ioc p q, (M - ⟪w_seq n τ, d⟫_ℝ) ∂volume) atTop
          (𝓝 (∫ τ in Ioc p q, (M - ⟪w τ, d⟫_ℝ) ∂volume)) := by
        have hsub_eq : ∀ (u : ℝ → E) (hu : MemLp u 2 μ),
            ∫ τ in Ioc p q, (M - ⟪u τ, d⟫_ℝ) ∂volume =
              (∫ τ in Ioc p q, M ∂volume) - ∫ τ in Ioc p q, ⟪u τ, d⟫_ℝ ∂volume := fun u hu ↦
          integral_sub (rest (integrable_const M))
            (rest (hu.integrable_inner (𝕜 := ℝ) (memLp_const d)))
        simp_rw [fun n ↦ hsub_eq (w_seq n) (hw_lp n), hsub_eq w hw_mem]
        exact tendsto_const_nhds.sub (tendsto_setIntegral_inner_of_tendsto_weak_L2
          hp hqb hw_lp hw_mem (memLp_const d) hw_weak)
      have h_enn_tend : Tendsto (fun n ↦ ∫⁻ τ, f_n n τ ∂ν) atTop
          (𝓝 (ENNReal.ofReal (∫ τ in Ioc p q, (M - ⟪w τ, d⟫_ℝ) ∂volume))) := by
        simp_rw [h_fn_eq]; exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_int_tend
      rw [h_lim_eq, h_enn_tend.liminf_eq] at h_lint_le
      have h_rhs_nn : 0 ≤ ∫ τ in Ioc p q, (M - ⟪w τ, d⟫_ℝ) ∂volume :=
        ge_of_tendsto h_int_tend (Eventually.of_forall fun n ↦ integral_nonneg fun τ ↦
          sub_nonneg.2 <| (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
            (norm_gradient_radialMollification_le hg (hlams_pos n) (x_seq n τ)) (norm_nonneg d)))
      have h_real_le := (ENNReal.ofReal_le_ofReal_iff h_rhs_nn).1 h_lint_le
      rw [integral_sub (rest (integrable_const M)) (rest hφ_int),
        integral_sub (rest (integrable_const M))
          (rest (hw_mem.integrable_inner (𝕜 := ℝ) (memLp_const d)))] at h_real_le
      linarith
    have hw_int := (hw_mem.integrable_inner (𝕜 := ℝ) (memLp_const d)).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
    have hφ_int_oo := hφ_int.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
    filter_upwards [MeasureTheory.ae_tendsto_inv_mul_setIntegral_Ioo_right hw_int,
      MeasureTheory.ae_tendsto_inv_mul_setIntegral_Ioo_right hφ_int_oo,
      ae_restrict_mem measurableSet_Ioo] with τ hw_τ hφ_τ hτ_ioo
    refine le_of_tendsto_of_tendsto hw_τ hφ_τ (Filter.eventually_of_mem
      (Ioo_mem_nhdsGT (sub_pos.2 hτ_ioo.2)) fun δ hδ ↦ ?_)
    dsimp only
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo]
    exact mul_le_mul_of_nonneg_left (h_int_le τ (τ + δ) hτ_ioo.1.le
      (le_add_of_nonneg_right hδ.1.le) (by linarith [hδ.2])) (inv_nonneg.2 hδ.1.le)
  obtain ⟨D_E, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have : Countable D_E := hD_count.to_subtype
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_all_iff.2 fun d : D_E ↦ h_ae_dir d.1] with τ hτ_d
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le]
  intro d
  rw [← (hK (x τ)).coe_toReal_clarkeDirDeriv d, EReal.coe_le_coe_iff]
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.1 (hD_dense d)
  have h_lhs : Tendsto (fun k ↦ ⟪w τ, seq k⟫_ℝ) atTop (𝓝 ⟪w τ, d⟫_ℝ) :=
    (continuous_const.inner continuous_id).tendsto d |>.comp hseq_lim
  have h_rhs : Tendsto (fun k ↦ (VariationalAnalysis.clarkeDirDeriv g (x τ) (seq k)).toReal)
      atTop (𝓝 (VariationalAnalysis.clarkeDirDeriv g (x τ) d).toReal) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.1 hseq_lim).const_mul (L : ℝ))
    rw [Real.norm_eq_abs]; exact (hK (x τ)).abs_toReal_clarkeDirDeriv_sub_le (seq k) d
  exact le_of_tendsto_of_tendsto h_lhs h_rhs
    (Eventually.of_forall fun k ↦ hτ_d ⟨seq k, hseq_mem k⟩)

end WeakSubdiffLimits

end Papers.arxiv_2412_05952
