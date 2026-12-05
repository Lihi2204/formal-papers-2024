module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Chowdhury, Subhajit Dutta, Marc G.
   Genton, "Uniform-over-dimension convergence with application to location tests for
   high-dimensional data", arXiv:2403.16328, https://arxiv.org/abs/2403.16328. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Papers.arxiv_2403_16328.EigenWeights
import Papers.arxiv_2403_16328.QuadraticEigenDecomp
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Moments.Chebyshev

/-!
# Counterexamples for Sample-Mean Quadratic-Form Convergence

Counterexamples witnessing discrepancies in `\label{lemma_gaussian}` of `arXiv:2403.16328`:
uncentered target (`exists_counterexample_lemma_gaussian_uncentered`), missing uniform higher
moments (`exists_counterexample_lemma_gaussian_without_uniform_moment`), and Condition (b) trace
divergence (`exists_counterexample_lemma_gaussian_condition_b_trace`).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2403_16328

private lemma not_tendsto_zero_of_eventually_ge {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ n, c ≤ a n) : ¬ Tendsto a atTop (𝓝 0) := fun ht ↦ by
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall h)]

private lemma bddAbove_abs_integral_sub {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)]
    (P : (p : ℕ) → Measure (Ω p)) (Q : ℕ → Measure ℝ) [∀ p, IsProbabilityMeasure (P p)]
    [∀ p, IsProbabilityMeasure (Q p)] (g : (p : ℕ) → Ω p → ℝ) (f : ℝ →ᵇ ℝ) :
    BddAbove (range fun p : ℕ ↦ |∫ z, f (g p z) ∂(P p) - ∫ x, f x ∂(Q p)|) := by
  refine ⟨2 * ‖f‖, ?_⟩; rintro _ ⟨p, rfl⟩
  have h1 : |∫ z, f (g p z) ∂(P p)| ≤ ‖f‖ := by
    rw [← Real.norm_eq_abs]
    by_cases hm : AEStronglyMeasurable (fun z ↦ f (g p z)) (P p)
    · simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := P p) (C := ‖f‖)
        (ae_of_all _ fun _ ↦ f.norm_coe_le_norm _)
    · rw [integral_non_aestronglyMeasurable hm, norm_zero]; exact norm_nonneg _
  have h2 : |∫ x, f x ∂(Q p)| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_integral_le_norm _
  exact (abs_sub _ _).trans (by linarith)

/-! ### 1. Counterexample to the uncentered target in Lemma `lemma_gaussian` -/

private lemma map_sum_pi_stdGaussian (n : ℕ) :
    (Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1)).map (fun z ↦ ∑ i, z i) =
      gaussianReal 0 ((n + 1 : ℕ) : ℝ≥0) := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_); rw [charFun_map_sum_pi_eq_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.pow_apply,
    charFun_gaussianReal, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma map_scaled_mean_sq_pi_gaussianReal (n : ℕ) :
    (Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1)).map
      (fun z : Fin (n + 1) → ℝ ↦ ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ∑ i, z i) ^ 2) =
      TauCeti.Probability.chiSquaredMeasure 1 := by
  let μ : Measure (Fin (n + 1) → ℝ) := Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1)
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hscale : μ.map (fun z ↦ (√((n : ℝ) + 1))⁻¹ * ∑ i, z i) = gaussianReal 0 1 := by
    rw [show (fun z : Fin (n + 1) → ℝ ↦ (√((n : ℝ) + 1))⁻¹ * ∑ i, z i) =
        ((√((n : ℝ) + 1))⁻¹ * ·) ∘ (fun z ↦ ∑ i, z i) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), map_sum_pi_stdGaussian,
      gaussianReal_map_const_mul, mul_zero]; congr 1; apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, inv_pow, Real.sq_sqrt hn.le]
    push_cast; field_simp
  rw [show (fun z : Fin (n + 1) → ℝ ↦ ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ∑ i, z i) ^ 2) =
      (· ^ 2) ∘ (fun z ↦ (√((n : ℝ) + 1))⁻¹ * ∑ i, z i) from by
        ext z; simp only [Function.comp_apply, mul_pow, inv_pow, Real.sq_sqrt hn.le]; field_simp,
    ← Measure.map_map (by fun_prop) (by fun_prop), hscale, TauCeti.Probability.gaussianReal_map_sq]

/-- For `p = 1` and i.i.d. `Z_i ~ N(0, 1)`, `(n + 1) * Z̄ ^ 2 - 1` has exact law
`(chiSquaredMeasure 1).map (· - 1)` for all `n`, strictly distinct from `chiSquaredMeasure 1`. -/
theorem exists_counterexample_lemma_gaussian_uncentered :
    ∃ (f : ℝ →ᵇ ℝ) (c : ℝ), 0 < c ∧
      (∀ n : ℕ, (Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1)).map
          (fun z : Fin (n + 1) → ℝ ↦ ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ∑ i, z i) ^ 2 - 1) =
        (TauCeti.Probability.chiSquaredMeasure 1).map (· - 1)) ∧
      (∀ n : ℕ, c ≤ |∫ z, f (((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ∑ i, z i) ^ 2 - 1)
            ∂Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) -
          ∫ w, f w ∂TauCeti.Probability.chiSquaredMeasure 1|) ∧
      ¬ Tendsto (fun n : ℕ ↦ |∫ z, f (((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ∑ i, z i) ^ 2 - 1)
            ∂Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) -
          ∫ w, f w ∂TauCeti.Probability.chiSquaredMeasure 1|) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ max 0 (min 1 (-x))) (by fun_prop) 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
  have hf_apply (x : ℝ) : f x = max 0 (min 1 (-x)) := rfl
  have hf_chi_zero : ∫ w, f w ∂TauCeti.Probability.chiSquaredMeasure 1 = 0 :=
    integral_eq_zero_of_ae ((TauCeti.Probability.ae_nonneg_chiSquaredMeasure 1).mono fun w hw ↦
      max_eq_left ((min_le_right 1 (-w)).trans (neg_nonpos.mpr hw)))
  have hf_shift_pos : 0 < ∫ w, f (w - 1) ∂TauCeti.Probability.chiSquaredMeasure 1 := by
    rw [← TauCeti.Probability.gaussianReal_map_sq,
      integral_map (φ := fun x : ℝ ↦ x ^ 2) (f := fun w : ℝ ↦ f (w - 1)) (by fun_prop)
        (f.continuous.comp (by fun_prop)).aestronglyMeasurable,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hnn : 0 ≤ fun x : ℝ ↦ gaussianPDFReal 0 1 x • f (x ^ 2 - 1) := fun x ↦
      mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (le_max_left _ _)
    have hint : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x • f (x ^ 2 - 1)) volume := by
      refine Integrable.mono' (integrable_gaussianPDFReal 0 1)
        (((measurable_gaussianPDFReal 0 1).aestronglyMeasurable).smul
          (f.continuous.comp (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
      have hle1 : |f (x ^ 2 - 1)| ≤ 1 := by
        rw [hf_apply, abs_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_left _ _)
      simpa using mul_le_mul_of_nonneg_left hle1 (gaussianPDFReal_nonneg 0 1 x)
    rw [integral_pos_iff_support_of_nonneg hnn hint]
    refine lt_of_lt_of_le (by simp [Real.volume_Ioo]) (measure_mono (s := Ioo (-1 : ℝ) 1) ?_)
    intro x hx; simp only [Function.mem_support, smul_eq_mul, ne_eq, mul_eq_zero, not_or, hf_apply]
    exact ⟨(gaussianPDFReal_pos 0 1 x one_ne_zero).ne',
      (lt_of_lt_of_le (lt_min one_pos (by nlinarith [hx.1, hx.2])) (le_max_right _ _)).ne'⟩
  have hlaw (n : ℕ) : (Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1)).map
      (fun z : Fin (n + 1) → ℝ ↦ ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ∑ i, z i) ^ 2 - 1) =
      (TauCeti.Probability.chiSquaredMeasure 1).map (· - 1) := by
    rw [show (fun z : Fin (n + 1) → ℝ ↦ ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ∑ i, z i) ^ 2 - 1) =
        (· - 1) ∘ (fun z ↦ ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ∑ i, z i) ^ 2) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), map_scaled_mean_sq_pi_gaussianReal]
  have hint_eq (n : ℕ) : |∫ z, f (((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ∑ i, z i) ^ 2 - 1)
        ∂Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) -
      ∫ w, f w ∂TauCeti.Probability.chiSquaredMeasure 1| =
      ∫ w, f (w - 1) ∂TauCeti.Probability.chiSquaredMeasure 1 := by
    rw [← integral_map (by fun_prop) f.continuous.aestronglyMeasurable, hlaw n,
      integral_map (by fun_prop) f.continuous.aestronglyMeasurable,
      hf_chi_zero, sub_zero, abs_of_pos hf_shift_pos]
  exact ⟨f, _, hf_shift_pos, hlaw, fun n ↦ (hint_eq n).ge,
    not_tendsto_zero_of_eventually_ge hf_shift_pos fun n ↦ (hint_eq n).ge⟩

/-! ### 2. Counterexample to Lemma `lemma_gaussian` without uniform higher-moment control -/

private def threePointLaw (p : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 - ((p : ℝ) + 1)⁻¹) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (2 * ((p : ℝ) + 1))⁻¹ • Measure.dirac (√((p : ℝ) + 1)) +
    ENNReal.ofReal (2 * ((p : ℝ) + 1))⁻¹ • Measure.dirac (-√((p : ℝ) + 1))
private lemma isProbabilityMeasure_threePointLaw (p : ℕ) :
    IsProbabilityMeasure (threePointLaw p) := by
  constructor
  have h1 : (0 : ℝ) ≤ 1 - ((p : ℝ) + 1)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) p]))
  have h2 : (0 : ℝ) ≤ (2 * ((p : ℝ) + 1))⁻¹ := by positivity
  simp only [threePointLaw, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul, mul_one, ← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h2]
  rw [show 1 - ((p : ℝ) + 1)⁻¹ + (2 * ((p : ℝ) + 1))⁻¹ + (2 * ((p : ℝ) + 1))⁻¹ = 1
    by field_simp; ring, ENNReal.ofReal_one]
private lemma integral_threePointLaw (p : ℕ) (g : ℝ → ℝ) :
    ∫ x, g x ∂threePointLaw p = (1 - ((p : ℝ) + 1)⁻¹) * g 0 +
      (2 * ((p : ℝ) + 1))⁻¹ * g (√((p : ℝ) + 1)) +
      (2 * ((p : ℝ) + 1))⁻¹ * g (-√((p : ℝ) + 1)) := by
  have h1 : (0 : ℝ) ≤ 1 - ((p : ℝ) + 1)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) p]))
  have h2 : (0 : ℝ) ≤ (2 * ((p : ℝ) + 1))⁻¹ := by positivity
  have hd (c a : ℝ) : Integrable g (ENNReal.ofReal c • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  rw [threePointLaw, integral_add_measure ((hd _ _).add_measure (hd _ _)) (hd _ _),
    integral_add_measure (hd _ _) (hd _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2]
private lemma threePointLaw_zero_ge (p : ℕ) :
    ENNReal.ofReal (1 - ((p : ℝ) + 1)⁻¹) ≤ threePointLaw p {0} := by
  simp only [threePointLaw, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_singleton _),
    smul_eq_mul, mul_one]; exact le_add_right (le_add_right le_rfl)

/-- Even after centering and `√2`-scaling `\label{lemma_gaussian}`, uniform-over-`p` convergence
fails without a uniform higher-moment or uniform-integrability assumption across `p`. -/
theorem exists_counterexample_lemma_gaussian_without_uniform_moment :
    let target : Measure ℝ := (TauCeti.Probability.chiSquaredMeasure 1).map (fun w ↦ (w - 1) / √2)
    ∃ (ν : ℕ → Measure ℝ) (f : ℝ →ᵇ ℝ),
      (∀ p, IsProbabilityMeasure (ν p)) ∧ (∀ p, ∫ x, x ∂(ν p) = 0) ∧
      (∀ p, ∫ x, x ^ 2 ∂(ν p) = 1) ∧
      (∀ n : ℕ, (1 / 4 : ℝ) ≤ ⨆ p : ℕ,
        |∫ z, f ((((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), z i) ^ 2 - 1) / √2)
            ∂Measure.pi (fun _ : Fin (n + 1) ↦ ν p) - ∫ x, f x ∂target|) ∧
      ¬ Tendsto (fun n : ℕ ↦ ⨆ p : ℕ,
        |∫ z, f ((((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), z i) ^ 2 - 1) / √2)
            ∂Measure.pi (fun _ : Fin (n + 1) ↦ ν p) - ∫ x, f x ∂target|) atTop (𝓝 0) := by
  intro target
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let _ : IsProbabilityMeasure target :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let g (M : ℕ) (x : ℝ) : ℝ := Real.exp (-((M : ℝ) * (x + 1 / √2) ^ 2))
  have hg_le_one (M : ℕ) (x : ℝ) : ‖g M x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg M) (sq_nonneg _)))
  have hg_lim : Tendsto (fun M : ℕ ↦ ∫ x, g M x ∂target) atTop (𝓝 0) := by
    have hne : ∀ᵐ x ∂target, x ≠ -(1 / √2) := by
      rw [ae_iff, show {x : ℝ | ¬ x ≠ -(1 / √2)} = {-(1 / √2)} by ext; simp,
        Measure.map_apply (by fun_prop) (measurableSet_singleton _),
        show (fun w : ℝ ↦ (w - 1) / √2) ⁻¹' {-(1 / √2)} = {0} from by
          ext w; simp only [mem_preimage, mem_singleton_iff]
          have : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
          exact ⟨fun h ↦ by have := congrArg (· * √2) h; field_simp at this; linarith,
            fun hw ↦ by subst hw; ring⟩]
      exact TauCeti.Probability.chiSquaredMeasure_singleton zero_lt_one 0
    simpa using tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
      (fun M ↦ (by fun_prop : Continuous (g M)).aestronglyMeasurable) (integrable_const (1 : ℝ))
      (fun M ↦ ae_of_all _ fun x ↦ hg_le_one M x) (hne.mono fun x hx ↦
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const
            (sq_pos_of_ne_zero fun h ↦ hx (by linarith)))))
  obtain ⟨M, hM⟩ := ((tendsto_order.mp hg_lim).2 (1 / 4) (by norm_num)).exists
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (g M) (by fun_prop) 1
    (hg_le_one M)
  have hprob : ∀ p, IsProbabilityMeasure (threePointLaw p) := isProbabilityMeasure_threePointLaw
  have hbound (n : ℕ) : (1 / 4 : ℝ) ≤ ⨆ p : ℕ,
      |∫ z, f ((((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), z i) ^ 2 - 1) / √2)
          ∂Measure.pi (fun _ : Fin (n + 1) ↦ threePointLaw p) - ∫ x, f x ∂target| := by
    let U (z : Fin (n + 1) → ℝ) : ℝ := (((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ∑ i, z i) ^ 2 - 1) / √2
    have hU_cont : Continuous U := by dsimp only [U]; fun_prop
    have hbdd := bddAbove_abs_integral_sub (Ω := fun _ ↦ Fin (n + 1) → ℝ)
      (fun p ↦ Measure.pi fun _ : Fin (n + 1) ↦ threePointLaw p) (fun _ ↦ target) (fun _ ↦ U) f
    let p₀ : ℕ := 2 * (n + 1); refine le_trans ?_ (le_ciSup hbdd p₀)
    let _ : IsProbabilityMeasure (threePointLaw p₀) := hprob p₀
    let μ₀ : Measure (Fin (n + 1) → ℝ) := Measure.pi (fun _ : Fin (n + 1) ↦ threePointLaw p₀)
    have hU_zero : U 0 = -(1 / √2) := by
      simp only [U, Pi.zero_apply, Finset.sum_const_zero, mul_zero, zero_pow two_ne_zero]; ring
    have hmass_half : (1 / 2 : ℝ) ≤ μ₀.real {0} := by
      have hpow_le : (ENNReal.ofReal (1 - ((p₀ : ℝ) + 1)⁻¹)) ^ (n + 1) ≤ μ₀ {0} := by
        rw [show μ₀ {0} = ∏ _i : Fin (n + 1), threePointLaw p₀ {0} by
          rw [← Set.univ_pi_singleton, Measure.pi_pi]; rfl,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_left' (threePointLaw_zero_ge p₀) (n + 1)
      have hinv_le : ((p₀ : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) p₀])
      rw [← ENNReal.ofReal_pow (by linarith)] at hpow_le
      have hbern : (1 / 2 : ℝ) ≤ (1 - ((p₀ : ℝ) + 1)⁻¹) ^ (n + 1) := by
        have hstep := one_add_mul_le_pow (a := -((p₀ : ℝ) + 1)⁻¹) (by linarith) (n + 1)
        have hfrac : (1 / 2 : ℝ) ≤ 1 + ((n + 1 : ℕ) : ℝ) * (-((p₀ : ℝ) + 1)⁻¹) := by
          rw [show (p₀ : ℝ) = 2 * ((n : ℝ) + 1) by push_cast [p₀]; ring]; push_cast
          rw [← sub_nonneg, show 1 + ((n : ℝ) + 1) * -(2 * ((n : ℝ) + 1) + 1)⁻¹ - 1 / 2 =
            1 / (2 * (2 * ((n : ℝ) + 1) + 1)) by field_simp; ring]; positivity
        exact hfrac.trans (by simpa [sub_eq_add_neg] using hstep)
      rw [Measure.real, ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact ENNReal.toReal_mono (measure_ne_top μ₀ {0})
        ((ENNReal.ofReal_le_ofReal hbern).trans hpow_le)
    have hset := setIntegral_le_integral (s := ({0} : Set (Fin (n + 1) → ℝ)))
      ((f.compContinuous ⟨U, hU_cont⟩).integrable μ₀) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac,
      BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, hU_zero,
      show f (-(1 / √2)) = 1 from by change g M (-(1 / √2)) = 1; simp [g],
      smul_eq_mul, mul_one] at hset
    have hint_ge : (1 / 2 : ℝ) ≤ ∫ z, f (U z) ∂μ₀ := hmass_half.trans hset
    exact (show (1 / 4 : ℝ) ≤ ∫ z, f (U z) ∂μ₀ - ∫ x, f x ∂target from by
      change (1 / 4 : ℝ) ≤ ∫ z, f (U z) ∂μ₀ - ∫ x, g M x ∂target; linarith).trans (le_abs_self _)
  refine ⟨threePointLaw, f, hprob, fun p ↦ by rw [integral_threePointLaw]; ring, fun p ↦ by
      rw [integral_threePointLaw, neg_sq, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (p : ℝ) + 1)]
      field_simp; ring, hbound, not_tendsto_zero_of_eventually_ge (by norm_num) hbound⟩

/-! ### 3. Counterexample to Condition (b) without uniform `ℓ¹` eigenvalue tail decay -/

private def radScaleLaw : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ) + ENNReal.ofReal (1 / 2) • Measure.dirac (√2)
private instance instIsProbRadScaleLaw : IsProbabilityMeasure radScaleLaw := by
  constructor
  simp only [radScaleLaw, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul, mul_one]; rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
private lemma integral_radScaleLaw (g : ℝ → ℝ) :
    ∫ r, g r ∂radScaleLaw = (1 / 2 : ℝ) * g 0 + (1 / 2 : ℝ) * g (√2) := by
  have hi (a : ℝ) : Integrable g (ENNReal.ofReal (1 / 2) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [radScaleLaw, integral_add_measure (hi 0) (hi (√2))]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
private lemma ae_mem_radScaleLaw : ∀ᵐ r ∂radScaleLaw, r = 0 ∨ r = √2 := by
  rw [ae_iff]; simp [radScaleLaw]

private lemma radScaleLaw_sq_eq_one_sub_le (s : ℝ) :
    radScaleLaw {r : ℝ | r ^ 2 - 1 + s = 0} ≤ ENNReal.ofReal (1 / 2) := by
  let S : Set ℝ := {r : ℝ | r ^ 2 - 1 + s = 0}
  have hms : MeasurableSet S := measurableSet_eq_fun (by fun_prop) measurable_const
  change radScaleLaw S ≤ ENNReal.ofReal (1 / 2)
  simp only [radScaleLaw, add_apply, smul_apply, Measure.dirac_apply' _ hms, smul_eq_mul]
  by_cases h0 : (0 : ℝ) ∈ S
  · have h2 : √2 ∉ S := fun h2 ↦ by
      have h0' : (0 : ℝ) ^ 2 - 1 + s = 0 := h0; have h2' : (√2) ^ 2 - 1 + s = 0 := h2
      rw [Real.sq_sqrt zero_le_two] at h2'; linarith
    simp [Set.indicator_of_mem h0, Set.indicator_of_notMem h2]
  · by_cases h2 : √2 ∈ S <;> simp [Set.indicator_of_notMem h0, h2]

private def lawEpsVec (p : ℕ) : Measure (Fin (p + 1) → ℝ) :=
  Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
private instance instIsProbLawEpsVec (p : ℕ) : IsProbabilityMeasure (lawEpsVec p) :=
  Measure.pi.instIsProbabilityMeasure _
private def lawR (n : ℕ) : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ ↦ radScaleLaw
private instance instIsProbLawR (n : ℕ) : IsProbabilityMeasure (lawR n) :=
  Measure.pi.instIsProbabilityMeasure _
private def lawEps (n p : ℕ) : Measure (Fin (n + 1) → Fin (p + 1) → ℝ) :=
  Measure.pi fun _ ↦ lawEpsVec p
private instance instIsProbLawEps (n p : ℕ) : IsProbabilityMeasure (lawEps n p) :=
  Measure.pi.instIsProbabilityMeasure _
private def radVecMeasure (p : ℕ) : Measure (EuclideanSpace ℝ (Fin (p + 1))) :=
  (radScaleLaw.prod (lawEpsVec p)).map (fun rε ↦ rε.1 • WithLp.toLp 2 rε.2)
private lemma measurable_vecMap (p : ℕ) :
    Measurable (fun rε : ℝ × (Fin (p + 1) → ℝ) ↦ rε.1 • WithLp.toLp 2 rε.2) :=
  Continuous.measurable <| continuous_fst.smul
    ((EuclideanSpace.equiv (Fin (p + 1)) ℝ).symm.continuous.comp continuous_snd)
private instance instIsProbRadVecMeasure (p : ℕ) : IsProbabilityMeasure (radVecMeasure p) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_vecMap p).aemeasurable).mpr inferInstance

private lemma ae_mem_lawEpsVec (p : ℕ) : ∀ᵐ ε ∂lawEpsVec p, ∀ k, ε k = 1 ∨ ε k = -1 :=
  Filter.eventually_all.2 fun _ ↦ (Measure.tendsto_eval_ae_ae
    (μ := fun _ : Fin (p + 1) ↦ TauCeti.Probability.rademacherMeasure)).eventually
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id)
private lemma ae_mem_lawR (n : ℕ) : ∀ᵐ R ∂lawR n, ∀ i : Fin (n + 1), R i = 0 ∨ R i = √2 :=
  Filter.eventually_all.2 fun _ ↦ (Measure.tendsto_eval_ae_ae
    (μ := fun _ : Fin (n + 1) ↦ radScaleLaw)).eventually ae_mem_radScaleLaw
private lemma ae_mem_lawEps (n p : ℕ) : ∀ᵐ ε ∂lawEps n p, ∀ i k, ε i k = 1 ∨ ε i k = -1 :=
  Filter.eventually_all.2 fun _ ↦ (Measure.tendsto_eval_ae_ae
    (μ := fun _ : Fin (n + 1) ↦ lawEpsVec p)).eventually (ae_mem_lawEpsVec p)

private lemma radVecMeasure_moments (p : ℕ) :
    (∫ z, z ∂radVecMeasure p = 0) ∧
    (∀ k l : Fin (p + 1), ∫ z, z k * z l ∂radVecMeasure p = if k = l then 1 else 0) ∧
    (∀ k : Fin (p + 1), ∫ z, (z k) ^ 4 ∂radVecMeasure p = 2) := by
  have hae : ∀ᵐ rε ∂(radScaleLaw.prod (lawEpsVec p)),
      (rε.1 = 0 ∨ rε.1 = √2) ∧ ∀ k : Fin (p + 1), rε.2 k = 1 ∨ rε.2 k = -1 :=
    (Measure.quasiMeasurePreserving_fst.ae ae_mem_radScaleLaw).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_mem_lawEpsVec p))
  have hmean : ∫ z, z ∂radVecMeasure p = 0 := by
    rw [radVecMeasure, integral_map (f := fun z : EuclideanSpace ℝ (Fin (p + 1)) ↦ z)
      (measurable_vecMap p).aemeasurable continuous_id.aestronglyMeasurable]
    have hnorm : ∀ᵐ rε ∂(radScaleLaw.prod (lawEpsVec p)),
        ‖rε.1 • WithLp.toLp 2 rε.2‖ ≤ √2 * √((p : ℝ) + 1) := by
      filter_upwards [hae] with rε ⟨hr, he⟩
      have hr0 : 0 ≤ rε.1 := by rcases hr with h | h; exacts [h.ge, h ▸ Real.sqrt_nonneg _]
      have hr2 : rε.1 ≤ √2 := by rcases hr with h | h; exacts [h ▸ Real.sqrt_nonneg _, h.le]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0, ← Real.sqrt_sq (norm_nonneg _),
        EuclideanSpace.norm_sq_eq]
      simp_rw [show ∀ k, ‖(WithLp.toLp 2 rε.2) k‖ ^ 2 = (1 : ℝ) from fun k ↦ by
        rcases he k with hk | hk <;> rw [WithLp.ofLp_toLp, hk] <;> norm_num]
      simpa using mul_le_mul_of_nonneg_right hr2 (Real.sqrt_nonneg _)
    rw [integral_prod _ (Integrable.of_bound (measurable_vecMap p).aestronglyMeasurable _ hnorm)]
    have hneg_map : (lawEpsVec p).map (fun ε : Fin (p + 1) → ℝ ↦ -ε) = lawEpsVec p := by
      rw [show (fun ε : Fin (p + 1) → ℝ ↦ -ε) = fun x i ↦ -x i from rfl, lawEpsVec,
        Measure.pi_map_pi fun _ ↦ measurable_neg.aemeasurable]; simp
    have hsym : ∫ ε, WithLp.toLp 2 ε ∂lawEpsVec p = -(∫ ε, WithLp.toLp 2 ε ∂lawEpsVec p) := by
      calc ∫ ε, WithLp.toLp 2 ε ∂lawEpsVec p
        _ = ∫ ε, WithLp.toLp 2 ε ∂((lawEpsVec p).map fun ε ↦ -ε) := by rw [hneg_map]
        _ = ∫ ε, WithLp.toLp 2 (-ε) ∂lawEpsVec p := integral_map measurable_neg.aemeasurable
              (EuclideanSpace.equiv (Fin (p + 1)) ℝ).symm.continuous.aestronglyMeasurable
        _ = -(∫ ε, WithLp.toLp 2 ε ∂lawEpsVec p) := by simp [WithLp.toLp_neg, integral_neg]
    have h2 : (2 : ℝ) • ∫ ε, WithLp.toLp 2 ε ∂lawEpsVec p = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hsym
    simp_rw [integral_smul, (smul_eq_zero.mp h2).resolve_left two_ne_zero, smul_zero, integral_zero]
  have hr2 : ∫ r : ℝ, r ^ 2 ∂radScaleLaw = 1 := by
    rw [integral_radScaleLaw, Real.sq_sqrt zero_le_two]; norm_num
  have hcov (k l : Fin (p + 1)) : ∫ z, z k * z l ∂radVecMeasure p = if k = l then 1 else 0 := by
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin (p + 1)) ↦ z k * z l :=
      (EuclideanSpace.proj k).continuous.mul (EuclideanSpace.proj l).continuous
    rw [radVecMeasure, integral_map (f := fun z : EuclideanSpace ℝ (Fin (p + 1)) ↦ z k * z l)
      (measurable_vecMap p).aemeasurable hcont.aestronglyMeasurable,
      show (fun rε : ℝ × (Fin (p + 1) → ℝ) ↦
        (rε.1 • WithLp.toLp 2 rε.2) k * (rε.1 • WithLp.toLp 2 rε.2) l) =
        fun rε ↦ (rε.1 ^ 2) * (rε.2 k * rε.2 l) from by ext; simp [PiLp.smul_apply]; ring,
      integral_prod_mul (f := fun r : ℝ ↦ r ^ 2) (g := fun ε : Fin (p + 1) → ℝ ↦ ε k * ε l),
      hr2, one_mul]
    by_cases hkl : k = l
    · subst l; simp only [↓reduceIte, lawEpsVec]
      rw [show (fun ε : Fin (p + 1) → ℝ ↦ ε k * ε k) = fun ε ↦ (ε k) ^ 2 from by ext; ring,
        integral_comp_eval (i := k) (μ := fun _ ↦ TauCeti.Probability.rademacherMeasure)
          (f := fun x : ℝ ↦ x ^ 2) (by fun_prop),
        TauCeti.Probability.integral_pow_rademacherMeasure]; simp
    · simp only [hkl, ↓reduceIte]
      have hint_kl : Integrable (fun ε : Fin (p + 1) → ℝ ↦ ε k * ε l) (lawEpsVec p) :=
        Integrable.of_bound (by fun_prop) 1 ((ae_mem_lawEpsVec p).mono fun ε he ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          rcases he k with hk | hk <;> rcases he l with hl | hl <;> simp [hk, hl])
      rw [lawEpsVec, ← TauCeti.integral_integral_update_pi _ k hint_kl]
      simp_rw [Function.update_self, Function.update_of_ne (Ne.symm hkl), integral_mul_const,
        TauCeti.Probability.integral_id_rademacherMeasure, zero_mul, integral_zero]
  have hmom4 (k : Fin (p + 1)) : ∫ z, (z k) ^ 4 ∂radVecMeasure p = 2 := by
    rw [radVecMeasure, integral_map (f := fun z : EuclideanSpace ℝ (Fin (p + 1)) ↦ (z k) ^ 4)
      (measurable_vecMap p).aemeasurable
      ((EuclideanSpace.proj k).continuous.pow 4).aestronglyMeasurable,
      show (fun rε : ℝ × (Fin (p + 1) → ℝ) ↦ ((rε.1 • WithLp.toLp 2 rε.2) k) ^ 4) =
        fun rε ↦ (rε.1 ^ 4) * (rε.2 k) ^ 4 from by ext; simp [PiLp.smul_apply]; ring,
      integral_prod_mul (f := fun r : ℝ ↦ r ^ 4) (g := fun ε : Fin (p + 1) → ℝ ↦ (ε k) ^ 4),
      show ∫ r : ℝ, r ^ 4 ∂radScaleLaw = 2 from by
        rw [integral_radScaleLaw, show (√2) ^ 4 = ((√2) ^ 2) ^ 2 by ring,
          Real.sq_sqrt zero_le_two]; norm_num,
      lawEpsVec, integral_comp_eval (i := k) (μ := fun _ ↦ TauCeti.Probability.rademacherMeasure)
        (f := fun x : ℝ ↦ x ^ 4) (by fun_prop),
      TauCeti.Probability.integral_pow_rademacherMeasure]; simp [show Even 4 by decide]
  exact ⟨hmean, hcov, hmom4⟩

private lemma integral_target_condB_ge (f : ℝ →ᵇ ℝ) (hf_lb : ∀ x, 1 - x ^ 2 / 4 ≤ f x) (p : ℕ) :
    (3 / 4 : ℝ) ≤ ∫ x, f x ∂((Measure.pi fun _ : Fin (p + 1) ↦
      TauCeti.Probability.chiSquaredMeasure 1).map
      (fun W ↦ (∑ k : Fin (p + 1), (W k - 1)) / √(2 * ((p : ℝ) + 1)))) := by
  let w : Fin (p + 1) → ℝ := fun _ ↦ (√(2 * ((p : ℝ) + 1)))⁻¹
  rw [show (Measure.pi fun _ : Fin (p + 1) ↦ TauCeti.Probability.chiSquaredMeasure 1).map
      (fun W ↦ (∑ k : Fin (p + 1), (W k - 1)) / √(2 * ((p : ℝ) + 1))) =
      weightedChiSqCenteredLaw w from by
    rw [weightedChiSqCenteredLaw_def]; congr 1; ext W; rw [div_eq_inv_mul, Finset.mul_sum]]
  let target := weightedChiSqCenteredLaw w
  have hsq : ∫ x : ℝ, x ^ 2 ∂target = 1 := by
    rw [integral_sq_weightedChiSqCenteredLaw]
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * ((p : ℝ) + 1))]; push_cast; field_simp
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) target := by
    by_contra hni; linarith [integral_undef hni, hsq]
  have hmono := integral_mono (f := fun x : ℝ ↦ 1 - x ^ 2 / 4)
    ((integrable_const 1).sub (hint_sq.div_const 4)) (f.integrable target) hf_lb
  rw [integral_sub (integrable_const 1) (hint_sq.div_const 4), integral_const, probReal_univ,
    one_smul, integral_div, hsq] at hmono; linarith

private lemma lawR_sum_sq_sub_one_eq_zero_le (n : ℕ) :
    (lawR n) {R : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), (R i ^ 2 - 1) = 0} ≤
      ENNReal.ofReal (1 / 2) := by
  let S : Set (Fin (n + 1) → ℝ) := {R | ∑ i : Fin (n + 1), (R i ^ 2 - 1) = 0}
  have hms : MeasurableSet S := measurableSet_eq_fun (by fun_prop) measurable_const
  rw [show (lawR n) S = ∫⁻ R, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) R ∂lawR n by
      rw [lintegral_indicator hms, setLIntegral_const, one_mul],
    lawR, ← TauCeti.lintegral_pi_update _ (measurable_const.indicator hms) 0]
  refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (1 / 2)) fun R ↦ ?_).trans_eq
    (by rw [lintegral_const, measure_univ, mul_one])
  let T : Set ℝ := {x | x ^ 2 - 1 + ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), (R j ^ 2 - 1) = 0}
  have hT_ms : MeasurableSet T := measurableSet_eq_fun (by fun_prop) measurable_const
  have hpre : (fun x : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Function.update R 0 x)) =
      T.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x; have hmem : Function.update R 0 x ∈ S ↔ x ∈ T := by
      change (∑ i, ((Function.update R 0 x i) ^ 2 - 1)) = 0 ↔
        x ^ 2 - 1 + ∑ j ∈ Finset.univ.erase 0, (R j ^ 2 - 1) = 0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))), Function.update_self,
        Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]
  rw [hpre, lintegral_indicator hT_ms, setLIntegral_const, one_mul]
  exact radScaleLaw_sq_eq_one_sub_le _
private def flatEpsEquiv (a b : ℕ) :
    (Fin (a + 1) → Fin (b + 1) → ℝ) ≃ᵐ (Fin (a + 1) × Fin (b + 1) → ℝ) :=
  ⟨⟨fun f ij ↦ f ij.1 ij.2, fun g i j ↦ g (i, j), fun _ ↦ rfl, fun _ ↦ rfl⟩,
    measurable_pi_iff.mpr fun ij ↦ (measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1),
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)⟩
private lemma map_uncurry_lawEps (a b : ℕ) : (lawEps a b).map (flatEpsEquiv a b) =
    Measure.pi fun _ : Fin (a + 1) × Fin (b + 1) ↦ TauCeti.Probability.rademacherMeasure := by
  refine (Measure.pi_eq fun s _ ↦ ?_).symm
  rw [(flatEpsEquiv a b).measurableEmbedding.map_apply, show flatEpsEquiv a b ⁻¹' univ.pi s =
      univ.pi fun i ↦ univ.pi fun j ↦ s (i, j) by ext f; simp [flatEpsEquiv], lawEps, Measure.pi_pi]
  simp_rw [lawEpsVec, Measure.pi_pi]
  exact (Fintype.prod_prod_type fun ij ↦ TauCeti.Probability.rademacherMeasure (s ij)).symm
private lemma map_flip_lawEps (n p : ℕ) : (lawEps n p).map flip = lawEps p n := by
  have hm_flip : Measurable (flip : (Fin (n + 1) → Fin (p + 1) → ℝ) → _) := by
    unfold flip; fun_prop
  apply (flatEpsEquiv p n).measurableEmbedding.map_injective
  rw [Measure.map_map (flatEpsEquiv p n).measurable hm_flip, show (⇑(flatEpsEquiv p n) ∘ flip) =
      (fun g (ki : Fin (p + 1) × Fin (n + 1)) ↦ g (Equiv.prodComm _ _ ki)) ∘ flatEpsEquiv n p
      from rfl, ← Measure.map_map (by fun_prop) (flatEpsEquiv n p).measurable,
    map_uncurry_lawEps, map_uncurry_lawEps]
  exact (measurePreserving_piCongrLeft
    (fun _ : Fin (p + 1) × Fin (n + 1) ↦ TauCeti.Probability.rademacherMeasure)
    (Equiv.prodComm (Fin (n + 1)) (Fin (p + 1)))).map_eq
private def centeredQuadSumB (n p : ℕ)
    (rε : (Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin (p + 1) → ℝ)) : ℝ :=
  (((n : ℝ) + 1) * √(2 * ((p : ℝ) + 1)))⁻¹ *
    ∑ k : Fin (p + 1), ((∑ i : Fin (n + 1), rε.1 i * rε.2 i k) ^ 2 - ∑ i : Fin (n + 1), rε.1 i ^ 2)

private lemma colCenteredTerm_moments {n : ℕ} (R : Fin (n + 1) → ℝ) (hR : ∀ i, R i = 0 ∨ R i = √2) :
    let Y (u : Fin (n + 1) → ℝ) : ℝ := (∑ i, R i * u i) ^ 2 - ∑ i, R i ^ 2
    MemLp Y 2 (lawEpsVec n) ∧ (∫ u, Y u ∂lawEpsVec n = 0) ∧
      ∫ u, (Y u) ^ 2 ∂lawEpsVec n ≤ 16 * ((n : ℝ) + 1) ^ 2 := by
  intro Y; have hR2 (i : Fin (n + 1)) : R i ^ 2 ≤ 2 := by
    rcases hR i with h | h <;> simp [h, Real.sq_sqrt zero_le_two]
  let Z (i : Fin (n + 1)) (u : Fin (n + 1) → ℝ) : ℝ := R i * u i
  have hind : iIndepFun Z (lawEpsVec n) :=
    (iIndepFun_pi (μ := fun _ : Fin (n + 1) ↦ TauCeti.Probability.rademacherMeasure)
      fun _ ↦ measurable_id.aemeasurable).comp (fun i x ↦ R i * x) fun _ ↦
        measurable_const.mul measurable_id
  have hZ4 (i : Fin (n + 1)) : MemLp (Z i) 4 (lawEpsVec n) :=
    MemLp.of_bound (by fun_prop) (√2) ((ae_mem_lawEpsVec n).mono fun u hu ↦ by
      rw [Real.norm_eq_abs, abs_mul]; rcases hu i with h | h <;> rcases hR i with hr | hr <;>
        simp [h, hr, abs_of_nonneg (Real.sqrt_nonneg 2)])
  have hZ_pow (i : Fin (n + 1)) (m : ℕ) :
      ∫ u, (Z i u) ^ m ∂lawEpsVec n = R i ^ m * (if Even m then 1 else 0) := by
    rw [lawEpsVec, show (fun u : Fin (n + 1) → ℝ ↦ (Z i u) ^ m) = fun u ↦ R i ^ m * (u i) ^ m
        from by ext; simp [Z, mul_pow],
      integral_comp_eval (i := i) (μ := fun _ ↦ TauCeti.Probability.rademacherMeasure)
        (f := fun x : ℝ ↦ R i ^ m * x ^ m) (by fun_prop),
      integral_const_mul, TauCeti.Probability.integral_pow_rademacherMeasure]
  have hZ_mean (i) : ∫ u, Z i u ∂lawEpsVec n = 0 := by
    simpa [show ¬ Even 1 by decide] using hZ_pow i 1
  have hZ_sq (i) : ∫ u, (Z i u) ^ 2 ∂lawEpsVec n = R i ^ 2 := by
    simpa [show Even 2 by decide] using hZ_pow i 2
  have hZ_p4 (i) : ∫ u, (Z i u) ^ 4 ∂lawEpsVec n = R i ^ 4 := by
    simpa [show Even 4 by decide] using hZ_pow i 4
  have hS4 : MemLp (fun u ↦ ∑ i, Z i u) 4 (lawEpsVec n) :=
    (memLp_finsetSum' Finset.univ fun i _ ↦ hZ4 i).ae_eq (ae_of_all _ fun _ ↦ by simp)
  have hY2 : MemLp Y 2 (lawEpsVec n) := by
    refine MemLp.sub ?_ (memLp_const _)
    rw [show (fun u ↦ (∑ i, Z i u) ^ 2) = (fun u ↦ ∑ i, Z i u) ^ 2 from rfl,
      memLp_two_iff_integrable_sq (hS4.aestronglyMeasurable.pow 2)]
    simpa [← pow_mul] using integrable_pow_of_memLp_four hS4 le_rfl
  have hS_sq : ∫ u, (∑ i, Z i u) ^ 2 ∂lawEpsVec n = ∑ i, R i ^ 2 :=
    (integral_finsetSum_sq_of_indep hind (fun i ↦ (hZ4 i).mono_exponent (by norm_num))
      hZ_mean Finset.univ).trans (Finset.sum_congr rfl fun i _ ↦ hZ_sq i)
  have hY_mean : ∫ u, Y u ∂lawEpsVec n = 0 := by
    rw [integral_sub (integrable_pow_of_memLp_four hS4 (by omega)) (integrable_const _),
      hS_sq, integral_const, probReal_univ, one_smul, sub_self]
  have hS_p4 : ∫ u, (∑ i, Z i u) ^ 4 ∂lawEpsVec n ≤ 16 * ((n : ℝ) + 1) ^ 2 := by
    have hb := integral_finsetSum_pow_four_le_of_indep hind hZ4 hZ_mean Finset.univ
    simp_rw [hZ_p4, hZ_sq] at hb
    have hR4 (i) : R i ^ 4 ≤ 4 := by nlinarith [hR2 i, sq_nonneg (R i)]
    have hs2 : ∑ i, R i ^ 2 ≤ 2 * ((n : ℝ) + 1) :=
      (Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ)) fun i _ ↦ hR2 i).trans (by simp; linarith)
    have hs4 : ∑ i, R i ^ 4 ≤ 4 * ((n : ℝ) + 1) :=
      (Finset.sum_le_sum (g := fun _ ↦ (4 : ℝ)) fun i _ ↦ hR4 i).trans (by simp; linarith)
    nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (R i),
      Nat.cast_nonneg (α := ℝ) n]
  refine ⟨hY2, hY_mean, ?_⟩
  have hi4 := integrable_pow_of_memLp_four hS4 le_rfl
  have hi2 := (integrable_pow_of_memLp_four hS4 (by omega : 2 ≤ 4)).const_mul (2 * ∑ i, R i ^ 2)
  calc ∫ u, (Y u) ^ 2 ∂lawEpsVec n
    _ = ∫ u, (((∑ i, Z i u) ^ 4 - (2 * ∑ i, R i ^ 2) * (∑ i, Z i u) ^ 2) +
        (∑ i, R i ^ 2) ^ 2) ∂lawEpsVec n :=
      integral_congr_ae (ae_of_all _ fun u ↦ by dsimp [Y, Z]; ring)
    _ = (∫ u, ((∑ i, Z i u) ^ 4 - (2 * ∑ i, R i ^ 2) * (∑ i, Z i u) ^ 2) ∂lawEpsVec n) +
        ∫ _, (∑ i, R i ^ 2) ^ 2 ∂lawEpsVec n :=
      integral_add (f := fun u ↦ (∑ i, Z i u) ^ 4 - (2 * ∑ i, R i ^ 2) * (∑ i, Z i u) ^ 2)
        (hi4.sub hi2) (integrable_const _)
    _ ≤ 16 * ((n : ℝ) + 1) ^ 2 := by
      rw [integral_sub (f := fun u ↦ (∑ i, Z i u) ^ 4) hi4 hi2, integral_const_mul, hS_sq,
        integral_const, probReal_univ, one_smul]; nlinarith [sq_nonneg (∑ i, R i ^ 2)]
private lemma meas_centeredQuadSumB_ge_twelve_le (n p : ℕ) :
    ((lawR n).prod (lawEps n p)) {rε | 12 ≤ |centeredQuadSumB n p rε|} ≤
      ENNReal.ofReal (1 / 16) := by
  let P := (lawR n).prod (lawEps n p)
  have hcont_B : Continuous fun rε ↦ ‖centeredQuadSumB n p rε‖ ^ 2 := by
    unfold centeredQuadSumB; fun_prop
  have hslice (R : Fin (n + 1) → ℝ) (hR : ∀ i, R i = 0 ∨ R i = √2) :
      ∫ ε, (centeredQuadSumB n p (R, ε)) ^ 2 ∂lawEps n p ≤ 8 := by
    let Y (u : Fin (n + 1) → ℝ) : ℝ := (∑ i, R i * u i) ^ 2 - ∑ i, R i ^ 2
    have hYm := colCenteredTerm_moments R hR
    let W (k : Fin (p + 1)) (η : Fin (p + 1) → Fin (n + 1) → ℝ) : ℝ := Y (η k)
    have hmY : Measurable Y := by dsimp [Y]; fun_prop
    have hindW : iIndepFun W (lawEps p n) := (iIndepFun_pi (μ := fun _ : Fin (p + 1) ↦ lawEpsVec n)
      fun _ ↦ measurable_id.aemeasurable).comp (fun _ ↦ Y) fun _ ↦ hmY
    have hW2 (k) : MemLp (W k) 2 (lawEps p n) :=
      hYm.1.comp_measurePreserving (measurePreserving_eval (fun _ ↦ lawEpsVec n) k)
    have hW_mean (k) : ∫ η, W k η ∂lawEps p n = 0 :=
      (integral_comp_eval (i := k) (μ := fun _ ↦ lawEpsVec n) hmY.aestronglyMeasurable).trans
        hYm.2.1
    have hW_sq (k) : ∫ η, (W k η) ^ 2 ∂lawEps p n ≤ 16 * ((n : ℝ) + 1) ^ 2 := by
      rw [lawEps, integral_comp_eval (i := k) (μ := fun _ ↦ lawEpsVec n) (f := fun u ↦ (Y u) ^ 2)
        (hmY.pow_const 2).aestronglyMeasurable]; exact hYm.2.2
    have hm_flip : Measurable (flip : (Fin (n + 1) → Fin (p + 1) → ℝ) → _) := by
      unfold flip; fun_prop
    let G (η : Fin (p + 1) → Fin (n + 1) → ℝ) : ℝ :=
      (((n : ℝ) + 1) * √(2 * ((p : ℝ) + 1)))⁻¹ ^ 2 * (∑ k, W k η) ^ 2
    have hG_meas : Measurable G := by dsimp [G, W]; fun_prop
    rw [show (fun ε : Fin (n + 1) → Fin (p + 1) → ℝ ↦ (centeredQuadSumB n p (R, ε)) ^ 2) =
        fun ε ↦ G (flip ε) by ext ε; simp [centeredQuadSumB, G, W, Y, flip, mul_pow],
      ← integral_map hm_flip.aemeasurable hG_meas.aestronglyMeasurable, map_flip_lawEps]
    dsimp only [G]; rw [integral_const_mul, integral_finsetSum_sq_of_indep hindW hW2 hW_mean _]
    have hsum_le : ∑ k : Fin (p + 1), ∫ η, (W k η) ^ 2 ∂lawEps p n ≤
        ((p : ℝ) + 1) * (16 * ((n : ℝ) + 1) ^ 2) :=
      (Finset.sum_le_sum (g := fun _ ↦ 16 * ((n : ℝ) + 1) ^ 2) fun k _ ↦ hW_sq k).trans
        (by simp [nsmul_eq_mul])
    refine (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)).trans_eq ?_
    rw [inv_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * ((p : ℝ) + 1))]
    field_simp; ring
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (Fin (n + 1) → ℝ) ×
    (Fin (n + 1) → Fin (p + 1) → ℝ)) 2).exists_bound_of_continuousOn hcont_B.continuousOn
  have hint_B : Integrable (fun rε ↦ ‖centeredQuadSumB n p rε‖ ^ 2) P := by
    refine Integrable.of_bound hcont_B.aestronglyMeasurable C ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst.ae (ae_mem_lawR n)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_mem_lawEps n p))] with rε ⟨hR, hε⟩
    refine hC rε ?_; simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le ((pi_norm_le_iff_of_nonneg zero_le_two).mpr fun i ↦ ?_)
      ((pi_norm_le_iff_of_nonneg zero_le_two).mpr fun i ↦
        (pi_norm_le_iff_of_nonneg zero_le_two).mpr fun k ↦ ?_)
    · rcases hR i with h | h <;> rw [h, Real.norm_eq_abs]; · norm_num
      · rw [abs_of_nonneg (Real.sqrt_nonneg 2), show (2 : ℝ) = √(2 ^ 2) from
          (Real.sqrt_sq zero_le_two).symm]; exact Real.sqrt_le_sqrt (by norm_num)
    · rcases hε i k with h | h <;> simp [h]
  have hB2 : ∫ rε, ‖centeredQuadSumB n p rε‖ ^ 2 ∂P ≤ 8 := by
    rw [integral_prod _ hint_B]
    exact (integral_mono_ae hint_B.integral_prod_left (integrable_const 8) ((ae_mem_lawR n).mono
      fun R hR ↦ by simpa [Real.norm_eq_abs, sq_abs] using hslice R hR)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  simpa [Real.norm_eq_abs] using
    (TauCeti.meas_ge_le_integral_norm_sq_div_sq hint_B (by norm_num : (0 : ℝ) < 12)).trans
      (ENNReal.ofReal_le_ofReal (by linarith : (∫ rε, ‖centeredQuadSumB n p rε‖ ^ 2 ∂P) / 12 ^ 2 ≤
        1 / 16))
private lemma radVecSample_integral_le (f : ℝ →ᵇ ℝ) (hf_le : ∀ x, f x ≤ 1)
    (hf_zero : ∀ x, 3 ≤ |x| → f x = 0) (n p₀ : ℕ) (hp₀ : p₀ + 1 = 800 * (n + 1) ^ 3) :
    let U (z : Fin (n + 1) → EuclideanSpace ℝ (Fin (p₀ + 1))) : ℝ :=
      (((n : ℝ) + 1) * ‖((n : ℝ) + 1)⁻¹ • ∑ i : Fin (n + 1), z i‖ ^ 2 - ((p₀ : ℝ) + 1)) /
        √(2 * ((p₀ : ℝ) + 1))
    ∫ z, f (U z) ∂Measure.pi (fun _ : Fin (n + 1) ↦ radVecMeasure p₀) ≤ 9 / 16 := by
  intro U; let P := (lawR n).prod (lawEps n p₀)
  let sampleMap (rε : (Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin (p₀ + 1) → ℝ)) (i : Fin (n + 1)) :
      EuclideanSpace ℝ (Fin (p₀ + 1)) :=
    rε.1 i • (EuclideanSpace.equiv (Fin (p₀ + 1)) ℝ).symm (rε.2 i)
  have hmeas_s : Measurable sampleMap := by unfold sampleMap; fun_prop
  have hmap_joint : P.map sampleMap = Measure.pi (fun _ : Fin (n + 1) ↦ radVecMeasure p₀) := by
    have hpi_mp : Measure.pi (fun _ : Fin (n + 1) ↦ radVecMeasure p₀) =
        (Measure.pi fun _ : Fin (n + 1) ↦ radScaleLaw.prod (lawEpsVec p₀)).map
          (fun x i ↦ (x i).1 • (EuclideanSpace.equiv (Fin (p₀ + 1)) ℝ).symm (x i).2) :=
      (Measure.pi_map_pi (f := fun (_ : Fin (n + 1)) (rε : ℝ × (Fin (p₀ + 1) → ℝ)) ↦
        rε.1 • (EuclideanSpace.equiv (Fin (p₀ + 1)) ℝ).symm rε.2)
        fun _ ↦ (measurable_vecMap p₀).aemeasurable).symm
    have harrow := (measurePreserving_arrowProdEquivProdArrow ℝ (Fin (p₀ + 1) → ℝ)
      (Fin (n + 1)) (fun _ ↦ radScaleLaw) (fun _ ↦ lawEpsVec p₀)).symm.map_eq
    rw [hpi_mp, ← harrow, Measure.map_map (by fun_prop)
      (MeasurableEquiv.arrowProdEquivProdArrow _ _ _).symm.measurable]; rfl
  let A (R : Fin (n + 1) → ℝ) : ℝ :=
    (((p₀ : ℝ) + 1) / √(2 * ((p₀ : ℝ) + 1))) * (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), (R i ^ 2 - 1))
  have hU_eq (rε) : U (sampleMap rε) = A rε.1 + centeredQuadSumB n p₀ rε := by
    have hnorm_sq : ‖((n : ℝ) + 1)⁻¹ • ∑ i : Fin (n + 1), sampleMap rε i‖ ^ 2 =
        (((n : ℝ) + 1)⁻¹) ^ 2 * ∑ k : Fin (p₀ + 1), (∑ i : Fin (n + 1), rε.1 i * rε.2 i k) ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        EuclideanSpace.norm_sq_eq]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]; congr 1
      change EuclideanSpace.proj k (∑ i, sampleMap rε i) = _
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [sampleMap]
    dsimp only [U, A, centeredQuadSumB]; rw [hnorm_sq]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; push_cast
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    have : √(2 * ((p₀ : ℝ) + 1)) ≠ 0 := by positivity
    field_simp; ring
  have hA_gt (R : Fin (n + 1) → ℝ) (hR : ∀ i, R i = 0 ∨ R i = √2)
      (hne : ∑ i : Fin (n + 1), (R i ^ 2 - 1) ≠ 0) : 15 < |A R| := by
    have hcoeff : (((p₀ : ℝ) + 1) / √(2 * ((p₀ : ℝ) + 1))) * ((n : ℝ) + 1)⁻¹ =
        √(400 * ((n : ℝ) + 1)) := by
      have hp_cast : (p₀ : ℝ) + 1 = 800 * ((n : ℝ) + 1) ^ 3 := by exact_mod_cast hp₀
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, div_pow,
        inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * ((p₀ : ℝ) + 1)), hp_cast]
      field_simp; ring
    have h15 : 15 < √(400 * ((n : ℝ) + 1)) := by
      rw [show (15 : ℝ) = √(15 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨m, hm⟩ : ∃ m : ℤ, ∑ i : Fin (n + 1), (R i ^ 2 - 1) = (m : ℝ) := by
      refine ⟨∑ i : Fin (n + 1), if R i = 0 then (-1 : ℤ) else 1, ?_⟩
      push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hR i with h | h; · simp [h]
      · rw [h, ite_eq_right_iff.mpr fun h0 ↦ (Real.sqrt_ne_zero'.mpr two_pos h0).elim,
          Real.sq_sqrt zero_le_two]; norm_num
    have hm_abs : (1 : ℝ) ≤ |∑ i : Fin (n + 1), (R i ^ 2 - 1)| := by
      rw [hm, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs fun h ↦ hne (by simp [hm, h])
    dsimp only [A]; rw [← mul_assoc, hcoeff, abs_mul, abs_of_pos (by positivity)]; nlinarith
  let bad : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin (p₀ + 1) → ℝ)) :=
    {rε | ∑ i : Fin (n + 1), (rε.1 i ^ 2 - 1) = 0} ∪ {rε | 12 ≤ |centeredQuadSumB n p₀ rε|}
  have hbad_le : P.real bad ≤ 9 / 16 := by
    have h1 : P {rε | ∑ i : Fin (n + 1), (rε.1 i ^ 2 - 1) = 0} ≤ ENNReal.ofReal (1 / 2) := by
      rw [show {rε : (Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin (p₀ + 1) → ℝ) |
          ∑ i : Fin (n + 1), (rε.1 i ^ 2 - 1) = 0} =
          Prod.fst ⁻¹' {R : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), (R i ^ 2 - 1) = 0} from rfl,
        ← Measure.map_apply measurable_fst (measurableSet_eq_fun (by fun_prop) measurable_const),
        Measure.map_fst_prod, measure_univ, one_smul]
      exact lawR_sum_sq_sub_one_eq_zero_le n
    have hP_bad : P bad ≤ ENNReal.ofReal (9 / 16) :=
      (measure_union_le _ _).trans ((add_le_add h1
        (meas_centeredQuadSumB_ge_twelve_le n p₀)).trans_eq
        (by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_bad).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  have hae_le : ∀ᵐ rε ∂P, f (U (sampleMap rε)) ≤ bad.indicator (fun _ ↦ (1 : ℝ)) rε := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_lawR n)] with rε hR
    by_cases hb : rε ∈ bad; · rw [Set.indicator_of_mem hb]; exact hf_le _
    · rw [Set.indicator_of_notMem hb, hU_eq rε]
      have hb1 : ∑ i, (rε.1 i ^ 2 - 1) ≠ 0 := fun h0 ↦ hb (Or.inl h0)
      have hb2 : |centeredQuadSumB n p₀ rε| < 12 := lt_of_not_ge fun h12 ↦ hb (Or.inr h12)
      have htri := abs_sub_abs_le_abs_add (A rε.1) (centeredQuadSumB n p₀ rε)
      exact (hf_zero _ (by linarith [hA_gt rε.1 hR hb1])).le
  have hbad_ms : MeasurableSet bad := (measurableSet_eq_fun (by fun_prop) measurable_const).union
    (measurableSet_le measurable_const (by unfold centeredQuadSumB; fun_prop))
  have hU_cont : Continuous U := by dsimp only [U]; fun_prop
  rw [← hmap_joint, integral_map (f := fun z ↦ f (U z)) hmeas_s.aemeasurable
    (f.continuous.comp hU_cont).aestronglyMeasurable]
  exact (integral_mono_ae (Integrable.of_bound (μ := P)
      ((f.continuous.comp hU_cont).aestronglyMeasurable.comp_measurable hmeas_s) ‖f‖
      (ae_of_all _ fun _ ↦ f.norm_coe_le_norm _))
    ((integrable_const (1 : ℝ)).indicator hbad_ms) hae_le).trans
    ((by simp [integral_indicator hbad_ms, Measure.real] :
      ∫ rε, bad.indicator (fun _ ↦ (1 : ℝ)) rε ∂P = P.real bad).trans_le hbad_le)

/-- Even when Condition (b) of `\label{lemma_gaussian}` and the uniform fourth-moment bound hold,
both the proof's claim that the trace ratio stays bounded (`manuscript_arxiv.tex` line 1281) and
the conclusion of `\label{lemma_gaussian}` itself fail without a uniform `ℓ¹` tail bound on the
normalized eigenvalues. -/
theorem exists_counterexample_lemma_gaussian_condition_b_trace :
    let δ : (p : ℕ) → Fin (p + 1) → ℝ := fun _ _ ↦ 1
    let r : ℕ → ℕ → ℝ := fun p k ↦
      if hk : k < p + 1 then δ p ⟨k, hk⟩ / √(∑ j : Fin (p + 1), (δ p j) ^ 2) else 0
    let ρ : ℕ → ℝ := fun _ ↦ 0
    let traceRatio : ℕ → ℝ := fun p ↦
      (∑ k : Fin (p + 1), δ p k) / √(2 * ∑ j : Fin (p + 1), (δ p j) ^ 2)
    let U (n p : ℕ) (z : Fin (n + 1) → EuclideanSpace ℝ (Fin (p + 1))) : ℝ :=
      (((n : ℝ) + 1) * ‖((n : ℝ) + 1)⁻¹ • ∑ i : Fin (n + 1), z i‖ ^ 2 -
        ∑ k : Fin (p + 1), δ p k) / √(2 * ∑ j : Fin (p + 1), (δ p j) ^ 2)
    let target (p : ℕ) : Measure ℝ :=
      (Measure.pi fun _ : Fin (p + 1) ↦ TauCeti.Probability.chiSquaredMeasure 1).map
        (fun W ↦ (∑ k : Fin (p + 1), δ p k * (W k - 1)) / √(2 * ∑ j : Fin (p + 1), (δ p j) ^ 2))
    (Summable ρ ∧ ∑' k, ρ k = 0 ∧ Tendsto (fun p : ℕ ↦ ⨆ k : ℕ, |r p k - ρ k|) atTop (𝓝 0)) ∧
    ((∀ p : ℕ, traceRatio p = √(((p : ℝ) + 1) / 2)) ∧ Tendsto traceRatio atTop atTop) ∧
    (∃ (μ : (p : ℕ) → Measure (EuclideanSpace ℝ (Fin (p + 1)))) (f : ℝ →ᵇ ℝ),
      (∀ p, IsProbabilityMeasure (μ p)) ∧ (∀ p, ∫ z, z ∂(μ p) = 0) ∧
      (∀ p (k l : Fin (p + 1)), ∫ z, z k * z l ∂(μ p) = if k = l then 1 else 0) ∧
      (∀ p (k : Fin (p + 1)), ∫ z, (z k) ^ 4 ∂(μ p) ≤ 2 * (δ p k) ^ 2) ∧
      (∀ n : ℕ, (3 / 16 : ℝ) ≤ ⨆ p : ℕ,
        |∫ z, f (U n p z) ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ p) - ∫ x, f x ∂target p|) ∧
      ¬ Tendsto (fun n : ℕ ↦ ⨆ p : ℕ,
        |∫ z, f (U n p z) ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ p) - ∫ x, f x ∂target p|)
        atTop (𝓝 0)) := by
  intro δ r ρ traceRatio U target
  have htr (p : ℕ) : traceRatio p = √(((p : ℝ) + 1) / 2) := by
    dsimp [traceRatio, δ]
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; symm
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * ((p : ℝ) + 1))]; field_simp
  have htr_top : Tendsto traceRatio atTop atTop := by
    rw [funext htr]; exact Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const two_pos)
  have hsup_r (p : ℕ) : (⨆ k : ℕ, |r p k - ρ k|) = 1 / √((p : ℝ) + 1) := by
    have hval (k : ℕ) : |r p k - ρ k| ≤ 1 / √((p : ℝ) + 1) := by
      dsimp [r, ρ, δ]; split_ifs with hk
      · simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, sub_zero]; push_cast; rw [abs_of_nonneg (by positivity)]
      · simp only [sub_zero, abs_zero]; positivity
    have h0 : |r p 0 - ρ 0| = 1 / √((p : ℝ) + 1) := by
      rw [show r p 0 = 1 / √((p : ℝ) + 1) by simp [r, δ]]; simp only [ρ, sub_zero]
      rw [abs_of_nonneg (by positivity)]
    exact le_antisymm (ciSup_le hval)
      (h0.ge.trans (le_ciSup ⟨1 / √((p : ℝ) + 1), by rintro _ ⟨k, rfl⟩; exact hval k⟩ 0))
  have hcond_b : Tendsto (fun p : ℕ ↦ ⨆ k : ℕ, |r p k - ρ k|) atTop (𝓝 0) := by
    simp_rw [hsup_r, one_div]; exact tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ max 0 (1 - x ^ 2 / 4)) (by fun_prop) 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (sub_le_self 1 (by positivity))
  have hf_le (x : ℝ) : f x ≤ 1 := max_le zero_le_one (sub_le_self 1 (by positivity))
  have hf_lb (x : ℝ) : 1 - x ^ 2 / 4 ≤ f x := le_max_right _ _
  have hf_zero (x : ℝ) (hx : 3 ≤ |x|) : f x = 0 :=
    max_eq_left (by have := pow_le_pow_left₀ (by norm_num) hx 2; rw [sq_abs] at this; linarith)
  let _ : ∀ p, IsProbabilityMeasure (target p) := fun p ↦ by
    let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
    exact (Measure.isProbabilityMeasure_map_iff ((Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul ((measurable_pi_apply k).sub measurable_const)).div_const
      _).aemeasurable).mpr inferInstance
  have hbound (n : ℕ) : (3 / 16 : ℝ) ≤ ⨆ p : ℕ,
      |∫ z, f (U n p z) ∂Measure.pi (fun _ : Fin (n + 1) ↦ radVecMeasure p) -
        ∫ x, f x ∂target p| := by
    have hbdd := bddAbove_abs_integral_sub
      (Ω := fun p ↦ Fin (n + 1) → EuclideanSpace ℝ (Fin (p + 1)))
      (fun p ↦ Measure.pi fun _ : Fin (n + 1) ↦ radVecMeasure p) target (U n) f
    obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℕ, p₀ + 1 = 800 * (n + 1) ^ 3 := ⟨800 * (n + 1) ^ 3 - 1, by
      have : 1 ≤ 800 * (n + 1) ^ 3 := Nat.mul_pos (by norm_num) (pow_pos (Nat.succ_pos n) 3); omega⟩
    refine le_trans ?_ (le_ciSup hbdd p₀)
    have hU_le : ∫ z, f (U n p₀ z) ∂Measure.pi (fun _ : Fin (n + 1) ↦ radVecMeasure p₀) ≤
        9 / 16 := by
      rw [show U n p₀ = fun z : Fin (n + 1) → EuclideanSpace ℝ (Fin (p₀ + 1)) ↦
          (((n : ℝ) + 1) * ‖((n : ℝ) + 1)⁻¹ • ∑ i : Fin (n + 1), z i‖ ^ 2 -
            ((p₀ : ℝ) + 1)) / √(2 * ((p₀ : ℝ) + 1)) from by ext z; simp [U, δ]]
      exact radVecSample_integral_le f hf_le hf_zero n p₀ hp₀
    have htarget_ge : (3 / 4 : ℝ) ≤ ∫ x, f x ∂target p₀ := by
      dsimp only [target]
      rw [show (fun W : Fin (p₀ + 1) → ℝ ↦
          (∑ k : Fin (p₀ + 1), δ p₀ k * (W k - 1)) / √(2 * ∑ j : Fin (p₀ + 1), (δ p₀ j) ^ 2)) =
          fun W ↦ (∑ k : Fin (p₀ + 1), (W k - 1)) / √(2 * ((p₀ : ℝ) + 1)) from by ext; simp [δ]]
      exact integral_target_condB_ge f hf_lb p₀
    exact (show (3 / 16 : ℝ) ≤ ∫ x, f x ∂target p₀ -
      ∫ z, f (U n p₀ z) ∂Measure.pi (fun _ : Fin (n + 1) ↦ radVecMeasure p₀) by linarith).trans
      (by rw [abs_sub_comm]; exact le_abs_self _)
  refine ⟨⟨summable_zero, tsum_zero, hcond_b⟩, ⟨htr, htr_top⟩,
    radVecMeasure, f, instIsProbRadVecMeasure, fun p ↦ (radVecMeasure_moments p).1,
    fun p ↦ (radVecMeasure_moments p).2.1,
    fun p k ↦ by simpa [δ] using ((radVecMeasure_moments p).2.2 k).le,
    hbound, not_tendsto_zero_of_eventually_ge (by norm_num) hbound⟩

end Papers.arxiv_2403_16328
