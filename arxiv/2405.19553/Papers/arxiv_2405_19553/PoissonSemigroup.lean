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

public import PaperLib.Probability.MarkovProcess.LocalPoincare
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Papers.arxiv_2405_19553.MarkovSemigroup

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Poisson Continuization Kernel and Reversible Semigroup Realization

Formalizes reversible Markov kernel bilinear tools (`integral_mul_markovStepOp_comm`,
`integral_compProd_sub_mul_sub_eq`, `isReversible_pow`) and the rate-1 Poisson continuization
kernel `poissonSemigroupKernel` realizing `P_t = e^{t(κ - I)}` (`main.tex:270–293`) as a
`ReversibleMarkovSemigroup` (`reversibleMarkovSemigroup_poisson`) with core `IsBoundedMeasurable`,
together with the discrete/continuous Dirichlet form identity (`\eqref{eq:df_equiv}`).

## Main declarations

- `Papers.arxiv_2405_19553.integral_bind_eq_markovStepOp`,
  `Papers.arxiv_2405_19553.integral_mul_markovStepOp_comm`,
  `Papers.arxiv_2405_19553.integral_compProd_sub_mul_sub_eq`,
  `Papers.arxiv_2405_19553.isReversible_pow`: reversible Markov kernel transition tools.
- `Papers.arxiv_2405_19553.poissonSemigroupKernel`,
  `Papers.arxiv_2405_19553.isMarkovSemigroup_poissonSemigroupKernel`,
  `Papers.arxiv_2405_19553.markovStepOp_poissonSemigroupKernel`,
  `Papers.arxiv_2405_19553.isReversible_poissonSemigroupKernel`: kernel realization of
  `P_t = e^{t(κ - I)}`.
- `Papers.arxiv_2405_19553.dirichletForm_discrete_eq_continuous`,
  `Papers.arxiv_2405_19553.reversibleMarkovSemigroup_poisson`: equivalence of discrete-time
  and continuous-time Dirichlet forms and canonical `ReversibleMarkovSemigroup` instance.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_19553

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

section ReversibleKernelTools

variable {E : Type*} [MeasurableSpace E]

/-- Expectation along `μ.bind κ` equals `∫ markovStepOp κ f dμ` for bounded measurable `f`. -/
lemma integral_bind_eq_markovStepOp {κ : Kernel E E} [IsMarkovKernel κ]
    (μ : Measure E) [IsFiniteMeasure μ] {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    ∫ x, f x ∂(μ.bind κ) = ∫ x, markovStepOp κ f x ∂μ := by
  have : IsFiniteMeasure (μ.bind κ) := inferInstance
  rw [Measure.integral_bind (Kernel.aemeasurable κ) hf.integrable_finite]
  rfl

/-- Symmetric `L²(π)` pairing identity for a `π`-reversible Markov kernel `κ`:
`∫ f(x) (P_κ g)(x) dπ(x) = ∫ (P_κ f)(x) g(x) dπ(x)` on bounded measurable observables. -/
theorem integral_mul_markovStepOp_comm {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E}
    [IsProbabilityMeasure π] (hrev : κ.IsReversible π) {f g : E → ℝ}
    (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    ∫ x, f x * markovStepOp κ g x ∂π = ∫ x, markovStepOp κ f x * g x ∂π := by
  have hswap : (π ⊗ₘ κ).map Prod.swap = π ⊗ₘ κ :=
    (isReversible_iff_map_swap_compProd (κ := κ) (μ := π)).mp hrev
  let Φ : E × E → ℝ := fun p ↦ f p.1 * g p.2
  have hΦ_bm : IsBoundedMeasurable Φ :=
    ⟨(hf.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd), by
      obtain ⟨Mf, hMf⟩ := hf.exists_abs_le
      obtain ⟨Mg, hMg⟩ := hg.exists_abs_le
      refine ⟨max Mf 0 * max Mg 0, fun p ↦ ?_⟩
      dsimp only [Φ]
      rw [abs_mul]
      exact mul_le_mul ((hMf p.1).trans (le_max_left _ _))
        ((hMg p.2).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)⟩
  have h1 : ∫ p, Φ p ∂(π ⊗ₘ κ) = ∫ x, f x * markovStepOp κ g x ∂π := by
    rw [Measure.integral_compProd hΦ_bm.integrable_finite]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Φ]
    rw [integral_const_mul, markovStepOp_apply]
  have h2 : ∫ p, (Φ ∘ Prod.swap) p ∂(π ⊗ₘ κ) = ∫ x, markovStepOp κ f x * g x ∂π := by
    have hΦs_bm : IsBoundedMeasurable (Φ ∘ Prod.swap) :=
      ⟨hΦ_bm.measurable.comp measurable_swap, by
        obtain ⟨M, hM⟩ := hΦ_bm.exists_abs_le
        exact ⟨M, fun p ↦ hM p.swap⟩⟩
    rw [Measure.integral_compProd hΦs_bm.integrable_finite]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Function.comp_apply, Prod.swap, Φ]
    have heq : (fun y ↦ f y * g x) = fun y ↦ g x * f y := funext fun y ↦ mul_comm _ _
    rw [heq, integral_const_mul, markovStepOp_apply, mul_comm]
  have hmap : ∫ p, Φ p ∂(π ⊗ₘ κ) = ∫ p, (Φ ∘ Prod.swap) p ∂(π ⊗ₘ κ) := by
    conv_lhs => rw [← hswap]
    rw [integral_map measurable_swap.aemeasurable hΦ_bm.measurable.aestronglyMeasurable]
    rfl
  rw [← h1, hmap, h2]

/-- Joint transition-difference identity for a `π`-reversible Markov kernel `κ`:
`∫ (f(x) - f(y))(g(x) - g(y)) d(π ⊗ₘ κ) = -2 ∫ f(x) (L_κ g)(x) dπ(x)`. -/
theorem integral_compProd_sub_mul_sub_eq {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E}
    [IsProbabilityMeasure π] (hrev : κ.IsReversible π) {f g : E → ℝ}
    (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    ∫ p, (f p.1 - f p.2) * (g p.1 - g p.2) ∂(π ⊗ₘ κ) =
      -2 * ∫ x, f x * markovDiffGenerator κ g x ∂π := by
  let Ψ : E × E → ℝ := fun p ↦ (f p.1 - f p.2) * (g p.1 - g p.2)
  have hΨ_bm : IsBoundedMeasurable Ψ := by
    have hf1 : IsBoundedMeasurable (fun p : E × E ↦ f p.1) :=
      ⟨hf.measurable.comp measurable_fst, by
        obtain ⟨M, hM⟩ := hf.exists_abs_le; exact ⟨M, fun p ↦ hM p.1⟩⟩
    have hf2 : IsBoundedMeasurable (fun p : E × E ↦ f p.2) :=
      ⟨hf.measurable.comp measurable_snd, by
        obtain ⟨M, hM⟩ := hf.exists_abs_le; exact ⟨M, fun p ↦ hM p.2⟩⟩
    have hg1 : IsBoundedMeasurable (fun p : E × E ↦ g p.1) :=
      ⟨hg.measurable.comp measurable_fst, by
        obtain ⟨M, hM⟩ := hg.exists_abs_le; exact ⟨M, fun p ↦ hM p.1⟩⟩
    have hg2 : IsBoundedMeasurable (fun p : E × E ↦ g p.2) :=
      ⟨hg.measurable.comp measurable_snd, by
        obtain ⟨M, hM⟩ := hg.exists_abs_le; exact ⟨M, fun p ↦ hM p.2⟩⟩
    exact (hf1.sub hf2).mul (hg1.sub hg2)
  have hfg_int : ∫ x, markovStepOp κ (f * g) x ∂π = ∫ x, f x * g x ∂π := by
    rw [← integral_bind_eq_markovStepOp π (hf.mul hg), hrev.invariant.def]
    rfl
  rw [Measure.integral_compProd hΨ_bm.integrable_finite]
  have hslice : ∀ x, ∫ y, Ψ (x, y) ∂(κ x) =
      f x * g x + markovStepOp κ (f * g) x - f x * markovStepOp κ g x -
        g x * markovStepOp κ f x := fun x ↦ by
    dsimp only [Ψ]
    have hpt : (fun y ↦ (f x - f y) * (g x - g y)) =
        fun y ↦ (f x * g x + f y * g y) - (f x * g y + g x * f y) := by
      ext y; ring
    have hi1 : Integrable (fun y ↦ f x * g x + f y * g y) (κ x) :=
      (integrable_const _).add (hf.mul hg).integrable_finite
    have hi2 : Integrable (fun y ↦ f x * g y + g x * f y) (κ x) :=
      (hg.integrable_finite.const_mul _).add (hf.integrable_finite.const_mul _)
    have hfg_pt : Integrable (fun y ↦ f y * g y) (κ x) := (hf.mul hg).integrable_finite
    rw [hpt, integral_sub hi1 hi2,
      integral_add (integrable_const _) hfg_pt,
      integral_add (hg.integrable_finite.const_mul _) (hf.integrable_finite.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      markovStepOp_apply, markovStepOp_apply, markovStepOp_apply]
    have hm : ∫ y, (f * g) y ∂(κ x) = ∫ y, f y * g y ∂(κ x) := rfl
    rw [hm]
    ring
  simp_rw [hslice]
  have hint1 : Integrable (fun x ↦ f x * g x) π := (hf.mul hg).integrable_finite
  have hint2 : Integrable (fun x ↦ markovStepOp κ (f * g) x) π :=
    (isBoundedMeasurable_markovStepOp κ (hf.mul hg)).integrable_finite
  have hint3 : Integrable (fun x ↦ f x * markovStepOp κ g x) π :=
    (hf.mul (isBoundedMeasurable_markovStepOp κ hg)).integrable_finite
  have hint4 : Integrable (fun x ↦ g x * markovStepOp κ f x) π :=
    (hg.mul (isBoundedMeasurable_markovStepOp κ hf)).integrable_finite
  have hint12 : Integrable (fun x ↦ f x * g x + markovStepOp κ (f * g) x) π := hint1.add hint2
  have hint34 : Integrable (fun x ↦ f x * markovStepOp κ g x + g x * markovStepOp κ f x) π :=
    hint3.add hint4
  have heq_sub : (fun x ↦ f x * g x + markovStepOp κ (f * g) x - f x * markovStepOp κ g x -
      g x * markovStepOp κ f x) =
      fun x ↦ (f x * g x + markovStepOp κ (f * g) x) -
        (f x * markovStepOp κ g x + g x * markovStepOp κ f x) := by
    ext x; ring
  rw [heq_sub, integral_sub hint12 hint34,
    integral_add hint1 hint2, integral_add hint3 hint4]
  have hcomm : ∫ x, g x * markovStepOp κ f x ∂π = ∫ x, f x * markovStepOp κ g x ∂π := by
    have h1 : ∫ x, g x * markovStepOp κ f x ∂π = ∫ x, markovStepOp κ f x * g x ∂π :=
      integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
    rw [h1, ← integral_mul_markovStepOp_comm hrev hf hg]
  rw [hfg_int, hcomm]
  have hdiff : ∫ x, f x * markovDiffGenerator κ g x ∂π =
      ∫ x, f x * markovStepOp κ g x ∂π - ∫ x, f x * g x ∂π := by
    have hpt : (fun x ↦ f x * markovDiffGenerator κ g x) =
        fun x ↦ f x * markovStepOp κ g x - f x * g x := by
      ext x; rw [markovDiffGenerator_apply]; ring
    rw [hpt, integral_sub hint3 hint1]
  linarith

/-- Reversibility is preserved by all natural-number powers `κ ^ n` of a Markov kernel `κ`. -/
theorem isReversible_pow {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E}
    [IsProbabilityMeasure π] (hrev : κ.IsReversible π) (n : ℕ) :
    (κ ^ n).IsReversible π := by
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def]
    intro A B hA hB
    simp_rw [Kernel.id_apply]
    rw [← lintegral_indicator hA, ← lintegral_indicator hB]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
      simp [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hB, hxA, hxB]
  | succ m ih =>
    intro A B hA hB
    have hIA : IsBoundedMeasurable (A.indicator (fun _ ↦ (1 : ℝ))) :=
      ⟨measurable_const.indicator hA, 1, fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]⟩
    have hIB : IsBoundedMeasurable (B.indicator (fun _ ↦ (1 : ℝ))) :=
      ⟨measurable_const.indicator hB, 1, fun x ↦ by by_cases hx : x ∈ B <;> simp [hx]⟩
    have hreal : ∀ (η : Kernel E E) [IsMarkovKernel η] {S T : Set E},
        MeasurableSet S → MeasurableSet T →
        (∫⁻ x in S, η x T ∂π).toReal =
          ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x *
            markovStepOp η (T.indicator (fun _ ↦ (1 : ℝ))) x ∂π := by
      intro η _ S T hS hT
      have hstepT : ∀ x, markovStepOp η (T.indicator (fun _ ↦ (1 : ℝ))) x = (η x T).toReal :=
        fun x ↦ by
          rw [markovStepOp_apply, integral_indicator hT, integral_const, smul_eq_mul, mul_one,
            Measure.real_def, Measure.restrict_apply_univ]
      simp_rw [hstepT]
      have hpt : (fun x ↦ S.indicator (fun _ ↦ (1 : ℝ)) x * (η x T).toReal) =
          S.indicator (fun x ↦ (η x T).toReal) := by
        ext x; by_cases hx : x ∈ S <;> simp [hx]
      rw [hpt, integral_indicator hS]
      have hlt : ∀ᵐ x ∂π.restrict S, η x T < ⊤ :=
        ae_of_all _ fun x ↦ measure_lt_top (η x) T
      rw [integral_toReal (η.measurable_coe hT).aemeasurable hlt]
    have hfin1 : (∫⁻ x in A, (κ ^ (m + 1)) x B ∂π) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun _ ↦ prob_le_one) ?_)
      simp [measure_lt_top π A]
    have hfin2 : (∫⁻ x in B, (κ ^ (m + 1)) x A ∂π) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun _ ↦ prob_le_one) ?_)
      simp [measure_lt_top π B]
    rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin2,
      hreal (κ ^ (m + 1)) hA hB, hreal (κ ^ (m + 1)) hB hA]
    have hpow_op : ∀ (g : E → ℝ), IsBoundedMeasurable g →
        markovStepOp (κ ^ (m + 1)) g = markovStepOp κ (markovStepOp (κ ^ m) g) := fun g hg ↦ by
      ext x
      rw [Kernel.pow_add, pow_one, markovStepOp_comp (κ ^ m) κ hg x]
    rw [hpow_op _ hIB, integral_mul_markovStepOp_comm hrev hIA
        (isBoundedMeasurable_markovStepOp (κ ^ m) hIB),
      integral_mul_markovStepOp_comm ih (isBoundedMeasurable_markovStepOp κ hIA) hIB]
    have hcomm_pow : markovStepOp (κ ^ m) (markovStepOp κ (A.indicator (fun _ ↦ (1 : ℝ)))) =
        markovStepOp (κ ^ (m + 1)) (A.indicator (fun _ ↦ (1 : ℝ))) := by
      ext x
      rw [add_comm m 1, Kernel.pow_add, pow_one, markovStepOp_comp κ (κ ^ m) hIA x]
    rw [hcomm_pow]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)

end ReversibleKernelTools

section PoissonRealization

variable {E : Type*} [MeasurableSpace E]

private lemma measurable_smul_kernel (c : ℝ≥0∞) (η : Kernel E E) :
    Measurable (fun x : E ↦ c • η x) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq : (fun x : E ↦ (c • η x) s) = fun x : E ↦ c * η x s := funext fun _ ↦ rfl
  rw [heq]
  exact measurable_const.mul (η.measurable_coe hs)

/-- Canonical continuous-time Markov transition kernel `P_t = e^{t(κ - I)}` (`t ≥ 0`) associated
with a discrete-time Markov transition kernel `κ` (`main.tex:270–293`), equal to `Kernel.id` for
`t ≤ 0` and `∑_{n=0}^∞ e^{-t} (t^n / n!) κ^n` for `t > 0`. -/
def poissonSemigroupKernel (κ : Kernel E E) (t : ℝ) : Kernel E E :=
  if t ≤ 0 then Kernel.id
  else Kernel.sum fun n : ℕ ↦
    ⟨fun x ↦ ENNReal.ofReal (Real.exp (-t) * (t ^ n / (n.factorial : ℝ))) • ((κ ^ n) x),
      measurable_smul_kernel _ (κ ^ n)⟩

lemma poissonSemigroupKernel_of_nonpos (κ : Kernel E E) {t : ℝ} (ht : t ≤ 0) :
    poissonSemigroupKernel κ t = Kernel.id := by
  simp [poissonSemigroupKernel, ht]

/-- Measure evaluation of `poissonSemigroupKernel κ t x s` for `t ≥ 0`. -/
lemma poissonSemigroupKernel_apply_of_nonneg (κ : Kernel E E) {t : ℝ} (ht : 0 ≤ t)
    (x : E) {s : Set E} (hs : MeasurableSet s) :
    poissonSemigroupKernel κ t x s =
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-t) * (t ^ n / (n.factorial : ℝ))) * ((κ ^ n) x s) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [poissonSemigroupKernel_of_nonpos κ le_rfl, Kernel.id_apply, tsum_eq_single 0]
    · simp [Kernel.one_def, Kernel.id_apply]
    · intro n hn
      simp [zero_pow hn]
  · have hnot : ¬ t ≤ 0 := not_le.mpr ht_pos
    simp only [poissonSemigroupKernel, hnot, ↓reduceIte]
    rw [Kernel.sum_apply' _ x hs]
    rfl

/-- `poissonSemigroupKernel κ t` is a Markov kernel for every `t : ℝ`. -/
instance isMarkovKernel_poissonSemigroupKernel (κ : Kernel E E) [IsMarkovKernel κ] (t : ℝ) :
    IsMarkovKernel (poissonSemigroupKernel κ t) := by
  by_cases ht : t ≤ 0
  · rw [poissonSemigroupKernel_of_nonpos κ ht]
    infer_instance
  · have ht0 : 0 ≤ t := le_of_not_ge ht
    refine ⟨fun x ↦ ⟨?_⟩⟩
    rw [poissonSemigroupKernel_apply_of_nonneg κ ht0 x MeasurableSet.univ]
    simp_rw [measure_univ, mul_one]
    have hnn : ∀ n : ℕ, 0 ≤ Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) := fun n ↦
      mul_nonneg (Real.exp_nonneg _) (div_nonneg (pow_nonneg ht0 n) (Nat.cast_nonneg _))
    have hsum : HasSum (fun n : ℕ ↦ Real.exp (-t) * (t ^ n / (n.factorial : ℝ))) 1 := by
      have hexp := (NormedSpace.expSeries_div_hasSum_exp t).mul_left (Real.exp (-t))
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hexp
      exact hexp
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

/-- Action of `poissonSemigroupKernel κ t` (`t ≥ 0`) on bounded measurable observables coincides
with `ProbabilityTheory.poissonSemigroup κ t` (`main.tex:271`). -/
theorem markovStepOp_poissonSemigroupKernel (κ : Kernel E E) [IsMarkovKernel κ]
    {t : ℝ} (ht : 0 ≤ t) {f : E → ℝ} (hf : IsBoundedMeasurable f) (x : E) :
    markovStepOp (poissonSemigroupKernel κ t) f x = poissonSemigroup κ t f x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [poissonSemigroupKernel_of_nonpos κ le_rfl, ← Kernel.one_def,
      markovStepOp_one f x hf.measurable, poissonSemigroup_zero_time κ hf.measurable x]
  · have hnot : ¬ t ≤ 0 := not_le.mpr ht_pos
    have hmeas_eq : poissonSemigroupKernel κ t x =
        Measure.sum (fun n : ℕ ↦
          ENNReal.ofReal (Real.exp (-t) * (t ^ n / (n.factorial : ℝ))) • ((κ ^ n) x)) := by
      simp only [poissonSemigroupKernel, hnot, ↓reduceIte, Kernel.sum_apply]
      rfl
    have hint : Integrable f (Measure.sum fun n : ℕ ↦
        ENNReal.ofReal (Real.exp (-t) * (t ^ n / (n.factorial : ℝ))) • ((κ ^ n) x)) := by
      rw [← hmeas_eq]
      exact hf.integrable_finite
    rw [markovStepOp_apply, hmeas_eq, integral_sum_measure hint, poissonSemigroup_apply,
      ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hwnn : 0 ≤ Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) :=
      mul_nonneg (Real.exp_nonneg _) (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _))
    rw [integral_smul_measure, ENNReal.toReal_ofReal hwnn, smul_eq_mul, mul_assoc]

/-- `poissonSemigroupKernel κ` forms a continuous-time Markov semigroup (`IsMarkovSemigroup`). -/
theorem isMarkovSemigroup_poissonSemigroupKernel (κ : Kernel E E) [IsMarkovKernel κ] :
    IsMarkovSemigroup (poissonSemigroupKernel κ) := by
  refine ⟨fun _ _ ↦ inferInstance, poissonSemigroupKernel_of_nonpos κ le_rfl,
    fun s hs t ht ↦ ?_⟩
  ext x A hA
  have hIA : IsBoundedMeasurable (A.indicator (fun _ ↦ (1 : ℝ))) :=
    ⟨measurable_const.indicator hA, 1, fun y ↦ by by_cases hy : y ∈ A <;> simp [hy]⟩
  have htoReal : ∀ (η : Kernel E E),
      (η x A).toReal = markovStepOp η (A.indicator (fun _ ↦ (1 : ℝ))) x := fun η ↦ by
    rw [markovStepOp_apply, integral_indicator hA, integral_const, smul_eq_mul, mul_one,
      Measure.real_def, Measure.restrict_apply_univ]
  have hfin1 : poissonSemigroupKernel κ (s + t) x A ≠ ⊤ := measure_ne_top _ _
  have hfin2 : ((poissonSemigroupKernel κ t ∘ₖ poissonSemigroupKernel κ s) x) A ≠ ⊤ :=
    measure_ne_top _ _
  rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin2,
    htoReal (poissonSemigroupKernel κ (s + t)),
    htoReal (poissonSemigroupKernel κ t ∘ₖ poissonSemigroupKernel κ s),
    markovStepOp_poissonSemigroupKernel κ (add_nonneg hs ht) hIA x,
    markovStepOp_comp (poissonSemigroupKernel κ t) (poissonSemigroupKernel κ s) hIA x,
    poissonSemigroup_add κ s t hIA x]
  have hpt : markovStepOp (poissonSemigroupKernel κ t) (A.indicator (fun _ ↦ (1 : ℝ))) =
      poissonSemigroup κ t (A.indicator (fun _ ↦ (1 : ℝ))) :=
    funext fun y ↦ markovStepOp_poissonSemigroupKernel κ ht hIA y
  rw [hpt, markovStepOp_poissonSemigroupKernel κ hs
    (isBoundedMeasurable_poissonSemigroup κ t hIA) x]

/-- If `κ` is `π`-reversible, then `poissonSemigroupKernel κ t` is `π`-reversible for all
`t ≥ 0`. -/
theorem isReversible_poissonSemigroupKernel {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hrev : κ.IsReversible π)
    {t : ℝ} (ht : 0 ≤ t) :
    (poissonSemigroupKernel κ t).IsReversible π := by
  intro A B hA hB
  simp_rw [poissonSemigroupKernel_apply_of_nonneg κ ht _ hB,
    poissonSemigroupKernel_apply_of_nonneg κ ht _ hA]
  rw [lintegral_tsum fun n ↦ ((κ ^ n).measurable_coe hB).aemeasurable.const_mul _,
    lintegral_tsum fun n ↦ ((κ ^ n).measurable_coe hA).aemeasurable.const_mul _]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_const_mul _ ((κ ^ n).measurable_coe hB),
    lintegral_const_mul _ ((κ ^ n).measurable_coe hA),
    isReversible_pow hrev n hA hB]

/-- Equivalence of discrete-time and continuous-time Dirichlet forms (`\eqref{eq:df_equiv}`,
`main.tex:279–293`):
`⟨f, (I - κ) f⟩_π = dirichletFormGen π (markovDiffGenerator κ) f f`. -/
theorem dirichletForm_discrete_eq_continuous (κ : Kernel E E) (π : Measure E) (f : E → ℝ) :
    (∫ x, f x * (f x - markovStepOp κ f x) ∂π) =
      dirichletFormGen π (markovDiffGenerator κ) f f := by
  rw [dirichletFormGen_def, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [markovDiffGenerator_apply]
  ring

/-- Canonical `ReversibleMarkovSemigroup` constructed from any `π`-reversible discrete-time Markov
kernel `κ` via Poisson continuization `P_t = e^{t(κ - I)}` (`main.tex:270–293`) with core
`IsBoundedMeasurable`. -/
def reversibleMarkovSemigroup_poisson {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hrev : κ.IsReversible π) :
    ReversibleMarkovSemigroup π where
  P := poissonSemigroupKernel κ
  L := markovDiffGenerator κ
  InCore := IsBoundedMeasurable
  isMarkovSemigroup := isMarkovSemigroup_poissonSemigroupKernel κ
  isReversible ht := isReversible_poissonSemigroupKernel hrev ht
  core_bm hf := hf
  core_const c := isBoundedMeasurable_const c
  core_add hf hg := hf.add hg
  core_smul c {_} hf := hf.const_mul c
  core_semigroup {_} _ {_} hf := isBoundedMeasurable_markovStepOp _ hf
  core_pos_rpow {f c q} hf hc hfc hq := by
    obtain ⟨Mf, hMf⟩ := hf.exists_abs_le
    have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ hc.le.trans (hfc x)
    refine ⟨hf.measurable.pow_const q, (max Mf 0) ^ q, fun x ↦ ?_⟩
    rw [abs_of_nonneg (Real.rpow_nonneg (hf_nn x) _)]
    exact Real.rpow_le_rpow (hf_nn x)
      ((le_abs_self _).trans ((hMf x).trans (le_max_left _ _))) hq.le
  core_dense {f _} hf _ hMf :=
    ⟨fun _ ↦ f, fun _ ↦ hf, fun _ x ↦ hMf x, fun hnn _ y ↦ hnn y, by simp⟩
  L_const c x := markovDiffGenerator_const κ c x
  L_add hf hg _ := markovDiffGenerator_add κ hf.integrable_finite hg.integrable_finite
  L_smul c {f} _ x := markovDiffGenerator_const_mul κ c f x
  L_integrable hf := (isBoundedMeasurable_markovDiffGenerator κ hf).integrable_finite
  L_semigroup_dom {f} hf {T} _ := by
    obtain ⟨Mf, hMf⟩ := hf.exists_abs_le
    refine ⟨fun _ ↦ 2 * max Mf 0, integrable_const _, fun t _ x ↦ ?_⟩
    have hu_bdd : ∀ y, |markovStepOp (poissonSemigroupKernel κ t) f y| ≤ max Mf 0 :=
      abs_markovStepOp_le _ fun z ↦ (hMf z).trans (le_max_left _ _)
    rw [markovDiffGenerator_apply]
    have h1 : |markovStepOp κ (markovStepOp (poissonSemigroupKernel κ t) f) x| ≤ max Mf 0 :=
      abs_markovStepOp_le κ hu_bdd x
    exact (abs_sub _ _).trans (by linarith [hu_bdd x])
  hasDerivWithinAt_semigroup {f} hf {t} ht x := by
    have hd := (hasDerivAt_poissonSemigroup κ hf t x).hasDerivWithinAt (s := Ici 0)
    have hfn : ∀ s ∈ Ici (0 : ℝ),
        markovStepOp (poissonSemigroupKernel κ s) f x = poissonSemigroup κ s f x :=
      fun s hs ↦ markovStepOp_poissonSemigroupKernel κ hs hf x
    have hPt : markovStepOp (poissonSemigroupKernel κ t) f = poissonSemigroup κ t f :=
      funext fun y ↦ markovStepOp_poissonSemigroupKernel κ ht hf y
    have hd' := hd.congr hfn (hfn t ht)
    rwa [← markovDiffGenerator_comm_poissonSemigroup κ t hf x, ← hPt] at hd'
  tendsto_diff_quotient {f g} hf hg := by
    obtain ⟨Mf, hMf⟩ := hf.exists_abs_le
    obtain ⟨Mg, hMg⟩ := hg.exists_abs_le
    have hbdd_deriv : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1,
        |poissonSemigroup κ s (markovDiffGenerator κ f) x| ≤ 2 * max Mf 0 := fun x s hs ↦ by
      have hLf_bdd : ∀ y, |markovDiffGenerator κ f y| ≤ 2 * max Mf 0 := fun y ↦ by
        rw [markovDiffGenerator_apply]
        have h1 : |f y| ≤ max Mf 0 := (hMf y).trans (le_max_left _ _)
        have h2 : |markovStepOp κ f y| ≤ max Mf 0 :=
          abs_markovStepOp_le κ (fun z ↦ (hMf z).trans (le_max_left _ _)) y
        exact (abs_sub _ _).trans (by linarith)
      exact abs_poissonSemigroup_le κ hs.1 hLf_bdd x
    have hquot_bdd : ∀ h ∈ Ioo (0 : ℝ) 1, ∀ x,
        |g x * ((markovStepOp (poissonSemigroupKernel κ h) f x - f x) / h)| ≤
          max Mg 0 * (2 * max Mf 0) := by
      intro h hh x
      rw [markovStepOp_poissonSemigroupKernel κ hh.1.le hf x,
        ← poissonSemigroup_zero_time κ hf.measurable x, abs_mul]
      refine mul_le_mul ((hMg x).trans (le_max_left _ _)) ?_ (abs_nonneg _) (le_max_right _ _)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 h)
        (f := fun r ↦ poissonSemigroup κ r f x) (C := 2 * max Mf 0)
        (fun s _ ↦ (hasDerivAt_poissonSemigroup κ hf s x).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [Real.norm_eq_abs]
          exact hbdd_deriv x s ⟨hs.1, hs.2.trans hh.2.le⟩)
        (convex_Icc 0 h) ⟨le_rfl, hh.1.le⟩ ⟨hh.1.le, le_rfl⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hh.1] at hmvt
      rw [abs_div, abs_of_pos hh.1, div_le_iff₀ hh.1]
      linarith
    have hpt_lim : ∀ x,
        Tendsto (fun h : ℝ ↦ g x * ((markovStepOp (poissonSemigroupKernel κ h) f x - f x) / h))
          (𝓝[>] 0) (𝓝 (g x * markovDiffGenerator κ f x)) := by
      intro x
      have hd0 := (hasDerivAt_poissonSemigroup κ hf 0 x).tendsto_slope_zero_right
      have hsl : ∀ᶠ h : ℝ in 𝓝[>] 0,
          (h⁻¹ • (poissonSemigroup κ (0 + h) f x - poissonSemigroup κ 0 f x)) =
            (markovStepOp (poissonSemigroupKernel κ h) f x - f x) / h := by
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        rw [zero_add, markovStepOp_poissonSemigroupKernel κ hh.le hf x,
          poissonSemigroup_zero_time κ hf.measurable x, smul_eq_mul, inv_mul_eq_div]
      rw [poissonSemigroup_zero_time κ (isBoundedMeasurable_markovDiffGenerator κ hf).measurable x]
        at hd0
      exact (hd0.congr' hsl).const_mul (g x)
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ max Mg 0 * (2 * max Mf 0)) ?_ ?_ (integrable_const _) (ae_of_all _ hpt_lim)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h _
      have hm : Measurable
          (fun x ↦ g x * ((markovStepOp (poissonSemigroupKernel κ h) f x - f x) / h)) :=
        hg.measurable.mul (((isBoundedMeasurable_markovStepOp
          (poissonSemigroupKernel κ h) hf).measurable.sub hf.measurable).div_const h)
      exact hm.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
      exact ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact hquot_bdd h hh x

@[simp] lemma reversibleMarkovSemigroup_poisson_P {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hrev : κ.IsReversible π) :
    (reversibleMarkovSemigroup_poisson hrev).P = poissonSemigroupKernel κ := by rfl

@[simp] lemma reversibleMarkovSemigroup_poisson_L {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hrev : κ.IsReversible π) :
    (reversibleMarkovSemigroup_poisson hrev).L = markovDiffGenerator κ := by rfl

@[simp] lemma reversibleMarkovSemigroup_poisson_InCore {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hrev : κ.IsReversible π) :
    (reversibleMarkovSemigroup_poisson hrev).InCore = IsBoundedMeasurable := by rfl

end PoissonRealization

end Papers.arxiv_2405_19553
