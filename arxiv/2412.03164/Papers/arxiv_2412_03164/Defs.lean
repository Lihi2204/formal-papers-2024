module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer,
   "Lebesgue constants for the Walsh system and the discrepancy of the van der Corput sequence",
   arXiv:2412.03164, https://arxiv.org/abs/2412.03164, DOI:
   https://doi.org/10.1007/s00013-024-02087-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.WalshBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.ContinuousApproximation

/-!
# Lebesgue Constants and the Real 1-Periodic Walsh Function System

Defines general Lebesgue functions and constants for orthonormal systems on `[a, b]` and the
real `1`-periodic base-`2` Walsh system `walshFn` on top of `QMC.walsh`, proving:

- Integral kernel representation and continuous-norm operator supremum identity
  `lebesgueFunction_eq_sSup_fourierPartialSum`.
- Exact binary-digit formula, `1`-periodicity, `{-1, 1}` range, and interval integrability for the
  Walsh system.
- The Walsh Dirichlet kernel `walshDirichletKernel`, Walsh Lebesgue function
  `walshLebesgueFunction`, and Walsh Lebesgue constant `walshLebesgueConst`.

## Main declarations

- `Papers.«arxiv-2412.03164».fourierCoeff`, `Papers.«arxiv-2412.03164».fourierPartialSum`,
  `Papers.«arxiv-2412.03164».lebesgueFunction`, `Papers.«arxiv-2412.03164».lebesgueConstant`.
- `Papers.«arxiv-2412.03164».lebesgueFunction_eq_sSup_fourierPartialSum`.
- `Papers.«arxiv-2412.03164».walshFn`, `Papers.«arxiv-2412.03164».walshDirichletKernel`,
  `Papers.«arxiv-2412.03164».walshLebesgueFunction`,
  `Papers.«arxiv-2412.03164».walshLebesgueConst`.

## Source correspondence

- `main.tex` (`arXiv:2412.03164`), paragraphs
  "Lebesgue Constants" (L49-58) and "Walsh functions" (L62-82).
-/

public section

namespace Papers.arxiv_2412_03164

open MeasureTheory Set Filter
open scoped BigOperators Topology

/-! ### 1. General Lebesgue Functions and Constants -/

/-- The `k`-th Fourier coefficient `∫ x in a..b, f x * Φ k x` of `f` with respect to a real
function system `Φ`. -/
noncomputable def fourierCoeff (a b : ℝ) (Φ : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in a..b, f x * Φ k x

/-- Definitional equality for `fourierCoeff`. -/
theorem fourierCoeff_def (a b : ℝ) (Φ : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (k : ℕ) :
    fourierCoeff a b Φ f k = ∫ x in a..b, f x * Φ k x := by rfl

/-- The `n`-th Fourier partial sum `∑_{k < n} \widehat{f}(k) Φ_k(u)` on `[a, b]`. -/
noncomputable def fourierPartialSum (a b : ℝ) (Φ : ℕ → ℝ → ℝ) (n : ℕ) (f : ℝ → ℝ)
    (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, fourierCoeff a b Φ f k * Φ k u

/-- Definitional equality for `fourierPartialSum`. -/
theorem fourierPartialSum_def (a b : ℝ) (Φ : ℕ → ℝ → ℝ) (n : ℕ) (f : ℝ → ℝ) (u : ℝ) :
    fourierPartialSum a b Φ n f u =
      ∑ k ∈ Finset.range n, fourierCoeff a b Φ f k * Φ k u := by rfl

/-- The `n`-th Lebesgue function `L_n^Φ(u) = ∫_a^b |∑_{k < n} Φ_k(x) Φ_k(u)| dx`. -/
noncomputable def lebesgueFunction (a b : ℝ) (Φ : ℕ → ℝ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  ∫ x in a..b, |∑ k ∈ Finset.range n, Φ k x * Φ k u|

/-- Definitional equality for `lebesgueFunction`. -/
theorem lebesgueFunction_def (a b : ℝ) (Φ : ℕ → ℝ → ℝ) (n : ℕ) (u : ℝ) :
    lebesgueFunction a b Φ n u = ∫ x in a..b, |∑ k ∈ Finset.range n, Φ k x * Φ k u| := by rfl

/-- The `n`-th Lebesgue constant `L_n^Φ`, defined as `L_n^Φ(a)` (matching the constant value
over `[a, b]` when `L_n^Φ` is constant on `[a, b]`). -/
noncomputable def lebesgueConstant (a b : ℝ) (Φ : ℕ → ℝ → ℝ) (n : ℕ) : ℝ :=
  lebesgueFunction a b Φ n a

/-- Definitional equality for `lebesgueConstant`. -/
theorem lebesgueConstant_def (a b : ℝ) (Φ : ℕ → ℝ → ℝ) (n : ℕ) :
    lebesgueConstant a b Φ n = lebesgueFunction a b Φ n a := by rfl

@[simp]
theorem lebesgueFunction_zero (a b : ℝ) (Φ : ℕ → ℝ → ℝ) (u : ℝ) :
    lebesgueFunction a b Φ 0 u = 0 := by
  simp [lebesgueFunction_def]

@[simp]
theorem lebesgueConstant_zero (a b : ℝ) (Φ : ℕ → ℝ → ℝ) :
    lebesgueConstant a b Φ 0 = 0 := by
  simp [lebesgueConstant_def]

theorem lebesgueFunction_nonneg {a b : ℝ} (hab : a ≤ b) (Φ : ℕ → ℝ → ℝ) (n : ℕ) (u : ℝ) :
    0 ≤ lebesgueFunction a b Φ n u := by
  rw [lebesgueFunction_def]
  exact intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _

theorem lebesgueFunction_eq_lebesgueConstant_of_const {a b : ℝ} (hab : a ≤ b) (Φ : ℕ → ℝ → ℝ)
    (n : ℕ) (hconst : ∃ c, ∀ v ∈ Set.Icc a b, lebesgueFunction a b Φ n v = c)
    {u : ℝ} (hu : u ∈ Set.Icc a b) :
    lebesgueFunction a b Φ n u = lebesgueConstant a b Φ n := by
  obtain ⟨c, hc⟩ := hconst
  rw [lebesgueConstant_def, hc u hu, hc a ⟨le_rfl, hab⟩]

private lemma continuousOn_extend_Icc {a b : ℝ} (f : C(Set.Icc a b, ℝ)) :
    ContinuousOn (Function.extend Subtype.val f (fun _ ↦ 0)) (Set.Icc a b) := by
  refine ContinuousOn.congr (f := fun x ↦ if hx : x ∈ Set.Icc a b then f ⟨x, hx⟩ else 0) ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Set.Icc a b).domRestrict
        (fun x ↦ if hx : x ∈ Set.Icc a b then f ⟨x, hx⟩ else 0) = f := by
      ext ⟨x, hx⟩
      dsimp only [Set.domRestrict_apply]
      split_ifs
      rfl
    rw [heq]
    exact f.continuous
  · intro x hx
    change Function.extend Subtype.val (⇑f) (fun _ ↦ 0) (⟨x, hx⟩ : Set.Icc a b).1 =
      if hx' : x ∈ Set.Icc a b then f ⟨x, hx'⟩ else 0
    rw [Subtype.val_injective.extend_apply]
    split_ifs
    rfl

/-- Integral kernel representation of `fourierPartialSum` for integrable basis functions. -/
theorem fourierPartialSum_eq_integral {a b : ℝ} (hab : a ≤ b) (Φ : ℕ → ℝ → ℝ) (n : ℕ)
    (hΦ : ∀ k < n, IntervalIntegrable (Φ k) volume a b) (f : C(Set.Icc a b, ℝ)) (u : ℝ) :
    fourierPartialSum a b Φ n (Function.extend Subtype.val f (fun _ ↦ 0)) u =
      ∫ x in a..b, (∑ k ∈ Finset.range n, Φ k x * Φ k u) *
        Function.extend Subtype.val f (fun _ ↦ 0) x := by
  let fExt : ℝ → ℝ := Function.extend Subtype.val f (fun _ ↦ 0)
  have hfExt_cont : ContinuousOn fExt (Set.Icc a b) := continuousOn_extend_Icc f
  have hterm_int : ∀ k ∈ Finset.range n,
      IntervalIntegrable (fun x ↦ (fExt x * Φ k x) * Φ k u) volume a b := by
    intro k hk
    have hfk_on : IntegrableOn (Φ k) (Set.Icc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 (hΦ k (Finset.mem_range.1 hk))
    have hfk : IntervalIntegrable (fun x ↦ fExt x * Φ k x) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact hfk_on.bdd_mul (hfExt_cont.aestronglyMeasurable measurableSet_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ by
          have hfx : fExt x = f ⟨x, hx⟩ :=
            Subtype.val_injective.extend_apply f (fun _ ↦ 0) ⟨x, hx⟩
          rw [hfx]
          exact ContinuousMap.norm_coe_le_norm f ⟨x, hx⟩)
    exact hfk.mul_const (Φ k u)
  rw [fourierPartialSum_def]
  have hsum : (∑ k ∈ Finset.range n, fourierCoeff a b Φ fExt k * Φ k u) =
      ∑ k ∈ Finset.range n, ∫ x in a..b, (fExt x * Φ k x) * Φ k u := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fourierCoeff_def, intervalIntegral.integral_mul_const]
  rw [hsum, ← intervalIntegral.integral_finsetSum hterm_int]
  change (∫ x in a..b, ∑ k ∈ Finset.range n, (fExt x * Φ k x) * Φ k u) =
    ∫ x in a..b, (∑ k ∈ Finset.range n, Φ k x * Φ k u) * fExt x
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Any integrable kernel `K` on `[a, b]` admits a continuous test function `f` with uniform norm
`‖f‖ ≤ 1` satisfying `(∫ x in a..b, |K x|) - ε ≤ |∫ x in a..b, K x * f x|`. -/
theorem exists_continuous_norm_le_one_integral_abs_sub_le {a b : ℝ} (hab : a ≤ b) {K : ℝ → ℝ}
    (hK : IntegrableOn K (Set.Icc a b) volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(Set.Icc a b, ℝ), ‖f‖ ≤ 1 ∧
      (∫ x in a..b, |K x|) - ε ≤
        |∫ x in a..b, K x * Function.extend Subtype.val f (fun _ ↦ 0) x| := by
  let α := Set.Icc a b
  let e : MeasurableEmbedding (Subtype.val : α → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  let μ : Measure α := volume.comap Subtype.val
  have hμ_map : μ.map Subtype.val = volume.restrict (Set.Icc a b) := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, Measure.restrict_apply hs]
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦ e.measurableSet_image.mpr ht) _ (e.measurable hs)]
    congr 1; ext x; simp [α, and_comm]
  have hfin : IsFiniteMeasure μ := by
    constructor
    have huniv : μ Set.univ = μ.map Subtype.val Set.univ := by
      rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ]
    rw [huniv, hμ_map, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  let Ksub : α → ℝ := fun x ↦ K x.1
  have hK_map : Integrable K (μ.map Subtype.val) := hμ_map ▸ hK
  have hKsub_int : Integrable Ksub μ :=
    (integrable_map_measure hK_map.aestronglyMeasurable e.measurable.aemeasurable).mp hK_map
  let Kmk : α → ℝ := hKsub_int.1.mk Ksub
  have hKmk_meas : Measurable Kmk := hKsub_int.1.stronglyMeasurable_mk.measurable
  have hKmk_ae : Ksub =ᵐ[μ] Kmk := hKsub_int.1.ae_eq_mk
  have hKmk_int : Integrable Kmk μ := hKsub_int.congr hKmk_ae
  let trunc : ℕ → α → ℝ := fun M x ↦ if |Kmk x| ≤ M then 0 else |Kmk x|
  have htrunc_lim : Tendsto (fun M : ℕ ↦ ∫ x, trunc M x ∂μ) atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∫ _ : α, (0 : ℝ) ∂μ := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |Kmk x|) ?_ hKmk_int.norm ?_ ?_
    · intro M
      exact (Measurable.ite (measurableSet_le hKmk_meas.norm measurable_const)
        measurable_const hKmk_meas.norm).aestronglyMeasurable
    · intro M
      refine Filter.Eventually.of_forall fun x ↦ ?_
      dsimp only [trunc]
      split_ifs <;> simp [Real.norm_eq_abs]
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt |Kmk x|
      refine tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM ↦ ?_
      dsimp only [trunc]
      have hle : |Kmk x| ≤ M := hM₀.le.trans (by exact_mod_cast hM)
      simp [hle]
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp htrunc_lim (ε / 4) (by positivity)
  let M : ℕ := max M₀ 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (le_max_right M₀ 1 : 1 ≤ M)
  have htail : ∫ x, trunc M x ∂μ < ε / 4 := by
    have := hM₀ M (le_max_left M₀ 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at this
    · exact this
    · exact integral_nonneg fun x ↦ by dsimp [trunc]; split_ifs <;> positivity
  let sgn : α → ℝ := fun x ↦ if 0 ≤ Kmk x then 1 else -1
  have hsgn_meas : AEStronglyMeasurable sgn μ :=
    (Measurable.ite (measurableSet_le measurable_const hKmk_meas)
      measurable_const measurable_const).aestronglyMeasurable
  have hsgn_bd : ∀ x : α, ‖sgn x‖ ≤ 1 := fun x ↦ by
    dsimp [sgn]; split_ifs <;> simp
  obtain ⟨f, hf_bd, hf_err⟩ :=
    exists_continuous_norm_le_forall_integral_norm_sub_le (μ := fun _ : Fin 1 ↦ μ)
      (fun _ ↦ hsgn_meas) hsgn_bd (ε := ε / (4 * (M : ℝ))) (by positivity)
  have hf_norm : ‖f‖ ≤ 1 := (ContinuousMap.norm_le f zero_le_one).2 fun x ↦ hf_bd x
  refine ⟨f, hf_norm, ?_⟩
  let fExt : ℝ → ℝ := Function.extend Subtype.val f (fun _ ↦ 0)
  have hfExt_cont : ContinuousOn fExt (Set.Icc a b) := continuousOn_extend_Icc f
  have hmul_on : IntegrableOn (fun x ↦ K x * fExt x) (Set.Icc a b) volume := by
    have hmul_comm : Integrable (fun x ↦ fExt x * K x) (volume.restrict (Set.Icc a b)) :=
      hK.bdd_mul (hfExt_cont.aestronglyMeasurable measurableSet_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ by
          have hfx : fExt x = f ⟨x, hx⟩ :=
            Subtype.val_injective.extend_apply f (fun _ ↦ 0) ⟨x, hx⟩
          rw [hfx]
          exact hf_bd ⟨x, hx⟩)
    exact hmul_comm.congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hKmk_abs_err : Integrable (fun x : α ↦ |Kmk x| * |sgn x - f x|) μ := by
    refine (hKmk_int.abs.bdd_mul (c := 2)
      (hsgn_meas.sub f.continuous.aestronglyMeasurable).norm
      (Filter.Eventually.of_forall fun x ↦ ?_)).congr
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    simp only [Real.norm_eq_abs, abs_abs, Pi.sub_apply]
    calc |sgn x - f x| ≤ |sgn x| + |f x| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hsgn_bd x) (hf_bd x)
      _ = 2 := by norm_num
  have hdiff_int : (∫ x in a..b, |K x|) - (∫ x in a..b, K x * fExt x) ≤
      ∫ x, |Kmk x| * |sgn x - f x| ∂μ := by
    have hKabs_map : Integrable (fun x ↦ |K x|) (μ.map Subtype.val) := hμ_map ▸ hK.abs
    have hmul_map : Integrable (fun x ↦ K x * fExt x) (μ.map Subtype.val) := hμ_map ▸ hmul_on
    have hK_int_sub : Integrable (fun x : α ↦ |Ksub x|) μ := hKsub_int.abs
    have hmul_sub : Integrable (fun x : α ↦ Ksub x * f x) μ :=
      (hKsub_int.bdd_mul f.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall hf_bd)).congr
        (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← hμ_map,
      integral_map e.measurable.aemeasurable hKabs_map.aestronglyMeasurable,
      integral_map e.measurable.aemeasurable hmul_map.aestronglyMeasurable]
    have hrew1 : (fun x : α ↦ |K x.1|) = fun x : α ↦ |Ksub x| := rfl
    have hrew2 : (fun x : α ↦ K x.1 * fExt x.1) = fun x : α ↦ Ksub x * f x := by
      ext x
      have hfx : fExt x.1 = f x := Subtype.val_injective.extend_apply f (fun _ ↦ 0) x
      rw [hfx]
    rw [hrew1, hrew2, ← integral_sub hK_int_sub hmul_sub]
    have hcongr_ae : (fun x : α ↦ |Ksub x| - Ksub x * f x) =ᵐ[μ]
        fun x : α ↦ |Kmk x| - Kmk x * f x := by
      filter_upwards [hKmk_ae] with x hx
      simp [hx]
    rw [integral_congr_ae hcongr_ae]
    have hKmk_mul_f : Integrable (fun x : α ↦ Kmk x * f x) μ :=
      (hKmk_int.bdd_mul f.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall hf_bd)).congr
        (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    refine integral_mono (hKmk_int.abs.sub hKmk_mul_f) hKmk_abs_err fun x ↦ ?_
    have hsgn_mul : |Kmk x| = Kmk x * sgn x := by
      dsimp [sgn]; split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
    have hrew_lhs : |Kmk x| - Kmk x * f x = Kmk x * (sgn x - f x) := by
      rw [hsgn_mul, ← mul_sub]
    rw [hrew_lhs]
    calc Kmk x * (sgn x - f x) ≤ |Kmk x * (sgn x - f x)| := le_abs_self _
      _ = |Kmk x| * |sgn x - f x| := abs_mul _ _
  have herr_bound : ∫ x, |Kmk x| * |sgn x - f x| ∂μ ≤ ε := by
    have hpt : ∀ x : α, |Kmk x| * |sgn x - f x| ≤
        (M : ℝ) * |sgn x - f x| + 2 * trunc M x := fun x ↦ by
      dsimp [trunc]
      split_ifs with hx
      · rw [mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      · have h1 : |sgn x - f x| ≤ 2 := by
          calc |sgn x - f x| ≤ |sgn x| + |f x| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (hsgn_bd x) (hf_bd x)
            _ = 2 := by norm_num
        have h2 : |Kmk x| * |sgn x - f x| ≤ 2 * |Kmk x| := by
          nlinarith [abs_nonneg (Kmk x)]
        linarith [mul_nonneg (Nat.cast_nonneg M) (abs_nonneg (sgn x - f x))]
    have hint_rhs1 : Integrable (fun x : α ↦ (M : ℝ) * |sgn x - f x|) μ :=
      ((Integrable.of_bound hsgn_meas 1 (Filter.Eventually.of_forall hsgn_bd)).sub
        (hf_err 0).1).norm.const_mul (M : ℝ)
    have hint_rhs2 : Integrable (fun x : α ↦ 2 * trunc M x) μ :=
      (hKmk_int.abs.mono'
        (Measurable.ite (measurableSet_le hKmk_meas.norm measurable_const)
          measurable_const hKmk_meas.norm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp [trunc]; split_ifs <;> simp)).const_mul 2
    calc ∫ x, |Kmk x| * |sgn x - f x| ∂μ
        ≤ ∫ x, ((M : ℝ) * |sgn x - f x| + 2 * trunc M x) ∂μ :=
          integral_mono hKmk_abs_err (hint_rhs1.add hint_rhs2) hpt
      _ = (M : ℝ) * (∫ x, |sgn x - f x| ∂μ) + 2 * (∫ x, trunc M x ∂μ) := by
          rw [integral_add hint_rhs1 hint_rhs2, integral_const_mul, integral_const_mul]
      _ ≤ (M : ℝ) * (ε / (4 * (M : ℝ))) + 2 * (ε / 4) := by
          gcongr
          simpa [Real.norm_eq_abs] using (hf_err 0).2
      _ = 3 * ε / 4 := by field_simp [hM_pos.ne']; ring
      _ ≤ ε := by linarith
  change (∫ x in a..b, |K x|) - ε ≤ |∫ x in a..b, K x * fExt x|
  linarith [le_abs_self (∫ x in a..b, K x * fExt x)]

/-- The `n`-th Lebesgue function `L_n^Φ(u)` equals the supremum of `|S_n(f)(u)|` over all
continuous functions `f ∈ C([a, b])` with uniform norm `‖f‖ ≤ 1`. -/
theorem lebesgueFunction_eq_sSup_fourierPartialSum {a b : ℝ} (hab : a ≤ b) (Φ : ℕ → ℝ → ℝ)
    (n : ℕ) (hΦ : ∀ k < n, IntervalIntegrable (Φ k) volume a b) (u : ℝ) :
    lebesgueFunction a b Φ n u =
      sSup ((fun f : C(Set.Icc a b, ℝ) ↦
        |fourierPartialSum a b Φ n (Function.extend Subtype.val f (fun _ ↦ 0)) u|) ''
          {f : C(Set.Icc a b, ℝ) | ‖f‖ ≤ 1}) := by
  let K : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range n, Φ k x * Φ k u
  have hK_int : IntervalIntegrable K volume a b := by
    have hsum : K = ∑ k ∈ Finset.range n, fun x ↦ Φ k x * Φ k u := by
      ext x; simp [K]
    rw [hsum]
    exact IntervalIntegrable.sum (Finset.range n) fun k hk ↦
      (hΦ k (Finset.mem_range.1 hk)).mul_const (Φ k u)
  have hK_on : IntegrableOn K (Set.Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hK_int
  let S := (fun f : C(Set.Icc a b, ℝ) ↦
    |fourierPartialSum a b Φ n (Function.extend Subtype.val f (fun _ ↦ 0)) u|) ''
      {f : C(Set.Icc a b, ℝ) | ‖f‖ ≤ 1}
  have hle_all : ∀ r ∈ S, r ≤ lebesgueFunction a b Φ n u := by
    rintro _ ⟨f, hf, rfl⟩
    let fExt : ℝ → ℝ := Function.extend Subtype.val f (fun _ ↦ 0)
    change |fourierPartialSum a b Φ n fExt u| ≤ lebesgueFunction a b Φ n u
    rw [fourierPartialSum_eq_integral hab Φ n hΦ f u, lebesgueFunction_def]
    have hmul_int : IntervalIntegrable (fun x ↦ K x * fExt x) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      refine (hK_on.bdd_mul (c := 1)
        ((continuousOn_extend_Icc f).aestronglyMeasurable measurableSet_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_)).congr
        (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
      have hfx : fExt x = f ⟨x, hx⟩ :=
        Subtype.val_injective.extend_apply f (fun _ ↦ 0) ⟨x, hx⟩
      change ‖fExt x‖ ≤ 1
      rw [hfx]
      exact (ContinuousMap.norm_coe_le_norm f ⟨x, hx⟩).trans hf
    have hnorm_le : |∫ x in a..b, K x * fExt x| ≤ ∫ x in a..b, |K x * fExt x| := by
      have h := intervalIntegral.norm_integral_le_integral_norm
        (f := fun x ↦ K x * fExt x) (μ := volume) hab
      simpa only [Real.norm_eq_abs] using h
    calc |∫ x in a..b, K x * fExt x|
        ≤ ∫ x in a..b, |K x * fExt x| := hnorm_le
      _ ≤ ∫ x in a..b, |K x| := by
          refine intervalIntegral.integral_mono_on hab hmul_int.abs hK_int.abs fun x hx ↦ ?_
          have hfx_eq : fExt x = f ⟨x, hx⟩ :=
            Subtype.val_injective.extend_apply f (fun _ ↦ 0) ⟨x, hx⟩
          have hfx : |fExt x| ≤ 1 := by
            rw [hfx_eq]
            exact (ContinuousMap.norm_coe_le_norm f ⟨x, hx⟩).trans hf
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) hfx
  have hS_ne : S.Nonempty := ⟨_, ⟨0, by simp, rfl⟩⟩
  have hS_bdd : BddAbove S := ⟨lebesgueFunction a b Φ n u, hle_all⟩
  refine le_antisymm ?_ (csSup_le hS_ne hle_all)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨f, hf, hlow⟩ := exists_continuous_norm_le_one_integral_abs_sub_le hab hK_on hε
  have hmem : |fourierPartialSum a b Φ n (Function.extend Subtype.val f (fun _ ↦ 0)) u| ∈ S :=
    ⟨f, hf, rfl⟩
  have hcs := le_csSup hS_bdd hmem
  rw [fourierPartialSum_eq_integral hab Φ n hΦ f u] at hcs
  rw [lebesgueFunction_def]
  linarith

/-! ### 2. Real 1-Periodic Walsh Functions and Walsh Lebesgue Constants -/

/-- The `k`-th real `1`-periodic base-`2` Walsh function `wal_k : ℝ → ℝ`, realized via
`QMC.walsh 2 k (Int.fract x)`. -/
noncomputable def walshFn (k : ℕ) (x : ℝ) : ℝ :=
  (QMC.walsh 2 k (Int.fract x)).re

/-- Definitional equality for `walshFn`. -/
theorem walshFn_def (k : ℕ) (x : ℝ) :
    walshFn k x = (QMC.walsh 2 k (Int.fract x)).re := by rfl

@[simp]
theorem walshFn_zero (x : ℝ) : walshFn 0 x = 1 := by
  simp [walshFn_def]

@[simp]
theorem walshFn_fract (k : ℕ) (x : ℝ) : walshFn k (Int.fract x) = walshFn k x := by
  simp [walshFn_def]

theorem walshFn_add_one (k : ℕ) (x : ℝ) : walshFn k (x + 1) = walshFn k x := by
  simp [walshFn_def, Int.fract_add_one]

theorem walshFn_add_intCast (k : ℕ) (x : ℝ) (m : ℤ) : walshFn k (x + m) = walshFn k x := by
  simp [walshFn_def, Int.fract_add_intCast]

theorem walshFn_periodic (k : ℕ) : Function.Periodic (walshFn k) 1 :=
  fun x ↦ walshFn_add_one k x

@[simp]
theorem walshFn_apply_zero (k : ℕ) : walshFn k 0 = 1 := by
  simp [walshFn_def, QMC.walsh_def, QMC.realDigit_zero]

theorem walshFn_eq_of_mem_Ico (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    walshFn k x = (QMC.walsh 2 k x).re := by
  rw [walshFn_def, Int.fract_eq_self.mpr hx]

/-- Exact binary-digit formula `wal_k(x) = (-1) ^ (∑ j < M, k_j * x_{j+1})` for `k < 2 ^ M`
and `x ∈ [0, 1)`. -/
theorem walshFn_eq_neg_one_pow_sum {k M : ℕ} (hk : k < 2 ^ M) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    walshFn k x =
      (-1 : ℝ) ^ (∑ j ∈ Finset.range M, QMC.digit 2 k j * QMC.realDigit 2 x j) := by
  rw [walshFn_eq_of_mem_Ico k hx,
    QMC.walsh_eq_pow_sum (by norm_num) (QMC.digitLen_le_of_lt_pow hk)]
  have hroot : QMC.walshRoot 2 = (-1 : ℂ) := by
    rw [QMC.walshRoot_def]
    have : 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  rw [hroot]
  norm_cast

theorem walshFn_eq_neg_one_or_one (k : ℕ) (x : ℝ) : walshFn k x = 1 ∨ walshFn k x = -1 := by
  have hx : Int.fract x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hk : k < 2 ^ QMC.digitLen 2 k := QMC.lt_pow_digitLen (by norm_num)
  rw [← walshFn_fract, walshFn_eq_neg_one_pow_sum hk hx]
  rcases neg_one_pow_eq_or ℝ (∑ j ∈ Finset.range (QMC.digitLen 2 k),
    QMC.digit 2 k j * QMC.realDigit 2 (Int.fract x) j) with h | h <;> simp [h]

@[simp]
theorem walshFn_mul_self (k : ℕ) (x : ℝ) : walshFn k x * walshFn k x = 1 := by
  rcases walshFn_eq_neg_one_or_one k x with h | h <;> simp [h]

@[simp]
theorem abs_walshFn (k : ℕ) (x : ℝ) : |walshFn k x| = 1 := by
  rcases walshFn_eq_neg_one_or_one k x with h | h <;> simp [h]

theorem qmcWalsh_two_real (k : ℕ) (x : ℝ) :
    QMC.walsh 2 k x = ((QMC.walsh 2 k x).re : ℂ) := by
  have hroot : QMC.walshRoot 2 = (-1 : ℂ) := by
    rw [QMC.walshRoot_def]
    have : 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  have hval : QMC.walsh 2 k x =
      (-1 : ℂ) ^ (∑ j ∈ Finset.range (QMC.digitLen 2 k),
        QMC.digit 2 k j * QMC.realDigit 2 x j) := by
    rw [QMC.walsh_eq_pow_sum (by norm_num) le_rfl, hroot]
  rw [hval]
  norm_cast

theorem intervalIntegrable_walshFn (k : ℕ) : IntervalIntegrable (walshFn k) volume 0 1 := by
  have heq : Set.EqOn (walshFn k) (fun x ↦ (QMC.walsh 2 k x).re) (Set.Ico (0 : ℝ) 1) :=
    fun x hx ↦ walshFn_eq_of_mem_Ico k hx
  have hw := QMC.intervalIntegrable_walsh (b := 2) (k := k) (by norm_num : 1 < 2)
  have hint : IntervalIntegrable (fun x ↦ (QMC.walsh 2 k x).re) volume 0 1 := by
    constructor
    · exact Complex.reCLM.integrable_comp hw.1
    · exact Complex.reCLM.integrable_comp hw.2
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one] at hint ⊢
  exact hint.congr_fun heq.symm measurableSet_Ico

/-- The Walsh Dirichlet kernel `D_n(x, u) = ∑_{k < n} wal_k(x) wal_k(u)`. -/
noncomputable def walshDirichletKernel (n : ℕ) (x u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, walshFn k x * walshFn k u

/-- Definitional equality for `walshDirichletKernel`. -/
theorem walshDirichletKernel_def (n : ℕ) (x u : ℝ) :
    walshDirichletKernel n x u = ∑ k ∈ Finset.range n, walshFn k x * walshFn k u := by rfl

@[simp]
theorem walshDirichletKernel_zero (x u : ℝ) : walshDirichletKernel 0 x u = 0 := by
  simp [walshDirichletKernel_def]

theorem walshDirichletKernel_comm (n : ℕ) (x u : ℝ) :
    walshDirichletKernel n x u = walshDirichletKernel n u x := by
  simp only [walshDirichletKernel_def]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- The `n`-th Walsh Lebesgue function `L_n(x) = ∫_0^1 |D_n(x, u)| du`. -/
noncomputable def walshLebesgueFunction (n : ℕ) (x : ℝ) : ℝ :=
  lebesgueFunction 0 1 walshFn n x

/-- Definitional equality for `walshLebesgueFunction`. -/
theorem walshLebesgueFunction_def (n : ℕ) (x : ℝ) :
    walshLebesgueFunction n x = ∫ u in (0 : ℝ)..1, |walshDirichletKernel n x u| := by
  rw [walshLebesgueFunction, lebesgueFunction_def]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [walshDirichletKernel_comm, walshDirichletKernel_def]

/-- The `n`-th Walsh Lebesgue constant `L_n = L_n(0) = ∫_0^1 |∑_{k < n} wal_k(u)| du`. -/
noncomputable def walshLebesgueConst (n : ℕ) : ℝ :=
  walshLebesgueFunction n 0

/-- Definitional equality for `walshLebesgueConst`. -/
theorem walshLebesgueConst_def (n : ℕ) :
    walshLebesgueConst n = walshLebesgueFunction n 0 := by rfl

@[simp]
theorem walshLebesgueFunction_zero (x : ℝ) : walshLebesgueFunction 0 x = 0 := by
  simp [walshLebesgueFunction]

@[simp]
theorem walshLebesgueConst_zero : walshLebesgueConst 0 = 0 := by
  simp [walshLebesgueConst_def]

theorem walshLebesgueConst_eq_integral_sum (n : ℕ) :
    walshLebesgueConst n = ∫ u in (0 : ℝ)..1, |∑ k ∈ Finset.range n, walshFn k u| := by
  rw [walshLebesgueConst_def, walshLebesgueFunction_def]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [walshDirichletKernel_def]
  simp only [walshFn_apply_zero, one_mul]

end Papers.arxiv_2412_03164
