module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Absolutely Continuous
   Representing Measures of Moment Sequences with an Emphasis on the Regularity of the
   Densities", arXiv:2411.03145v1, https://arxiv.org/abs/2411.03145. Original paper copyright (c)
   2024 Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2411_03145.CompactUnitCube
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Multivariate Mixed Distributional Derivatives and Corollary 3.5 on `[0, 1]^n`

This module formalizes Corollary 3.5 (`\label{cor:absContMultiDim}`, lines 623–658) of Philipp J.
di Dio, *"Absolutely Continuous Representing Measures of Moment Sequences with an Emphasis on the
Regularity of the Densities"* (`arXiv:2411.03145v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_03145.mixedFirstPartials`,
  `Papers.arxiv_2411_03145.HasUnitCubeMixedDistDeriv`,
  `Papers.arxiv_2411_03145.unitCubeCDF`,
  `Papers.arxiv_2411_03145.absCont_unitCube_iff`,
  `Papers.arxiv_2411_03145.absCont_unitCube_nonneg`.

## Source correspondence

* Corollary 3.5 (`\label{cor:absContMultiDim}`, lines 623–658):
  `Papers.arxiv_2411_03145.mixedFirstPartials`,
  `Papers.arxiv_2411_03145.HasUnitCubeMixedDistDeriv`,
  `Papers.arxiv_2411_03145.unitCubeCDF`,
  `Papers.arxiv_2411_03145.absCont_unitCube_iff`,
  `Papers.arxiv_2411_03145.absCont_unitCube_nonneg`.

## Formalization notes

None (see `Papers.arxiv_2411_03145.CompactUnitCube` for the Theorem 3.2 and Example 3.4
formalization notes).
-/

public section
noncomputable section

namespace Papers.arxiv_2411_03145

open MeasureTheory Filter Function Metric Set Topology
open scoped NNReal ContDiff Polynomial

/-! ### Multivariate Mixed Distributional Derivatives and Corollary 3.5 -/

section MultivariateAbsCont

private lemma apply_Iic_eq_posPart_sub_negPart_mv {K : Type*} [TopologicalSpace K] [PartialOrder K]
    [ClosedIicTopology K] [MeasurableSpace K] [BorelSpace K] (μ : RadonSignedMeasure K) (x : K) :
    μ (Set.Iic x) = μ.toSignedMeasure.toJordanDecomposition.posPart.real (Set.Iic x) -
      μ.toSignedMeasure.toJordanDecomposition.negPart.real (Set.Iic x) := by
  rw [← RadonSignedMeasure.coe_toSignedMeasure]
  exact μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real measurableSet_Iic

private lemma continuous_cubeMonomial_mv {n : ℕ} (α : Fin n → ℕ) :
    Continuous (fun x : Fin n → unitInterval ↦ ∏ j : Fin n, (x j : ℝ) ^ α j) := by
  let p : MvPolynomial (Fin n) ℝ := ∏ j : Fin n, MvPolynomial.X j ^ α j
  have hfn : (⇑(mvPolyToCubeCont p)) = fun x : Fin n → unitInterval ↦ ∏ j, (x j : ℝ) ^ α j := by
    funext x; simp [p, mvPolyToCubeCont_apply]
  exact hfn ▸ (mvPolyToCubeCont p).continuous

private lemma exists_bound_mvBernsteinL1Sum_of_radon' {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    {μ : RadonSignedMeasure (Fin n → unitInterval)}
    (hμ : ∀ α : Fin n → ℕ, s α = ∫ᵛ x : Fin n → unitInterval, (∏ j : Fin n, (x j : ℝ) ^ α j)
      ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin n → ℕ, mvBernsteinL1Sum s d < C := by
  have hint (τ : SignedMeasure (Fin n → unitInterval)) (α : Fin n → ℕ) :
      τ.Integrable (fun x : Fin n → unitInterval ↦ ∏ j : Fin n, (x j : ℝ) ^ α j) :=
    (continuous_cubeMonomial_mv α).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact (signed_hausdorff_mv_radonSignedMeasure s).mp
    ⟨μ, hμ, fun τ hτ ↦ eq_of_forall_integral_monomial_radonSignedMeasure fun α ↦ by
      rw [← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
            τ.toSignedMeasure (hint _ α),
        ← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
            μ.toSignedMeasure (hint _ α), ← hτ α, ← hμ α]⟩

private lemma measureReal_Iic_eq_integral_mv {K : Type*} [TopologicalSpace K] [PartialOrder K]
    [ClosedIicTopology K] [MeasurableSpace K] [BorelSpace K] (ρ : Measure K)
    (x : K) : ρ.real (Set.Iic x) = ∫ y : K, (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) y ∂ρ := by
  rw [integral_indicator measurableSet_Iic, integral_const, measureReal_restrict_apply_univ,
    smul_eq_mul, mul_one]

private lemma stronglyMeasurable_measureReal_Iic_mv {K : Type*} [TopologicalSpace K]
    [SecondCountableTopology K] [PartialOrder K] [ClosedIicTopology K] [MeasurableSpace K]
    [BorelSpace K] (ρ : Measure K) [IsFiniteMeasure ρ]
    (hclosed : IsClosed {p : K × K | p.2 ≤ p.1}) :
    StronglyMeasurable (fun x : K ↦ ρ.real (Set.Iic x)) := by
  let g : K → K → ℝ := fun x y ↦ {p : K × K | p.2 ≤ p.1}.indicator (fun _ ↦ (1 : ℝ)) (x, y)
  have hg : StronglyMeasurable (Function.uncurry g) :=
    (measurable_const.indicator hclosed.measurableSet).stronglyMeasurable
  have heq : (fun x : K ↦ ρ.real (Set.Iic x)) = fun x : K ↦ ∫ y : K, g x y ∂ρ := by
    ext x; rw [measureReal_Iic_eq_integral_mv]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp [g]; by_cases h : y ≤ x <;> simp [h])
  rw [heq]; exact hg.integral_prod_right

private lemma continuousAt_cdf_of_null_mv {K : Type*} [MetricSpace K] [PartialOrder K]
    [ClosedIicTopology K] [MeasurableSpace K] [BorelSpace K] (μ : RadonSignedMeasure K) {x : K}
    {H : Set K} (hH : μ.toSignedMeasure.totalVariation H = 0)
    (hmem : ∀ z ∉ H, z ≤ x → ∀ᶠ w in 𝓝 x, z ≤ w)
    (hnot : ∀ z ∉ H, ¬ z ≤ x → ∀ᶠ w in 𝓝 x, ¬ z ≤ w) :
    ContinuousAt (fun y : K ↦ μ (Set.Iic y)) x := by
  have hpart (ρ : Measure K) [IsFiniteMeasure ρ] (hρ : ρ H = 0) :
      ContinuousAt (fun y : K ↦ ρ.real (Set.Iic y)) x := by
    simp_rw [ContinuousAt, measureReal_Iic_eq_integral_mv]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (.of_forall fun _ ↦ (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable)
      (.of_forall fun y ↦ .of_forall fun z ↦ by by_cases hz : z ∈ Set.Iic y <;> simp [hz])
      (integrable_const 1) ?_
    filter_upwards [compl_mem_ae_iff.mpr hρ] with z hz
    by_cases hzx : z ≤ x
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hmem z hz hzx] with w hw
      rw [Set.indicator_of_mem hzx, Set.indicator_of_mem hw]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hnot z hz hzx] with w hw
      rw [Set.indicator_of_notMem hzx, Set.indicator_of_notMem hw]
  have hp0 : μ.toSignedMeasure.toJordanDecomposition.posPart H = 0 :=
    nonpos_iff_eq_zero.mp ((le_add_right le_rfl : _ ≤ _).trans_eq hH)
  have hn0 : μ.toSignedMeasure.toJordanDecomposition.negPart H = 0 :=
    nonpos_iff_eq_zero.mp ((le_add_left le_rfl : _ ≤ _).trans_eq hH)
  rw [funext (apply_Iic_eq_posPart_sub_negPart_mv μ)]
  exact (hpart _ hp0).sub (hpart _ hn0)

private lemma integral_cdf_mul_of_setIntegral_Ici_mv {K : Type*} [MetricSpace K] [CompactSpace K]
    [PartialOrder K] [ClosedIicTopology K] [ClosedIciTopology K] [MeasureSpace K] [BorelSpace K]
    [IsFiniteMeasure (volume : Measure K)] (hcl : IsClosed {p : K × K | p.2 ≤ p.1})
    (μ : RadonSignedMeasure K) {Dφ Rφ : K → ℝ} (hDφ : Continuous Dφ) (hRφ : Continuous Rφ)
    (hIci : ∀ y : K, (∫ x in Set.Ici y, Dφ x ∂(volume : Measure K)) = Rφ y) :
    (∫ x : K, μ (Set.Iic x) * Dφ x ∂(volume : Measure K)) =
      ∫ᵛ y : K, Rφ y ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by
  classical
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hDφ.continuousOn
  by_cases hne : Nonempty K
  · obtain ⟨x₀⟩ := hne
    have hM0 : 0 ≤ M := (norm_nonneg (Dφ x₀)).trans (hM x₀ (Set.mem_univ x₀))
    have hRφ_int (ρ : Measure K) [IsFiniteMeasure ρ] : Integrable Rφ ρ :=
      hRφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpart (ρ : Measure K) [IsFiniteMeasure ρ] :
        (∫ x : K, ρ.real (Set.Iic x) * Dφ x ∂(volume : Measure K)) = ∫ y : K, Rφ y ∂ρ := by
      let G : K × K → ℝ := {p : K × K | p.2 ≤ p.1}.indicator (fun p ↦ Dφ p.1)
      have hG_meas : Measurable G :=
        (hDφ.measurable.comp measurable_fst).indicator hcl.measurableSet
      have hG_int : Integrable G ((volume : Measure K).prod ρ) :=
        Integrable.of_bound hG_meas.aestronglyMeasurable M (.of_forall fun p ↦
          (norm_indicator_le_norm_self _ p).trans (hM p.1 (Set.mem_univ _)))
      have hlhs : (∫ x : K, ρ.real (Set.Iic x) * Dφ x ∂(volume : Measure K)) =
          ∫ x : K, ∫ y : K, G (x, y) ∂ρ ∂(volume : Measure K) :=
        integral_congr_ae (.of_forall fun x ↦ by
          change ρ.real (Set.Iic x) * Dφ x = ∫ y : K, G (x, y) ∂ρ
          rw [measureReal_Iic_eq_integral_mv, ← integral_mul_const]
          exact integral_congr_ae (.of_forall fun y ↦ by
            dsimp [G]; by_cases h : y ≤ x <;> simp [h]))
      rw [hlhs, ← integral_prod G hG_int, integral_prod_symm G hG_int]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      change (∫ x : K, G (x, y) ∂(volume : Measure K)) = Rφ y
      have hind : (fun x : K ↦ G (x, y)) = (Set.Ici y).indicator Dφ := by
        ext x; dsimp [G]; by_cases hyx : y ≤ x <;> simp [hyx]
      rw [hind, integral_indicator measurableSet_Ici, hIci y]
    have hfn (x : K) : μ (Set.Iic x) * Dφ x =
        μ.toSignedMeasure.toJordanDecomposition.posPart.real (Set.Iic x) * Dφ x -
          μ.toSignedMeasure.toJordanDecomposition.negPart.real (Set.Iic x) * Dφ x := by
      rw [← sub_mul, apply_Iic_eq_posPart_sub_negPart_mv]
    have hint_part (ρ : Measure K) [IsFiniteMeasure ρ] :
        Integrable (fun x : K ↦ ρ.real (Set.Iic x) * Dφ x) (volume : Measure K) :=
      Integrable.of_bound
        ((stronglyMeasurable_measureReal_Iic_mv ρ hcl).measurable.mul
          hDφ.measurable).aestronglyMeasurable
        (ρ.real Set.univ * M) (.of_forall fun x ↦ by
          rw [norm_mul, Real.norm_eq_abs (ρ.real _), abs_of_nonneg measureReal_nonneg]
          exact mul_le_mul (measureReal_mono (Set.subset_univ _)) (hM x (Set.mem_univ _))
            (norm_nonneg _) measureReal_nonneg)
    simp_rw [hfn]
    rw [integral_sub (hint_part _) (hint_part _), hpart _, hpart _,
      VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ.toSignedMeasure
        (hRφ_int _)]
  · have : IsEmpty K := not_nonempty_iff.mp hne
    rw [MeasureTheory.integral_of_isEmpty, MeasureTheory.VectorMeasure.integral_of_isEmpty]

private lemma setIntegral_Ici_deriv_unitInterval_mv {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (y : unitInterval) :
    (∫ x in Set.Ici y, deriv φ (x : ℝ) ∂(volume : Measure unitInterval)) = φ 1 - φ (y : ℝ) := by
  have hpre : (Subtype.val : unitInterval → ℝ) ⁻¹' Set.Icc (y : ℝ) 1 = Set.Ici y := by
    rw [← Set.image_subtype_val_Icc_Ici y, Set.preimage_image_eq _ Subtype.val_injective]
  calc (∫ x in Set.Ici y, deriv φ (x : ℝ) ∂(volume : Measure unitInterval))
      = ∫ x in (Subtype.val : unitInterval → ℝ) ⁻¹' Set.Icc (y : ℝ) 1,
          deriv φ (x : ℝ) ∂(volume : Measure unitInterval) := by rw [hpre]
    _ = ∫ t in Set.Icc (y : ℝ) 1, deriv φ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
          rw [← unitInterval.measurePreserving_coe.setIntegral_preimage_emb
            unitInterval.measurableEmbedding_coe (fun t ↦ deriv φ t) (Set.Icc (y : ℝ) 1)]
    _ = ∫ t in (y : ℝ)..1, deriv φ t := by
          rw [Measure.restrict_restrict measurableSet_Icc,
            Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc y.2.1 le_rfl),
            intervalIntegral.integral_of_le y.2.2, MeasureTheory.integral_Icc_eq_integral_Ioc]
    _ = φ 1 - φ (y : ℝ) := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ (hφ.differentiable (by simp) t).hasDerivAt)
          ((hφ.continuous_deriv (by simp)).intervalIntegrable (y : ℝ) 1)

/-- First-order coordinatewise mixed partial derivative `∂_0 … ∂_{n-1} φ` on `Fin n → ℝ`. -/
def mixedFirstPartials : {n : ℕ} → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | 0, φ, x => φ x
  | _ + 1, φ, x =>
      deriv (fun t : ℝ ↦ mixedFirstPartials (fun z ↦ φ (Fin.cons t z)) (Fin.tail x)) (x 0)

/-- Definitional base case `n = 0` of `Papers.arxiv_2411_03145.mixedFirstPartials`. -/
@[simp, grind =]
theorem mixedFirstPartials_zero_dim (φ : (Fin 0 → ℝ) → ℝ) (x : Fin 0 → ℝ) :
    mixedFirstPartials φ x = φ x := by rfl

/-- Recursive unfolding of `Papers.arxiv_2411_03145.mixedFirstPartials` on `Fin (n + 1) → ℝ`. -/
theorem mixedFirstPartials_succ_dim {n : ℕ} (φ : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) :
    mixedFirstPartials φ x =
      deriv (fun t : ℝ ↦ mixedFirstPartials (fun z ↦ φ (Fin.cons t z)) (Fin.tail x)) (x 0) := by
  rfl

/-- Scalar homogeneity of `mixedFirstPartials` in the target function. -/
theorem mixedFirstPartials_const_mul {n : ℕ} (c : ℝ) (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    mixedFirstPartials (fun y ↦ c * φ y) x = c * mixedFirstPartials φ x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mixedFirstPartials_succ_dim, mixedFirstPartials_succ_dim]
    have hfn : (fun t : ℝ ↦ mixedFirstPartials (fun z ↦ c * φ (Fin.cons t z)) (Fin.tail x)) =
        fun t : ℝ ↦ c * mixedFirstPartials (fun z ↦ φ (Fin.cons t z)) (Fin.tail x) :=
      funext fun t ↦ ih (fun z ↦ φ (Fin.cons t z)) (Fin.tail x)
    rw [hfn]; simp_rw [mul_comm c]; exact deriv_mul_const_field c

/-- Separable product rule `∂_0 … ∂_{n-1} (∏ j, g_j(x_j)) = ∏ j, g_j'(x_j)`. -/
theorem mixedFirstPartials_prod {n : ℕ} (g : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    mixedFirstPartials (fun y : Fin n → ℝ ↦ ∏ j : Fin n, g j (y j)) x =
      ∏ j : Fin n, deriv (g j) (x j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mixedFirstPartials_succ_dim, Fin.prod_univ_succ]
    have hinner (t : ℝ) :
        mixedFirstPartials
          (fun z : Fin n → ℝ ↦
            ∏ j : Fin (n + 1), g j (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) t z j))
          (Fin.tail x) = g 0 t * ∏ j : Fin n, deriv (g j.succ) (x j.succ) := by
      have hp : (fun z : Fin n → ℝ ↦
            ∏ j : Fin (n + 1), g j (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) t z j)) =
          fun z : Fin n → ℝ ↦ g 0 t * ∏ j : Fin n, g j.succ (z j) := by
        ext z; rw [Fin.prod_univ_succ]; simp
      rw [hp, mixedFirstPartials_const_mul, ih (fun j ↦ g j.succ) (Fin.tail x)]; rfl
    simp_rw [hinner]; exact deriv_mul_const_field _

private lemma contDiff_deriv_snd {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {G : Q × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun p : Q × ℝ ↦ deriv (fun t ↦ G (p.1, t)) p.2) := by
  let G' : Q × ℝ → ℝ := fun p ↦ fderiv ℝ G p ((0 : Q), (1 : ℝ))
  have hG' : ContDiff ℝ ∞ G' :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : Q), (1 : ℝ))).contDiff.comp (hG.fderiv_right (by simp))
  have heq : (fun p : Q × ℝ ↦ deriv (fun t ↦ G (p.1, t)) p.2) = G' := funext fun ⟨q, t⟩ ↦
    ((hG.differentiable (by simp) (q, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t q).prodMk (hasDerivAt_id t))).deriv
  exact heq ▸ hG'

private lemma contDiff_mixedFirstPartials_param {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {n : ℕ} {Φ : P → (Fin n → ℝ) → ℝ}
    (hΦ : ContDiff ℝ ∞ (fun q : P × (Fin n → ℝ) ↦ Φ q.1 q.2)) :
    ContDiff ℝ ∞ (fun q : P × (Fin n → ℝ) ↦ mixedFirstPartials (Φ q.1) q.2) := by
  induction n generalizing P with
  | zero => exact hΦ
  | succ n ih =>
    let Ψ : (P × ℝ) → (Fin n → ℝ) → ℝ := fun pt z ↦ Φ pt.1 (Fin.cons pt.2 z)
    have hcons : ContDiff ℝ ∞ (fun r : (P × ℝ) × (Fin n → ℝ) ↦
        (r.1.1, Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) r.1.2 r.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk (contDiff_pi.mpr fun i ↦
        Fin.cases (motive := fun i ↦ ContDiff ℝ ∞ fun r : (P × ℝ) × (Fin n → ℝ) ↦
            Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) r.1.2 r.2 i)
          (contDiff_snd.comp contDiff_fst)
          (fun j : Fin n ↦ (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp contDiff_snd) i)
    have hH : ContDiff ℝ ∞ (fun pzt : (P × (Fin n → ℝ)) × ℝ ↦
        mixedFirstPartials (Ψ (pzt.1.1, pzt.2)) pzt.1.2) :=
      (ih (Φ := Ψ) (hΦ.comp hcons)).comp
        (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
          (contDiff_snd.comp contDiff_fst))
    have htail : ContDiff ℝ ∞ (fun q : P × (Fin (n + 1) → ℝ) ↦ ((q.1, Fin.tail q.2), q.2 0)) :=
      (contDiff_fst.prodMk (contDiff_pi.mpr fun j : Fin n ↦
        (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) j.succ).comp contDiff_snd)).prodMk
        ((contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) 0).comp contDiff_snd)
    exact (contDiff_deriv_snd hH).comp htail

/-- Smoothness preservation: `mixedFirstPartials φ` is `C^∞` whenever `φ` is `C^∞`. -/
theorem contDiff_mixedFirstPartials {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (mixedFirstPartials φ) :=
  (contDiff_mixedFirstPartials_param (P := ℝ) (Φ := fun _ ↦ φ)
    (hφ.comp contDiff_snd)).comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

/-- Zero-extended distributional mixed derivative `∂_0 … ∂_{n-1} f = μ` on
`Fin n → unitInterval`. -/
def HasUnitCubeMixedDistDeriv {n : ℕ} (f : (Fin n → unitInterval) → ℝ)
    (μ : RadonSignedMeasure (Fin n → unitInterval)) : Prop :=
  Integrable f volume ∧ ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ →
    (-1 : ℝ) ^ n * ∫ x : Fin n → unitInterval,
        f x * mixedFirstPartials φ (fun j ↦ (x j : ℝ)) =
      ∫ᵛ x : Fin n → unitInterval, φ (fun j ↦ (x j : ℝ))
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]

/-- Definitional unfolding of `Papers.arxiv_2411_03145.HasUnitCubeMixedDistDeriv`. -/
theorem hasUnitCubeMixedDistDeriv_def {n : ℕ} (f : (Fin n → unitInterval) → ℝ)
    (μ : RadonSignedMeasure (Fin n → unitInterval)) :
    HasUnitCubeMixedDistDeriv f μ = (Integrable f volume ∧
      ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ →
        (-1 : ℝ) ^ n * ∫ x : Fin n → unitInterval,
            f x * mixedFirstPartials φ (fun j ↦ (x j : ℝ)) =
          ∫ᵛ x : Fin n → unitInterval, φ (fun j ↦ (x j : ℝ))
            ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) := by rfl

@[simp, grind =]
theorem hasUnitCubeMixedDistDeriv_iff {n : ℕ} {f : (Fin n → unitInterval) → ℝ}
    {μ : RadonSignedMeasure (Fin n → unitInterval)} :
    HasUnitCubeMixedDistDeriv f μ ↔ Integrable f volume ∧
      ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ →
        (-1 : ℝ) ^ n * ∫ x : Fin n → unitInterval,
            f x * mixedFirstPartials φ (fun j ↦ (x j : ℝ)) =
          ∫ᵛ x : Fin n → unitInterval, φ (fun j ↦ (x j : ℝ))
            ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by rfl

/-- Multivariate cumulative distribution function `F_μ(x) := μ([0, x_0] × … × [0, x_{n-1}])`. -/
def unitCubeCDF {n : ℕ} (μ : RadonSignedMeasure (Fin n → unitInterval))
    (x : Fin n → unitInterval) : ℝ :=
  μ (Set.Iic x)

/-- Definitional unfolding of `Papers.arxiv_2411_03145.unitCubeCDF`. -/
theorem unitCubeCDF_def {n : ℕ} (μ : RadonSignedMeasure (Fin n → unitInterval)) :
    unitCubeCDF μ = fun x : Fin n → unitInterval ↦ μ (Set.Iic x) := by rfl

@[simp, grind =]
theorem unitCubeCDF_apply {n : ℕ} (μ : RadonSignedMeasure (Fin n → unitInterval))
    (x : Fin n → unitInterval) :
    unitCubeCDF μ x = μ (Set.Iic x) := by rfl

/-- Uniform bound `|unitCubeCDF μ x| ≤ ‖μ‖` on `Fin n → unitInterval`. -/
theorem abs_unitCubeCDF_le_norm {n : ℕ} (μ : RadonSignedMeasure (Fin n → unitInterval))
    (x : Fin n → unitInterval) :
    |unitCubeCDF μ x| ≤ ‖μ‖ :=
  μ.abs_apply_le_norm (Set.Iic x)

private lemma isClosed_cubeLe (n : ℕ) :
    IsClosed {p : (Fin n → unitInterval) × (Fin n → unitInterval) | p.2 ≤ p.1} := by
  simp_rw [Pi.le_def, Set.ofPred_forall]
  exact isClosed_iInter fun j ↦ isClosed_le
    ((continuous_apply j).comp continuous_snd) ((continuous_apply j).comp continuous_fst)

private lemma continuous_cubeVal (n : ℕ) :
    Continuous (fun x : Fin n → unitInterval ↦ fun j : Fin n ↦ (x j : ℝ)) :=
  continuous_pi fun j ↦
    continuous_subtype_val.comp (continuous_apply (A := fun _ : Fin n ↦ unitInterval) j)

/-- `unitCubeCDF μ` is Borel measurable on `Fin n → unitInterval`. -/
theorem measurable_unitCubeCDF {n : ℕ} (μ : RadonSignedMeasure (Fin n → unitInterval)) :
    Measurable (unitCubeCDF μ) := by
  rw [unitCubeCDF_def, funext (apply_Iic_eq_posPart_sub_negPart_mv μ)]
  exact ((stronglyMeasurable_measureReal_Iic_mv _ (isClosed_cubeLe n)).sub
    (stronglyMeasurable_measureReal_Iic_mv _ (isClosed_cubeLe n))).measurable

/-- `unitCubeCDF μ` is Bochner integrable with respect to `volume` on `Fin n → unitInterval`. -/
theorem integrable_unitCubeCDF {n : ℕ} (μ : RadonSignedMeasure (Fin n → unitInterval)) :
    Integrable (unitCubeCDF μ) volume :=
  Integrable.of_bound (measurable_unitCubeCDF μ).aestronglyMeasurable ‖μ‖
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_unitCubeCDF_le_norm μ x)

/-- `unitCubeCDF μ` is `volume`-almost everywhere continuous on `Fin n → unitInterval`. -/
theorem ae_continuousAt_unitCubeCDF {n : ℕ} (μ : RadonSignedMeasure (Fin n → unitInterval)) :
    ∀ᵐ x : Fin n → unitInterval ∂volume, ContinuousAt (unitCubeCDF μ) x := by
  let tv : Measure (Fin n → unitInterval) := μ.toSignedMeasure.totalVariation
  let B : Set (Fin n → unitInterval) :=
    ⋃ j : Fin n, (Function.eval j) ⁻¹'
      (Measure.map (fun y : Fin n → unitInterval ↦ y j) tv).positiveSingletons
  have hB_null : (volume : Measure (Fin n → unitInterval)) B = 0 := by
    refine measure_iUnion_null fun j ↦ ?_
    let tv_j := Measure.map (fun y : Fin n → unitInterval ↦ y j) tv
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ (volume : Measure unitInterval)) j
    change (Measure.pi fun _ : Fin n ↦ (volume : Measure unitInterval))
      (Function.eval j ⁻¹' tv_j.positiveSingletons) = 0
    rw [hmp.measure_preimage tv_j.measurableSet_positiveSingletons.nullMeasurableSet]
    exact tv_j.countable_positiveSingletons.measure_zero _
  filter_upwards [compl_mem_ae_iff.mpr hB_null] with x hx
  have hcoord0 (j : Fin n) : tv {y : Fin n → unitInterval | y j = x j} = 0 := by
    have hnot : x j ∉ (Measure.map (fun y : Fin n → unitInterval ↦ y j) tv).positiveSingletons :=
      fun hmem ↦ hx (Set.mem_iUnion.mpr ⟨j, hmem⟩)
    have h0 := not_not.mp ((Measure.mem_positiveSingletons_iff _ (x j)).not.mp hnot)
    rwa [Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton (x j))] at h0
  rw [unitCubeCDF_def]
  refine continuousAt_cdf_of_null_mv μ (measure_iUnion_null hcoord0)
    (fun z hz hzx ↦ ?_) (fun z _ hzx ↦ ?_)
  · have hlt (j : Fin n) : z j < x j :=
      lt_of_le_of_ne (hzx j) fun heq ↦ hz (Set.mem_iUnion.mpr ⟨j, heq⟩)
    have hopen : IsOpen {w : Fin n → unitInterval | ∀ j : Fin n, z j < w j} := by
      simp_rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (continuous_apply j)
    filter_upwards [hopen.mem_nhds hlt] with w hw j using (hw j).le
  · simp only [Pi.le_def, not_forall, not_le] at hzx
    obtain ⟨j₀, hj₀⟩ := hzx
    filter_upwards [(isOpen_Iio.preimage (continuous_apply j₀)).mem_nhds hj₀] with w hw hzw
      using (hw : w j₀ < z j₀).not_ge (hzw j₀)

private lemma setIntegral_Ici_mixedFirstPartials :
    ∀ {n : ℕ} {φ : (Fin n → ℝ) → ℝ}, ContDiff ℝ ∞ φ → ∀ y : Fin n → unitInterval,
      (∫ x in Set.Ici y, mixedFirstPartials φ (fun j ↦ (x j : ℝ))
        ∂(volume : Measure (Fin n → unitInterval))) =
        ∑ b : Fin n → Bool, (∏ j : Fin n, if b j then (1 : ℝ) else -1) *
          φ (fun j ↦ if b j then 1 else (y j : ℝ))
  | 0, φ, _, y => by
    have hIci : Set.Ici y = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      rw [Subsingleton.elim x y]; exact Set.mem_Ici.mpr le_rfl
    have hconst : (fun x : Fin 0 → unitInterval ↦ mixedFirstPartials φ (fun j ↦ (x j : ℝ))) =
        fun _ ↦ φ Fin.elim0 := funext fun x ↦ by
      rw [mixedFirstPartials_zero_dim]; exact congrArg φ (Subsingleton.elim _ _)
    rw [hIci, Measure.restrict_univ, hconst, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun _ _ ↦ Subsingleton.elim _ _⟩
    rw [huniv, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact congrArg φ (Subsingleton.elim _ _)
  | n + 1, φ, hφ, y => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ unitInterval) 0).symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ unitInterval) 0).symm
    have he_apply (p : unitInterval × (Fin n → unitInterval)) : e p = Fin.cons p.1 p.2 := by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e]
    have he_cont : Continuous e := by
      rw [show (⇑e) = fun p : unitInterval × (Fin n → unitInterval) ↦ Fin.cons p.1 p.2 from
        funext he_apply]
      exact continuous_pi fun i ↦ Fin.cases
        (motive := fun i ↦ Continuous fun p : unitInterval × (Fin n → unitInterval) ↦
          Fin.cons (α := fun _ : Fin (n + 1) ↦ unitInterval) p.1 p.2 i)
        continuous_fst (fun j : Fin n ↦
          (continuous_apply (A := fun _ : Fin n ↦ unitInterval) j).comp continuous_snd) i
    have hpre : e ⁻¹' Set.Ici y = Set.Ici (y 0) ×ˢ Set.Ici (Fin.tail y) := by
      ext ⟨t, z⟩; simp [he_apply, Pi.le_def, Fin.forall_fin_succ, Fin.tail]
    let g_cube : (Fin (n + 1) → unitInterval) → ℝ :=
      fun x ↦ mixedFirstPartials φ (fun j ↦ (x j : ℝ))
    have hcont_g : Continuous g_cube :=
      (contDiff_mixedFirstPartials hφ).continuous.comp (continuous_cubeVal (n + 1))
    have hint_swap : IntegrableOn (fun q : (Fin n → unitInterval) × unitInterval ↦
        g_cube (e q.swap)) (Set.Ici (Fin.tail y) ×ˢ Set.Ici (y 0)) (volume.prod volume) :=
      ((hcont_g.comp (he_cont.comp continuous_swap)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
    have hstep1 : (∫ x in Set.Ici y, g_cube x ∂volume) =
        ∫ z in Set.Ici (Fin.tail y), ∫ t in Set.Ici (y 0),
          g_cube (Fin.cons t z) ∂volume ∂volume := by
      rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding g_cube (Set.Ici y), hpre,
        ← setIntegral_prod_swap (Set.Ici (y 0)) (Set.Ici (Fin.tail y)) (fun p ↦ g_cube (e p)),
        setIntegral_prod _ hint_swap]
      refine setIntegral_congr_fun measurableSet_Ici fun z _ ↦
        setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
      dsimp only [Prod.swap]; rw [he_apply]
    have hinner (z : Fin n → unitInterval) :
        (∫ t in Set.Ici (y 0), g_cube (Fin.cons t z) ∂volume) =
          mixedFirstPartials (fun w ↦ φ (Fin.cons 1 w)) (fun j ↦ (z j : ℝ)) -
            mixedFirstPartials (fun w ↦ φ (Fin.cons (y 0 : ℝ) w)) (fun j ↦ (z j : ℝ)) := by
      let ψ : ℝ → ℝ := fun s ↦
        mixedFirstPartials (fun w : Fin n → ℝ ↦ φ (Fin.cons s w)) (fun j ↦ (z j : ℝ))
      have hψ_smooth : ContDiff ℝ ∞ ψ :=
        (contDiff_mixedFirstPartials_param (P := ℝ)
          (Φ := fun s w ↦ φ (Fin.cons s w)) (hφ.comp (contDiff_pi.mpr fun i ↦
            Fin.cases (motive := fun i ↦ ContDiff ℝ ∞ fun p : ℝ × (Fin n → ℝ) ↦
                Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) p.1 p.2 i)
              contDiff_fst
              (fun j : Fin n ↦
                (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp contDiff_snd) i))).comp
          (contDiff_id.prodMk (contDiff_const (c := fun j : Fin n ↦ (z j : ℝ))))
      have hfg (t : unitInterval) : g_cube (Fin.cons t z) = deriv ψ (t : ℝ) := by
        dsimp [g_cube, ψ]; rw [mixedFirstPartials_succ_dim]
        have htail_eq : Fin.tail (fun j : Fin (n + 1) ↦
            ((Fin.cons (α := fun _ : Fin (n + 1) ↦ unitInterval) t z j : unitInterval) : ℝ)) =
            fun j : Fin n ↦ (z j : ℝ) := by ext j; simp [Fin.tail]
        have hhead_eq :
            ((Fin.cons (α := fun _ : Fin (n + 1) ↦ unitInterval) t z 0 : unitInterval) : ℝ) =
            (t : ℝ) := rfl
        rw [htail_eq, hhead_eq]
      simp_rw [hfg]; exact setIntegral_Ici_deriv_unitInterval_mv hψ_smooth (y 0)
    have hcons_c (c₀ : ℝ) : ContDiff ℝ ∞ (fun w : Fin n → ℝ ↦ φ (Fin.cons c₀ w)) :=
      hφ.comp (contDiff_pi.mpr fun i ↦ Fin.cases
        (motive := fun i ↦ ContDiff ℝ ∞ fun w : Fin n → ℝ ↦
          Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) c₀ w i)
        contDiff_const (fun j : Fin n ↦ contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j) i)
    have hint_c (c₀ : ℝ) : IntegrableOn (fun z : Fin n → unitInterval ↦
        mixedFirstPartials (fun w ↦ φ (Fin.cons c₀ w)) (fun j ↦ (z j : ℝ)))
        (Set.Ici (Fin.tail y)) volume :=
      (((contDiff_mixedFirstPartials (hcons_c c₀)).continuous.comp (continuous_cubeVal n))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
    rw [show (∫ x in Set.Ici y, mixedFirstPartials φ (fun j ↦ (x j : ℝ)) ∂volume) =
        ∫ x in Set.Ici y, g_cube x ∂volume from rfl, hstep1]
    simp_rw [hinner]
    rw [integral_sub (hint_c 1) (hint_c (y 0 : ℝ)),
      setIntegral_Ici_mixedFirstPartials (hcons_c 1) (Fin.tail y),
      setIntegral_Ici_mixedFirstPartials (hcons_c (y 0 : ℝ)) (Fin.tail y)]
    let eb : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
      Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)
    rw [← Equiv.sum_comp eb, Fintype.sum_prod_type, Fintype.sum_bool, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun b' _ ↦ ?_
      change _ = (∏ j : Fin (n + 1),
          if Fin.cons (α := fun _ : Fin (n + 1) ↦ Bool) true b' j then (1 : ℝ) else -1) *
        φ (fun j ↦ if Fin.cons (α := fun _ : Fin (n + 1) ↦ Bool) true b' j then 1 else (y j : ℝ))
      rw [Fin.prod_univ_succ]
      have hpt : (fun j : Fin (n + 1) ↦
          if Fin.cons (α := fun _ : Fin (n + 1) ↦ Bool) true b' j then (1 : ℝ) else (y j : ℝ)) =
          Fin.cons 1 (fun j : Fin n ↦ if b' j then 1 else (Fin.tail y j : ℝ)) := by
        ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      rw [hpt]; simp
    · refine Finset.sum_congr rfl fun b' _ ↦ ?_
      change _ = (∏ j : Fin (n + 1),
          if Fin.cons (α := fun _ : Fin (n + 1) ↦ Bool) false b' j then (1 : ℝ) else -1) *
        φ (fun j ↦ if Fin.cons (α := fun _ : Fin (n + 1) ↦ Bool) false b' j then 1 else (y j : ℝ))
      rw [Fin.prod_univ_succ]
      have hpt : (fun j : Fin (n + 1) ↦
          if Fin.cons (α := fun _ : Fin (n + 1) ↦ Bool) false b' j then (1 : ℝ) else (y j : ℝ)) =
          Fin.cons (y 0 : ℝ) (fun j : Fin n ↦ if b' j then 1 else (Fin.tail y j : ℝ)) := by
        ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      rw [hpt]; simp

private lemma integral_zero_of_coord_indep {n : ℕ} {μ : RadonSignedMeasure (Fin n → unitInterval)}
    {t : (Fin n → ℕ) → ℝ}
    (hμ : ∀ β : Fin n → ℕ, t β = ∫ᵛ x : Fin n → unitInterval, (∏ j : Fin n, (x j : ℝ) ^ β j)
      ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure])
    (j₀ : Fin n) (ht0 : ∀ β : Fin n → ℕ, β j₀ = 0 → t β = 0)
    (ψ : C(Fin n → unitInterval, ℝ))
    (hψ : ∀ y : Fin n → unitInterval, ψ (Function.update y j₀ 0) = ψ y) :
    ∫ᵛ y : Fin n → unitInterval, ψ y ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] = 0 := by
  let Λ : StrongDual ℝ C(Fin n → unitInterval, ℝ) := signedRieszMarkovEquiv.symm μ
  let posM := μ.toSignedMeasure.toJordanDecomposition.posPart
  let negM := μ.toSignedMeasure.toJordanDecomposition.negPart
  let sPos : (Fin n → ℕ) → ℝ := fun β ↦ ∫ x, (∏ j : Fin n, (x j : ℝ) ^ β j) ∂posM
  let sNeg : (Fin n → ℕ) → ℝ := fun β ↦ ∫ x, (∏ j : Fin n, (x j : ℝ) ^ β j) ∂negM
  have hint_mon (ρ : Measure (Fin n → unitInterval)) [IsFiniteMeasure ρ] (β : Fin n → ℕ) :
      Integrable (fun x : Fin n → unitInterval ↦ ∏ j : Fin n, (x j : ℝ) ^ β j) ρ :=
    (continuous_cubeMonomial_mv β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ht_sub : t = sPos - sNeg := funext fun β ↦ by
    rw [Pi.sub_apply, hμ β]
    exact VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ.toSignedMeasure
      (hint_mon _ β)
  have hΛ_poly (p : MvPolynomial (Fin n) ℝ) : Λ (mvPolyToCubeCont p) = mvRieszFunctional t p := by
    rw [ht_sub, mvRieszFunctional_sub_seq, signedRieszMarkovEquiv_symm_apply_apply,
      mvRieszFunctional_integral_eq (hint_mon posM) (fun _ ↦ rfl) p,
      mvRieszFunctional_integral_eq (hint_mon negM) (fun _ ↦ rfl) p]
    simp_rw [mvPolyToCubeCont_apply]; rfl
  let kill : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
    MvPolynomial.aeval (Function.update MvPolynomial.X j₀ 0)
  have hriesz_kill (p : MvPolynomial (Fin n) ℝ) : mvRieszFunctional t (kill p) = 0 := by
    induction p using MvPolynomial.induction_on' with
    | monomial α c =>
      by_cases hα0 : α j₀ = 0
      · have hkill_eq : kill (MvPolynomial.monomial α c) = MvPolynomial.monomial α c := by
          rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
          have hprod : (α.prod fun j k ↦ Function.update MvPolynomial.X j₀
              (0 : MvPolynomial (Fin n) ℝ) j ^ k) = α.prod fun j k ↦ MvPolynomial.X j ^ k :=
            Finsupp.prod_congr fun j hj ↦ by
              have hjne : j ≠ j₀ := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hj hα0
              rw [Function.update_of_ne hjne]
          rw [hprod, ← MvPolynomial.monomial_eq]
        rw [hkill_eq, mvRieszFunctional_monomial, ht0 _ hα0, mul_zero]
      · have hkill0 : kill (MvPolynomial.monomial α c) = 0 := by
          rw [MvPolynomial.aeval_monomial, Finsupp.prod]
          have hprod0 : (∏ j ∈ α.support, Function.update MvPolynomial.X j₀
              (0 : MvPolynomial (Fin n) ℝ) j ^ α j) = 0 :=
            Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hα0)
              (by rw [Function.update_self, zero_pow hα0])
          rw [hprod0, mul_zero]
        rw [hkill0, map_zero]
    | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
  let π : C(Fin n → unitInterval, Fin n → unitInterval) :=
    ⟨fun y ↦ Function.update y j₀ 0, continuous_pi fun i ↦ by
      by_cases hi : i = j₀
      · subst hi; simpa [Function.update_self] using continuous_const
      · simpa [Function.update_of_ne hi] using
          continuous_apply (A := fun _ : Fin n ↦ unitInterval) i⟩
  have hcomp_poly :
      (ContinuousMap.compRightAlgHom ℝ ℝ π).comp mvPolyToCubeCont = mvPolyToCubeCont.comp kill :=
    MvPolynomial.algHom_ext fun i ↦ by
      ext y; by_cases hi : i = j₀ <;> simp [mvPolyToCubeCont_apply, kill, π, hi]
  have heq_fn : (fun g : C(Fin n → unitInterval, ℝ) ↦ Λ (g.comp π)) = fun _ ↦ 0 :=
    DenseRange.equalizer (denseRange_mvPolyToCubeCont n)
      (Λ.continuous.comp (ContinuousMap.compRightContinuousMap ℝ π).continuous)
      continuous_const (funext fun p ↦ by
        have hp : (mvPolyToCubeCont p).comp π = mvPolyToCubeCont (kill p) :=
          AlgHom.congr_fun hcomp_poly p
        dsimp only [Function.comp_apply]; rw [hp, hΛ_poly, hriesz_kill])
  have hψ_comp : ψ.comp π = ψ := by ext y; exact hψ y
  have hΛ_ψ : Λ ψ = 0 := by rw [← hψ_comp]; exact congrFun heq_fn ψ
  rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ.toSignedMeasure
    (ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact (signedRieszMarkovEquiv_symm_apply_apply μ ψ).symm.trans hΛ_ψ

/-- When `μ` represents `mvMomentDeriv (fun _ ↦ 1) s` on `Fin n → unitInterval`, `unitCubeCDF μ`
has zero-extended mixed distributional derivative `μ` and mixed power moments equal to `s`. -/
theorem unitCubeCDF_distDeriv_and_moments {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    {μ : RadonSignedMeasure (Fin n → unitInterval)}
    (hμ : ∀ β : Fin n → ℕ, mvMomentDeriv (fun _ ↦ 1) s β =
      ∫ᵛ y : Fin n → unitInterval, (∏ j : Fin n, (y j : ℝ) ^ β j)
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) :
    HasUnitCubeMixedDistDeriv (unitCubeCDF μ) μ ∧
      ∀ α : Fin n → ℕ,
        s α = ∫ x : Fin n → unitInterval, (∏ j : Fin n, (x j : ℝ) ^ α j) * unitCubeCDF μ x := by
  have hdd : HasUnitCubeMixedDistDeriv (unitCubeCDF μ) μ := by
    refine ⟨integrable_unitCubeCDF μ, fun φ hφ ↦ ?_⟩
    let Rφ : (Fin n → unitInterval) → ℝ := fun y ↦
      ∑ b : Fin n → Bool, (∏ j : Fin n, if b j then (1 : ℝ) else -1) *
        φ (fun j ↦ if b j then 1 else (y j : ℝ))
    have hcont_b (b : Fin n → Bool) :
        Continuous (fun y : Fin n → unitInterval ↦ φ (fun j ↦ if b j then 1 else (y j : ℝ))) := by
      have hcoord (j : Fin n) :
          Continuous (fun y : Fin n → unitInterval ↦ if b j then (1 : ℝ) else (y j : ℝ)) := by
        have hj : Continuous (fun y : Fin n → unitInterval ↦ (y j : ℝ)) :=
          continuous_subtype_val.comp (continuous_apply (A := fun _ : Fin n ↦ unitInterval) j)
        by_cases hb : b j
        · simpa only [hb, ite_true] using (continuous_const : Continuous fun _ ↦ (1 : ℝ))
        · simpa only [hb, Bool.false_eq_true, ite_false] using hj
      exact hφ.continuous.comp (continuous_pi hcoord)
    have hRφ_cont : Continuous Rφ := by
      classical
      suffices h : ∀ S : Finset (Fin n → Bool), Continuous (fun y : Fin n → unitInterval ↦
          ∑ b ∈ S, (∏ j : Fin n, if b j then (1 : ℝ) else -1) *
            φ (fun j ↦ if b j then 1 else (y j : ℝ))) from h Finset.univ
      intro S; induction S using Finset.induction with
      | empty => simpa using continuous_const
      | insert b S hb ih =>
        rw [show (fun y : Fin n → unitInterval ↦ ∑ b' ∈ insert b S,
              (∏ j : Fin n, if b' j then (1 : ℝ) else -1) *
                φ (fun j ↦ if b' j then 1 else (y j : ℝ))) =
            fun y ↦ (∏ j : Fin n, if b j then (1 : ℝ) else -1) *
                φ (fun j ↦ if b j then 1 else (y j : ℝ)) +
              ∑ b' ∈ S, (∏ j : Fin n, if b' j then (1 : ℝ) else -1) *
                φ (fun j ↦ if b' j then 1 else (y j : ℝ)) from
          funext fun _ ↦ Finset.sum_insert hb]
        exact Continuous.add (Continuous.mul continuous_const (hcont_b b)) ih
    have h1 := integral_cdf_mul_of_setIntegral_Ici_mv (isClosed_cubeLe n) μ
      (Dφ := fun x : Fin n → unitInterval ↦ mixedFirstPartials φ (fun j ↦ (x j : ℝ)))
      (Rφ := Rφ)
      ((contDiff_mixedFirstPartials hφ).continuous.comp (continuous_cubeVal n))
      hRφ_cont (setIntegral_Ici_mixedFirstPartials hφ)
    change (-1 : ℝ) ^ n * ∫ x : Fin n → unitInterval,
        μ (Set.Iic x) * mixedFirstPartials φ (fun j ↦ (x j : ℝ)) = _
    rw [h1]
    have hint_b (ρ : Measure (Fin n → unitInterval)) [IsFiniteMeasure ρ] (b : Fin n → Bool) :
        Integrable (fun y : Fin n → unitInterval ↦
          (∏ j : Fin n, if b j then (1 : ℝ) else -1) *
            φ (fun j ↦ if b j then 1 else (y j : ℝ))) ρ :=
      ((hcont_b b).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _
    have hsum_int : ∫ᵛ y : Fin n → unitInterval, Rφ y
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] =
        ∑ b : Fin n → Bool, (∏ j : Fin n, if b j then (1 : ℝ) else -1) *
          ∫ᵛ y : Fin n → unitInterval, φ (fun j ↦ if b j then 1 else (y j : ℝ))
            ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by
      rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ.toSignedMeasure
        (integrable_finsetSum _ fun b _ ↦ hint_b _ b),
        integral_finsetSum _ fun b _ ↦ hint_b _ b, integral_finsetSum _ fun b _ ↦ hint_b _ b,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_const_mul, integral_const_mul, ← mul_sub,
        ← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ.toSignedMeasure
          ((hcont_b b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hterm_zero (b : Fin n → Bool) (hb : b ≠ fun _ ↦ false) :
        ∫ᵛ y : Fin n → unitInterval, φ (fun j ↦ if b j then 1 else (y j : ℝ))
          ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] = 0 := by
      have hex : ∃ j₀ : Fin n, b j₀ = true := by
        by_contra! hall; exact hb (funext fun j ↦ Bool.eq_false_iff.mpr (hall j))
      obtain ⟨j₀, hj₀⟩ := hex
      refine integral_zero_of_coord_indep hμ j₀
        (fun β hβ0 ↦ mvMomentDeriv_of_not_le (fun hle ↦ by
          have h1 : 1 ≤ β j₀ := hle j₀; omega) s)
        ⟨fun y ↦ φ (fun j ↦ if b j then 1 else (y j : ℝ)), hcont_b b⟩ (fun y ↦ ?_)
      change φ (fun j ↦ if b j then 1 else ((Function.update y j₀ 0 j : unitInterval) : ℝ)) =
        φ (fun j ↦ if b j then 1 else (y j : ℝ))
      congr 1; ext j
      by_cases hjj : j = j₀
      · subst hjj; simp [hj₀]
      · simp [Function.update_of_ne hjj]
    rw [hsum_int, Fintype.sum_eq_single (fun _ : Fin n ↦ false)
      (fun b hb ↦ by rw [hterm_zero b hb, mul_zero])]
    simp only [Bool.false_eq_true, ite_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← mul_assoc]
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [hsign, one_mul]
  refine ⟨hdd, fun α ↦ ?_⟩
  let φ : (Fin n → ℝ) → ℝ := fun z ↦ ∏ j : Fin n, (z j ^ (α j + 1) / (α j + 1 : ℝ))
  have hφ_smooth : ContDiff ℝ ∞ φ :=
    contDiff_prod fun j _ ↦
      ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).pow (α j + 1)).div_const _
  have hφ_part (z : Fin n → ℝ) : mixedFirstPartials φ z = ∏ j : Fin n, z j ^ α j := by
    dsimp only [φ]
    rw [mixedFirstPartials_prod (fun j t ↦ t ^ (α j + 1) / (α j + 1 : ℝ))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [((hasDerivAt_pow (α j + 1) (z j)).div_const (α j + 1 : ℝ)).deriv, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ (by positivity)]
  have htest := hdd.2 φ hφ_smooth
  simp_rw [hφ_part] at htest
  let c : ℝ := ∏ j : Fin n, (α j + 1 : ℝ)
  have hc_pos : 0 < c := Finset.prod_pos fun j _ ↦ by positivity
  have hφ_val (x : Fin n → unitInterval) :
      φ (fun j ↦ (x j : ℝ)) = c⁻¹ * ∏ j : Fin n, (x j : ℝ) ^ (α j + 1) := by
    dsimp [φ, c]; rw [Finset.prod_div_distrib, div_eq_inv_mul]
  have hint_m (ρ : Measure (Fin n → unitInterval)) [IsFiniteMeasure ρ] :
      Integrable (fun x : Fin n → unitInterval ↦ ∏ j : Fin n, (x j : ℝ) ^ (α j + 1)) ρ :=
    (continuous_cubeMonomial_mv _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hrhs : ∫ᵛ x : Fin n → unitInterval, φ (fun j ↦ (x j : ℝ))
      ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] = (-1 : ℝ) ^ n * s α := by
    simp_rw [hφ_val]
    rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ.toSignedMeasure
        ((hint_m _).const_mul c⁻¹), integral_const_mul, integral_const_mul, ← mul_sub,
      ← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ.toSignedMeasure
        (hint_m _), ← hμ (fun j ↦ α j + 1),
      mvMomentDeriv_of_le (fun j ↦ Nat.le_add_left 1 (α j))]
    have hsum1 : (∑ _ : Fin n, (1 : ℕ)) = n := by simp
    have hprod1 : (∏ j : Fin n, ((1 : ℕ).factorial * (α j + 1).choose 1 : ℝ)) = c := by
      dsimp [c]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [Nat.choose_one_right, Nat.cast_add]
    have hsub1 : (fun j : Fin n ↦ α j + 1) - (fun _ : Fin n ↦ 1) = α := by ext j; simp
    rw [hsum1, hprod1, hsub1]
    calc c⁻¹ * ((-1 : ℝ) ^ n * c * s α) = (-1 : ℝ) ^ n * (c⁻¹ * c) * s α := by ring
      _ = (-1 : ℝ) ^ n * s α := by rw [inv_mul_cancel₀ hc_pos.ne', mul_one]
  rw [hrhs] at htest
  have hint_eq := mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0)) htest
  simpa [mul_comm] using hint_eq.symm

/-- Conversely, if `HasUnitCubeMixedDistDeriv f μ` holds and `f` has mixed power moments `s`, then
`μ` represents `mvMomentDeriv (fun _ ↦ 1) s`. -/
theorem represents_mvMomentDeriv_one_of_hasUnitCubeMixedDistDeriv {n : ℕ}
    {s : (Fin n → ℕ) → ℝ} {f : (Fin n → unitInterval) → ℝ}
    {μ : RadonSignedMeasure (Fin n → unitInterval)}
    (hdd : HasUnitCubeMixedDistDeriv f μ)
    (hs : ∀ α : Fin n → ℕ,
      s α = ∫ x : Fin n → unitInterval, (∏ j : Fin n, (x j : ℝ) ^ α j) * f x)
    (β : Fin n → ℕ) :
    mvMomentDeriv (fun _ ↦ 1) s β =
      ∫ᵛ x : Fin n → unitInterval, (∏ j : Fin n, (x j : ℝ) ^ β j)
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by
  let φ : (Fin n → ℝ) → ℝ := fun z ↦ ∏ j : Fin n, z j ^ β j
  have hφ_smooth : ContDiff ℝ ∞ φ :=
    contDiff_prod fun j _ ↦ (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).pow (β j)
  have htest := hdd.2 φ hφ_smooth
  by_cases hle : (fun _ : Fin n ↦ 1) ≤ β
  · let α : Fin n → ℕ := fun j ↦ β j - 1
    have hsub : β - (fun _ : Fin n ↦ 1) = α := rfl
    rw [mvMomentDeriv_of_le hle, hsub, hs α, ← htest]
    have hpart (z : Fin n → ℝ) :
        mixedFirstPartials φ z =
          (∏ j : Fin n, (β j : ℝ)) * ∏ j : Fin n, z j ^ α j := by
      dsimp only [φ, α]
      rw [mixedFirstPartials_prod (fun j t ↦ t ^ β j), ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ (hasDerivAt_pow (β j) (z j)).deriv
    simp_rw [hpart]
    have hfn : (fun x : Fin n → unitInterval ↦
          f x * ((∏ j : Fin n, (β j : ℝ)) * ∏ j : Fin n, (x j : ℝ) ^ α j)) =
        fun x : Fin n → unitInterval ↦
          (∏ j : Fin n, (β j : ℝ)) * ((∏ j : Fin n, (x j : ℝ) ^ α j) * f x) := by ext; ring
    rw [hfn, integral_const_mul]
    have hsum1 : (∑ _ : Fin n, (1 : ℕ)) = n := by simp
    have hprod1 : (∏ j : Fin n, ((1 : ℕ).factorial * (β j).choose 1 : ℝ)) =
        ∏ j : Fin n, (β j : ℝ) := by simp [Nat.choose_one_right]
    rw [hsum1, hprod1, mul_assoc]
  · rw [mvMomentDeriv_of_not_le hle, ← htest]
    simp only [Pi.le_def, not_forall, not_le, Nat.lt_one_iff] at hle
    obtain ⟨j₀, hj₀⟩ := hle
    have hpart0 (z : Fin n → ℝ) : mixedFirstPartials φ z = 0 := by
      dsimp only [φ]; rw [mixedFirstPartials_prod (fun j t ↦ t ^ β j)]
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      rw [hj₀]; simp
    simp_rw [hpart0, mul_zero, integral_zero, mul_zero]

/-- **Corollary 3.5**: `s : (Fin n → ℕ) → ℝ` is the mixed power
moment sequence of a bounded, `volume`-almost everywhere continuous density
`f : (Fin n → unitInterval) → ℝ` with zero-extended mixed distributional derivative `μ` iff both
`mvBernsteinL1Sum s d` and `mvBernsteinL1Sum (mvMomentDeriv (fun _ ↦ 1) s) d` are uniformly
bounded in `d : Fin n → ℕ`. -/
theorem absCont_unitCube_iff {n : ℕ} (s : (Fin n → ℕ) → ℝ) :
    (∃ f : (Fin n → unitInterval) → ℝ,
      AEStronglyMeasurable f volume ∧
        BddAbove (Set.range fun x : Fin n → unitInterval ↦ |f x|) ∧
        (∀ᵐ x : Fin n → unitInterval ∂volume, ContinuousAt f x) ∧
        (∃ μ : RadonSignedMeasure (Fin n → unitInterval), HasUnitCubeMixedDistDeriv f μ) ∧
        ∀ α : Fin n → ℕ,
          s α = ∫ x : Fin n → unitInterval, (∏ j : Fin n, (x j : ℝ) ^ α j) * f x) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ d : Fin n → ℕ,
        mvBernsteinL1Sum s d < C ∧
          mvBernsteinL1Sum (mvMomentDeriv (fun _ ↦ 1) s) d < C) := by
  constructor
  · rintro ⟨f, _, _, _, ⟨μ, hdd⟩, hs⟩
    let ν := RadonSignedMeasure.ofSignedMeasure (measureIota volume f)
    obtain ⟨C₁, hC₁, hB₁⟩ := exists_bound_mvBernsteinL1Sum_of_radon' (s := s) (μ := ν) fun α ↦ by
      simp only [ν, RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, measureIota_def]
      rw [VectorMeasure.integral_mul_withDensityᵥ hdd.1, hs α]
    obtain ⟨C₂, _, hB₂⟩ := exists_bound_mvBernsteinL1Sum_of_radon'
      (represents_mvMomentDeriv_one_of_hasUnitCubeMixedDistDeriv hdd hs)
    exact ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun d ↦
      ⟨(hB₁ d).trans_le (le_max_left _ _), (hB₂ d).trans_le (le_max_right _ _)⟩⟩
  · rintro ⟨C, hC, hB⟩
    obtain ⟨μ, hμ, -⟩ := (signed_hausdorff_mv_radonSignedMeasure (mvMomentDeriv (fun _ ↦ 1) s)).mpr
      ⟨C, hC, fun d ↦ (hB d).2⟩
    obtain ⟨hdd, hs⟩ := unitCubeCDF_distDeriv_and_moments hμ
    exact ⟨unitCubeCDF μ, (measurable_unitCubeCDF μ).aestronglyMeasurable,
      ⟨‖μ‖, by rintro _ ⟨x, rfl⟩; exact abs_unitCubeCDF_le_norm μ x⟩,
      ae_continuousAt_unitCubeCDF μ, ⟨μ, hdd⟩, hs⟩

/-- Nonnegativity addendum to Corollary 3.5: multivariate Bernstein
nonnegativity of `s` implies `0 ≤ f` `volume`-almost everywhere on `Fin n → unitInterval`. -/
theorem absCont_unitCube_nonneg {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    {f : (Fin n → unitInterval) → ℝ} (hf : Integrable f volume)
    (hs : ∀ α : Fin n → ℕ,
      s α = ∫ x : Fin n → unitInterval, (∏ j : Fin n, (x j : ℝ) ^ α j) * f x)
    (hpos : ∀ k l : Fin n → ℕ, 0 ≤ mvRieszFunctional s
      (∏ j : Fin n, MvPolynomial.X j ^ k j * (1 - MvPolynomial.X j) ^ l j)) :
    ∀ᵐ x : Fin n → unitInterval ∂volume, 0 ≤ f x :=
  ae_nonneg_of_mvRieszFunctional_bernstein_nonneg hf hs hpos

/-- Non-vacuity witness: the zero measure satisfies
`HasUnitCubeMixedDistDeriv (unitCubeCDF 0) 0`. -/
theorem hasUnitCubeMixedDistDeriv_unitCubeCDF_zero (n : ℕ) :
    HasUnitCubeMixedDistDeriv (unitCubeCDF (0 : RadonSignedMeasure (Fin n → unitInterval))) 0 :=
  (unitCubeCDF_distDeriv_and_moments (s := 0) (μ := 0) fun β ↦ by
    have hcont : Continuous (fun y : Fin n → unitInterval ↦ ∏ j : Fin n, (y j : ℝ) ^ β j) :=
      continuous_cubeMonomial_mv β
    let ψ : C(Fin n → unitInterval, ℝ) := ⟨_, hcont⟩
    rw [mvMomentDeriv_zero_seq]
    change (0 : ℝ) = ∫ᵛ y : Fin n → unitInterval, ψ y
      ∂[ContinuousLinearMap.mul ℝ ℝ; (0 : RadonSignedMeasure (Fin n →
        unitInterval)).toSignedMeasure]
    rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _
      (ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      ← signedRieszMarkovEquiv_symm_apply_apply, map_zero, zero_apply]).1

end MultivariateAbsCont

end Papers.arxiv_2411_03145
