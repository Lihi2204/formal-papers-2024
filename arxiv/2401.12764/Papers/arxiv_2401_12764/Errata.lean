module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh T. Doan, "Fast Nonlinear
   Two-Time-Scale Stochastic Approximation: Achieving $O(1/k)$ Finite-Sample Complexity",
   arXiv:2401.12764, https://arxiv.org/abs/2401.12764. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2401_12764.Defs

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.ConditionalExpectation

/-!
# Fast Nonlinear Two-Time-Scale Stochastic Approximation: Source Counterexamples

This module formalizes compiling counterexamples on genuine Euclidean and probability spaces for
three literal statement discrepancies in Thinh T. Doan's `arXiv:2401.12764` (2024), all proved
under standard Lean axioms.

## Main declarations

- `thm_rate_unsquared_noise_counterexample`: exhibits an infinite-horizon fair-coin product
  probability space `ℕ → Bool`, linear identity operators on `EuclideanSpace ℝ (Fin 1)`,
  mutually and temporally independent zero-mean i.i.d. Rademacher noise `ξ_k = ±3 e₀`, `ψ_k = 0`
  with constant conditional second moments `Γ₁₁ = 9` and `Γ₂₂ = 0`, and positive harmonic step-size
  constants satisfying every hypothesis of `thm:rate:stepsizes`, for which the literal inequality
  with unsquared `‖ξ_0‖` fails strictly at `k = 0`.
- `lem_rate_stepsizes_counterexample`: exhibits a deterministic instance on
  `EuclideanSpace ℝ (Fin 1)` whose step-size constants match `lem:rate:stepsizes` with exact
  equality, yet `lam 0 > 1 / 4` and the bound of `lem:rate:Ineq` fails strictly at `k = 0`.
- `errataRemarkA11`, `errataRemarkFastOp`, `remark_assumption_matrix_not_definite`: verifies that
  the `2 × 2` fast-block matrix from the linear example of `remark:assumption` has vanishing
  quadratic form on `e₁ = (0, 1)`, so the induced fast operator is neither strongly monotone nor
  strongly anti-monotone.

## Source correspondence

- `thm:rate:Ineq` (`prelim.tex:277`): `thm_rate_unsquared_noise_counterexample`.
- `lem:rate:stepsizes`, `lem:rate:Ineq` (`prelim.tex:304-319`):
  `lem_rate_stepsizes_counterexample`.
- `remark:assumption` (`AccTSA.tex:87-90`): `errataRemarkA11`, `errataRemarkFastOp`,
  `remark_assumption_matrix_not_definite`.
-/

public section

namespace Papers.arxiv_2401_12764

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal

section Helpers

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev ΩBoolSeq := ℕ → Bool

private noncomputable def errataUnitVec : E1 :=
  EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private lemma norm_errataUnitVec : ‖errataUnitVec‖ = 1 := by
  simp [errataUnitVec]

private lemma norm_sq_errataUnitVec : ‖errataUnitVec‖ ^ 2 = 1 := by
  rw [norm_errataUnitVec, one_pow]

private noncomputable def errataBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_errataBoolMeasure :
    IsProbabilityMeasure errataBoolMeasure where
  measure_univ := by
    simp only [errataBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_errataBoolMeasure {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (f : Bool → V) :
    ∫ b, f b ∂errataBoolMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  rw [errataBoolMeasure,
    integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  have hhalf : ((1 / 2 : ℝ≥0∞).toReal : ℝ) = 1 / 2 := by
    simp [one_div]
  rw [hhalf]

private noncomputable def errataIidMeasure : Measure ΩBoolSeq :=
  have : IsProbabilityMeasure errataBoolMeasure := isProbabilityMeasure_errataBoolMeasure
  Measure.infinitePi (fun _ : ℕ ↦ errataBoolMeasure)

private lemma isProbabilityMeasure_errataIidMeasure :
    IsProbabilityMeasure errataIidMeasure := by
  have : IsProbabilityMeasure errataBoolMeasure := isProbabilityMeasure_errataBoolMeasure
  change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ errataBoolMeasure))
  infer_instance

private def errataIidFiltration : Filtration ℕ (inferInstance : MeasurableSpace ΩBoolSeq) where
  seq n := ⨆ i ∈ Set.Iio n, MeasurableSpace.comap (fun ω : ΩBoolSeq ↦ ω i) inferInstance
  mono' _ _ hmn := biSup_mono fun _ hi ↦ lt_of_lt_of_le hi hmn
  le' _ := iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le

private noncomputable def errataUnitFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Unit) where
  seq _ := ⊤
  mono' _ _ _ := le_rfl
  le' _ _ _ := trivial

private lemma id_coupled_assumptions :
    let F : E1 → E1 → E1 := fun x _ ↦ x
    let G : E1 → E1 → E1 := fun _ y ↦ y
    let H : E1 → E1 := fun _ ↦ 0
    IsCoupledRoot F G 0 0 ∧
      IsCoupledLipschitz F G H 1 ∧
      IsCoupledStronglyMonotone F G H 0 1 1 := by
  dsimp only
  rw [isCoupledRoot_iff, isCoupledLipschitz_iff, isCoupledStronglyMonotone_iff]
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · refine ⟨by norm_num, fun _ ↦ rfl, fun y₁ y₂ ↦ ?_, fun x₁ x₂ y₁ y₂ ↦ ?_,
      fun x₁ x₂ y₁ y₂ ↦ ?_⟩
    · simp only [sub_self, norm_zero, one_mul, norm_nonneg]
    · simp only [one_mul, le_add_iff_nonneg_right, norm_nonneg]
    · simp only [one_mul, le_add_iff_nonneg_left, norm_nonneg]
  · refine ⟨by norm_num, le_rfl, fun x z _ ↦ ?_, fun y ↦ ?_⟩
    · rw [one_mul, real_inner_self_eq_norm_sq]
    · rw [one_mul, sub_zero, real_inner_self_eq_norm_sq]

end Helpers

section RateUnsquaredNoise

private noncomputable def errataStepVec (b : Bool) : E1 :=
  (if b then (3 : ℝ) else -3) • errataUnitVec

private lemma stronglyMeasurable_errataStepVec : StronglyMeasurable errataStepVec := by
  have heq : errataStepVec = fun b ↦ if b then errataStepVec true else errataStepVec false := by
    funext b; cases b <;> rfl
  rw [heq]
  exact StronglyMeasurable.ite MeasurableSet.of_discrete
    stronglyMeasurable_const stronglyMeasurable_const

private noncomputable def errataNoiseXi (k : ℕ) (ω : ΩBoolSeq) : E1 :=
  errataStepVec (ω k)

private lemma errataNoiseXi_norm (k : ℕ) (ω : ΩBoolSeq) : ‖errataNoiseXi k ω‖ = 3 := by
  rw [errataNoiseXi, errataStepVec, norm_smul, norm_errataUnitVec, mul_one, Real.norm_eq_abs]
  cases ω k <;> norm_num

private lemma errataNoiseXi_norm_sq (k : ℕ) (ω : ΩBoolSeq) : ‖errataNoiseXi k ω‖ ^ 2 = 9 := by
  rw [errataNoiseXi_norm]; norm_num

private lemma stronglyMeasurable_errataNoiseXi_comap (k : ℕ) :
    StronglyMeasurable[MeasurableSpace.comap (fun ω : ΩBoolSeq ↦ ω k) inferInstance]
      (errataNoiseXi k) :=
  stronglyMeasurable_errataStepVec.comp_measurable (Measurable.of_comap_le le_rfl)

private lemma indep_coord_errataIidFiltration (k : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ΩBoolSeq ↦ ω k) inferInstance)
      (errataIidFiltration k) errataIidMeasure := by
  have : IsProbabilityMeasure errataBoolMeasure := isProbabilityMeasure_errataBoolMeasure
  have hi : iIndepFun (fun (i : ℕ) (ω : ΩBoolSeq) ↦ ω i) errataIidMeasure :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ errataBoolMeasure)
      (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  have hind := ProbabilityTheory.indep_iSup_of_disjoint
    (m := fun i : ℕ ↦ MeasurableSpace.comap (fun ω : ΩBoolSeq ↦ ω i) inferInstance)
    (fun i ↦ (measurable_pi_apply i).comap_le) hi
    (S := {k}) (T := Set.Iio k) (by simp)
  change Indep _ (⨆ i ∈ Set.Iio k, MeasurableSpace.comap (fun ω : ΩBoolSeq ↦ ω i) inferInstance) _
  simpa only [iSup_singleton] using hind

private lemma errataNoiseXi_properties :
    let _ : MeasurableSpace E1 := borel E1
    IsMartingaleDifference errataNoiseXi errataIidFiltration errataIidMeasure ∧
    iIndepFun errataNoiseXi errataIidMeasure ∧
    (∀ k, Measure.map (errataNoiseXi k) errataIidMeasure =
      Measure.map (errataNoiseXi 0) errataIidMeasure) ∧
    (∀ k, MemLp (errataNoiseXi k) 2 errataIidMeasure) ∧
    (∀ k,
      errataIidMeasure[fun ω ↦ ‖errataNoiseXi k ω‖ ^ 2 | errataIidFiltration k] =ᵐ[errataIidMeasure]
        fun _ ↦ (9 : ℝ)) := by
  let _ : MeasurableSpace E1 := borel E1
  have : BorelSpace E1 := ⟨rfl⟩
  have : IsProbabilityMeasure errataBoolMeasure := isProbabilityMeasure_errataBoolMeasure
  have : IsProbabilityMeasure errataIidMeasure := isProbabilityMeasure_errataIidMeasure
  have hmeas_succ : ∀ k, StronglyMeasurable[errataIidFiltration (k + 1)] (errataNoiseXi k) := by
    intro k
    exact (stronglyMeasurable_errataNoiseXi_comap k).mono
      (le_iSup₂_of_le k (Nat.lt_succ_self k) le_rfl)
  have hL2 : ∀ k, MemLp (errataNoiseXi k) 2 errataIidMeasure := by
    intro k
    refine MemLp.of_bound
      ((hmeas_succ k).mono (errataIidFiltration.le (k + 1))).aestronglyMeasurable 3
      (Filter.Eventually.of_forall fun ω ↦ by rw [errataNoiseXi_norm])
  have hi_coord : iIndepFun (fun (i : ℕ) (ω : ΩBoolSeq) ↦ ω i) errataIidMeasure :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ errataBoolMeasure)
      (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  have hi_xi : iIndepFun errataNoiseXi errataIidMeasure :=
    hi_coord.comp (fun _ ↦ errataStepVec) (fun _ ↦ stronglyMeasurable_errataStepVec.measurable)
  have hmap_eq : ∀ k, Measure.map (errataNoiseXi k) errataIidMeasure =
      Measure.map errataStepVec errataBoolMeasure := by
    intro k
    have hm1 : Measurable errataStepVec := stronglyMeasurable_errataStepVec.measurable
    have hm2 : Measurable (fun ω : ΩBoolSeq ↦ ω k) := measurable_pi_apply k
    have heval : Measure.map (fun ω : ΩBoolSeq ↦ ω k) errataIidMeasure = errataBoolMeasure :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ errataBoolMeasure) k
    change Measure.map (errataStepVec ∘ fun ω : ΩBoolSeq ↦ ω k) errataIidMeasure = _
    rw [← Measure.map_map hm1 hm2, heval]
  have hid_dist : ∀ k, Measure.map (errataNoiseXi k) errataIidMeasure =
      Measure.map (errataNoiseXi 0) errataIidMeasure :=
    fun k ↦ (hmap_eq k).trans (hmap_eq 0).symm
  have hint_zero : ∀ k, ∫ ω, errataNoiseXi k ω ∂errataIidMeasure = 0 := by
    intro k
    have hmap : errataIidMeasure.map (fun ω : ΩBoolSeq ↦ ω k) = errataBoolMeasure :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ errataBoolMeasure) k
    have hchg : ∫ ω, errataStepVec (ω k) ∂errataIidMeasure =
        ∫ b, errataStepVec b ∂(errataIidMeasure.map (fun ω : ΩBoolSeq ↦ ω k)) :=
      (integral_map (measurable_pi_apply k).aemeasurable
        stronglyMeasurable_errataStepVec.aestronglyMeasurable).symm
    change ∫ ω, errataStepVec (ω k) ∂errataIidMeasure = 0
    rw [hchg, hmap, integral_errataBoolMeasure]
    simp only [errataStepVec, ↓reduceIte, Bool.false_eq_true, smul_smul]
    rw [← add_smul]
    norm_num
  have hcond : ∀ k, errataIidMeasure[errataNoiseXi k | errataIidFiltration k] =ᵐ[errataIidMeasure]
      0 := by
    intro k
    have h := condExp_indep_eq ((measurable_pi_apply k).comap_le) (errataIidFiltration.le k)
      (stronglyMeasurable_errataNoiseXi_comap k) (indep_coord_errataIidFiltration k)
    filter_upwards [h] with ω hω
    rw [hω, hint_zero k]; rfl
  have hcvar : ∀ k,
      errataIidMeasure[fun ω ↦ ‖errataNoiseXi k ω‖ ^ 2 | errataIidFiltration k] =ᵐ[errataIidMeasure]
        fun _ ↦ (9 : ℝ) := by
    intro k
    have heq : (fun ω ↦ ‖errataNoiseXi k ω‖ ^ 2) = fun _ ↦ (9 : ℝ) :=
      funext (errataNoiseXi_norm_sq k)
    rw [heq]
    exact Filter.EventuallyEq.of_eq (condExp_const (errataIidFiltration.le k) (9 : ℝ))
  exact ⟨isMartingaleDifference_iff.mpr ⟨hmeas_succ, fun k ↦ (hL2 k).integrable one_le_two, hcond⟩,
    hi_xi, hid_dist, hL2, hcvar⟩

/-- Counterexample showing that the literal one-step Lyapunov inequality with an unsquared fast
noise norm `‖ξ_0‖` fails strictly on `EuclideanSpace ℝ (Fin 1)` under i.i.d. zero-mean Rademacher
noise (`ξ_k = ±3 e₀`, `ψ_k = 0`) with constant conditional second moments (`Γ₁₁ = 9`, `Γ₂₂ = 0`),
identity operators (`L = μF = μG = 1`), and positive harmonic step-size constants satisfying all
step-size ratio conditions. -/
theorem thm_rate_unsquared_noise_counterexample :
    let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 1)) := borel (EuclideanSpace ℝ (Fin 1))
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
      (F G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (ξ ψ : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (s₀ : Iterate (EuclideanSpace ℝ (Fin 1)))
      (Clam Calp Cbet h : ℝ),
      let lam := harmonicStep Clam h
      let alp := harmonicStep Calp h
      let bet := harmonicStep Cbet h
      IsProbabilityMeasure μ ∧
      0 < Clam ∧ 0 < Calp ∧ 0 < Cbet ∧ 0 < h ∧
      IsCoupledRoot F G 0 0 ∧
      IsCoupledLipschitz F G H 1 ∧
      IsCoupledStronglyMonotone F G H 0 1 1 ∧
      IsMartingaleDifference ξ ℱ μ ∧
      IsMartingaleDifference ψ ℱ μ ∧
      iIndepFun ξ μ ∧
      iIndepFun ψ μ ∧
      (∀ j k, IndepFun (ξ j) (ψ k) μ) ∧
      (∀ k : ℕ, Measure.map (ξ k) μ = Measure.map (ξ 0) μ ∧
        Measure.map (ψ k) μ = Measure.map (ψ 0) μ) ∧
      (∀ k : ℕ, MemLp (ξ k) 2 μ ∧ MemLp (ψ k) 2 μ) ∧
      (∀ k : ℕ, μ[fun ω ↦ ‖ξ k ω‖ ^ 2 | ℱ k] =ᵐ[μ] fun _ ↦ (9 : ℝ)) ∧
      (∀ k : ℕ, μ[fun ω ↦ ‖ψ k ω‖ ^ 2 | ℱ k] =ᵐ[μ] fun _ ↦ (0 : ℝ)) ∧
      (∀ k : ℕ,
        0 < lam k ∧ lam k ≤ 1 / 4 ∧ 0 < alp k ∧ 0 < bet k ∧
        bet k / alp k ≤ (1 : ℝ) * 1 / (32 * 1 ^ 2 * (1 + 1) ^ 4) ∧
        alp k ≤ min ((1 : ℝ) / (32 * 1 ^ 2 * (1 + 1) ^ 2)) ((1 : ℝ) / (1 ^ 4 * (1 + 1) ^ 2)) ∧
        alp k / lam k ≤
          min ((1 : ℝ) / (24 * 1))
            (min ((1 : ℝ) / (144 * (1 + 1))) ((1 : ℝ) / (192 * 1 ^ 4 * (1 + 1) ^ 2)))) ∧
      (1 - 1 * bet 0) *
          (∫ ω, lyapunov F G H 0
            (fastTSAIter F G lam lam alp bet (fun k ↦ ξ k ω) (fun k ↦ ψ k ω) s₀ 0) ∂μ) +
        2 * (lam 0) ^ 2 * (∫ ω, (‖ξ 0 ω‖ + ‖ψ 0 ω‖ ^ 2) ∂μ) <
      ∫ ω, lyapunov F G H 0
        (fastTSAIter F G lam lam alp bet (fun k ↦ ξ k ω) (fun k ↦ ψ k ω) s₀ 1) ∂μ := by
  let _ : MeasurableSpace E1 := borel E1
  have : BorelSpace E1 := ⟨rfl⟩
  have : IsProbabilityMeasure errataIidMeasure := isProbabilityMeasure_errataIidMeasure
  obtain ⟨hroot, hlip, hsm⟩ := id_coupled_assumptions
  obtain ⟨hξ_md, hξ_indep, hξ_id, hξ_L2, hξ_cvar⟩ := errataNoiseXi_properties
  refine ⟨ΩBoolSeq, inferInstance, errataIidMeasure, errataIidFiltration,
    (fun x _ ↦ x), (fun _ y ↦ y), (fun _ ↦ 0),
    errataNoiseXi, (fun _ _ ↦ 0), ⟨0, 0, 0, 0⟩,
    786432, 1024, 2, 3145728, ?_⟩
  dsimp only
  have hψ_indep : iIndepFun (fun (_ : ℕ) (_ : ΩBoolSeq) ↦ (0 : E1)) errataIidMeasure :=
    hξ_indep.comp (fun _ _ ↦ (0 : E1)) (fun _ ↦ measurable_const)
  have hξψ_indep : ∀ j k : ℕ, IndepFun (errataNoiseXi j) (fun _ : ΩBoolSeq ↦ (0 : E1))
      errataIidMeasure :=
    fun j _ ↦ ProbabilityTheory.indepFun_const_right (errataNoiseXi j) (0 : E1)
  have hψ_cvar : ∀ k : ℕ,
      errataIidMeasure[fun _ : ΩBoolSeq ↦ ‖(0 : E1)‖ ^ 2 | errataIidFiltration k]
        =ᵐ[errataIidMeasure] fun _ ↦ (0 : ℝ) := by
    intro k
    have heq : (fun _ : ΩBoolSeq ↦ ‖(0 : E1)‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
      funext _; simp
    rw [heq]
    exact Filter.EventuallyEq.of_eq (condExp_const (errataIidFiltration.le k) (0 : ℝ))
  refine ⟨isProbabilityMeasure_errataIidMeasure, by norm_num, by norm_num, by norm_num,
    by norm_num, hroot, hlip, hsm, hξ_md, isMartingaleDifference_zero _ _,
    hξ_indep, hψ_indep, hξψ_indep, fun k ↦ ⟨hξ_id k, rfl⟩,
    fun k ↦ ⟨hξ_L2 k, MemLp.zero⟩, hξ_cvar, hψ_cvar, ?_, ?_⟩
  · intro k
    have hh : (-1 : ℝ) < 3145728 := by norm_num
    refine ⟨harmonicStep_pos (by norm_num) hh k, ?_,
      harmonicStep_pos (by norm_num) hh k, harmonicStep_pos (by norm_num) hh k, ?_, ?_, ?_⟩
    · exact le_trans (harmonicStep_le_init (by norm_num) hh k) (by norm_num)
    · rw [harmonicStep_div hh k]
      norm_num
    · exact le_trans (harmonicStep_le_init (by norm_num) hh k) (by norm_num)
    · rw [harmonicStep_div hh k]
      norm_num
  · have hlam0_pos : 0 < harmonicStep 786432 3145728 0 :=
      harmonicStep_pos (by norm_num) (by norm_num) 0
    have hV0 : ∀ ω : ΩBoolSeq,
        lyapunov (fun x _ ↦ x) (fun _ y ↦ y) (fun _ ↦ 0) 0
          (fastTSAIter (fun x _ ↦ x) (fun _ y ↦ y)
            (harmonicStep 786432 3145728) (harmonicStep 786432 3145728)
            (harmonicStep 1024 3145728) (harmonicStep 2 3145728)
            (fun k ↦ errataNoiseXi k ω) (fun _ ↦ 0) ⟨0, 0, 0, 0⟩ 0) = 0 := by
      intro ω
      simp [lyapunov_apply, fastTSAIter_zero, deltaF_apply, deltaG_apply, xHat_apply, yHat_apply]
    have hxi0_norm : ∀ ω : ΩBoolSeq, ‖errataNoiseXi 0 ω‖ = 3 := errataNoiseXi_norm 0
    have hV1 : ∀ ω : ΩBoolSeq,
        lyapunov (fun x _ ↦ x) (fun _ y ↦ y) (fun _ ↦ 0) 0
          (fastTSAIter (fun x _ ↦ x) (fun _ y ↦ y)
            (harmonicStep 786432 3145728) (harmonicStep 786432 3145728)
            (harmonicStep 1024 3145728) (harmonicStep 2 3145728)
            (fun k ↦ errataNoiseXi k ω) (fun _ ↦ 0) ⟨0, 0, 0, 0⟩ 1) =
          9 * (harmonicStep 786432 3145728 0) ^ 2 := by
      intro ω
      simp only [fastTSAIter_succ, fastTSAIter_zero, lyapunov_apply, deltaF_apply, deltaG_apply,
        xHat_apply, yHat_apply, fastTSAStep_f, fastTSAStep_g, fastTSAStep_x, fastTSAStep_y,
        smul_zero, zero_add, add_zero, sub_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, norm_smul, Real.norm_eq_abs, hxi0_norm ω, mul_pow, sq_abs]
      ring
    simp_rw [hV0, hxi0_norm, hV1]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      integral_const, probReal_univ, smul_eq_mul, mul_zero, zero_add]
    nlinarith [sq_pos_of_pos hlam0_pos]

end RateUnsquaredNoise

section StepSizeShiftCounterexample

/-- Counterexample showing that choosing the shift `h` from the ratio involving `Cα` alone, without
enforcing `h ≥ 4 * Cλ`, violates `lam 0 ≤ 1 / 4` and strictly violates the `O(1/k)` Lyapunov bound
at `k = 0` even in the noiseless deterministic setting on `EuclideanSpace ℝ (Fin 1)`. -/
theorem lem_rate_stepsizes_counterexample :
    ∃ (μ : Measure Unit) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (F G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (ξ ψ : ℕ → Unit → EuclideanSpace ℝ (Fin 1))
      (s₀ : Iterate (EuclideanSpace ℝ (Fin 1)))
      (Clam Calp Cbet h : ℝ),
      let lam := harmonicStep Clam h
      let alp := harmonicStep Calp h
      let bet := harmonicStep Cbet h
      IsProbabilityMeasure μ ∧
      IsCoupledRoot F G 0 0 ∧
      IsCoupledLipschitz F G H 1 ∧
      IsCoupledStronglyMonotone F G H 0 1 1 ∧
      IsMartingaleDifference ξ ℱ μ ∧
      IsMartingaleDifference ψ ℱ μ ∧
      (∀ k : ℕ, MemLp (ξ k) 2 μ ∧ MemLp (ψ k) 2 μ ∧
        (μ[fun ω ↦ ‖ξ k ω‖ ^ 2 | ℱ k] =ᵐ[μ] fun _ ↦ (0 : ℝ)) ∧
        (μ[fun ω ↦ ‖ψ k ω‖ ^ 2 | ℱ k] =ᵐ[μ] fun _ ↦ (0 : ℝ)) ∧
        ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ = 0 ∧ ∫ ω, ‖ψ k ω‖ ^ 2 ∂μ = 0) ∧
      Cbet = 2 / (1 : ℝ) ∧
      Calp = 64 * (1 : ℝ) ^ 2 * (1 + 1) ^ 4 / (1 * 1 ^ 2) ∧
      Clam = Calp /
        min (1 / (24 * (1 : ℝ)))
          (min (1 / (144 * (1 + 1))) (1 / (192 * 1 ^ 4 * (1 + 1) ^ 2))) ∧
      h = Calp /
        min (1 / 4 : ℝ)
          (min (1 / (32 * 1 ^ 2 * (1 + 1) ^ 2)) (1 / (1 ^ 4 * (1 + 1) ^ 2))) ∧
      1 / 4 < lam 0 ∧
      h ^ 2 *
          (∫ ω, lyapunov F G H 0
            (fastTSAIter F G lam lam alp bet (fun k ↦ ξ k ω) (fun k ↦ ψ k ω) s₀ 0) ∂μ) /
          ((0 : ℝ) + h + 1) ^ 2 +
        Clam ^ 2 * (0 + 0) / ((0 : ℝ) + h + 1) <
      ∫ ω, lyapunov F G H 0
        (fastTSAIter F G lam lam alp bet (fun k ↦ ξ k ω) (fun k ↦ ψ k ω) s₀ 1) ∂μ := by
  refine ⟨Measure.dirac (), errataUnitFiltration,
    (fun x _ ↦ x), (fun _ y ↦ y), (fun _ ↦ 0),
    (fun _ _ ↦ 0), (fun _ _ ↦ 0), ⟨errataUnitVec, 0, 0, 0⟩,
    786432, 1024, 2, 131072, ?_⟩
  dsimp only
  obtain ⟨hroot, hlip, hsm⟩ := id_coupled_assumptions
  refine ⟨inferInstance, hroot, hlip, hsm,
    isMartingaleDifference_zero _ _, isMartingaleDifference_zero _ _, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro k
    have hc0 : (Measure.dirac ())[fun _ : Unit ↦ ‖(0 : E1)‖ ^ 2 | errataUnitFiltration k]
        =ᵐ[Measure.dirac ()] fun _ ↦ (0 : ℝ) := by
      have heq : (fun _ : Unit ↦ ‖(0 : E1)‖ ^ 2) = fun _ ↦ (0 : ℝ) := by funext _; simp
      rw [heq]
      exact Filter.EventuallyEq.of_eq (condExp_const (errataUnitFiltration.le k) (0 : ℝ))
    exact ⟨MemLp.zero, MemLp.zero, hc0, hc0, by simp, by simp⟩
  · rw [harmonicStep_apply]
    norm_num
  · rw [integral_dirac, integral_dirac]
    have hV0 :
        lyapunov (fun x _ ↦ x) (fun _ y ↦ y) (fun _ ↦ 0) 0
          (fastTSAIter (fun x _ ↦ x) (fun _ y ↦ y)
            (harmonicStep 786432 131072) (harmonicStep 786432 131072)
            (harmonicStep 1024 131072) (harmonicStep 2 131072)
            (fun _ ↦ 0) (fun _ ↦ 0) ⟨errataUnitVec, 0, 0, 0⟩ 0) = 1 := by
      simp [lyapunov_apply, fastTSAIter_zero, deltaF_apply, deltaG_apply, xHat_apply, yHat_apply,
        norm_errataUnitVec]
    have hV1 :
        lyapunov (fun x _ ↦ x) (fun _ y ↦ y) (fun _ ↦ 0) 0
          (fastTSAIter (fun x _ ↦ x) (fun _ y ↦ y)
            (harmonicStep 786432 131072) (harmonicStep 786432 131072)
            (harmonicStep 1024 131072) (harmonicStep 2 131072)
            (fun _ ↦ 0) (fun _ ↦ 0) ⟨errataUnitVec, 0, 0, 0⟩ 1) =
          (1 - harmonicStep 786432 131072 0 + harmonicStep 1024 131072 0) ^ 2 +
            (harmonicStep 1024 131072 0) ^ 2 := by
      simp only [fastTSAIter_succ, fastTSAIter_zero, lyapunov_apply, deltaF_apply, deltaG_apply,
        xHat_apply, yHat_apply, fastTSAStep_f, fastTSAStep_g, fastTSAStep_x, fastTSAStep_y,
        smul_zero, add_zero, zero_sub, sub_zero, sub_self, sub_neg_eq_add,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_neg]
      rw [← add_smul, norm_smul, norm_smul, norm_errataUnitVec, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    rw [hV0, hV1, harmonicStep_apply, harmonicStep_apply]
    norm_num

end StepSizeShiftCounterexample

section RemarkMatrixNotDefinite

/-- The `2 × 2` fast-block matrix from the linear coupled-operator example, with entries
`[[-3.5, -8.5], [1, 0]]`. -/
def errataRemarkA11 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -3.5
    | 0, 1 => -8.5
    | 1, 0 => 1
    | 1, 1 => 0

theorem errataRemarkA11_def :
    errataRemarkA11 =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => -3.5
        | 0, 1 => -8.5
        | 1, 0 => 1
        | 1, 1 => 0 := by rfl

@[simp] theorem errataRemarkA11_apply (i j : Fin 2) :
    errataRemarkA11 i j =
      match i, j with
      | 0, 0 => -3.5
      | 0, 1 => -8.5
      | 1, 0 => 1
      | 1, 1 => 0 := by rfl

/-- The linear fast-scale operator `F(x, y) = A₁₁ x + 2 y` on `EuclideanSpace ℝ (Fin 2)` built
from `errataRemarkA11`. -/
noncomputable def errataRemarkFastOp (x y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (errataRemarkA11.mulVec (EuclideanSpace.equiv (Fin 2) ℝ x) +
      (2 : ℝ) • EuclideanSpace.equiv (Fin 2) ℝ y)

theorem errataRemarkFastOp_def :
    errataRemarkFastOp = fun x y ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (errataRemarkA11.mulVec (EuclideanSpace.equiv (Fin 2) ℝ x) +
          (2 : ℝ) • EuclideanSpace.equiv (Fin 2) ℝ y) := by rfl

@[simp] theorem errataRemarkFastOp_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    errataRemarkFastOp x y =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (errataRemarkA11.mulVec (EuclideanSpace.equiv (Fin 2) ℝ x) +
          (2 : ℝ) • EuclideanSpace.equiv (Fin 2) ℝ y) := by rfl

/-- Counterexample showing that `errataRemarkFastOp` is neither strongly monotone nor strongly
anti-monotone in its first argument: the unit vector `v = (0, 1)` satisfies
`⟪v, F(v, 0) - F(0, 0)⟫ = 0`. -/
theorem remark_assumption_matrix_not_definite :
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    v ≠ 0 ∧ ‖v‖ = 1 ∧
      ⟪v, errataRemarkFastOp v 0 - errataRemarkFastOp 0 0⟫_ℝ = 0 ∧
      (¬ ∃ μF > 0, ∀ x z y,
        μF * ‖x - z‖ ^ 2 ≤ ⟪x - z, errataRemarkFastOp x y - errataRemarkFastOp z y⟫_ℝ) ∧
      (¬ ∃ μF > 0, ∀ x z y,
        μF * ‖x - z‖ ^ 2 ≤ ⟪x - z, -(errataRemarkFastOp x y - errataRemarkFastOp z y)⟫_ℝ) := by
  let v : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hv_norm : ‖v‖ = 1 := by simp [v]
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv_norm
    norm_num at hv_norm
  have hinner : ⟪v, errataRemarkFastOp v 0 - errataRemarkFastOp 0 0⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [v, errataRemarkFastOp_apply, Matrix.mulVec, dotProduct]
  refine ⟨hv_ne, hv_norm, hinner, ?_, ?_⟩
  · rintro ⟨μF, hμF, hmono⟩
    have h := hmono v 0 0
    rw [sub_zero, hv_norm, hinner] at h
    norm_num at h
    linarith
  · rintro ⟨μF, hμF, hmono⟩
    have h := hmono v 0 0
    rw [sub_zero, hv_norm, inner_neg_right, hinner, neg_zero] at h
    norm_num at h
    linarith

end RemarkMatrixNotDefinite

end Papers.arxiv_2401_12764
