module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorje C. Brody, Lane P. Hughston,
   "Decoherence Implies Information Gain", arXiv:2402.16740 (v2),
   https://arxiv.org/abs/2402.16740v2, DOI: https://doi.org/10.1103/PhysRevResearch.7.L012040.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16740.Propositions
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration

/-!
# Special Cases, Phase-Independence Counterexample, and Joint Non-Vacuity Witness

Formalization of the post-Proposition 1 regimes in Brody and Hughston, "Decoherence Implies
Information Gain" (`arXiv:2402.16740v2`):
1. Independent probabilities and random phases, including the exact equality criterion and an
   explicit counterexample to the paper's remark at line 294.
2. Maximal information (`mI ≥ σ[X]`), causing off-diagonal density matrix elements to vanish.
3. Constant probabilities (`πᵢ = pᵢ` a.e.) with random phases, giving equality in Cauchy-Schwarz
   while still producing decoherence from phase averaging.
4. A concrete joint non-vacuity witness on `EuclideanSpace ℂ (Fin 2)` and `Bool × Bool`
   simultaneously satisfying all hypotheses and strict conclusions of Propositions 1--4.

## Main declarations

- `indep_meanDensityMatrix_eq_mul`, `indep_meanDensityMatrix_norm_eq`,
  `indep_meanDensityMatrix_norm_eq_left_iff`: factorization and exact equality characterization
  for independent random probabilities and phases.
- `exists_counterexample_indep_phases_strict`: explicit counterexample showing that independence
  of `π` and `φ` does not force equality in `‖ρ_{ij}‖ ≤ E[√(π_i π_j)]`.
- `maximalInfo_condProbRV_eq_indicator`, `maximalInfo_meanDensityMatrix_offDiag_eq_zero`:
  complete off-diagonal dephasing under maximal information `σ[X] ≤ mI`.
- `const_prob_sqrt_integral_eq`, `const_prob_random_phase_decoherence`,
  `const_prob_random_phase_decoherence_of_not_ae_const`, `const_prob_variance_and_entropy_eq`:
  unitary phase-averaged decoherence and unchanged variance/Shannon entropy when `π` is almost
  surely constant.
- `vonNeumannEntropy_pureDensityMatrix_le_meanDensityMatrix`: non-decrease of von Neumann entropy
  from an initial pure state to the mean density matrix.
- `exists_joint_nonvacuity_witness`: concrete joint realization of Propositions 1--4 on a
  nontrivial two-level quantum system with partial information.

## Source correspondence

In `main.tex` (`arXiv:2402.16740v2`):
- Von Neumann entropy non-decrease after transformation (lines 182--186):
  `vonNeumannEntropy_pureDensityMatrix_le_meanDensityMatrix`.
- Independent `π` and `φ` remark (lines 294--295): `indep_meanDensityMatrix_eq_mul`,
  `indep_meanDensityMatrix_norm_eq`, `indep_meanDensityMatrix_norm_eq_left_iff`,
  `exists_counterexample_indep_phases_strict`.
- Maximal information `I = σ[X]` (line 296): `maximalInfo_condProbRV_eq_indicator`,
  `maximalInfo_meanDensityMatrix_offDiag_eq_zero`.
- Constant `π` with random phases (lines 297--303): `const_prob_sqrt_integral_eq`,
  `const_prob_random_phase_decoherence`, `const_prob_random_phase_decoherence_of_not_ae_const`,
  `const_prob_variance_and_entropy_eq`.

## Formalization Notes

* Line 294 claims that if `{π_i}` and `{φ_i}` are independent, the leftmost inequality of
  `\label{inequality for matrix elements of state}` (`|ρ_{ij}| ≤ E[√(π_i π_j)]`) is an equality.
  In fact, under independence `|ρ_{ij}| = E[√(π_i π_j)] · |E[exp(i(φ_i - φ_j))]|`, so equality
  holds if and only if `E[√(π_i π_j)] = 0` or `exp(i(φ_i - φ_j))` is almost surely constant
  (`indep_meanDensityMatrix_norm_eq_left_iff`); `exists_counterexample_indep_phases_strict` gives
  an explicit counterexample with independent `π`, `φ`, linearly independent positive `π`, and
  `‖ρ_{01}‖ = 0 < √3 / 4 = E[√(π_0 π_1)]`.
-/

public section

namespace Papers.arxiv_2402_16740

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace NNReal

section IndependentPhasesAndErratum

variable {ι H Ω : Type*}

/-- Under independence of `π` and `φ`, each `(i, j)` matrix element of `meanDensityMatrix`
factors into `E[√(π_i π_j)] * E[exp(i (φ_i - φ_j))]`. -/
theorem indep_meanDensityMatrix_eq_mul [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [MeasurableSpace Ω] (b : OrthonormalBasis ι ℂ H)
    {π φ : ι → Ω → ℝ} {P : Measure Ω}
    (hπ : ∀ᵐ ω ∂P, ∀ k, 0 ≤ π k ω)
    (hπm : ∀ k, AEStronglyMeasurable (π k) P)
    (hφm : ∀ k, AEStronglyMeasurable (φ k) P)
    (h_ind : IndepFun (fun ω k ↦ π k ω) (fun ω k ↦ φ k ω) P) (i j : ι) :
    meanDensityMatrix b π φ P i j =
      ((∫ ω, Real.sqrt (π i ω * π j ω) ∂P : ℝ) : ℂ) *
        ∫ ω, Complex.exp (Complex.I * ((φ i ω - φ j ω : ℝ) : ℂ)) ∂P := by
  rw [meanDensityMatrix_apply_eq_integral b φ P hπ i j]
  let f : (ι → ℝ) → ℂ := fun v ↦ (Real.sqrt (v i * v j) : ℂ)
  let g : (ι → ℝ) → ℂ := fun u ↦ Complex.exp (Complex.I * ((u i - u j : ℝ) : ℂ))
  have hf_meas : Measurable f :=
    Complex.measurable_ofReal.comp
      (Real.continuous_sqrt.measurable.comp ((measurable_pi_apply i).mul (measurable_pi_apply j)))
  have hg_meas : Measurable g :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul
        (Complex.measurable_ofReal.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))))
  have hfg_ind : (fun ω ↦ f (fun k ↦ π k ω)) ⟂ᵢ[P] (fun ω ↦ g (fun k ↦ φ k ω)) :=
    h_ind.comp hf_meas hg_meas
  have hf_ae : AEStronglyMeasurable (fun ω ↦ f (fun k ↦ π k ω)) P :=
    (Complex.continuous_ofReal.comp Real.continuous_sqrt).comp_aestronglyMeasurable
      ((hπm i).mul (hπm j))
  have hg_ae : AEStronglyMeasurable (fun ω ↦ g (fun k ↦ φ k ω)) P :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).comp_aestronglyMeasurable
      ((hφm i).sub (hφm j))
  have hmul := hfg_ind.integral_fun_mul_eq_mul_integral hf_ae hg_ae
  dsimp only [f, g] at hmul
  have hreal : (∫ x : Ω, ((Real.sqrt (π i x * π j x) : ℝ) : ℂ) ∂P) =
      ((∫ ω : Ω, Real.sqrt (π i ω * π j ω) ∂P : ℝ) : ℂ) := integral_ofReal
  exact hmul.trans (congrArg (· * _) hreal)

/-- Under independence of `π` and `φ`, the magnitude of `meanDensityMatrix b π φ P i j` equals
`E[√(π_i π_j)] * ‖E[exp(i (φ_i - φ_j))]‖`. -/
theorem indep_meanDensityMatrix_norm_eq [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [MeasurableSpace Ω] (b : OrthonormalBasis ι ℂ H)
    {π φ : ι → Ω → ℝ} {P : Measure Ω}
    (hπ : ∀ᵐ ω ∂P, ∀ k, 0 ≤ π k ω)
    (hπm : ∀ k, AEStronglyMeasurable (π k) P)
    (hφm : ∀ k, AEStronglyMeasurable (φ k) P)
    (h_ind : IndepFun (fun ω k ↦ π k ω) (fun ω k ↦ φ k ω) P) (i j : ι) :
    ‖meanDensityMatrix b π φ P i j‖ =
      (∫ ω, Real.sqrt (π i ω * π j ω) ∂P) *
        ‖∫ ω, Complex.exp (Complex.I * ((φ i ω - φ j ω : ℝ) : ℂ)) ∂P‖ := by
  rw [indep_meanDensityMatrix_eq_mul b hπ hπm hφm h_ind i j, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω ↦ Real.sqrt_nonneg _)]

/-- Under independence of `π` and `φ`, equality holds in `‖ρ_{ij}‖ ≤ E[√(π_i π_j)]` if and
only if either `E[√(π_i π_j)] = 0` or `exp(i (φ_i - φ_j))` is almost surely constant. -/
theorem indep_meanDensityMatrix_norm_eq_left_iff [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [MeasurableSpace Ω] (b : OrthonormalBasis ι ℂ H)
    {π φ : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hπ : ∀ᵐ ω ∂P, ∀ k, 0 ≤ π k ω)
    (hπm : ∀ k, AEStronglyMeasurable (π k) P)
    (hφm : ∀ k, AEStronglyMeasurable (φ k) P)
    (h_ind : IndepFun (fun ω k ↦ π k ω) (fun ω k ↦ φ k ω) P) (i j : ι) :
    ‖meanDensityMatrix b π φ P i j‖ = ∫ ω, Real.sqrt (π i ω * π j ω) ∂P ↔
      ∫ ω, Real.sqrt (π i ω * π j ω) ∂P = 0 ∨
        ∃ u : ℂ, ‖u‖ = 1 ∧
          (fun ω ↦ Complex.exp (Complex.I * ((φ i ω - φ j ω : ℝ) : ℂ))) =ᵐ[P] fun _ ↦ u := by
  let U : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * ((φ i ω - φ j ω : ℝ) : ℂ))
  have hU_norm : ∀ ω : Ω, ‖U ω‖ = 1 := fun ω ↦ by
    simp only [U, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hU_ae : AEStronglyMeasurable U P :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).comp_aestronglyMeasurable
      ((hφm i).sub (hφm j))
  have hU_int : Integrable U P :=
    Integrable.of_bound hU_ae 1 (ae_of_all P fun ω ↦ le_of_eq (hU_norm ω))
  have h_int_norm : ∫ ω, ‖U ω‖ ∂P = 1 := by
    simp only [hU_norm, integral_const, smul_eq_mul, MeasureTheory.probReal_univ, mul_one]
  rw [indep_meanDensityMatrix_norm_eq b hπ hπm hφm h_ind i j]
  change (∫ ω, Real.sqrt (π i ω * π j ω) ∂P) * ‖∫ ω, U ω ∂P‖ =
      ∫ ω, Real.sqrt (π i ω * π j ω) ∂P ↔ _
  constructor
  · intro heq
    by_cases hS : ∫ ω, Real.sqrt (π i ω * π j ω) ∂P = 0
    · exact Or.inl hS
    · right
      have hU_eq_one : ‖∫ ω, U ω ∂P‖ = 1 := by
        have hmul : (∫ ω, Real.sqrt (π i ω * π j ω) ∂P) * ‖∫ ω, U ω ∂P‖ =
            (∫ ω, Real.sqrt (π i ω * π j ω) ∂P) * 1 := by
          simpa only [mul_one] using heq
        exact mul_left_cancel₀ hS hmul
      have h_eq_int : ‖∫ ω, U ω ∂P‖ = ∫ ω, ‖U ω‖ ∂P := hU_eq_one.trans h_int_norm.symm
      rcases (norm_integral_eq_integral_norm_iff hU_int).mp h_eq_int with ⟨_, hU0⟩ |
          ⟨u, hu_norm, hU_ray⟩
      · exfalso
        obtain ⟨ω, hω⟩ := hU0.exists
        have h1 : ‖U ω‖ = 0 := by simp [hω]
        linarith [hU_norm ω]
      · refine ⟨u, hu_norm, ?_⟩
        filter_upwards [hU_ray] with ω hω
        change U ω = (‖U ω‖ : ℂ) * u at hω
        rw [hU_norm ω, Complex.ofReal_one, one_mul] at hω
        exact hω
  · rintro (hS | ⟨u, hu_norm, hU_const⟩)
    · rw [hS, zero_mul]
    · have hU_int_eq : ∫ ω, U ω ∂P = u := by
        rw [integral_congr_ae hU_const, integral_const, MeasureTheory.probReal_univ, one_smul]
      rw [hU_int_eq, hu_norm, mul_one]

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (Prod.fst : α × β → α) ⟂ᵢ[μ.prod ν] Prod.snd := by
  rw [ProbabilityTheory.IndepFun_iff]
  rintro t₁ t₂ ⟨s, _, rfl⟩ ⟨t, _, rfl⟩
  have h_inter : (Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' t) = s ×ˢ t := by
    ext ⟨a, b⟩
    simp
  have h1 : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set β) := by
    ext ⟨a, b⟩
    simp
  have h2 : Prod.snd ⁻¹' t = (Set.univ : Set α) ×ˢ t := by
    ext ⟨a, b⟩
    simp
  rw [h_inter, h1, h2, MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.prod_prod,
    MeasureTheory.Measure.prod_prod]
  simp only [measure_univ, mul_one, one_mul]

/-- Counterexample to the remark at line 294 of `arXiv:2402.16740v2`: there exist a probability
space, linearly independent positive random probabilities `π`, and random phases `φ` independent
of `π` satisfying `E[π k] = 1/2`, yet `‖ρ_{01}‖ = 0 < √3 / 4 = E[√(π_0 π_1)]`. -/
theorem exists_counterexample_indep_phases_strict :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (π φ : Fin 2 → Ω → ℝ),
      (∀ ω, IsProbDist (fun k ↦ π k ω)) ∧
      (∀ k, AEStronglyMeasurable (π k) P) ∧
      (∀ k, AEStronglyMeasurable (φ k) P) ∧
      IndepFun (fun ω k ↦ π k ω) (fun ω k ↦ φ k ω) P ∧
      AeLinIndep π P ∧
      (∀ k, ∫ ω, π k ω ∂P = 1 / 2) ∧
      ‖meanDensityMatrix (EuclideanSpace.basisFun (Fin 2) ℂ) π φ P 0 1‖ <
        ∫ ω, Real.sqrt (π 0 ω * π 1 ω) ∂P := by
  let pHalf : unitInterval := ⟨(1 / 2 : ℝ), by norm_num⟩
  let P0 : Measure Bool := ProbabilityTheory.bernoulliMeasure true false pHalf
  let P : Measure (Bool × Bool) := P0.prod P0
  let fπ : Bool → Fin 2 → ℝ := fun a k ↦
    if k = 0 then (if a then 1 / 4 else 3 / 4) else (if a then 3 / 4 else 1 / 4)
  let gφ : Bool → Fin 2 → ℝ := fun b k ↦ if k = 0 then (if b then 0 else Real.pi) else 0
  let π : Fin 2 → Bool × Bool → ℝ := fun k ω ↦ fπ ω.1 k
  let φ : Fin 2 → Bool × Bool → ℝ := fun k ω ↦ gφ ω.2 k
  have h_ind_πφ : IndepFun (fun ω k ↦ π k ω) (fun ω k ↦ φ k ω) P :=
    (indepFun_fst_snd_prod P0 P0).comp
      (Measurable.of_discrete : Measurable fπ) (Measurable.of_discrete : Measurable gφ)
  refine ⟨Bool × Bool, (inferInstance : MeasurableSpace (Bool × Bool)), P, inferInstance,
    π, φ, ?_, ?_, ?_, h_ind_πφ, ?_, ?_, ?_⟩
  · intro ω
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k <;> by_cases h1 : ω.1 <;> simp [π, fπ, h1] <;> norm_num
    · rw [Fin.sum_univ_two]
      by_cases h1 : ω.1 <;> simp [π, fπ, h1] <;> norm_num
  · intro k
    exact MeasureTheory.AEStronglyMeasurable.of_discrete
  · intro k
    exact MeasureTheory.AEStronglyMeasurable.of_discrete
  · have hsum : ∀ᵐ ω ∂P, π 0 ω + π 1 ω = 1 := ae_of_all P fun ω ↦ by
      by_cases h1 : ω.1 <;> simp [π, fπ, h1] <;> norm_num
    rw [aeLinIndep_fin_two_iff_not_ae_const hsum]
    have h_pos : ∀ a : Bool, P0 {a} ≠ 0 := by
      intro a h0
      cases a
      · have hr := ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem
          (x := true) (y := false) pHalf (measurableSet_singleton false) (by simp) rfl
        change P0.real {false} = 1 - (pHalf : ℝ) at hr
        rw [Measure.real, h0, ENNReal.toReal_zero] at hr
        norm_num [pHalf] at hr
      · have hr := ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
          (x := true) (y := false) pHalf (measurableSet_singleton true) rfl (by simp)
        change P0.real {true} = (pHalf : ℝ) at hr
        rw [Measure.real, h0, ENNReal.toReal_zero] at hr
        norm_num [pHalf] at hr
    have h_pair_pos : ∀ a b : Bool, P {(a, b)} ≠ 0 := by
      intro a b h0
      have h_eq : ({(a, b)} : Set (Bool × Bool)) = {a} ×ˢ {b} := by
        ext ⟨u, v⟩
        simp [Prod.ext_iff]
      have hprod : P {(a, b)} = P0 {a} * P0 {b} := by
        rw [h_eq]
        exact MeasureTheory.Measure.prod_prod {a} {b}
      have hmul : P0 {a} * P0 {b} = 0 := hprod.symm.trans h0
      exact (mul_eq_zero.mp hmul).elim (h_pos a) (h_pos b)
    have h_not_const : ∀ k : Fin 2, ¬ ∃ c : ℝ, π k =ᵐ[P] fun _ ↦ c := by
      intro k ⟨c, hc⟩
      have h_zero : P {ω : Bool × Bool | π k ω ≠ c} = 0 := ae_iff.mp hc
      have h_at : ∀ a b : Bool, π k (a, b) = c := by
        intro a b
        by_contra hne
        have hle : P {(a, b)} ≤ P {ω : Bool × Bool | π k ω ≠ c} :=
          measure_mono (Set.singleton_subset_iff.mpr hne)
        rw [h_zero] at hle
        exact h_pair_pos a b (le_antisymm hle bot_le)
      have ht := h_at true true
      have hf := h_at false true
      fin_cases k
      · simp only [π, fπ, Fin.ext_iff, Fin.val_zero, ite_true, Bool.false_eq_true,
          ite_false] at ht hf
        linarith
      · simp only [π, fπ, Fin.ext_iff, Fin.val_zero, Nat.one_ne_zero, ite_false,
          ite_true, Bool.false_eq_true] at ht hf
        linarith
    exact ⟨h_not_const 0, h_not_const 1⟩
  · intro k
    have h_int : Integrable (π k) P := Integrable.of_finite
    rw [MeasureTheory.integral_prod _ h_int]
    have h_inner : ∀ a : Bool, ∫ _y : Bool, π k (a, _y) ∂P0 = fπ a k := fun a ↦ by
      change ∫ _y : Bool, fπ a k ∂P0 = fπ a k
      rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    simp_rw [h_inner]
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    fin_cases k
    · simp only [fπ, Fin.ext_iff, Fin.val_zero, ite_true, Bool.false_eq_true, ite_false,
        smul_eq_mul, pHalf]
      norm_num
    · simp only [fπ, Fin.ext_iff, Fin.val_zero, Nat.one_ne_zero, ite_false, ite_true,
        Bool.false_eq_true, smul_eq_mul, pHalf]
      norm_num
  · have h_nonneg : ∀ᵐ ω ∂P, ∀ k, 0 ≤ π k ω := ae_of_all P fun ω k ↦ by
      fin_cases k <;> by_cases h1 : ω.1 <;> simp [π, fπ, h1] <;> norm_num
    rw [indep_meanDensityMatrix_norm_eq (EuclideanSpace.basisFun (Fin 2) ℂ) h_nonneg
      (fun _ ↦ MeasureTheory.AEStronglyMeasurable.of_discrete)
      (fun _ ↦ MeasureTheory.AEStronglyMeasurable.of_discrete) h_ind_πφ 0 1]
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    have h_phase : ∫ ω, Complex.exp (Complex.I * ((φ 0 ω - φ 1 ω : ℝ) : ℂ)) ∂P = 0 := by
      have h_int : Integrable (fun ω ↦ Complex.exp (Complex.I * ((φ 0 ω - φ 1 ω : ℝ) : ℂ))) P :=
        Integrable.of_finite
      rw [MeasureTheory.integral_prod _ h_int]
      have h_inner : ∀ a : Bool,
          ∫ y : Bool, Complex.exp (Complex.I * ((φ 0 (a, y) - φ 1 (a, y) : ℝ) : ℂ)) ∂P0 = 0 := by
        intro a
        rw [ProbabilityTheory.integral_bernoulliMeasure]
        simp only [φ, gφ, ite_true, h01, ite_false, Bool.false_eq_true, sub_zero,
          Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.real_smul, pHalf]
        have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
          simpa [mul_comm] using Complex.exp_pi_mul_I
        rw [hpi]
        norm_num
      simp_rw [h_inner, MeasureTheory.integral_zero]
    have h_sqrt_pos : 0 < ∫ ω, Real.sqrt (π 0 ω * π 1 ω) ∂P := by
      have h_int : Integrable (fun ω ↦ Real.sqrt (π 0 ω * π 1 ω)) P := Integrable.of_finite
      rw [MeasureTheory.integral_prod _ h_int]
      have h_inner : ∀ a : Bool,
          ∫ _y : Bool, Real.sqrt (π 0 (a, _y) * π 1 (a, _y)) ∂P0 =
            Real.sqrt (fπ a 0 * fπ a 1) := fun a ↦ by
        change ∫ _y : Bool, Real.sqrt (fπ a 0 * fπ a 1) ∂P0 = Real.sqrt (fπ a 0 * fπ a 1)
        rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
      simp_rw [h_inner]
      rw [ProbabilityTheory.integral_bernoulliMeasure]
      simp only [fπ, ite_true, h01, ite_false, Bool.false_eq_true, smul_eq_mul, pHalf]
      positivity
    rw [h_phase, norm_zero, mul_zero]
    exact h_sqrt_pos

end IndependentPhasesAndErratum

section MaximalInfoAndConstantProbs

variable {ι H Ω : Type*}

/-- Under maximal information (`σ[X] ≤ mI`), the conditional probability random variable
`condProbRV P mI X x k` equals the indicator function `1{X = x k}`. -/
theorem maximalInfo_condProbRV_eq_indicator {mI mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hmI : mI ≤ mΩ) {X : Ω → ℝ} (hX : Measurable X)
    (h_max : MeasurableSpace.comap X inferInstance ≤ mI) (x : ι → ℝ) (k : ι) :
    condProbRV P mI X x k = (X ⁻¹' {x k}).indicator (fun _ ↦ (1 : ℝ)) := by
  rw [condProbRV_apply]
  have hsm : StronglyMeasurable[mI] ((X ⁻¹' {x k}).indicator (fun _ ↦ (1 : ℝ))) :=
    ((stronglyMeasurable_const :
        StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun _ ↦ (1 : ℝ))).indicator
      (MeasurableSet.preimage (measurableSet_singleton (x k)) (comap_measurable X))).mono h_max
  have hint : Integrable ((X ⁻¹' {x k}).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (hX (measurableSet_singleton (x k)))
  exact MeasureTheory.condExp_of_stronglyMeasurable hmI hsm hint

/-- When `σ[X] ≤ mI` (in particular for maximal information `mI = σ[X]`), all off-diagonal
elements of `meanDensityMatrix` vanish identically. -/
theorem maximalInfo_meanDensityMatrix_offDiag_eq_zero [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {mI mΩ : MeasurableSpace Ω} (b : OrthonormalBasis ι ℂ H)
    (P : Measure Ω) [IsProbabilityMeasure P] (hmI : mI ≤ mΩ) {X : Ω → ℝ} (hX : Measurable X)
    (h_max : MeasurableSpace.comap X inferInstance ≤ mI) {x : ι → ℝ}
    (hx : Function.Injective x) (φ : ι → Ω → ℝ) {i j : ι} (hij : i ≠ j) :
    meanDensityMatrix b (condProbRV P mI X x) φ P i j = 0 := by
  have h_nonneg : ∀ᵐ ω ∂P, ∀ k, 0 ≤ condProbRV P mI X x k ω :=
    ae_all_iff.mpr fun k ↦ condProbRV_nonneg_ae P X x k
  rw [meanDensityMatrix_apply_eq_integral b φ P h_nonneg i j,
    maximalInfo_condProbRV_eq_indicator hmI hX h_max x i,
    maximalInfo_condProbRV_eq_indicator hmI hX h_max x j]
  have hzero : (fun ω ↦ (Real.sqrt
      (((X ⁻¹' {x i}).indicator (fun _ ↦ (1 : ℝ)) ω) *
        ((X ⁻¹' {x j}).indicator (fun _ ↦ (1 : ℝ)) ω)) : ℂ) *
      Complex.exp (Complex.I * ((φ i ω - φ j ω : ℝ) : ℂ))) = fun _ ↦ (0 : ℂ) := by
    ext ω
    by_cases hi : ω ∈ X ⁻¹' {x i}
    · have hj : ω ∉ X ⁻¹' {x j} := by
        intro hj
        apply hij
        apply hx
        have h1 : X ω = x i := by simpa using hi
        have h2 : X ω = x j := by simpa using hj
        exact h1.symm.trans h2
      simp [hi, hj]
    · simp [hi]
  rw [hzero, MeasureTheory.integral_zero]

/-- If the random probabilities `π` are almost surely constant (`π k =ᵐ p k`), then equality
holds in the square-root Cauchy-Schwarz bound: `E[√(π_i π_j)] = √(p_i p_j) = ‖r_{ij}‖`. -/
theorem const_prob_sqrt_integral_eq [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace Ω] (b : OrthonormalBasis ι ℂ H) {π : ι → Ω → ℝ} {p : ι → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hp : ∀ k, 0 ≤ p k)
    (h_const : ∀ k, π k =ᵐ[P] fun _ ↦ p k) (θ : ι → ℝ) (i j : ι) :
    ∫ ω, Real.sqrt (π i ω * π j ω) ∂P = Real.sqrt (p i * p j) ∧
      Real.sqrt (p i * p j) = ‖pureDensityMatrix b (stateVector b p θ) i j‖ := by
  have hae : (fun ω ↦ Real.sqrt (π i ω * π j ω)) =ᵐ[P] fun _ ↦ Real.sqrt (p i * p j) := by
    filter_upwards [h_const i, h_const j] with ω hi hj
    rw [hi, hj]
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul]
  exact ⟨rfl, (norm_pureDensityMatrix_stateVector_apply b hp θ i j).symm⟩

/-- Even when `π` is almost surely constant (`π k =ᵐ p k`) on a probability space with
`AEStronglyMeasurable` phases `φ`, random phases satisfying `‖E[exp(i (φ_i - φ_j))]‖ < 1` still
produce strict decoherence (`‖ρ_{ij}‖ < ‖r_{ij}‖`). -/
theorem const_prob_random_phase_decoherence [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [MeasurableSpace Ω] (b : OrthonormalBasis ι ℂ H)
    {π φ : ι → Ω → ℝ} {p : ι → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hp : ∀ k, 0 ≤ p k) (h_const : ∀ k, π k =ᵐ[P] fun _ ↦ p k)
    (hφm : ∀ k, AEStronglyMeasurable (φ k) P) (i j : ι)
    (hpi : 0 < p i) (hpj : 0 < p j)
    (h_phase : ‖∫ ω, Complex.exp (Complex.I * ((φ i ω - φ j ω : ℝ) : ℂ)) ∂P‖ < 1)
    (θ : ι → ℝ) :
    ‖meanDensityMatrix b π φ P i j‖ < ‖pureDensityMatrix b (stateVector b p θ) i j‖ := by
  have hπ_nonneg : ∀ᵐ ω ∂P, ∀ k, 0 ≤ π k ω := by
    rw [ae_all_iff]
    intro k
    filter_upwards [h_const k] with ω hω
    rw [hω]
    exact hp k
  have hπm : ∀ k, AEStronglyMeasurable (π k) P := fun k ↦
    aestronglyMeasurable_const.congr (h_const k).symm
  have hae_pi : (fun _ : Ω ↦ p) =ᵐ[P] fun ω k ↦ π k ω := by
    filter_upwards [ae_all_iff.mpr h_const] with ω hω
    exact (funext hω).symm
  have h_ind : IndepFun (fun ω k ↦ π k ω) (fun ω k ↦ φ k ω) P :=
    (ProbabilityTheory.indepFun_const_left p (fun ω k ↦ φ k ω)).congr hae_pi Filter.EventuallyEq.rfl
  obtain ⟨h_sqrt, h_norm⟩ := const_prob_sqrt_integral_eq b hp h_const θ i j
  rw [indep_meanDensityMatrix_norm_eq b hπ_nonneg hπm hφm h_ind i j, h_sqrt, ← h_norm]
  exact mul_lt_of_lt_one_right (Real.sqrt_pos.mpr (mul_pos hpi hpj)) h_phase

/-- When `π` is almost surely constant (`π k =ᵐ p k`) on a probability space and the relative
phase factor `exp(i (φ_i - φ_j))` is not almost surely constant, phase averaging yields strict
off-diagonal decoherence (`‖ρ_{ij}‖ < ‖r_{ij}‖`). -/
theorem const_prob_random_phase_decoherence_of_not_ae_const [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [MeasurableSpace Ω] (b : OrthonormalBasis ι ℂ H)
    {π φ : ι → Ω → ℝ} {p : ι → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hp : ∀ k, 0 ≤ p k) (h_const : ∀ k, π k =ᵐ[P] fun _ ↦ p k)
    (hφm : ∀ k, AEStronglyMeasurable (φ k) P) (i j : ι)
    (hpi : 0 < p i) (hpj : 0 < p j)
    (h_not_const : ¬ ∃ u : ℂ,
      (fun ω ↦ Complex.exp (Complex.I * ((φ i ω - φ j ω : ℝ) : ℂ))) =ᵐ[P] fun _ ↦ u)
    (θ : ι → ℝ) :
    ‖meanDensityMatrix b π φ P i j‖ < ‖pureDensityMatrix b (stateVector b p θ) i j‖ := by
  let U : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * ((φ i ω - φ j ω : ℝ) : ℂ))
  have hU_norm : ∀ ω : Ω, ‖U ω‖ = 1 := fun ω ↦ by
    simp only [U, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hU_ae : AEStronglyMeasurable U P :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).comp_aestronglyMeasurable
      ((hφm i).sub (hφm j))
  have hU_int : Integrable U P :=
    Integrable.of_bound hU_ae 1 (ae_of_all P fun ω ↦ le_of_eq (hU_norm ω))
  have h_int_norm : ∫ ω, ‖U ω‖ ∂P = 1 := by
    simp only [hU_norm, integral_const, smul_eq_mul, MeasureTheory.probReal_univ, mul_one]
  have h_le : ‖∫ ω, U ω ∂P‖ ≤ 1 := by
    simpa only [h_int_norm] using norm_integral_le_integral_norm_complex U P
  have h_lt : ‖∫ ω, U ω ∂P‖ < 1 := by
    refine lt_of_le_of_ne h_le fun heq ↦ ?_
    have h_eq_int : ‖∫ ω, U ω ∂P‖ = ∫ ω, ‖U ω‖ ∂P := heq.trans h_int_norm.symm
    rcases (norm_integral_eq_integral_norm_iff hU_int).mp h_eq_int with ⟨_, hU0⟩ |
        ⟨u, _, hU_ray⟩
    · obtain ⟨ω, hω⟩ := hU0.exists
      have h1 : ‖U ω‖ = 0 := by simp [hω]
      linarith [hU_norm ω]
    · refine h_not_const ⟨u, ?_⟩
      filter_upwards [hU_ray] with ω hω
      change U ω = (‖U ω‖ : ℂ) * u at hω
      rw [hU_norm ω, Complex.ofReal_one, one_mul] at hω
      exact hω
  exact const_prob_random_phase_decoherence b hp h_const hφm i j hpi hpj h_lt θ

/-- When the probabilities `π` are almost surely constant (`π k =ᵐ p k`), even if random phases
induce decoherence, both expected observable variance and expected Shannon entropy remain unchanged
from the initial state (`\label{basic inequality}` / lines 297--303). -/
theorem const_prob_variance_and_entropy_eq [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [MeasurableSpace Ω] (b : OrthonormalBasis ι ℂ H) (x : ι → ℝ)
    {π : ι → Ω → ℝ} (φ : ι → Ω → ℝ) {p : ι → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hp : IsProbDist p) (h_const : ∀ k, π k =ᵐ[P] fun _ ↦ p k) (θ : ι → ℝ) :
    (∫ ω, QuantumInformation.variance (observableOp b x)
        (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω)) ∂P =
      QuantumInformation.variance (observableOp b x) (stateVector b p θ)) ∧
      (∫ ω, InformationTheory.finiteShannonEntropy (fun k ↦ π k ω) ∂P =
        InformationTheory.finiteShannonEntropy p) := by
  have h_all : ∀ᵐ ω ∂P, ∀ k, π k ω = p k := ae_all_iff.mpr h_const
  have hae_var : (fun ω ↦ QuantumInformation.variance (observableOp b x)
      (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω))) =ᵐ[P]
      fun _ ↦ QuantumInformation.variance (observableOp b x) (stateVector b p θ) := by
    filter_upwards [h_all] with ω hω
    have h_eq : (fun k ↦ π k ω) = p := funext hω
    rw [h_eq, variance_observableOp_stateVector b x hp,
      variance_observableOp_stateVector b x hp]
  have hae_ent : (fun ω ↦ InformationTheory.finiteShannonEntropy (fun k ↦ π k ω)) =ᵐ[P]
      fun _ ↦ InformationTheory.finiteShannonEntropy p := by
    filter_upwards [h_all] with ω hω
    have h_eq : (fun k ↦ π k ω) = p := funext hω
    rw [h_eq]
  refine ⟨?_, ?_⟩
  · rw [integral_congr_ae hae_var, integral_const, smul_eq_mul, MeasureTheory.probReal_univ,
      one_mul]
  · rw [integral_congr_ae hae_ent, integral_const, smul_eq_mul, MeasureTheory.probReal_univ,
      one_mul]

/-- The von Neumann entropy of the mean density matrix `meanDensityMatrix b π φ P` is always at
least the von Neumann entropy of the initial pure state (which equals `0`). -/
theorem vonNeumannEntropy_pureDensityMatrix_le_meanDensityMatrix [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace Ω]
    (b : OrthonormalBasis ι ℂ H) {π φ : ι → Ω → ℝ} {p : ι → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hp : IsProbDist p) (hπ : ∀ᵐ ω ∂P, IsProbDist (fun k ↦ π k ω))
    (hπm : ∀ k, AEStronglyMeasurable (π k) P) (hφm : ∀ k, AEStronglyMeasurable (φ k) P)
    (θ : ι → ℝ) :
    Matrix.vonNeumannEntropy (pureDensityMatrix b (stateVector b p θ)) ≤
      Matrix.vonNeumannEntropy (meanDensityMatrix b π φ P) := by
  rw [vonNeumannEntropy_pureDensityMatrix_eq_zero b (isNormalizedState_stateVector b hp θ)]
  exact (isDensityMatrix_meanDensityMatrix b hπ hπm hφm).vonNeumannEntropy_nonneg

end MaximalInfoAndConstantProbs

section JointNonVacuityWitness

@[instance_reducible]
private def prodFstSigma : MeasurableSpace (Bool × Bool) :=
  @MeasurableSpace.comap (Bool × Bool) Bool Prod.fst inferInstance

/-- Joint non-vacuity witness on a nontrivial two-level quantum system `EuclideanSpace ℂ (Fin 2)`
and product coin space `Bool × Bool`: conditioning on the first coordinate `mI = σ[Prod.fst]`
for `X = 1{(true, true)}` satisfies every hypothesis and strict conclusion of Propositions 1, 2,
3, and 4 simultaneously. -/
theorem exists_joint_nonvacuity_witness :
    ∃ (Ω : Type) (mI mΩ : MeasurableSpace Ω) (_ : mI ≤ mΩ) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Ω → ℝ) (x : Fin 2 → ℝ) (φ : Fin 2 → Ω → ℝ)
      (θ : Fin 2 → ℝ),
      let b := EuclideanSpace.basisFun (Fin 2) ℂ
      let π := condProbRV P mI X x
      let p : Fin 2 → ℝ := fun k ↦ P.real (X ⁻¹' {x k})
      Function.Injective x ∧
      Measurable X ∧
      (∀ ω, X ω ∈ Set.range x) ∧
      ¬ Indep (MeasurableSpace.comap X inferInstance) mI P ∧
      AeLinIndep π P ∧
      (∀ k, ∫ ω, π k ω ∂P = p k) ∧
      IsProbDist p ∧
      QuantumInformation.IsNormalizedState (stateVector b p θ) ∧
      (meanDensityMatrix b π φ P).IsDensityMatrix ∧
      ‖meanDensityMatrix b π φ P 0 1‖ <
        ‖pureDensityMatrix b (stateVector b p θ) 0 1‖ ∧
      ∫ ω, QuantumInformation.variance (observableOp b x)
          (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω)) ∂P <
        QuantumInformation.variance (observableOp b x) (stateVector b p θ) ∧
      ∫ ω, InformationTheory.finiteShannonEntropy (fun k ↦ π k ω) ∂P <
        InformationTheory.finiteShannonEntropy p := by
  let pHalf : unitInterval := ⟨(1 / 2 : ℝ), by norm_num⟩
  let P0 : Measure Bool := ProbabilityTheory.bernoulliMeasure true false pHalf
  let P : Measure (Bool × Bool) := P0.prod P0
  have hmI : prodFstSigma ≤ Prod.instMeasurableSpace :=
    (measurable_fst : Measurable (Prod.fst : Bool × Bool → Bool)).comap_le
  let X : Bool × Bool → ℝ := fun ω ↦ if ω.1 ∧ ω.2 then 1 else 0
  let x : Fin 2 → ℝ := ![0, 1]
  let φ : Fin 2 → Bool × Bool → ℝ := fun _ _ ↦ 0
  let θ : Fin 2 → ℝ := ![0, 0]
  have hx : Function.Injective x := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [x]
  have hX : Measurable X := Measurable.of_discrete
  have hX_range : ∀ ω, X ω ∈ Set.range x := by
    intro ⟨a, b⟩
    cases a <;> cases b
    · exact ⟨0, by simp [X, x]⟩
    · exact ⟨0, by simp [X, x]⟩
    · exact ⟨0, by simp [X, x]⟩
    · exact ⟨1, by simp [X, x]⟩
  have h_not_indep : ¬ Indep (MeasurableSpace.comap X inferInstance) prodFstSigma P := by
    intro h_ind
    rw [ProbabilityTheory.Indep_iff] at h_ind
    have ht1 : MeasurableSet[MeasurableSpace.comap X inferInstance] (X ⁻¹' ({1} : Set ℝ)) :=
      ⟨{1}, measurableSet_singleton 1, rfl⟩
    have ht2 : MeasurableSet[prodFstSigma] (Prod.fst ⁻¹' ({true} : Set Bool)) :=
      ⟨{true}, measurableSet_singleton true, rfl⟩
    have h_eq := h_ind _ _ ht1 ht2
    have h_s1 : X ⁻¹' ({1} : Set ℝ) = ({true} : Set Bool) ×ˢ ({true} : Set Bool) := by
      ext ⟨a, b⟩
      cases a <;> cases b <;> simp [X]
    have h_s2 : Prod.fst ⁻¹' ({true} : Set Bool) =
        ({true} : Set Bool) ×ˢ (Set.univ : Set Bool) := by
      ext ⟨a, b⟩
      simp
    have h_inter : (X ⁻¹' ({1} : Set ℝ)) ∩ (Prod.fst ⁻¹' ({true} : Set Bool)) =
        ({true} : Set Bool) ×ˢ ({true} : Set Bool) := by
      rw [h_s1, h_s2]
      ext ⟨a, b⟩
      simp
    rw [h_inter, h_s1, h_s2] at h_eq
    simp_rw [show P = P0.prod P0 from rfl, MeasureTheory.Measure.prod_prod] at h_eq
    simp only [measure_univ, mul_one] at h_eq
    have h_true_enn : P0 {true} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem
        (x := true) (y := false) pHalf (measurableSet_singleton true) rfl (by simp)]
      congr 1
    rw [h_true_enn] at h_eq
    have h_eq_real := congrArg ENNReal.toReal h_eq
    norm_num at h_eq_real
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have h_indep : AeLinIndep (condProbRV P prodFstSigma X x) P :=
    aeLinIndep_condProbRV_fin_two_of_not_indep hmI hX hx hX_range h_not_indep
  have h_mean : ∀ k, ∫ ω, condProbRV P prodFstSigma X x k ω ∂P = P.real (X ⁻¹' {x k}) :=
    fun k ↦ integral_condProbRV_eq hmI hX x k
  have h_ae_prob := ae_isProbDist_condProbRV (P := P) hmI hX hx hX_range
  have h_meas_π : ∀ k, AEStronglyMeasurable (condProbRV P prodFstSigma X x k) P :=
    fun k ↦ aestronglyMeasurable_condProbRV hmI X x k
  have hp : IsProbDist (fun k ↦ P.real (X ⁻¹' {x k})) :=
    isProbDist_of_ae_isProbDist_integral h_ae_prob h_meas_π h_mean
  refine ⟨Bool × Bool, prodFstSigma, Prod.instMeasurableSpace, hmI, P, inferInstance, X, x, φ, θ,
    hx, hX, hX_range, h_not_indep, h_indep, h_mean, hp, ?_, ?_, ?_, ?_, ?_⟩
  · exact isNormalizedState_stateVector b hp θ
  · exact isDensityMatrix_meanDensityMatrix b h_ae_prob h_meas_π
      (fun _ ↦ aestronglyMeasurable_const)
  · exact proposition1_fin_two b P hmI hX hx hX_range φ
      (fun _ ↦ aestronglyMeasurable_const) h_not_indep θ (by decide)
  · exact proposition3 b hx φ h_ae_prob h_meas_π h_indep h_mean θ
  · exact proposition4 h_ae_prob h_meas_π h_indep h_mean

end JointNonVacuityWitness

end Papers.arxiv_2402_16740
