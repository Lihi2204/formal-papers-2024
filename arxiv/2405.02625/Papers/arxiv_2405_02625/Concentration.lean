module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Padilla-Garza, Luke Peilen, Eric
   Thoma, "Emergence of a Poisson process in weakly interacting particle systems",
   arXiv:2405.02625, https://arxiv.org/abs/2405.02625. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02625.Defs
public import Papers.arxiv_2405_02625.Equilibrium
public import Papers.arxiv_2405_02625.ThermalEquilibrium

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Concentration Bounds and Laplace Asymptotics for Potential Field Fluctuations

Formalizes Sections 4 and 5 (Propositions 2.3 and 2.4) of Padilla-Garza, Peilen, and Thoma
(`arXiv:2405.02625`):
- **Proposition 2.3** (`concentration_potentialField`, `\label{prop:concentration}`): sub-Gaussian
  concentration of linear combinations of potential-field fluctuations
  `∑ i : Fin k, (h^{emp_N}(y i) - h^{μ_θ}(y i))` under the `N`-particle Gibbs measure
  `gibbsMeasure g V N β`;
- **Proposition 2.4** (`laplace_potentialField_asymptotic`, `\label{prop:laplace}`): Laplace
  transform asymptotics of `exp(-N β ∑ i : Fin k, h^{emp_N}(y i))` around the thermal equilibrium
  field `h^{μ_θ}` with explicit multiplicative and additive error bounds.

## Main declarations

- `Papers.«arxiv-2405.02625».remainderFunctional_add_diag_eq_fourier`: Fourier representation of
  `F_N(X_N, μ) + N⁻¹ g(0)` as `∫ ‖ℱ(emp_N)(ξ) - ℱ(μ)(ξ)‖^2 Re(ℱ g(ξ)) dξ`.
- `Papers.«arxiv-2405.02625».potentialField_sub_sq_le`: deterministic coercivity bound
  `|h^{emp_N}(y) - h^μ(y)|^2 ≤ g(0) (F_N(X_N, μ) + N⁻¹ g(0))`.
- `Papers.«arxiv-2405.02625».concentration_potentialField`: Proposition 2.3 concentration bound.
- `Papers.«arxiv-2405.02625».laplace_potentialField_asymptotic`: Proposition 2.4 Laplace
  asymptotics.

## Source correspondence

- `main.tex` (`arXiv:2405.02625`):
  - Section 2 & Section 4, Proposition 2.3 (`\label{prop:concentration}`):
    `concentration_potentialField`.
  - Section 2 & Section 5, Proposition 2.4 (`\label{prop:laplace}`):
    `laplace_potentialField_asymptotic` (with the `β` factor in `|\log M_N|` and `|A_N|`
    matching `N β ε` in Section 5).
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ENNReal Finset FourierTransform NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_02625

/-! ### Fourier representation of the remainder functional and field coercivity -/

section FieldCoercivity

variable {d : ℕ}

private noncomputable def measureChar (μ : Measure (Space d)) (ξ : Space d) : ℂ :=
  ∫ x : Space d, (𝐞 (-⟪x, ξ⟫) : ℂ) ∂μ

private lemma integrable_char (μ : Measure (Space d)) [IsFiniteMeasure μ] (ξ : Space d) :
    Integrable (fun x : Space d ↦ (𝐞 (-⟪x, ξ⟫) : ℂ)) μ := by
  have hcont : Continuous fun x : Space d ↦ (𝐞 (-⟪x, ξ⟫) : ℂ) := by fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
  simp [Circle.norm_coe]

private lemma norm_measureChar_le (μ : Measure (Space d)) [IsFiniteMeasure μ] (ξ : Space d) :
    ‖measureChar μ ξ‖ ≤ μ.real Set.univ := by
  have h1 : ‖∫ x : Space d, (𝐞 (-⟪x, ξ⟫) : ℂ) ∂μ‖ ≤ (1 : ℝ) * μ.real Set.univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ fun x : Space d ↦ by simp [Circle.norm_coe])
  simpa [measureChar] using h1

private lemma continuous_measureChar (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    Continuous (measureChar μ) := by
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro ξ
    exact (integrable_char μ ξ).aestronglyMeasurable
  · intro ξ
    exact ae_of_all _ fun x ↦ by simp [Circle.norm_coe]
  · refine ae_of_all _ fun x ↦ ?_
    fun_prop

private lemma integrable_kernel_sub {g : Space d → ℝ} (hg : IsWeaklyInteracting g)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun p : Space d × Space d ↦ g (p.1 - p.2)) (μ.prod ν) := by
  have hmeas : AEStronglyMeasurable (fun p : Space d × Space d ↦ g (p.1 - p.2)) (μ.prod ν) :=
    (hg.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  refine Integrable.of_bound hmeas (g 0) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]
  exact hg.le_zero _

private lemma fourier_kernel_eq_ofReal_re {g : Space d → ℝ} (hg : IsWeaklyInteracting g)
    (ξ : Space d) :
    𝓕 (fun x ↦ (g x : ℂ)) ξ = ((𝓕 (fun x ↦ (g x : ℂ)) ξ).re : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [hg.fourier_im_eq_zero ξ]

private lemma cross_interaction_fourier {g : Space d → ℝ} (hg : IsWeaklyInteracting g)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫ p : Space d × Space d, g (p.1 - p.2) ∂(μ.prod ν)) =
      ∫ ξ : Space d,
        (starRingEnd ℂ (measureChar μ ξ) * measureChar ν ξ).re *
          (𝓕 (fun x ↦ (g x : ℂ)) ξ).re := by
  have hprod_fin : IsFiniteMeasure (μ.prod ν) := inferInstance
  have hF_meas : AEStronglyMeasurable
      (fun q : (Space d × Space d) × Space d ↦
        (𝐞 ⟪q.2, q.1.1 - q.1.2⟫) • 𝓕 (fun y ↦ (g y : ℂ)) q.2) ((μ.prod ν).prod volume) := by
    have h1 : Continuous fun q : (Space d × Space d) × Space d ↦
        (𝐞 ⟪q.2, q.1.1 - q.1.2⟫ : ℂ) := by fun_prop
    have h2 : AEStronglyMeasurable
        (fun q : (Space d × Space d) × Space d ↦ 𝓕 (fun y ↦ (g y : ℂ)) q.2)
        ((μ.prod ν).prod volume) :=
      hg.fourier_integrable.aestronglyMeasurable.comp_snd
    have hmul : AEStronglyMeasurable
        (fun q : (Space d × Space d) × Space d ↦
          (𝐞 ⟪q.2, q.1.1 - q.1.2⟫ : ℂ) * 𝓕 (fun y ↦ (g y : ℂ)) q.2) ((μ.prod ν).prod volume) :=
      h1.aestronglyMeasurable.mul h2
    simpa only [Circle.smul_def, smul_eq_mul] using hmul
  have hF_dom : Integrable
      (fun q : (Space d × Space d) × Space d ↦ ‖𝓕 (fun y ↦ (g y : ℂ)) q.2‖)
      ((μ.prod ν).prod volume) := by
    simpa using (integrable_const (μ := μ.prod ν) (1 : ℝ)).mul_prod hg.fourier_integrable.norm
  have hF_int : Integrable
      (fun q : (Space d × Space d) × Space d ↦
        (𝐞 ⟪q.2, q.1.1 - q.1.2⟫) • 𝓕 (fun y ↦ (g y : ℂ)) q.2) ((μ.prod ν).prod volume) := by
    refine hF_dom.mono' hF_meas (ae_of_all _ fun q ↦ ?_)
    simp [Circle.norm_smul]
  have hc : ((∫ p : Space d × Space d, g (p.1 - p.2) ∂(μ.prod ν) : ℝ) : ℂ) =
      ∫ ξ : Space d,
        (starRingEnd ℂ (measureChar μ ξ) * measureChar ν ξ) * 𝓕 (fun y ↦ (g y : ℂ)) ξ := by
    have hcoe : ((∫ p : Space d × Space d, g (p.1 - p.2) ∂(μ.prod ν) : ℝ) : ℂ) =
        ∫ p : Space d × Space d, (g (p.1 - p.2) : ℂ) ∂(μ.prod ν) :=
      (integral_ofReal (f := fun p : Space d × Space d ↦ g (p.1 - p.2))).symm
    rw [hcoe]
    conv_lhs =>
      arg 2
      ext p
      rw [hg.eq_integral_fourier (p.1 - p.2)]
    rw [integral_integral_swap hF_int]
    congr 1 with ξ
    have hsplit : ∀ p : Space d × Space d,
        (𝐞 ⟪ξ, p.1 - p.2⟫) • 𝓕 (fun y ↦ (g y : ℂ)) ξ =
          ((𝐞 ⟪p.1, ξ⟫ : ℂ) * (𝐞 (-⟪p.2, ξ⟫) : ℂ)) * 𝓕 (fun y ↦ (g y : ℂ)) ξ := by
      intro p
      have harg : ⟪ξ, p.1 - p.2⟫ = ⟪p.1, ξ⟫ + -⟪p.2, ξ⟫ := by
        rw [real_inner_comm, inner_sub_left, sub_eq_add_neg]
      rw [Circle.smul_def, smul_eq_mul, harg, AddChar.map_add_eq_mul, Circle.coe_mul]
    simp_rw [hsplit]
    rw [integral_mul_const,
      integral_prod_mul (fun x : Space d ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) (fun y : Space d ↦ (𝐞 (-⟪y, ξ⟫) : ℂ))]
    congr 2
    have hconj : ∀ x : Space d, (𝐞 ⟪x, ξ⟫ : ℂ) = starRingEnd ℂ (𝐞 (-⟪x, ξ⟫) : ℂ) := by
      intro x
      simp [AddChar.map_neg_eq_inv]
    simp_rw [hconj, integral_conj]
    rfl
  have hre := congrArg Complex.re hc
  rw [ofReal_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm] at hre
  · rw [hre]
    congr 1 with ξ
    dsimp only [Complex.reCLM_apply]
    nth_rw 1 [fourier_kernel_eq_ofReal_re hg ξ]
    rw [mul_comm, Complex.re_ofReal_mul, mul_comm]
  · refine (hg.fourier_integrable.norm.const_mul (μ.real Set.univ * ν.real Set.univ)).mono' ?_ ?_
    · have hcont := (continuous_measureChar μ).star.mul (continuous_measureChar ν)
      exact hcont.aestronglyMeasurable.mul hg.fourier_integrable.aestronglyMeasurable
    · refine ae_of_all _ fun ξ ↦ ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      gcongr
      · exact norm_measureChar_le μ ξ
      · exact norm_measureChar_le ν ξ

private lemma empiricalMeasure_isProbabilityMeasure {N : ℕ} (hN : 1 ≤ N)
    (X : Fin N → Space d) : IsProbabilityMeasure (empiricalMeasure X) := by
  refine ⟨?_⟩
  rw [empiricalMeasure_def, smul_apply, smul_eq_mul]
  have hsum : ∀ s : Finset (Fin N), (∑ i ∈ s, Measure.dirac (X i)) Set.univ = (s.card : ℝ≥0∞) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, ih, Finset.card_insert_of_notMem ha,
        Nat.cast_add, Nat.cast_one, add_comm]
  rw [hsum Finset.univ, Finset.card_univ, Fintype.card_fin]
  have hNne : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ENNReal.inv_mul_cancel hNne (ENNReal.natCast_ne_top N)

private lemma integral_empiricalMeasure {N : ℕ} (X : Fin N → Space d) (f : Space d → ℝ) :
    ∫ x : Space d, f x ∂empiricalMeasure X = (N : ℝ)⁻¹ * ∑ i : Fin N, f (X i) := by
  rw [empiricalMeasure_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul]
  congr 1
  have hint_fin : ∀ s : Finset (Fin N), Integrable f (∑ i ∈ s, Measure.dirac (X i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact integrable_add_measure.mpr ⟨integrable_dirac (by norm_num), ih⟩
  have hsum : ∀ s : Finset (Fin N),
      (∫ x : Space d, f x ∂∑ i ∈ s, Measure.dirac (X i)) = ∑ i ∈ s, f (X i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        integral_add_measure (integrable_dirac (by norm_num)) (hint_fin s), integral_dirac, ih]
  exact hsum Finset.univ

private lemma potentialField_empiricalMeasure {N : ℕ}
    (g : Space d → ℝ) (X : Fin N → Space d) (y : Space d) :
    potentialField g (empiricalMeasure X) y = (N : ℝ)⁻¹ * ∑ i : Fin N, g (y - X i) := by
  rw [potentialField_def, integral_empiricalMeasure]

private lemma interactionEnergy_empiricalMeasure {N : ℕ} (hN : 1 ≤ N)
    {g : Space d → ℝ} (hg : IsWeaklyInteracting g) (X : Fin N → Space d) :
    interactionEnergy g (empiricalMeasure X) =
      ((N : ℝ) ^ 2)⁻¹ * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
        (N : ℝ)⁻¹ * g 0 := by
  have _ := empiricalMeasure_isProbabilityMeasure hN X
  rw [interactionEnergy_def, integral_prod _ (integrable_kernel_sub hg _ _)]
  have hinner : ∀ x : Space d,
      (∫ y : Space d, g (x - y) ∂empiricalMeasure X) = (N : ℝ)⁻¹ * ∑ j : Fin N, g (x - X j) :=
    fun x ↦ potentialField_empiricalMeasure g X x
  simp_rw [hinner]
  rw [integral_const_mul, integral_empiricalMeasure]
  have hsplit_diag : (∑ i : Fin N, ∑ j : Fin N, g (X i - X j)) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) + (N : ℝ) * g 0 := by
    have hdiag : (N : ℝ) * g 0 = ∑ _ : Fin N, g 0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    conv_rhs => rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sub_self, add_comm]
  rw [hsplit_diag]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hNne]

/-- **Fourier representation of the remainder functional.**
For `1 ≤ N` and any probability measure `μ`,
`F_N(X_N, μ) + N⁻¹ g(0) = ∫ ‖ℱ(emp_N)(ξ) - ℱ(μ)(ξ)‖^2 Re(ℱ g(ξ)) dξ`. -/
theorem remainderFunctional_add_diag_eq_fourier {N : ℕ} (hN : 1 ≤ N)
    {g : Space d → ℝ} (hg : IsWeaklyInteracting g) (μ : Measure (Space d))
    [IsProbabilityMeasure μ] (X : Fin N → Space d) :
    remainderFunctional g μ X + (N : ℝ)⁻¹ * g 0 =
      ∫ ξ : Space d,
        ‖(∫ x : Space d, (𝐞 (-⟪x, ξ⟫) : ℂ) ∂empiricalMeasure X) -
          (∫ x : Space d, (𝐞 (-⟪x, ξ⟫) : ℂ) ∂μ)‖ ^ 2 *
          (𝓕 (fun x ↦ (g x : ℂ)) ξ).re := by
  have _ := empiricalMeasure_isProbabilityMeasure hN X
  change remainderFunctional g μ X + (N : ℝ)⁻¹ * g 0 =
    ∫ ξ : Space d,
      ‖measureChar (empiricalMeasure X) ξ - measureChar μ ξ‖ ^ 2 *
        (𝓕 (fun x ↦ (g x : ℂ)) ξ).re
  have hrem_eq : remainderFunctional g μ X + (N : ℝ)⁻¹ * g 0 =
      interactionEnergy g (empiricalMeasure X) + interactionEnergy g μ -
        2 * ∫ p : Space d × Space d, g (p.1 - p.2) ∂((empiricalMeasure X).prod μ) := by
    rw [remainderFunctional_def, interactionEnergy_empiricalMeasure hN hg X,
      integral_prod _ (integrable_kernel_sub hg (empiricalMeasure X) μ)]
    have hcross : (∫ x : Space d, ∫ y : Space d, g (x - y) ∂μ ∂empiricalMeasure X) =
        (N : ℝ)⁻¹ * ∑ i : Fin N, potentialField g μ (X i) := by
      simp_rw [← potentialField_def]
      rw [integral_empiricalMeasure]
    rw [hcross]
    ring
  rw [hrem_eq, interactionEnergy_eq_integral_fourier hg (empiricalMeasure X),
    interactionEnergy_eq_integral_fourier hg μ,
    cross_interaction_fourier hg (empiricalMeasure X) μ]
  change (∫ ξ : Space d, ‖measureChar (empiricalMeasure X) ξ‖ ^ 2 *
      (𝓕 (fun x ↦ (g x : ℂ)) ξ).re) +
    (∫ ξ : Space d, ‖measureChar μ ξ‖ ^ 2 * (𝓕 (fun x ↦ (g x : ℂ)) ξ).re) -
    2 * (∫ ξ : Space d, (starRingEnd ℂ (measureChar (empiricalMeasure X) ξ) * measureChar μ ξ).re *
      (𝓕 (fun x ↦ (g x : ℂ)) ξ).re) =
    ∫ ξ : Space d, ‖measureChar (empiricalMeasure X) ξ - measureChar μ ξ‖ ^ 2 *
      (𝓕 (fun x ↦ (g x : ℂ)) ξ).re
  have hint_fre : Integrable (fun ξ : Space d ↦ (𝓕 (fun x ↦ (g x : ℂ)) ξ).re) volume :=
    Complex.reCLM.integrable_comp hg.fourier_integrable
  have hint1 : Integrable
      (fun ξ : Space d ↦ ‖measureChar (empiricalMeasure X) ξ‖ ^ 2 *
        (𝓕 (fun x ↦ (g x : ℂ)) ξ).re) volume := by
    refine (hint_fre.norm.const_mul 1).mono' ?_ ?_
    · exact ((continuous_measureChar (empiricalMeasure X)).norm.pow 2).aestronglyMeasurable.mul
        hint_fre.aestronglyMeasurable
    · refine ae_of_all _ fun ξ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), ← Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hb := norm_measureChar_le (empiricalMeasure X) ξ
      rw [probReal_univ] at hb
      nlinarith [norm_nonneg (measureChar (empiricalMeasure X) ξ)]
  have hint2 : Integrable
      (fun ξ : Space d ↦ ‖measureChar μ ξ‖ ^ 2 * (𝓕 (fun x ↦ (g x : ℂ)) ξ).re) volume := by
    refine (hint_fre.norm.const_mul 1).mono' ?_ ?_
    · exact ((continuous_measureChar μ).norm.pow 2).aestronglyMeasurable.mul
        hint_fre.aestronglyMeasurable
    · refine ae_of_all _ fun ξ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), ← Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hb := norm_measureChar_le μ ξ
      rw [probReal_univ] at hb
      nlinarith [norm_nonneg (measureChar μ ξ)]
  have hint12 : Integrable
      (fun ξ : Space d ↦
        2 * ((starRingEnd ℂ (measureChar (empiricalMeasure X) ξ) * measureChar μ ξ).re *
          (𝓕 (fun x ↦ (g x : ℂ)) ξ).re)) volume := by
    refine (hint_fre.norm.const_mul 2).mono' ?_ ?_
    · have hc : Continuous fun ξ : Space d ↦
          (starRingEnd ℂ (measureChar (empiricalMeasure X) ξ) * measureChar μ ξ).re :=
        Complex.continuous_re.comp
          ((continuous_measureChar (empiricalMeasure X)).star.mul (continuous_measureChar μ))
      exact (hc.aestronglyMeasurable.mul hint_fre.aestronglyMeasurable).const_mul 2
    · refine ae_of_all _ fun ξ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      have hre_le := Complex.abs_re_le_norm
        (starRingEnd ℂ (measureChar (empiricalMeasure X) ξ) * measureChar μ ξ)
      rw [norm_mul, Complex.norm_conj] at hre_le
      have hb1 := norm_measureChar_le (empiricalMeasure X) ξ
      have hb2 := norm_measureChar_le μ ξ
      rw [probReal_univ] at hb1 hb2
      have hprod1 :
          |((starRingEnd ℂ (measureChar (empiricalMeasure X) ξ)) * measureChar μ ξ).re| ≤ 1 := by
        nlinarith [norm_nonneg (measureChar (empiricalMeasure X) ξ),
          norm_nonneg (measureChar μ ξ)]
      simpa only [one_mul, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_right hprod1 (abs_nonneg _)
  have hadd := integral_add hint1 hint2
  have hsub := integral_sub (hint1.add hint2) hint12
  dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  rw [← integral_const_mul, ← hadd, ← hsub]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  set z₁ : ℂ := measureChar (empiricalMeasure X) ξ
  set z₂ : ℂ := measureChar μ ξ
  have hnorm : ‖z₁ - z₂‖ ^ 2 = ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 - 2 * (starRingEnd ℂ z₁ * z₂).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hnorm]
  ring

private lemma potentialField_eq_integral_fourier {g : Space d → ℝ} (hg : IsWeaklyInteracting g)
    (μ : Measure (Space d)) [IsFiniteMeasure μ] (y : Space d) :
    potentialField g μ y =
      ∫ ξ : Space d,
        ((𝐞 ⟪ξ, y⟫ : ℂ) * measureChar μ ξ).re * (𝓕 (fun x ↦ (g x : ℂ)) ξ).re := by
  rw [potentialField_def]
  have hF_meas : AEStronglyMeasurable
      (fun q : Space d × Space d ↦
        (𝐞 ⟪q.2, y - q.1⟫) • 𝓕 (fun z ↦ (g z : ℂ)) q.2) (μ.prod volume) := by
    have h1 : Continuous fun q : Space d × Space d ↦ (𝐞 ⟪q.2, y - q.1⟫ : ℂ) := by fun_prop
    have h2 : AEStronglyMeasurable
        (fun q : Space d × Space d ↦ 𝓕 (fun z ↦ (g z : ℂ)) q.2) (μ.prod volume) :=
      hg.fourier_integrable.aestronglyMeasurable.comp_snd
    have hmul : AEStronglyMeasurable
        (fun q : Space d × Space d ↦
          (𝐞 ⟪q.2, y - q.1⟫ : ℂ) * 𝓕 (fun z ↦ (g z : ℂ)) q.2) (μ.prod volume) :=
      h1.aestronglyMeasurable.mul h2
    simpa only [Circle.smul_def, smul_eq_mul] using hmul
  have hF_dom : Integrable
      (fun q : Space d × Space d ↦ ‖𝓕 (fun z ↦ (g z : ℂ)) q.2‖) (μ.prod volume) := by
    simpa using (integrable_const (μ := μ) (1 : ℝ)).mul_prod hg.fourier_integrable.norm
  have hF_int : Integrable
      (fun q : Space d × Space d ↦
        (𝐞 ⟪q.2, y - q.1⟫) • 𝓕 (fun z ↦ (g z : ℂ)) q.2) (μ.prod volume) := by
    refine hF_dom.mono' hF_meas (ae_of_all _ fun q ↦ ?_)
    simp [Circle.norm_smul]
  have hc : ((∫ x : Space d, g (y - x) ∂μ : ℝ) : ℂ) =
      ∫ ξ : Space d, ((𝐞 ⟪ξ, y⟫ : ℂ) * measureChar μ ξ) * 𝓕 (fun z ↦ (g z : ℂ)) ξ := by
    have hcoe : ((∫ x : Space d, g (y - x) ∂μ : ℝ) : ℂ) =
        ∫ x : Space d, (g (y - x) : ℂ) ∂μ :=
      (integral_ofReal (f := fun x : Space d ↦ g (y - x))).symm
    rw [hcoe]
    conv_lhs =>
      arg 2
      ext x
      rw [hg.eq_integral_fourier (y - x)]
    rw [integral_integral_swap hF_int]
    congr 1 with ξ
    have hsplit : ∀ x : Space d,
        (𝐞 ⟪ξ, y - x⟫) • 𝓕 (fun z ↦ (g z : ℂ)) ξ =
          ((𝐞 ⟪ξ, y⟫ : ℂ) * (𝐞 (-⟪x, ξ⟫) : ℂ)) * 𝓕 (fun z ↦ (g z : ℂ)) ξ := by
      intro x
      have harg : ⟪ξ, y - x⟫ = ⟪ξ, y⟫ + -⟪x, ξ⟫ := by
        rw [inner_sub_right, real_inner_comm ξ x, sub_eq_add_neg]
      rw [Circle.smul_def, smul_eq_mul, harg, AddChar.map_add_eq_mul, Circle.coe_mul]
    simp_rw [hsplit]
    rw [integral_mul_const, integral_const_mul]
    rfl
  have hre := congrArg Complex.re hc
  rw [ofReal_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm] at hre
  · rw [hre]
    congr 1 with ξ
    dsimp only [Complex.reCLM_apply]
    nth_rw 1 [fourier_kernel_eq_ofReal_re hg ξ]
    rw [mul_comm, Complex.re_ofReal_mul, mul_comm]
  · refine (hg.fourier_integrable.norm.const_mul (μ.real Set.univ)).mono' ?_ ?_
    · have hcont : Continuous fun ξ : Space d ↦ (𝐞 ⟪ξ, y⟫ : ℂ) * measureChar μ ξ :=
        (by fun_prop : Continuous fun ξ : Space d ↦ (𝐞 ⟪ξ, y⟫ : ℂ)).mul (continuous_measureChar μ)
      exact hcont.aestronglyMeasurable.mul hg.fourier_integrable.aestronglyMeasurable
    · refine ae_of_all _ fun ξ ↦ ?_
      rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
      exact mul_le_mul_of_nonneg_right (norm_measureChar_le μ ξ) (norm_nonneg _)

/-- **Deterministic field-to-energy coercivity bound.**
For `1 ≤ N`, any probability measure `μ`, any configuration `X : Fin N → Space d`, and any
`y : Space d`, `|h^{emp_N}(y) - h^μ(y)|^2 ≤ g(0) (F_N(X, μ) + N⁻¹ g(0))`. -/
theorem potentialField_sub_sq_le {N : ℕ} (hN : 1 ≤ N)
    {g : Space d → ℝ} (hg : IsWeaklyInteracting g) (μ : Measure (Space d))
    [IsProbabilityMeasure μ] (X : Fin N → Space d) (y : Space d) :
    |potentialField g (empiricalMeasure X) y - potentialField g μ y| ^ 2 ≤
      g 0 * (remainderFunctional g μ X + (N : ℝ)⁻¹ * g 0) := by
  have _ := empiricalMeasure_isProbabilityMeasure hN X
  have hint_fre : Integrable (fun ξ : Space d ↦ (𝓕 (fun x ↦ (g x : ℂ)) ξ).re) volume :=
    Complex.reCLM.integrable_comp hg.fourier_integrable
  let u : Space d → ℝ := fun ξ ↦
    ‖measureChar (empiricalMeasure X) ξ - measureChar μ ξ‖ * (𝓕 (fun x ↦ (g x : ℂ)) ξ).re
  let v : Space d → ℝ := fun ξ ↦
    ‖measureChar (empiricalMeasure X) ξ - measureChar μ ξ‖ ^ 2 * (𝓕 (fun x ↦ (g x : ℂ)) ξ).re
  let w : Space d → ℝ := fun ξ ↦ (𝓕 (fun x ↦ (g x : ℂ)) ξ).re
  have hu_int : Integrable u volume := by
    refine (hint_fre.norm.const_mul 2).mono' ?_ ?_
    · exact ((continuous_measureChar (empiricalMeasure X)).sub
        (continuous_measureChar μ)).norm.aestronglyMeasurable.mul hint_fre.aestronglyMeasurable
    · refine ae_of_all _ fun ξ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), ← Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hb1 := norm_measureChar_le (empiricalMeasure X) ξ
      have hb2 := norm_measureChar_le μ ξ
      rw [probReal_univ] at hb1 hb2
      calc ‖measureChar (empiricalMeasure X) ξ - measureChar μ ξ‖
          ≤ ‖measureChar (empiricalMeasure X) ξ‖ + ‖measureChar μ ξ‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
  have hv_int : Integrable v volume := by
    refine (hint_fre.norm.const_mul 4).mono' ?_ ?_
    · exact (((continuous_measureChar (empiricalMeasure X)).sub
        (continuous_measureChar μ)).norm.pow 2).aestronglyMeasurable.mul
          hint_fre.aestronglyMeasurable
    · refine ae_of_all _ fun ξ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), ← Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hb1 := norm_measureChar_le (empiricalMeasure X) ξ
      have hb2 := norm_measureChar_le μ ξ
      rw [probReal_univ] at hb1 hb2
      have hsub : ‖measureChar (empiricalMeasure X) ξ - measureChar μ ξ‖ ≤ 2 := by
        linarith [norm_sub_le (measureChar (empiricalMeasure X) ξ) (measureChar μ ξ)]
      nlinarith [norm_nonneg (measureChar (empiricalMeasure X) ξ - measureChar μ ξ)]
  have hdiff_le : |potentialField g (empiricalMeasure X) y - potentialField g μ y| ≤
      ∫ ξ : Space d, u ξ := by
    rw [potentialField_eq_integral_fourier hg (empiricalMeasure X) y,
      potentialField_eq_integral_fourier hg μ y]
    have hint_t1 : Integrable
        (fun ξ : Space d ↦ ((𝐞 ⟪ξ, y⟫ : ℂ) * measureChar (empiricalMeasure X) ξ).re *
          (𝓕 (fun x ↦ (g x : ℂ)) ξ).re) volume := by
      refine (hint_fre.norm.const_mul 1).mono' ?_ ?_
      · have hc : Continuous fun ξ : Space d ↦
            ((𝐞 ⟪ξ, y⟫ : ℂ) * measureChar (empiricalMeasure X) ξ).re :=
          Complex.continuous_re.comp
            ((by fun_prop : Continuous fun ξ : Space d ↦ (𝐞 ⟪ξ, y⟫ : ℂ)).mul
              (continuous_measureChar (empiricalMeasure X)))
        exact hc.aestronglyMeasurable.mul hint_fre.aestronglyMeasurable
      · refine ae_of_all _ fun ξ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        rw [← Real.norm_eq_abs (𝓕 (fun x ↦ (g x : ℂ)) ξ).re]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hre := Complex.abs_re_le_norm ((𝐞 ⟪ξ, y⟫ : ℂ) * measureChar (empiricalMeasure X) ξ)
        rw [norm_mul, Circle.norm_coe, one_mul] at hre
        have hb := norm_measureChar_le (empiricalMeasure X) ξ
        rw [probReal_univ] at hb
        linarith
    have hint_t2 : Integrable
        (fun ξ : Space d ↦ ((𝐞 ⟪ξ, y⟫ : ℂ) * measureChar μ ξ).re *
          (𝓕 (fun x ↦ (g x : ℂ)) ξ).re) volume := by
      refine (hint_fre.norm.const_mul 1).mono' ?_ ?_
      · have hc : Continuous fun ξ : Space d ↦
            ((𝐞 ⟪ξ, y⟫ : ℂ) * measureChar μ ξ).re :=
          Complex.continuous_re.comp
            ((by fun_prop : Continuous fun ξ : Space d ↦ (𝐞 ⟪ξ, y⟫ : ℂ)).mul
              (continuous_measureChar μ))
        exact hc.aestronglyMeasurable.mul hint_fre.aestronglyMeasurable
      · refine ae_of_all _ fun ξ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        rw [← Real.norm_eq_abs (𝓕 (fun x ↦ (g x : ℂ)) ξ).re]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hre := Complex.abs_re_le_norm ((𝐞 ⟪ξ, y⟫ : ℂ) * measureChar μ ξ)
        rw [norm_mul, Circle.norm_coe, one_mul] at hre
        have hb := norm_measureChar_le μ ξ
        rw [probReal_univ] at hb
        linarith
    rw [← integral_sub hint_t1 hint_t2, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hu_int (hg.fourier_pos_ae.mono fun ξ hξ ↦ ?_)
    dsimp only [u]
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_pos hξ]
    refine mul_le_mul_of_nonneg_right ?_ hξ.le
    rw [← Complex.sub_re, ← mul_sub]
    have hre := Complex.abs_re_le_norm
      ((𝐞 ⟪ξ, y⟫ : ℂ) * (measureChar (empiricalMeasure X) ξ - measureChar μ ξ))
    rwa [norm_mul, Circle.norm_coe, one_mul] at hre
  have hu_nonneg : 0 ≤ ∫ ξ : Space d, u ξ :=
    integral_nonneg_of_ae (hg.fourier_pos_ae.mono fun ξ hξ ↦ mul_nonneg (norm_nonneg _) hξ.le)
  have hcs : (∫ ξ : Space d, u ξ) ^ 2 ≤ (∫ ξ : Space d, v ξ) * (∫ ξ : Space d, w ξ) := by
    have hv_nonneg : 0 ≤ ∫ ξ : Space d, v ξ :=
      integral_nonneg_of_ae (hg.fourier_pos_ae.mono fun ξ hξ ↦ mul_nonneg (sq_nonneg _) hξ.le)
    have hw_eq : (∫ ξ : Space d, w ξ) = g 0 := hg.zero_eq_integral_fourier.symm
    have hw_pos : 0 < ∫ ξ : Space d, w ξ := hw_eq ▸ hg.zero_pos
    rcases eq_or_lt_of_le hv_nonneg with hv0 | hv_pos
    · have hu0 : (∫ ξ : Space d, u ξ) = 0 := by
        have hae0 : v =ᵐ[volume] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae
            (hg.fourier_pos_ae.mono fun ξ hξ ↦ mul_nonneg (sq_nonneg _) hξ.le) hv_int).mp hv0.symm
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae0, hg.fourier_pos_ae] with ξ hξv hξg
        have hsq0 : ‖measureChar (empiricalMeasure X) ξ - measureChar μ ξ‖ ^ 2 = 0 :=
          (mul_eq_zero.mp hξv).resolve_right hξg.ne'
        simp [u, sq_eq_zero_iff.mp hsq0]
      rw [hu0, ← hv0]; norm_num
    · set t : ℝ := Real.sqrt ((∫ ξ : Space d, w ξ) / (∫ ξ : Space d, v ξ))
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hw_pos hv_pos)
      have ht_sq : t ^ 2 = (∫ ξ : Space d, w ξ) / (∫ ξ : Space d, v ξ) :=
        Real.sq_sqrt (div_nonneg hw_pos.le hv_pos.le)
      have hamgm : ∀ᵐ ξ ∂volume, 2 * u ξ ≤ t * v ξ + t⁻¹ * w ξ := by
        filter_upwards [hg.fourier_pos_ae] with ξ hξ
        dsimp only [u, v, w]
        set a : ℝ := ‖measureChar (empiricalMeasure X) ξ - measureChar μ ξ‖
        have hsq : 0 ≤ (t * a - 1) ^ 2 * (t⁻¹ * (𝓕 (fun x ↦ (g x : ℂ)) ξ).re) :=
          mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr ht_pos.le) hξ.le)
        have hid : (t * a - 1) ^ 2 * (t⁻¹ * (𝓕 (fun x ↦ (g x : ℂ)) ξ).re) =
            t * (a ^ 2 * (𝓕 (fun x ↦ (g x : ℂ)) ξ).re) +
              t⁻¹ * (𝓕 (fun x ↦ (g x : ℂ)) ξ).re - 2 * (a * (𝓕 (fun x ↦ (g x : ℂ)) ξ).re) := by
          field_simp [ht_pos.ne']
          ring
        linarith
      have hint_lhs : Integrable (fun ξ : Space d ↦ 2 * u ξ) volume := hu_int.const_mul 2
      have hint_rhs : Integrable (fun ξ : Space d ↦ t * v ξ + t⁻¹ * w ξ) volume :=
        (hv_int.const_mul t).add (hint_fre.const_mul t⁻¹)
      have hint_ineq := integral_mono_ae hint_lhs hint_rhs hamgm
      rw [integral_const_mul, integral_add (hv_int.const_mul t) (hint_fre.const_mul t⁻¹),
        integral_const_mul, integral_const_mul] at hint_ineq
      have hprod_le : (∫ ξ : Space d, u ξ) ≤
          Real.sqrt ((∫ ξ : Space d, v ξ) * (∫ ξ : Space d, w ξ)) := by
        have h1 : t * (∫ ξ : Space d, v ξ) + t⁻¹ * (∫ ξ : Space d, w ξ) =
            2 * Real.sqrt ((∫ ξ : Space d, v ξ) * (∫ ξ : Space d, w ξ)) := by
          have hdiv : t⁻¹ * (∫ ξ : Space d, w ξ) = t * (∫ ξ : Space d, v ξ) := by
            have hmul : t ^ 2 * (∫ ξ : Space d, v ξ) = ∫ ξ : Space d, w ξ := by
              rw [ht_sq, div_mul_cancel₀ _ hv_pos.ne']
            calc t⁻¹ * (∫ ξ : Space d, w ξ)
                = t⁻¹ * (t ^ 2 * (∫ ξ : Space d, v ξ)) := by rw [hmul]
              _ = t * (∫ ξ : Space d, v ξ) := by field_simp [ht_pos.ne']
          rw [hdiv]
          have hsqrt_id : t * (∫ ξ : Space d, v ξ) =
              Real.sqrt ((∫ ξ : Space d, v ξ) * (∫ ξ : Space d, w ξ)) := by
            calc t * (∫ ξ : Space d, v ξ)
                = Real.sqrt ((∫ ξ : Space d, w ξ) / (∫ ξ : Space d, v ξ)) *
                    Real.sqrt ((∫ ξ : Space d, v ξ) ^ 2) := by
                  rw [Real.sqrt_sq hv_pos.le]
              _ = Real.sqrt (((∫ ξ : Space d, w ξ) / (∫ ξ : Space d, v ξ)) *
                    (∫ ξ : Space d, v ξ) ^ 2) :=
                  (Real.sqrt_mul (div_nonneg hw_pos.le hv_pos.le) _).symm
              _ = Real.sqrt ((∫ ξ : Space d, v ξ) * (∫ ξ : Space d, w ξ)) := by
                  congr 1; field_simp [hv_pos.ne']
          linarith
        linarith
      calc (∫ ξ : Space d, u ξ) ^ 2
          ≤ (Real.sqrt ((∫ ξ : Space d, v ξ) * (∫ ξ : Space d, w ξ))) ^ 2 := by
            gcongr
        _ = (∫ ξ : Space d, v ξ) * (∫ ξ : Space d, w ξ) :=
            Real.sq_sqrt (mul_nonneg hv_pos.le hw_pos.le)
  have hvw : (∫ ξ : Space d, v ξ) * (∫ ξ : Space d, w ξ) =
      g 0 * (remainderFunctional g μ X + (N : ℝ)⁻¹ * g 0) := by
    have hrem_f := remainderFunctional_add_diag_eq_fourier hN hg μ X
    change remainderFunctional g μ X + (N : ℝ)⁻¹ * g 0 = ∫ ξ : Space d, v ξ at hrem_f
    rw [← hrem_f, hg.zero_eq_integral_fourier.symm, mul_comm]
  calc |potentialField g (empiricalMeasure X) y - potentialField g μ y| ^ 2
      ≤ (∫ ξ : Space d, u ξ) ^ 2 := by gcongr
    _ ≤ (∫ ξ : Space d, v ξ) * (∫ ξ : Space d, w ξ) := hcs
    _ = g 0 * (remainderFunctional g μ X + (N : ℝ)⁻¹ * g 0) := hvw

end FieldCoercivity

/-! ### Proposition 2.3 (`\label{prop:concentration}`): Concentration bounds -/

section ConcentrationBound

variable {d : ℕ}

private lemma measurable_thermalDensity_local {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ) :
    Measurable (thermalDensity hg hV hθ) := by
  have hpot : Measurable (potentialField g (thermalEquilibriumMeasure hg hV hθ)) := by
    have hcont : Continuous (potentialField g (thermalEquilibriumMeasure hg hV hθ)) := by
      refine continuous_of_dominated (bound := fun _ ↦ g 0)
        (fun x ↦ (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (fun x ↦ ae_of_all _ fun y ↦ ?_) (integrable_const (g 0))
        (ae_of_all _ fun y ↦ hg.continuous.comp (continuous_id.sub continuous_const))
      rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]; exact hg.le_zero _
    exact hcont.measurable
  have hfn : thermalDensity hg hV hθ = fun x ↦
      (thermalNormalization hg hV hθ)⁻¹ *
        Real.exp (-θ * (2 * potentialField g (thermalEquilibriumMeasure hg hV hθ) x + V x)) :=
    funext (thermal_euler_lagrange hg hV hθ)
  rw [hfn]
  exact measurable_const.mul ((measurable_const.mul ((measurable_const.mul hpot).add
    hV.lsc.measurable)).exp)

private lemma lintegral_prod_thermalDensity_eq_one {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ)
    (N : ℕ) :
    (∫⁻ X : Fin N → Space d, ∏ i : Fin N, ENNReal.ofReal (thermalDensity hg hV hθ (X i))
      ∂Measure.pi (fun _ : Fin N ↦ (volume : Measure (Space d)))) = 1 := by
  have h1 : (∫⁻ x : Space d, ENNReal.ofReal (thermalDensity hg hV hθ x)) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← thermalEquilibriumMeasure_eq_withDensity hg hV hθ, measure_univ]
  have hp_meas : Measurable fun x : Space d ↦ ENNReal.ofReal (thermalDensity hg hV hθ x) :=
    (measurable_thermalDensity_local hg hV hθ).ennreal_ofReal
  induction N with
  | zero =>
    simp
  | succ M ih =>
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ Space d) 0
    change (∫⁻ X : Fin (M + 1) → Space d,
      ∏ i : Fin (M + 1), ENNReal.ofReal (thermalDensity hg hV hθ (X i)) ∂volume) = 1
    rw [← hmp.symm.lintegral_comp'
      (f := fun X : Fin (M + 1) → Space d ↦
        ∏ i : Fin (M + 1), ENNReal.ofReal (thermalDensity hg hV hθ (X i)))
      (Finset.measurable_prod _ fun j _ ↦ hp_meas.comp (measurable_pi_apply j)).aemeasurable]
    have hrew : (fun q : Space d × (Fin M → Space d) ↦
        ∏ i : Fin (M + 1),
          ENNReal.ofReal (thermalDensity hg hV hθ
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ Space d) 0).symm q i))) =
        fun q : Space d × (Fin M → Space d) ↦
          ENNReal.ofReal (thermalDensity hg hV hθ q.1) *
            ∏ j : Fin M, ENNReal.ofReal (thermalDensity hg hV hθ (q.2 j)) := by
      ext q
      rw [Fin.prod_univ_succ]
      simp
    rw [hrew]
    change (∫⁻ q : Space d × (Fin M → Space d),
      ENNReal.ofReal (thermalDensity hg hV hθ q.1) *
        ∏ j : Fin M, ENNReal.ofReal (thermalDensity hg hV hθ (q.2 j))
      ∂(volume.prod (Measure.pi fun _ ↦ volume))) = 1
    rw [lintegral_prod_mul
        (f := fun x : Space d ↦ ENNReal.ofReal (thermalDensity hg hV hθ x))
        (g := fun X : Fin M → Space d ↦ ∏ j : Fin M, ENNReal.ofReal (thermalDensity hg hV hθ (X j)))
        hp_meas.aemeasurable
        (Finset.measurable_prod _ fun j _ ↦ hp_meas.comp (measurable_pi_apply j)).aemeasurable,
      h1, ih, mul_one]

/-- **Proposition 2.3 (`\label{prop:concentration}`).**
Assume `g` is weakly interacting and `V` is admissible. For any `N ≥ 1`, `β > 0` with
`α₀ < N * β`, `k : ℕ`, `ε > 0`, and points `y : Fin k → Space d`,
`ℙ_{N,β}(|∑ i, (h^{emp_N}(y i) - h^{μ_θ}(y i))| > ε) ≤ exp(N β g(0) - N^2 β ε^2 / (g(0) k^2))`. -/
theorem concentration_potentialField {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) (hθ : α₀ < (N : ℝ) * β)
    {k : ℕ} {ε : ℝ} (hε : 0 < ε) (y : Fin k → Space d) :
    let μθ : Measure (Space d) := (thermalEquilibriumMeasure hg hV hθ : Measure (Space d))
    (gibbsMeasure g V N β).real
      {X : Fin N → Space d |
        ε < |∑ i : Fin k, (potentialField g (empiricalMeasure X) (y i) -
          potentialField g μθ (y i))|} ≤
      Real.exp ((N : ℝ) * β * g 0 -
        ((N : ℝ) ^ 2 * β * ε ^ 2) / (g 0 * (k : ℝ) ^ 2)) := by
  dsimp only
  set μθ : Measure (Space d) := (thermalEquilibriumMeasure hg hV hθ : Measure (Space d))
  set Eθ : ℝ := (thermalEnergy g V ((N : ℝ) * β) μθ).toReal
  set K : ℝ := nextOrderPartitionFunction g V N β Eθ
  set E : Set (Fin N → Space d) :=
    {X : Fin N → Space d |
      ε < |∑ i : Fin k, (potentialField g (empiricalMeasure X) (y i) -
        potentialField g μθ (y i))|}
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hE_empty : E = ∅ := by
      ext X
      simp only [E, Set.mem_ofPred_eq, Finset.univ_eq_empty, Finset.sum_empty, abs_zero,
        Set.mem_empty_iff_false, iff_false, not_lt]
      exact hε.le
    rw [hE_empty, measureReal_empty]
    exact (Real.exp_pos _).le
  · have hK_gt_one : 1 < K := nextOrderPartitionFunction_gt_one hg hV hN hβ hθ
    have hK_pos : 0 < K := zero_lt_one.trans hK_gt_one
    have hg0_pos : 0 < g 0 := hg.zero_pos
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrem_lower : ∀ X ∈ E,
        ε ^ 2 / (g 0 * (k : ℝ) ^ 2) - (N : ℝ)⁻¹ * g 0 ≤ remainderFunctional g μθ X := by
      intro X hX
      have hsum_le : |∑ i : Fin k, (potentialField g (empiricalMeasure X) (y i) -
          potentialField g μθ (y i))| ≤
          ∑ i : Fin k, |potentialField g (empiricalMeasure X) (y i) -
            potentialField g μθ (y i)| := Finset.abs_sum_le_sum_abs _ _
      have hterm_le : ∀ i : Fin k,
          |potentialField g (empiricalMeasure X) (y i) - potentialField g μθ (y i)| ≤
            Real.sqrt (g 0 * (remainderFunctional g μθ X + (N : ℝ)⁻¹ * g 0)) := by
        intro i
        have hsq := potentialField_sub_sq_le hN hg μθ X (y i)
        calc |potentialField g (empiricalMeasure X) (y i) - potentialField g μθ (y i)|
            = Real.sqrt (|potentialField g (empiricalMeasure X) (y i) -
                potentialField g μθ (y i)| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
          _ ≤ Real.sqrt (g 0 * (remainderFunctional g μθ X + (N : ℝ)⁻¹ * g 0)) :=
              Real.sqrt_le_sqrt hsq
      have hsum_bound : ∑ i : Fin k, |potentialField g (empiricalMeasure X) (y i) -
          potentialField g μθ (y i)| ≤
          (k : ℝ) * Real.sqrt (g 0 * (remainderFunctional g μθ X + (N : ℝ)⁻¹ * g 0)) := by
        calc ∑ i : Fin k, |potentialField g (empiricalMeasure X) (y i) -
              potentialField g μθ (y i)|
            ≤ ∑ _ : Fin k, Real.sqrt (g 0 * (remainderFunctional g μθ X + (N : ℝ)⁻¹ * g 0)) :=
              Finset.sum_le_sum fun i _ ↦ hterm_le i
          _ = (k : ℝ) * Real.sqrt (g 0 * (remainderFunctional g μθ X + (N : ℝ)⁻¹ * g 0)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hlt : ε < (k : ℝ) * Real.sqrt (g 0 * (remainderFunctional g μθ X + (N : ℝ)⁻¹ * g 0)) :=
        lt_of_lt_of_le hX (hsum_le.trans hsum_bound)
      have hsq_lt : ε ^ 2 ≤
          ((k : ℝ) * Real.sqrt (g 0 * (remainderFunctional g μθ X + (N : ℝ)⁻¹ * g 0))) ^ 2 := by
        gcongr
      have hnonneg_arg : 0 ≤ g 0 * (remainderFunctional g μθ X + (N : ℝ)⁻¹ * g 0) :=
        le_trans (sq_nonneg _) (potentialField_sub_sq_le hN hg μθ X (y ⟨0, hk⟩))
      rw [mul_pow, Real.sq_sqrt hnonneg_arg] at hsq_lt
      have hdenom_pos : 0 < g 0 * (k : ℝ) ^ 2 := mul_pos hg0_pos (sq_pos_of_pos hk_pos)
      rw [sub_le_iff_le_add, div_le_iff₀ hdenom_pos]
      nlinarith
    have hsplit := gibbsMeasure_eq_splitting hg hV hN hβ hθ
    dsimp only at hsplit
    let VolN : Measure (Fin N → Space d) :=
      Measure.pi (fun _ : Fin N ↦ (volume : Measure (Space d)))
    have hE_meas : MeasurableSet E := by
      refine measurableSet_lt measurable_const ?_
      change Measurable fun X : Fin N → Space d ↦
        ‖∑ i : Fin k, (potentialField g (empiricalMeasure X) (y i) - potentialField g μθ (y i))‖
      refine Measurable.norm (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      refine Measurable.sub ?_ measurable_const
      rw [funext (potentialField_empiricalMeasure g · (y i))]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
        hg.continuous.measurable.comp (measurable_const.sub (measurable_pi_apply j)))
    rw [hsplit, measureReal_def, withDensity_apply _ hE_meas]
    set C : ℝ := Real.exp ((N : ℝ) * β * g 0 -
      ((N : ℝ) ^ 2 * β * ε ^ 2) / (g 0 * (k : ℝ) ^ 2))
    have hC_pos : 0 < C := Real.exp_pos _
    have hpoint : ∀ X ∈ E,
        ENNReal.ofReal (K⁻¹ * Real.exp (-(N : ℝ) ^ 2 * β * remainderFunctional g μθ X) *
          ∏ i : Fin N, thermalDensity hg hV hθ (X i)) ≤
          ENNReal.ofReal C * ∏ i : Fin N, ENNReal.ofReal (thermalDensity hg hV hθ (X i)) := by
      intro X hX
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (thermalDensity_pos hg hV hθ (X i)).le]
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
      have h1 : K⁻¹ * Real.exp (-(N : ℝ) ^ 2 * β * remainderFunctional g μθ X) ≤
          1 * Real.exp (-(N : ℝ) ^ 2 * β * remainderFunctional g μθ X) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact inv_le_one_of_one_le₀ hK_gt_one.le
      have h2 : Real.exp (-(N : ℝ) ^ 2 * β * remainderFunctional g μθ X) ≤ C := by
        refine Real.exp_le_exp.mpr ?_
        have hrem := hrem_lower X hX
        have hmul : (N : ℝ) ^ 2 * β * (ε ^ 2 / (g 0 * (k : ℝ) ^ 2) - (N : ℝ)⁻¹ * g 0) ≤
            (N : ℝ) ^ 2 * β * remainderFunctional g μθ X :=
          mul_le_mul_of_nonneg_left hrem (by positivity)
        have hsimp : (N : ℝ) ^ 2 * β * (ε ^ 2 / (g 0 * (k : ℝ) ^ 2) - (N : ℝ)⁻¹ * g 0) =
            ((N : ℝ) ^ 2 * β * ε ^ 2) / (g 0 * (k : ℝ) ^ 2) - (N : ℝ) * β * g 0 := by
          field_simp [hN_pos.ne', hg0_pos.ne', hk_pos.ne']
        linarith
      linarith
    have hlint : (∫⁻ X in E,
        ENNReal.ofReal (K⁻¹ * Real.exp (-(N : ℝ) ^ 2 * β * remainderFunctional g μθ X) *
          ∏ i : Fin N, thermalDensity hg hV hθ (X i)) ∂VolN) ≤
        ENNReal.ofReal C := by
      calc (∫⁻ X in E,
            ENNReal.ofReal (K⁻¹ * Real.exp (-(N : ℝ) ^ 2 * β * remainderFunctional g μθ X) *
              ∏ i : Fin N, thermalDensity hg hV hθ (X i)) ∂VolN)
          ≤ ∫⁻ X in E,
              ENNReal.ofReal C * ∏ i : Fin N, ENNReal.ofReal (thermalDensity hg hV hθ (X i))
              ∂VolN := setLIntegral_mono' hE_meas hpoint
        _ = ENNReal.ofReal C *
              ∫⁻ X in E, ∏ i : Fin N, ENNReal.ofReal (thermalDensity hg hV hθ (X i)) ∂VolN :=
            lintegral_const_mul _
              (Finset.measurable_prod _ fun i _ ↦
                (measurable_thermalDensity_local hg hV hθ).ennreal_ofReal.comp
                  (measurable_pi_apply i))
        _ ≤ ENNReal.ofReal C *
              ∫⁻ X : Fin N → Space d,
                ∏ i : Fin N, ENNReal.ofReal (thermalDensity hg hV hθ (X i)) ∂VolN :=
            mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
        _ = ENNReal.ofReal C := by
            rw [lintegral_prod_thermalDensity_eq_one hg hV hθ N, mul_one]
    calc (∫⁻ X in E,
          ENNReal.ofReal (K⁻¹ * Real.exp (-(N : ℝ) ^ 2 * β * remainderFunctional g μθ X) *
            ∏ i : Fin N, thermalDensity hg hV hθ (X i)) ∂VolN).toReal
        ≤ (ENNReal.ofReal C).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
      _ = C := ENNReal.toReal_ofReal hC_pos.le

end ConcentrationBound

/-! ### Proposition 2.4 (`\label{prop:laplace}`): Laplace transform asymptotics -/

section LaplaceAsymptotic

variable {d : ℕ}

/-- **Proposition 2.4 (`\label{prop:laplace}`).**
Assume `g` is weakly interacting and `V` is admissible. For `N ≥ 1`, `β > 0` with
`α₀ < N * β`, `k : ℕ`, and `y : Fin k → Space d`, there exist `M_N > 0` and `A_N : ℝ` such that
`𝔼_{N,β}[exp(-N β ∑ i, h^{emp_N}(y i))] = M_N exp(-N β ∑ i, h^{μ_θ}(y i)) + A_N` with
`|log M_N| ≤ √(2N) β g(0) k` and `|A_N| ≤ exp(-N β g(0)) (1 + exp(√(2N) β g(0) k))`. -/
theorem laplace_potentialField_asymptotic {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) (hθ : α₀ < (N : ℝ) * β)
    (k : ℕ) (y : Fin k → Space d) :
    let μθ : Measure (Space d) := (thermalEquilibriumMeasure hg hV hθ : Measure (Space d))
    ∃ (M_N A_N : ℝ), 0 < M_N ∧
      (∫ X : Fin N → Space d,
        Real.exp (-(N : ℝ) * β * ∑ i : Fin k, potentialField g (empiricalMeasure X) (y i))
        ∂gibbsMeasure g V N β) =
        M_N * Real.exp (-(N : ℝ) * β * ∑ i : Fin k, potentialField g μθ (y i)) + A_N ∧
      |Real.log M_N| ≤ Real.sqrt (2 * (N : ℝ)) * β * g 0 * (k : ℝ) ∧
      |A_N| ≤ Real.exp (-(N : ℝ) * β * g 0) *
        (1 + Real.exp (Real.sqrt (2 * (N : ℝ)) * β * g 0 * (k : ℝ))) := by
  dsimp only
  set μθ : Measure (Space d) := (thermalEquilibriumMeasure hg hV hθ : Measure (Space d))
  set P_G : Measure (Fin N → Space d) := gibbsMeasure g V N β
  have _ : IsProbabilityMeasure P_G := isProbabilityMeasure_gibbsMeasure hg hV hβ hθ.le
  have hg0_pos : 0 < g 0 := hg.zero_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, 0, zero_lt_one, ?_, ?_, ?_⟩
    · simp [probReal_univ]
    · simp
    · simp only [abs_zero, neg_mul, CharP.cast_eq_zero, mul_zero, Real.exp_zero]
      positivity
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    set ε : ℝ := Real.sqrt 2 * g 0 * (k : ℝ) / Real.sqrt (N : ℝ)
    have hε_pos : 0 < ε := by positivity
    let G : Set (Fin N → Space d) :=
      {X : Fin N → Space d |
        ε < |∑ i : Fin k, (potentialField g (empiricalMeasure X) (y i) -
          potentialField g μθ (y i))|}
    have hG_meas : MeasurableSet G := by
      refine measurableSet_lt measurable_const ?_
      change Measurable fun X : Fin N → Space d ↦
        ‖∑ i : Fin k, (potentialField g (empiricalMeasure X) (y i) - potentialField g μθ (y i))‖
      refine Measurable.norm (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      refine Measurable.sub ?_ measurable_const
      rw [funext (potentialField_empiricalMeasure g · (y i))]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
        hg.continuous.measurable.comp (measurable_const.sub (measurable_pi_apply j)))
    have hPG_bound : P_G.real G ≤ Real.exp (-(N : ℝ) * β * g 0) := by
      have hc := concentration_potentialField hg hV hN hβ hθ hε_pos y
      dsimp only at hc
      have hexp_eq : (N : ℝ) * β * g 0 -
          ((N : ℝ) ^ 2 * β * ε ^ 2) / (g 0 * (k : ℝ) ^ 2) = -(N : ℝ) * β * g 0 := by
        dsimp only [ε]
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hN_pos.le]
        field_simp [hN_pos.ne', hg0_pos.ne', hk_pos.ne']
        ring
      rwa [hexp_eq] at hc
    have hPG_lt_one : P_G.real G < 1 := by
      refine lt_of_le_of_lt hPG_bound ?_
      rw [Real.exp_lt_one_iff]
      nlinarith [mul_pos (mul_pos hN_pos hβ) hg0_pos]
    have hPGc_pos : 0 < P_G.real Gᶜ := by
      rw [measureReal_compl hG_meas, probReal_univ]
      linarith
    set Sθ : ℝ := ∑ i : Fin k, potentialField g μθ (y i)
    set S_emp : (Fin N → Space d) → ℝ :=
      fun X ↦ ∑ i : Fin k, potentialField g (empiricalMeasure X) (y i)
    have hS_emp_nonneg : ∀ X, 0 ≤ S_emp X := by
      intro X
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [potentialField_empiricalMeasure g X (y i)]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hg.nonneg _)
    have hSθ_nonneg : 0 ≤ Sθ :=
      Finset.sum_nonneg fun i _ ↦ integral_nonneg fun z ↦ hg.nonneg _
    let f : (Fin N → Space d) → ℝ := fun X ↦ Real.exp (-(N : ℝ) * β * S_emp X)
    have hf_meas : Measurable f := by
      refine (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)).exp
      rw [funext (potentialField_empiricalMeasure g · (y i))]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
        hg.continuous.measurable.comp (measurable_const.sub (measurable_pi_apply j)))
    have hf_int : Integrable f P_G := by
      refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun X ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith [mul_pos hN_pos hβ, hS_emp_nonneg X]
    have hNβε_eq : (N : ℝ) * β * ε = Real.sqrt (2 * (N : ℝ)) * β * g 0 * (k : ℝ) := by
      dsimp only [ε]
      have hsqrt_prod : Real.sqrt (2 * (N : ℝ)) = Real.sqrt 2 * Real.sqrt (N : ℝ) :=
        Real.sqrt_mul zero_le_two (N : ℝ)
      have hsqN : (N : ℝ) = Real.sqrt (N : ℝ) ^ 2 := (Real.sq_sqrt hN_pos.le).symm
      rw [hsqrt_prod]
      conv_lhs => rw [hsqN]
      field_simp [hN_pos.ne']
      rw [Real.sq_sqrt hN_pos.le]
    have hGc_bounds : ∀ X ∈ Gᶜ,
        Real.exp (-(N : ℝ) * β * ε) * Real.exp (-(N : ℝ) * β * Sθ) ≤ f X ∧
        f X ≤ Real.exp ((N : ℝ) * β * ε) * Real.exp (-(N : ℝ) * β * Sθ) := by
      intro X hX
      simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hX
      have hdiff : |S_emp X - Sθ| ≤ ε := by
        dsimp only [S_emp, Sθ]
        rwa [← Finset.sum_sub_distrib]
      rw [abs_le] at hdiff
      rw [← Real.exp_add, ← Real.exp_add]
      refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
      · nlinarith [mul_pos hN_pos hβ]
      · nlinarith [mul_pos hN_pos hβ]
    set I_Gc : ℝ := ∫ X in Gᶜ, f X ∂P_G
    set I_G : ℝ := ∫ X in G, f X ∂P_G
    have hI_split : (∫ X, f X ∂P_G) = I_Gc + I_G := by
      rw [← integral_add_compl hG_meas hf_int, add_comm]
    have hIGc_lower :
        Real.exp (-(N : ℝ) * β * ε) * Real.exp (-(N : ℝ) * β * Sθ) * P_G.real Gᶜ ≤ I_Gc := by
      calc Real.exp (-(N : ℝ) * β * ε) * Real.exp (-(N : ℝ) * β * Sθ) * P_G.real Gᶜ
          = ∫ _ in Gᶜ, Real.exp (-(N : ℝ) * β * ε) * Real.exp (-(N : ℝ) * β * Sθ) ∂P_G := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ X in Gᶜ, f X ∂P_G :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top P_G Gᶜ))
              hf_int.integrableOn hG_meas.compl fun X hX ↦ (hGc_bounds X hX).1
    have hIGc_upper :
        I_Gc ≤ Real.exp ((N : ℝ) * β * ε) * Real.exp (-(N : ℝ) * β * Sθ) * P_G.real Gᶜ := by
      calc ∫ X in Gᶜ, f X ∂P_G
          ≤ ∫ _ in Gᶜ, Real.exp ((N : ℝ) * β * ε) * Real.exp (-(N : ℝ) * β * Sθ) ∂P_G :=
            setIntegral_mono_on hf_int.integrableOn
              (integrableOn_const (measure_ne_top P_G Gᶜ)) hG_meas.compl fun X hX ↦
                (hGc_bounds X hX).2
        _ = Real.exp ((N : ℝ) * β * ε) * Real.exp (-(N : ℝ) * β * Sθ) * P_G.real Gᶜ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    set denom : ℝ := Real.exp (-(N : ℝ) * β * Sθ) * P_G.real Gᶜ
    have hdenom_pos : 0 < denom := mul_pos (Real.exp_pos _) hPGc_pos
    set M_N : ℝ := I_Gc / denom
    have hMN_lower : Real.exp (-(N : ℝ) * β * ε) ≤ M_N := by
      rw [le_div_iff₀ hdenom_pos]
      simpa [denom, mul_assoc] using hIGc_lower
    have hMN_upper : M_N ≤ Real.exp ((N : ℝ) * β * ε) := by
      rw [div_le_iff₀ hdenom_pos]
      simpa [denom, mul_assoc] using hIGc_upper
    have hMN_pos : 0 < M_N := lt_of_lt_of_le (Real.exp_pos _) hMN_lower
    have hlogMN : |Real.log M_N| ≤ Real.sqrt (2 * (N : ℝ)) * β * g 0 * (k : ℝ) := by
      rw [← hNβε_eq, abs_le]
      constructor
      · have h1 := Real.log_le_log (Real.exp_pos _) hMN_lower
        rw [Real.log_exp] at h1
        linarith
      · have h2 := Real.log_le_log hMN_pos hMN_upper
        rwa [Real.log_exp] at h2
    set A_N : ℝ := I_G - M_N * Real.exp (-(N : ℝ) * β * Sθ) * P_G.real G
    have hIG_nonneg : 0 ≤ I_G :=
      setIntegral_nonneg hG_meas fun X _ ↦ (Real.exp_pos _).le
    have hIG_le : I_G ≤ P_G.real G := by
      calc ∫ X in G, f X ∂P_G
          ≤ ∫ _ in G, (1 : ℝ) ∂P_G :=
            setIntegral_mono_on hf_int.integrableOn
              (integrableOn_const (measure_ne_top P_G G)) hG_meas fun X _ ↦ by
                dsimp only [f]
                rw [Real.exp_le_one_iff]
                nlinarith [mul_pos hN_pos hβ, hS_emp_nonneg X]
        _ = P_G.real G := by rw [setIntegral_const, smul_eq_mul, mul_one]
    have hsec_nonneg : 0 ≤ M_N * Real.exp (-(N : ℝ) * β * Sθ) * P_G.real G :=
      mul_nonneg (mul_nonneg hMN_pos.le (Real.exp_pos _).le) measureReal_nonneg
    have hsec_le : M_N * Real.exp (-(N : ℝ) * β * Sθ) * P_G.real G ≤
        Real.exp (-(N : ℝ) * β * g 0) * Real.exp ((N : ℝ) * β * ε) := by
      have hexpSθ : Real.exp (-(N : ℝ) * β * Sθ) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [mul_pos hN_pos hβ, hSθ_nonneg]
      calc M_N * Real.exp (-(N : ℝ) * β * Sθ) * P_G.real G
          ≤ Real.exp ((N : ℝ) * β * ε) * 1 * Real.exp (-(N : ℝ) * β * g 0) := by
            gcongr
        _ = Real.exp (-(N : ℝ) * β * g 0) * Real.exp ((N : ℝ) * β * ε) := by ring
    refine ⟨M_N, A_N, hMN_pos, ?_, hlogMN, ?_⟩
    · rw [hI_split]
      have hIGc_eq : I_Gc = M_N * denom := (div_mul_cancel₀ _ hdenom_pos.ne').symm
      have hprob_sum : P_G.real Gᶜ + P_G.real G = 1 := by
        rw [measureReal_compl hG_meas, probReal_univ]; ring
      dsimp only [A_N, denom] at hIGc_eq ⊢
      linear_combination hIGc_eq + M_N * Real.exp (-(N : ℝ) * β * Sθ) * hprob_sum
    · rw [← hNβε_eq, abs_le]
      constructor
      · have hpos1 : 0 ≤ Real.exp (-(N : ℝ) * β * g 0) := (Real.exp_pos _).le
        linarith
      · linarith

end LaplaceAsymptotic

end Papers.arxiv_2405_02625
