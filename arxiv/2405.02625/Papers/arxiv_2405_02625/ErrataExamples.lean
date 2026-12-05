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

public import Mathlib.Analysis.Real.Pi.Bounds
public import Papers.arxiv_2405_02625.MainTheorems

/-!
# Counterexamples for Source Discrepancies (`arXiv:2405.02625`)

Provides self-contained, `sorry`-free Lean 4 counterexamples on genuine carriers satisfying all
standing and local assumptions of `arXiv:2405.02625` for the source discrepancies recorded in
`README.md#formalization-notes`:

- `erratum_lemma_3_3_counterexample`: misplaced closing parenthesis in Lemma 3.3
  (`\label{lem:splitting}`, eq. `(3.9)`), which multiplies `N ∑ ζ_θ(x_i)` by `N^2`.
- `erratum_corollary_3_4_counterexample`: sign error in the denominator of Corollary 3.4
  (eq. `(3.12)`), writing `exp(N^2 β E_θ(μ_θ))` instead of `exp(-N^2 β E_θ(μ_θ))`.
- `erratum_remark_3_7_counterexample`: omitted `ent[μ_V] < ∞` hypothesis in Remark 3.7
  (`\label{rem:qual}`, eq. `(3.38)`), falsified when `V(0) = 0` and `V(x) = ‖x‖^2 + 20` (`x ≠ 0`).
- `erratum_corollary_2_6_counterexample`: omitted factor `1/2` on `V(x)` in the confinement
  condition of Corollary 2.5 (eq. `(2.8)`), falsified for `K = ∅` when `V(x) = ‖x‖^2 + 1`.
- `erratum_lemma_7_7_counterexample`: omitted local uniform integrability hypothesis in Lemma 7.7
  (`\label{lem:weakconv}` / `\label{lem:weakconv2}`), falsified by a unit-mass escaping spike
  `R_1^N = (N + 1) 1_{[0, 1/(N+1)]}`.
-/

@[expose] public section

noncomputable section

open Bornology Complex Filter InformationTheory MeasureTheory Metric Real Set Topology
open scoped BoundedContinuousFunction ENNReal Finset FourierTransform NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_02625

section ErrataCounterexamples

/-- Standard Gaussian pair interaction kernel `g(x) = exp(-‖x‖²)` in `ℝ¹`. -/
def stdGaussKernel : Space 1 → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)

/-- Standard quadratic confining potential `V(x) = ‖x‖²` in `ℝ¹`. -/
def stdQuadPotential : Space 1 → ℝ := fun x ↦ ‖x‖ ^ 2

/-- Shifted quadratic confining potential `V(x) = ‖x‖² + 1` in `ℝ¹`. -/
def shiftedQuadPotential : Space 1 → ℝ := fun x ↦ ‖x‖ ^ 2 + 1

private lemma measurePreserving_space1_real :
    MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ))
      volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)

private lemma integral_gaussian_space1 (b : ℝ) :
    (∫ x : Space 1, Real.exp (-b * ‖x‖ ^ 2) ∂volume) = Real.sqrt (Real.pi / b) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he_norm : ∀ x : Space 1, ‖x‖ ^ 2 = (e x) ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.sq_sqrt (sq_nonneg _), Real.norm_eq_abs, sq_abs]
    rfl
  have hfn : (fun x : Space 1 ↦ Real.exp (-b * ‖x‖ ^ 2)) =
      fun x : Space 1 ↦
        (fun t : ℝ ↦ Real.exp (-b * t ^ 2))
          (((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
            (MeasurableEquiv.funUnique (Fin 1) ℝ)) x) := by
    ext x; simp [e, he_norm x]
  rw [hfn]
  exact (measurePreserving_space1_real.integral_comp' (fun t : ℝ ↦ Real.exp (-b * t ^ 2))).trans
    (integral_gaussian b)

private lemma integrable_stdGaussKernel :
    Integrable stdGaussKernel (volume : Measure (Space 1)) := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := Space 1) (b := (1 : ℂ)) zero_lt_one 0 (0 : Space 1)
  refine (Complex.reCLM.integrable_comp hc).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [Function.comp_def, Complex.reCLM_apply]
  have hexp : (-(1 : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : Space 1), x⟫ : ℂ)) =
      ((-‖x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hexp, Complex.exp_ofReal_re]
  rfl

private lemma fourier_stdGaussKernel (ξ : Space 1) :
    𝓕 (fun x : Space 1 ↦ (stdGaussKernel x : ℂ)) ξ =
      ((Real.sqrt Real.pi * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  have hfn : (fun x : Space 1 ↦ (stdGaussKernel x : ℂ)) =
      fun x ↦ Complex.exp (-(1 : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x
    simp [stdGaussKernel, Complex.ofReal_exp]
  rw [hfn, fourier_gaussian_innerProductSpace (by norm_num : (0 : ℂ).re < (1 : ℂ).re) ξ]
  simp only [div_one, finrank_euclideanSpace_fin]
  have hsq : ((Real.pi : ℂ) ^ ((1 : ℂ) / 2)) = (Real.sqrt Real.pi : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  have hexp : Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2) =
      (Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast; ring
  rw [Complex.ofReal_mul, ← hsq, ← hexp]
  norm_num

/-- `stdGaussKernel` is a weakly interacting kernel in `ℝ¹`. -/
lemma isWeaklyInteracting_stdGaussKernel :
    IsWeaklyInteracting (d := 1) stdGaussKernel := by
  refine
    { even := fun x ↦ by simp [stdGaussKernel]
      integrable := integrable_stdGaussKernel
      fourier_pos_ae := ae_of_all _ fun ξ ↦ by
        rw [fourier_stdGaussKernel, Complex.ofReal_re]
        exact mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.exp_pos _)
      fourier_integrable := by
        have hint_real : Integrable
            (fun ξ : Space 1 ↦ Real.sqrt Real.pi * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2)) volume := by
          have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
            (V := Space 1) (b := ((Real.pi ^ 2 : ℝ) : ℂ))
            (by exact_mod_cast sq_pos_of_pos Real.pi_pos) 0 (0 : Space 1)
          refine ((Complex.reCLM.integrable_comp hc).const_mul (Real.sqrt Real.pi)).congr
            (ae_of_all _ fun ξ ↦ ?_)
          dsimp only [Function.comp_def, Complex.reCLM_apply]
          have hexp : (-((Real.pi ^ 2 : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2 + 0 * (⟪(0 : Space 1), ξ⟫ : ℂ)) =
              ((-Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
          rw [hexp, Complex.exp_ofReal_re]
        have heq : 𝓕 (fun x : Space 1 ↦ (stdGaussKernel x : ℂ)) =
            fun ξ ↦ ((Real.sqrt Real.pi * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
          ext ξ; exact fourier_stdGaussKernel ξ
        rw [heq]
        exact hint_real.ofReal
      pos_ae := ae_of_all _ fun x ↦ Real.exp_pos _
      continuous := by unfold stdGaussKernel; fun_prop }

/-- `stdQuadPotential` is an admissible confining potential in `ℝ¹` with `α₀ = 1 / 8`. -/
lemma isAdmissiblePotential_stdQuadPotential :
    IsAdmissiblePotential (d := 1) stdQuadPotential (1 / 8) := by
  refine
    { alpha_pos := by norm_num
      lsc := (by unfold stdQuadPotential; fun_prop :
        Continuous (stdQuadPotential : Space 1 → ℝ)).lowerSemicontinuous
      coercive := by
        unfold stdQuadPotential
        exact (tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cobounded_atTop (E := Space 1))
      exp_integrable := by
        have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
          (V := Space 1) (b := ((1 / 8 : ℝ) : ℂ)) (by norm_num) 0 (0 : Space 1)
        refine (Complex.reCLM.integrable_comp hc).congr (ae_of_all _ fun x ↦ ?_)
        dsimp only [Function.comp_def, Complex.reCLM_apply]
        have hexp : (-((1 / 8 : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : Space 1), x⟫ : ℂ)) =
            ((-(1 / 8 : ℝ) * stdQuadPotential x : ℝ) : ℂ) := by
          simp only [stdQuadPotential]; push_cast; ring
        rw [hexp, Complex.exp_ofReal_re]
      nonneg := fun x ↦ sq_nonneg ‖x‖
      bddAbove_compact := fun K hK ↦
        (hK.image (by unfold stdQuadPotential; fun_prop)).bddAbove }

/-- `shiftedQuadPotential` is an admissible confining potential in `ℝ¹` with `α₀ = 1 / 8`. -/
lemma isAdmissiblePotential_shiftedQuadPotential :
    IsAdmissiblePotential (d := 1) shiftedQuadPotential (1 / 8) := by
  refine
    { alpha_pos := by norm_num
      lsc := (by unfold shiftedQuadPotential; fun_prop :
        Continuous (shiftedQuadPotential : Space 1 → ℝ)).lowerSemicontinuous
      coercive := by
        unfold shiftedQuadPotential
        exact Filter.tendsto_atTop_add_const_right (cobounded (Space 1)) (1 : ℝ)
          ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cobounded_atTop (E := Space 1)))
      exp_integrable := by
        refine (isAdmissiblePotential_stdQuadPotential.exp_integrable.const_mul
          (Real.exp (-(1 / 8 : ℝ)))).congr (ae_of_all _ fun x ↦ ?_)
        dsimp only [shiftedQuadPotential, stdQuadPotential]
        rw [← Real.exp_add]; congr 1; ring
      nonneg := fun x ↦ by unfold shiftedQuadPotential; positivity
      bddAbove_compact := fun K hK ↦
        (hK.image (by unfold shiftedQuadPotential; fun_prop)).bddAbove }

/-- **Counterexample to Lemma 3.3 (`\label{lem:splitting}`, eq. `(3.9)`)**: for `d = 1`, `N = 2`,
`θ = 1 / 4`, `g(x) = exp(-‖x‖^2)`, `V(x) = ‖x‖^2`, and `X_2 = (0, 0)`, the literal printed
splitting formula
`N^2 (E_θ(μ_θ) + F_2(X_2, μ_θ) + N ∑_{i=1}^2 ζ_θ(x_i))`
does not equal `H_2(X_2)` because placing `N ∑ ζ_θ(x_i)` inside the `N^2` parentheses yields
`N^3 ∑ ζ_θ(x_i)` instead of `N ∑ ζ_θ(x_i)`. -/
theorem erratum_lemma_3_3_counterexample :
    let hg := isWeaklyInteracting_stdGaussKernel
    let hV := isAdmissiblePotential_stdQuadPotential
    let hθ : (1 / 8 : ℝ) < (1 / 4 : ℝ) := by norm_num
    let μθ : Measure (Space 1) :=
      (thermalEquilibriumMeasure (d := 1) hg hV hθ : Measure (Space 1))
    let X : Fin 2 → Space 1 := fun _ ↦ 0
    hamiltonian stdGaussKernel stdQuadPotential X ≠
      (2 : ℝ) ^ 2 *
        ((thermalEnergy stdGaussKernel stdQuadPotential (1 / 4) μθ).toReal +
          remainderFunctional stdGaussKernel μθ X +
          (2 : ℝ) * ∑ i : Fin 2, thermalPotential hg hV hθ (X i)) := by
  dsimp only
  set hg := isWeaklyInteracting_stdGaussKernel
  set hV := isAdmissiblePotential_stdQuadPotential
  have hθ : (1 / 8 : ℝ) < (1 / 4 : ℝ) := by norm_num
  set μθ : Measure (Space 1) :=
    (thermalEquilibriumMeasure (d := 1) hg hV hθ : Measure (Space 1))
  set X : Fin 2 → Space 1 := fun _ ↦ 0
  have hsplit := hamiltonian_splitting hg hV hθ (by norm_num : 1 ≤ 2) X
  intro hfalse
  have hzeta_zero : ∑ i : Fin 2, thermalPotential hg hV hθ (X i) = 0 := by
    have heq : (2 : ℝ) ^ 2 *
        ((thermalEnergy stdGaussKernel stdQuadPotential (1 / 4) μθ).toReal +
          remainderFunctional stdGaussKernel μθ X +
          (2 : ℝ) * ∑ i : Fin 2, thermalPotential hg hV hθ (X i)) =
        (2 : ℝ) ^ 2 *
          ((thermalEnergy stdGaussKernel stdQuadPotential (1 / 4) μθ).toReal +
            remainderFunctional stdGaussKernel μθ X) +
        (2 : ℝ) * ∑ i : Fin 2, thermalPotential hg hV hθ (X i) := hfalse.symm.trans hsplit
    linarith
  have hzeta0 : thermalPotential hg hV hθ 0 = 0 := by
    simp only [X, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hzeta_zero
    linarith
  have hdens0 : thermalDensity hg hV hθ 0 = 1 := by
    rw [thermalPotential_def] at hzeta0
    have hlog0 : Real.log (thermalDensity hg hV hθ 0) = 0 := by linarith
    have hpos0 := thermalDensity_pos hg hV hθ 0
    rw [← Real.exp_log hpos0, hlog0, Real.exp_zero]
  have hpot_le : potentialField stdGaussKernel μθ 0 ≤ 1 := by
    rw [potentialField_def]
    have hint : Integrable (fun y : Space 1 ↦ stdGaussKernel (0 - y)) μθ :=
      Integrable.of_bound
        (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        1 (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]
          simp [stdGaussKernel])
    calc ∫ y : Space 1, stdGaussKernel (0 - y) ∂μθ
        ≤ ∫ _ : Space 1, (1 : ℝ) ∂μθ :=
          integral_mono hint (integrable_const _) fun y ↦ by simp [stdGaussKernel]
      _ = 1 := by simp
  have hL_gt1 : 1 < thermalNormalization hg hV hθ := by
    rw [thermalNormalization_def]
    have hint_g : Integrable (fun y : Space 1 ↦ Real.exp (-((1 / 2 : ℝ) + (1 / 4 : ℝ) * ‖y‖ ^ 2)))
        volume := by
      have hint := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := Space 1) (b := ((1 / 4 : ℝ) : ℂ)) (by norm_num) 0 (0 : Space 1)).const_mul
        (Real.exp (-(1 / 2 : ℝ)))
      refine (hint.re).congr (ae_of_all _ fun y ↦ ?_)
      dsimp only [Function.comp_def, Complex.reCLM_apply]
      have hexp : (-((1 / 4 : ℝ) : ℂ) * (‖y‖ : ℂ) ^ 2 + 0 * (⟪(0 : Space 1), y⟫ : ℂ)) =
          ((-(1 / 4 : ℝ) * ‖y‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
      simp only [RCLike.re_to_complex, Complex.ofReal_re, ← Real.exp_add]
      congr 1; ring
    have hmono : (∫ y : Space 1, Real.exp (-((1 / 2 : ℝ) + (1 / 4 : ℝ) * ‖y‖ ^ 2)) ∂volume) ≤
        ∫ y : Space 1,
          Real.exp (-(1 / 4 : ℝ) * (2 * potentialField stdGaussKernel μθ y + stdQuadPotential y))
          ∂volume := by
      refine integral_mono hint_g ?_ fun y ↦ ?_
      · have hpos := thermalNormalization_pos hg hV hθ
        rw [thermalNormalization_def] at hpos
        by_contra hnot
        rw [integral_undef hnot] at hpos
        exact lt_irrefl 0 hpos
      · refine Real.exp_le_exp.mpr ?_
        have hpy : potentialField stdGaussKernel μθ y ≤ 1 := by
          rw [potentialField_def]
          have hint : Integrable (fun z : Space 1 ↦ stdGaussKernel (y - z)) μθ :=
            Integrable.of_bound
              (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
              1 (ae_of_all _ fun z ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]
                simp [stdGaussKernel])
          calc ∫ z : Space 1, stdGaussKernel (y - z) ∂μθ
              ≤ ∫ _ : Space 1, (1 : ℝ) ∂μθ :=
                integral_mono hint (integrable_const _) fun z ↦ by simp [stdGaussKernel]
            _ = 1 := by simp
        dsimp only [stdQuadPotential]
        linarith
    have hval : (∫ y : Space 1, Real.exp (-((1 / 2 : ℝ) + (1 / 4 : ℝ) * ‖y‖ ^ 2)) ∂volume) =
        Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (Real.pi / (1 / 4 : ℝ)) := by
      have hrew : (fun y : Space 1 ↦ Real.exp (-((1 / 2 : ℝ) + (1 / 4 : ℝ) * ‖y‖ ^ 2))) =
          fun y : Space 1 ↦ Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) := by
        ext y; rw [← Real.exp_add]; congr 1; ring
      rw [hrew, integral_const_mul, integral_gaussian_space1]
    have hpi_gt : 1 < Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (Real.pi / (1 / 4 : ℝ)) := by
      have h1 : Real.pi / (1 / 4 : ℝ) = 4 * Real.pi := by ring
      rw [h1, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      have hexp_gt : 1 / 2 < Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
      have hsqrt_pi : 1 ≤ Real.sqrt Real.pi := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
      nlinarith
    linarith
  have hdens_lt1 : thermalDensity hg hV hθ 0 < 1 := by
    rw [thermalDensity_def]
    have hexp_le1 : Real.exp (-(1 / 4 : ℝ) *
        (2 * potentialField stdGaussKernel μθ 0 + stdQuadPotential 0)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hnn : 0 ≤ potentialField stdGaussKernel μθ 0 := by
        rw [potentialField_def]; exact integral_nonneg fun y ↦ hg.nonneg _
      simp only [stdQuadPotential, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      linarith
    have hinv_lt1 : (thermalNormalization hg hV hθ)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ hL_gt1
    nlinarith [Real.exp_pos (-(1 / 4 : ℝ) *
      (2 * potentialField stdGaussKernel μθ 0 + stdQuadPotential 0))]
  linarith

/-- **Counterexample to Corollary 3.4 (eq. `(3.12)`)**: for `d = 1`, `N = 1`, `β = 10`, `θ = 10`,
`g(x) = exp(-‖x‖^2)`, and `V(x) = ‖x‖^2`, the printed ratio
`Z_{1, 10}^V / exp(1^2 · 10 · E_{10}(μ_{10}))` is strictly less than `1`, whereas the true
next-order partition function `K_{1, 10}^{10}` is strictly greater than `1`. -/
theorem erratum_corollary_3_4_counterexample :
    let hg := isWeaklyInteracting_stdGaussKernel
    let hV := isAdmissiblePotential_stdQuadPotential
    let hθ : (1 / 8 : ℝ) < (1 : ℕ) * (10 : ℝ) := by norm_num
    let μθ : Measure (Space 1) :=
      (thermalEquilibriumMeasure (d := 1) hg hV hθ : Measure (Space 1))
    let E10 := (thermalEnergy stdGaussKernel stdQuadPotential 10 μθ).toReal
    nextOrderPartitionFunction stdGaussKernel stdQuadPotential 1 10 E10 ≠
      partitionFunction stdGaussKernel stdQuadPotential 1 10 /
        Real.exp ((1 : ℝ) ^ 2 * 10 * E10) := by
  dsimp only
  set hg := isWeaklyInteracting_stdGaussKernel
  set hV := isAdmissiblePotential_stdQuadPotential
  have hβ : (0 : ℝ) < 10 := by norm_num
  have hθ : (1 / 8 : ℝ) < (1 : ℕ) * (10 : ℝ) := by norm_num
  set μθ_prob : ProbabilityMeasure (Space 1) := thermalEquilibriumMeasure (d := 1) hg hV hθ
  set μθ : Measure (Space 1) := (μθ_prob : Measure (Space 1))
  set E10 := (thermalEnergy stdGaussKernel stdQuadPotential 10 μθ).toReal
  have hK_gt1 : 1 < nextOrderPartitionFunction stdGaussKernel stdQuadPotential 1 10 E10 := by
    have h := nextOrderPartitionFunction_gt_one hg hV (by norm_num : 1 ≤ 1) hβ hθ
    simpa [E10, μθ, μθ_prob, Nat.cast_one, one_mul] using h
  have hZ_lt1 : partitionFunction stdGaussKernel stdQuadPotential 1 10 < 1 := by
    rw [partitionFunction_def]
    have hmp := MeasureTheory.measurePreserving_piUnique
      (fun _ : Fin 1 ↦ (volume : Measure (Space 1)))
    have hrew0 : (fun X : Fin 1 → Space 1 ↦
        Real.exp (-10 * hamiltonian stdGaussKernel stdQuadPotential X)) =
        fun X : Fin 1 → Space 1 ↦
          (fun x : Space 1 ↦ Real.exp (-10 * hamiltonian stdGaussKernel stdQuadPotential
            (fun _ : Fin 1 ↦ x)))
            (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ Space 1) X) := by
      ext X; congr 3; ext i; fin_cases i; rfl
    have hint_eq := hmp.integral_comp'
      (fun x : Space 1 ↦
        Real.exp (-10 * hamiltonian stdGaussKernel stdQuadPotential (fun _ : Fin 1 ↦ x)))
    rw [hrew0, hint_eq]
    have hrew : (fun x : Space 1 ↦
        Real.exp (-10 * hamiltonian stdGaussKernel stdQuadPotential (fun _ : Fin 1 ↦ x))) =
        fun x : Space 1 ↦ Real.exp (-10 * ‖x‖ ^ 2) := by
      ext x
      simp [hamiltonian_def, stdQuadPotential]
    rw [hrew, integral_gaussian_space1]
    rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by norm_num)]
    linarith [Real.pi_lt_four]
  have hE_nonneg : 0 ≤ E10 := by
    dsimp only [E10]
    have hint10 : Integrable (fun x : Space 1 ↦ Real.exp (-10 * stdQuadPotential x)) volume := by
      have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := Space 1) (b := ((10 : ℝ) : ℂ)) (by norm_num) 0 (0 : Space 1)
      refine (h.re).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [Function.comp_def, Complex.reCLM_apply]
      have hexp : (-((10 : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : Space 1), x⟫ : ℂ)) =
          ((-10 * stdQuadPotential x : ℝ) : ℂ) := by
        simp only [stdQuadPotential]; push_cast; ring
      rw [hexp, RCLike.re_to_complex, Complex.exp_ofReal_re]
    have hV10 : IsAdmissiblePotential (d := 1) stdQuadPotential 10 :=
      { alpha_pos := by norm_num
        lsc := hV.lsc
        coercive := hV.coercive
        exp_integrable := hint10
        nonneg := hV.nonneg
        bddAbove_compact := hV.bddAbove_compact }
    have hVμ := thermalEquilibriumMeasure_integrable_potential hg hV hθ
    have h1 := thermalEnergy_eq_klDiv (g := stdGaussKernel) hV10 (le_refl 10) μθ_prob hVμ
    let R10 := refExpMeasure stdQuadPotential 10
    have hR10_eq : R10 Set.univ =
        ENNReal.ofReal (∫ x : Space 1, Real.exp (-10 * stdQuadPotential x) ∂volume) := by
      dsimp only [R10]
      rw [refExpMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hint10 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    have href_lt1 : (R10 Set.univ).toReal < 1 := by
      rw [hR10_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
      have hrew : (fun x : Space 1 ↦ Real.exp (-10 * stdQuadPotential x)) =
          fun x : Space 1 ↦ Real.exp (-10 * ‖x‖ ^ 2) := rfl
      rw [hrew, integral_gaussian_space1, Real.sqrt_lt' zero_lt_one, one_pow,
        div_lt_one (by norm_num)]
      linarith [Real.pi_lt_four]
    have hkl_ne_top : klDiv μθ R10 ≠ ⊤ := by
      have hR10_pos : 0 < R10 Set.univ := by
        rw [hR10_eq, ENNReal.ofReal_pos]
        exact integral_pos_of_integrable_nonneg_ne_zero
          (by unfold stdQuadPotential; fun_prop) hint10
          (fun _ ↦ (Real.exp_pos _).le)
          (Real.exp_pos (-10 * stdQuadPotential 0)).ne'
      have hR10_lt_top : R10 Set.univ < ⊤ := by
        rw [hR10_eq]; exact ENNReal.ofReal_lt_top
      have : IsFiniteMeasure R10 := ⟨hR10_lt_top⟩
      let c : ℝ≥0 := ((R10 Set.univ)⁻¹).toNNReal
      have hc_coe : (c : ℝ≥0∞) = (R10 Set.univ)⁻¹ :=
        ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hR10_pos.ne')
      have hc_ne_top : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
      let γ : ProbabilityMeasure (Space 1) :=
        ⟨c • R10, ⟨by
          simp [hc_coe, ENNReal.inv_mul_cancel hR10_pos.ne' hR10_lt_top.ne]⟩⟩
      have hVγ : Integrable stdQuadPotential (γ : Measure (Space 1)) := by
        have h_int : Integrable (fun x : Space 1 ↦
            stdQuadPotential x * Real.exp (-10 * stdQuadPotential x)) volume := by
          have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
            (V := Space 1) (b := ((5 : ℝ) : ℂ)) (by norm_num) 0 (0 : Space 1)
          refine (h.re).mono'
            (by unfold stdQuadPotential; fun_prop :
              Continuous (fun x : Space 1 ↦
                stdQuadPotential x * Real.exp (-10 * stdQuadPotential x))).aestronglyMeasurable
            (ae_of_all _ fun x ↦ ?_)
          dsimp only [Function.comp_def, Complex.reCLM_apply, stdQuadPotential]
          have hexp : (-((5 : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : Space 1), x⟫ : ℂ)) =
              ((-5 * ‖x‖ ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
          rw [hexp, RCLike.re_to_complex, Complex.exp_ofReal_re,
            Real.norm_of_nonneg (by positivity)]
          have hle := Real.add_one_le_exp (5 * ‖x‖ ^ 2)
          have hexp_eq : Real.exp (-5 * ‖x‖ ^ 2) =
              Real.exp (5 * ‖x‖ ^ 2) * Real.exp (-10 * ‖x‖ ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_eq]
          nlinarith [sq_nonneg ‖x‖, Real.exp_pos (-10 * ‖x‖ ^ 2)]
        refine ⟨(by unfold stdQuadPotential; fun_prop :
          Continuous (stdQuadPotential : Space 1 → ℝ)).aestronglyMeasurable, ?_⟩
        change HasFiniteIntegral stdQuadPotential (c • R10)
        rw [HasFiniteIntegral, lintegral_smul_measure]
        dsimp only [R10, refExpMeasure_def]
        have hdens_meas : Measurable (fun x : Space 1 ↦
            ENNReal.ofReal (Real.exp (-10 * stdQuadPotential x))) :=
          ENNReal.continuous_ofReal.measurable.comp
            (by unfold stdQuadPotential; fun_prop :
              Continuous (fun x : Space 1 ↦ Real.exp (-10 * stdQuadPotential x))).measurable
        rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas
            (by unfold stdQuadPotential; fun_prop :
              Continuous (fun x : Space 1 ↦ ‖stdQuadPotential x‖ₑ)).measurable]
        refine ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc_ne_top) ?_
        have hfin := h_int.hasFiniteIntegral
        rw [HasFiniteIntegral] at hfin
        refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hfin
        rw [Pi.mul_apply, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm,
          Real.norm_of_nonneg (hV.nonneg x),
          Real.norm_of_nonneg (mul_nonneg (hV.nonneg x) (Real.exp_pos _).le)]
      have hkl_γ : klDiv (γ : Measure (Space 1)) R10 ≠ ⊤ := by
        rw [klDiv_ne_top_iff]
        have hac : (γ : Measure (Space 1)) ≪ R10 :=
          Measure.AbsolutelyContinuous.smul_left (Measure.AbsolutelyContinuous.rfl (μ := R10)) c
        refine ⟨hac, ?_⟩
        have hrn : (γ : Measure (Space 1)).rnDeriv R10 =ᵐ[(γ : Measure (Space 1))] fun _ ↦ c := by
          have h1_rn := Measure.rnDeriv_smul_left (ν := R10) (μ := R10) c
          filter_upwards [hac h1_rn, hac (Measure.rnDeriv_self R10)] with x hx1 hx2
          change (c • R10).rnDeriv R10 x = ↑c
          rw [hx1, Pi.smul_apply, hx2, ENNReal.smul_def, smul_eq_mul, mul_one]
        refine (integrable_congr (hrn.mono fun x hx ↦ ?_)).mpr
          (integrable_const (Real.log (c : ℝ)))
        simp [MeasureTheory.llr, hx]
      have hEγ_ne_top :
          thermalEnergy stdGaussKernel stdQuadPotential 10 (γ : Measure (Space 1)) ≠ ⊤ := by
        rw [thermalEnergy_eq_klDiv (g := stdGaussKernel) hV10 (le_refl 10) γ hVγ]
        dsimp only [R10] at hkl_γ
        have hkl_ereal :
            (klDiv (γ : Measure (Space 1)) (refExpMeasure stdQuadPotential 10) : EReal) ≠ ⊤ := by
          simpa using hkl_γ
        have hne1 :
            (interactionEnergy stdGaussKernel (γ : Measure (Space 1)) +
              (1 - 10 / 10) * ∫ x : Space 1, stdQuadPotential x ∂(γ : Measure (Space 1)) -
              10⁻¹ * ((refExpMeasure stdQuadPotential 10 Set.univ).toReal - 1) : EReal) ≠ ⊤ :=
          EReal.coe_ne_top _
        have hinv : ((10 : ℝ) : EReal)⁻¹ = ((10⁻¹ : ℝ) : EReal) := by norm_cast
        have hne2 :
            ((10 : ℝ) : EReal)⁻¹ *
              (klDiv (γ : Measure (Space 1)) (refExpMeasure stdQuadPotential 10) : EReal) ≠ ⊤ := by
          rw [hinv]
          exact (EReal.mul_ne_top _ _).mpr
            ⟨Or.inl (EReal.coe_ne_bot _),
             Or.inl (by norm_cast; norm_num),
             Or.inl (EReal.coe_ne_top _),
             Or.inr hkl_ereal⟩
        exact EReal.add_ne_top hne1 hne2
      have hmin := thermalEquilibriumMeasure_isMin hg hV hθ γ hVγ
      have hmin' : thermalEnergy stdGaussKernel stdQuadPotential 10 μθ ≤
          thermalEnergy stdGaussKernel stdQuadPotential 10 (γ : Measure (Space 1)) := by
        simpa [μθ, μθ_prob, Nat.cast_one, one_mul] using hmin
      have hE_ne_top : thermalEnergy stdGaussKernel stdQuadPotential 10 μθ ≠ ⊤ :=
        ne_top_of_le_ne_top hEγ_ne_top hmin'
      rw [h1] at hE_ne_top
      intro htop
      dsimp only [R10] at htop
      have htop' : (klDiv μθ (refExpMeasure stdQuadPotential 10) : EReal) = ⊤ := by
        simp [htop]
      rw [htop'] at hE_ne_top
      rw [EReal.coe_mul_top_of_pos (by norm_num : (0 : ℝ) < 10⁻¹),
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hE_ne_top
      exact hE_ne_top rfl
    rw [h1]
    have hkl_real : (klDiv μθ R10).toReal ≥ 0 := ENNReal.toReal_nonneg
    have hinter_nn : 0 ≤ interactionEnergy stdGaussKernel μθ :=
      interactionEnergy_nonneg hg μθ
    have hexp_eq :
        ((interactionEnergy stdGaussKernel μθ -
            (10 : ℝ)⁻¹ * ((R10 Set.univ).toReal - 1) : EReal) +
          ((10 : ℝ) : EReal)⁻¹ * (klDiv μθ R10 : EReal)).toReal =
        (interactionEnergy stdGaussKernel μθ -
            (10 : ℝ)⁻¹ * ((R10 Set.univ).toReal - 1)) +
          (10 : ℝ)⁻¹ * (klDiv μθ R10).toReal := by
      have hkl_coe : (klDiv μθ R10 : EReal) = ((klDiv μθ R10).toReal : EReal) := by
        rw [← ENNReal.ofReal_toReal hkl_ne_top]
        simp
      rw [hkl_coe]
      norm_cast
    have hsub : (1 - 10 / 10 : ℝ) = 0 := by norm_num
    rw [hsub, zero_mul, add_zero]
    change (((interactionEnergy stdGaussKernel μθ -
        (10 : ℝ)⁻¹ * ((R10 Set.univ).toReal - 1) : EReal) +
      ((10 : ℝ) : EReal)⁻¹ * (klDiv μθ R10 : EReal)).toReal) ≥ 0
    rw [hexp_eq]
    nlinarith
  have hexp_ge1 : 1 ≤ Real.exp ((1 : ℝ) ^ 2 * 10 * E10) := by
    rw [Real.one_le_exp_iff]
    nlinarith
  have hdiv_lt1 : partitionFunction stdGaussKernel stdQuadPotential 1 10 /
      Real.exp ((1 : ℝ) ^ 2 * 10 * E10) < 1 := by
    rw [div_lt_one (Real.exp_pos _)]
    linarith
  linarith

/-- Confining potential `V(0) = 0`, `V(x) = ‖x‖² + 20` (`x ≠ 0`) with Dirac equilibrium
measure `δ_0` (`ent[δ_0] = ∞`). -/
def spikedPotential : Space 1 → ℝ :=
  fun x ↦ if x = 0 then 0 else ‖x‖ ^ 2 + 20

/-- `spikedPotential` is admissible in `ℝ¹` with `α₀ = 1`. -/
lemma isAdmissiblePotential_spikedPotential :
    IsAdmissiblePotential (d := 1) spikedPotential 1 := by
  refine
    { alpha_pos := zero_lt_one
      lsc := ?_
      coercive := ?_
      exp_integrable := ?_
      nonneg := fun x ↦ by unfold spikedPotential; split_ifs <;> positivity
      bddAbove_compact := fun K hK ↦ ?_ }
  · intro x₀
    by_cases hx₀ : x₀ = 0
    · subst hx₀
      intro y hy
      simp only [spikedPotential, ↓reduceIte] at hy
      filter_upwards [univ_mem] with x _
      unfold spikedPotential
      split_ifs
      · exact hy
      · linarith [sq_nonneg ‖x‖]
    · have hcont_at : ContinuousAt spikedPotential x₀ := by
        refine (ContinuousAt.congr (f := fun x : Space 1 ↦ ‖x‖ ^ 2 + 20) ?_ ?_)
        · fun_prop
        · filter_upwards [isOpen_ne.mem_nhds hx₀] with x hx
          simp [spikedPotential, hx]
      exact hcont_at.lowerSemicontinuousAt
  · rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (max |b| 1)] with x hx
    have hx_ne : x ≠ 0 := by
      intro h0; subst h0; simp at hx; linarith [le_max_right |b| 1]
    simp only [spikedPotential, hx_ne, ↓reduceIte]
    have h1 : 1 ≤ ‖x‖ := (le_max_right |b| 1).trans hx.le
    have h2 : |b| ≤ ‖x‖ := (le_max_left |b| 1).trans hx.le
    nlinarith [le_abs_self b]
  · have hmeas : Measurable spikedPotential :=
      Measurable.ite (measurableSet_singleton 0) measurable_const
        (by fun_prop : Measurable fun x : Space 1 ↦ ‖x‖ ^ 2 + 20)
    refine isAdmissiblePotential_stdQuadPotential.exp_integrable.mono'
      (measurable_const.mul hmeas).exp.aestronglyMeasurable ?_
    have hae_ne : ∀ᵐ x : Space 1 ∂volume, x ≠ 0 := by
      simp [ae_iff]
    filter_upwards [hae_ne] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    simp only [spikedPotential, stdQuadPotential, hx, ↓reduceIte]
    linarith [sq_nonneg ‖x‖]
  · obtain ⟨M, hM⟩ := (hK.image (by fun_prop : Continuous fun x : Space 1 ↦ ‖x‖ ^ 2 + 20)).bddAbove
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨x, hxK, rfl⟩
    unfold spikedPotential
    split_ifs
    · exact le_max_right M 0
    · exact le_trans (hM ⟨x, hxK, rfl⟩) (le_max_left M 0)

/-- **Counterexample to Remark 3.7 (`\label{rem:qual}`, eq. `(3.38)`)**: without the finite-entropy
hypothesis `ent[μ_V] < ∞` from Lemma 3.6, the conclusion `lim_{θ → ∞} -(1/θ) log L_θ = 2 c_∞`
fails. For `d = 1`, `g(x) = exp(-‖x‖^2)`, `V(0) = 0`, and `V(x) = ‖x‖^2 + 20` (`x ≠ 0`),
`V` is admissible and `μ_V = δ_0` gives `2 c_∞ = 2`, whereas `-(1/θ) log L_θ ≥ 19` for all
`θ > 1`. -/
theorem erratum_remark_3_7_counterexample :
    let hg := isWeaklyInteracting_stdGaussKernel
    let hV := isAdmissiblePotential_spikedPotential
    2 * equilibriumConstant (d := 1) hg hV = 2 ∧
      ∀ {θ : ℝ} (hθ : 1 < θ),
        19 ≤ -θ⁻¹ * Real.log (thermalNormalization (d := 1) hg hV hθ) := by
  dsimp only
  set hg := isWeaklyInteracting_stdGaussKernel
  set hV := isAdmissiblePotential_spikedPotential
  let δ₀ : ProbabilityMeasure (Space 1) := ⟨Measure.dirac 0, inferInstance⟩
  have hμV_dirac : equilibriumMeasure (d := 1) hg hV = δ₀ := by
    symm
    refine equilibriumMeasure_unique hg hV (μ := δ₀)
      (integrable_dirac (by simp [spikedPotential])) fun ν hνV ↦ ?_
    rw [meanFieldEnergy_def, meanFieldEnergy_def]
    have hdir_E : interactionEnergy stdGaussKernel (δ₀ : Measure (Space 1)) = 1 := by
      rw [interactionEnergy_def]
      simp [δ₀, stdGaussKernel, Measure.dirac_prod_dirac]
    have hdir_V : ∫ x : Space 1, spikedPotential x ∂(δ₀ : Measure (Space 1)) = 0 := by
      simp [δ₀, spikedPotential]
    rw [hdir_E, hdir_V, add_zero]
    by_cases hν0 : (ν : Measure (Space 1)) {(0 : Space 1)} = 1
    · have hν_eq : ν = δ₀ := by
        ext s hs
        by_cases h0 : (0 : Space 1) ∈ s
        · have hle : (ν : Measure (Space 1)) s ≤ 1 := by
            simpa using measure_mono (Set.subset_univ s) (μ := (ν : Measure (Space 1)))
          have hge : 1 ≤ (ν : Measure (Space 1)) s :=
            hν0 ▸ measure_mono (Set.singleton_subset_iff.mpr h0)
          simp [δ₀, h0, le_antisymm hle hge]
        · have hdisj : Disjoint s {(0 : Space 1)} := Set.disjoint_singleton_right.mpr h0
          have hunion := measure_union hdisj (measurableSet_singleton (0 : Space 1))
            (μ := (ν : Measure (Space 1)))
          have hle1 : (ν : Measure (Space 1)) (s ∪ {(0 : Space 1)}) ≤ 1 := by
            simpa using measure_mono (Set.subset_univ _) (μ := (ν : Measure (Space 1)))
          rw [hunion, hν0] at hle1
          have hs0 : (ν : Measure (Space 1)) s = 0 := by
            have hle01 : (ν : Measure (Space 1)) s + 1 ≤ 0 + 1 := by simpa using hle1
            exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hle01)
          simp [δ₀, h0, hs0]
      rw [hν_eq, interactionEnergy_def]
      simp [δ₀, stdGaussKernel, spikedPotential, Measure.dirac_prod_dirac]
    · have hν_lt1 : ((ν : Measure (Space 1)) {(0 : Space 1)}).toReal < 1 := by
        have hle1 : (ν : Measure (Space 1)) {(0 : Space 1)} ≤ 1 := by
          simpa using measure_mono (Set.subset_univ _) (μ := (ν : Measure (Space 1)))
        have hlt1 : (ν : Measure (Space 1)) {(0 : Space 1)} < 1 := lt_of_le_of_ne hle1 hν0
        exact (ENNReal.toReal_lt_toReal (lt_of_lt_of_le hlt1 le_top).ne ENNReal.one_ne_top).mpr hlt1
      have hcompl_eq : ((ν : Measure (Space 1)) ({(0 : Space 1)}ᶜ)).toReal =
          1 - ((ν : Measure (Space 1)) {(0 : Space 1)}).toReal := by
        have hc := measureReal_compl (measurableSet_singleton (0 : Space 1))
          (μ := (ν : Measure (Space 1)))
        simpa [probReal_univ, measureReal_def] using hc
      have hcompl_pos : 0 < ((ν : Measure (Space 1)) ({(0 : Space 1)}ᶜ)).toReal := by
        linarith
      have hV_ge : 20 * ((ν : Measure (Space 1)) ({(0 : Space 1)}ᶜ)).toReal ≤
          ∫ x : Space 1, spikedPotential x ∂(ν : Measure (Space 1)) := by
        calc 20 * ((ν : Measure (Space 1)) ({(0 : Space 1)}ᶜ)).toReal
            = ∫ _ in ({(0 : Space 1)} : Set (Space 1))ᶜ, (20 : ℝ) ∂(ν : Measure (Space 1)) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
          _ ≤ ∫ x in ({(0 : Space 1)} : Set (Space 1))ᶜ, spikedPotential x
                ∂(ν : Measure (Space 1)) := by
              refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
                hνV.integrableOn (measurableSet_singleton (0 : Space 1)).compl fun x hx ↦ ?_
              have hx_ne : x ≠ 0 := by simpa using hx
              simp only [spikedPotential, hx_ne, ↓reduceIte]
              linarith [sq_nonneg ‖x‖]
          _ ≤ ∫ x : Space 1, spikedPotential x ∂(ν : Measure (Space 1)) :=
              setIntegral_le_integral hνV (ae_of_all _ fun x ↦ hV.nonneg x)
      have h_int_ge : (((ν : Measure (Space 1)) {(0 : Space 1)}).toReal) ^ 2 ≤
          interactionEnergy stdGaussKernel (ν : Measure (Space 1)) := by
        rw [interactionEnergy_def]
        have hint_g : Integrable (fun p : Space 1 × Space 1 ↦ stdGaussKernel (p.1 - p.2))
            ((ν : Measure (Space 1)).prod (ν : Measure (Space 1))) :=
          Integrable.of_bound
            (hg.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
            1 (ae_of_all _ fun p ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]
              simp [stdGaussKernel])
        calc (((ν : Measure (Space 1)) {(0 : Space 1)}).toReal) ^ 2
            = (((ν : Measure (Space 1)).prod (ν : Measure (Space 1)))
                (({(0 : Space 1)} : Set (Space 1)) ×ˢ ({(0 : Space 1)} : Set (Space 1)))).toReal *
              1 := by
              rw [Measure.prod_prod, ENNReal.toReal_mul, sq, mul_one]
          _ = ∫ _ in (({(0 : Space 1)} : Set (Space 1)) ×ˢ ({(0 : Space 1)} : Set (Space 1))),
                (1 : ℝ) ∂((ν : Measure (Space 1)).prod (ν : Measure (Space 1))) := by
              rw [setIntegral_const, smul_eq_mul, measureReal_def]
          _ ≤ ∫ p in (({(0 : Space 1)} : Set (Space 1)) ×ˢ ({(0 : Space 1)} : Set (Space 1))),
                stdGaussKernel (p.1 - p.2)
                ∂((ν : Measure (Space 1)).prod (ν : Measure (Space 1))) := by
              refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
                hint_g.integrableOn
                ((measurableSet_singleton (0 : Space 1)).prod
                  (measurableSet_singleton (0 : Space 1))) fun p hp ↦ ?_
              simp only [Set.mem_prod, Set.mem_singleton_iff] at hp
              rw [hp.1, hp.2]
              simp [stdGaussKernel]
          _ ≤ ∫ p : Space 1 × Space 1, stdGaussKernel (p.1 - p.2)
                ∂((ν : Measure (Space 1)).prod (ν : Measure (Space 1))) :=
              setIntegral_le_integral hint_g (ae_of_all _ fun p ↦ hg.nonneg _)
      set p := ((ν : Measure (Space 1)) {(0 : Space 1)}).toReal
      nlinarith
  constructor
  · rw [equilibriumConstant_def, hμV_dirac, interactionEnergy_def]
    simp [δ₀, stdGaussKernel, spikedPotential, Measure.dirac_prod_dirac]
  · intro θ hθ
    have hθ_pos : 0 < θ := lt_trans zero_lt_one hθ
    have hL_le : thermalNormalization (d := 1) hg hV hθ ≤ Real.exp (-19 * θ) := by
      rw [thermalNormalization_def]
      have hae_ne : ∀ᵐ x : Space 1 ∂volume, x ≠ 0 := by
        simp [ae_iff]
      have hint_bnd : Integrable (fun x : Space 1 ↦ Real.exp (-20 * θ - θ * ‖x‖ ^ 2)) volume := by
        have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
          (V := Space 1) (b := (θ : ℂ)) (by exact_mod_cast hθ_pos) 0 (0 : Space 1)).const_mul
          (Real.exp (-20 * θ))
        refine (h.re).congr (ae_of_all _ fun x ↦ ?_)
        dsimp only [Function.comp_def, Complex.reCLM_apply]
        have hexp : (-(θ : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : Space 1), x⟫ : ℂ)) =
            ((-θ * ‖x‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
        simp only [RCLike.re_to_complex, Complex.ofReal_re, ← Real.exp_add]
        congr 1; ring
      have hint_L : Integrable
          (fun x : Space 1 ↦
            Real.exp (-θ * (2 * potentialField stdGaussKernel
              (thermalEquilibriumMeasure (d := 1) hg hV hθ : Measure (Space 1)) x +
              spikedPotential x)))
          volume := by
        have hpos := thermalNormalization_pos (d := 1) hg hV hθ
        rw [thermalNormalization_def] at hpos
        by_contra hnot
        rw [integral_undef hnot] at hpos
        exact lt_irrefl 0 hpos
      calc ∫ x : Space 1,
            Real.exp (-θ * (2 * potentialField stdGaussKernel
              (thermalEquilibriumMeasure (d := 1) hg hV hθ : Measure (Space 1)) x +
              spikedPotential x))
            ∂volume
          ≤ ∫ x : Space 1, Real.exp (-20 * θ - θ * ‖x‖ ^ 2) ∂volume := by
            refine integral_mono_ae hint_L hint_bnd ?_
            filter_upwards [hae_ne] with x hx
            refine Real.exp_le_exp.mpr ?_
            have hh_nn : 0 ≤ potentialField stdGaussKernel
                (thermalEquilibriumMeasure (d := 1) hg hV hθ : Measure (Space 1)) x := by
              rw [potentialField_def]; exact integral_nonneg fun y ↦ hg.nonneg _
            simp only [spikedPotential, hx, ↓reduceIte]
            nlinarith
        _ = Real.exp (-20 * θ) * Real.sqrt (Real.pi / θ) := by
            have hrew : (fun x : Space 1 ↦ Real.exp (-20 * θ - θ * ‖x‖ ^ 2)) =
                fun x : Space 1 ↦ Real.exp (-20 * θ) * Real.exp (-θ * ‖x‖ ^ 2) := by
              ext x; rw [← Real.exp_add]; congr 1; ring
            rw [hrew, integral_const_mul, integral_gaussian_space1]
        _ ≤ Real.exp (-20 * θ) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            rw [Real.sqrt_le_iff]
            refine ⟨by norm_num, ?_⟩
            rw [div_le_iff₀ hθ_pos]
            nlinarith [Real.pi_lt_four]
        _ ≤ Real.exp (-20 * θ) * Real.exp θ := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            have := Real.add_one_le_exp θ
            linarith
        _ = Real.exp (-19 * θ) := by
            rw [← Real.exp_add]; congr 1; ring
    have hL_pos := thermalNormalization_pos (d := 1) hg hV hθ
    have hlog_le : Real.log (thermalNormalization (d := 1) hg hV hθ) ≤ -19 * θ :=
      (Real.log_le_log hL_pos hL_le).trans (by rw [Real.log_exp])
    have hmul : 19 * θ ≤ -Real.log (thermalNormalization (d := 1) hg hV hθ) := by linarith
    calc 19 = θ⁻¹ * (19 * θ) := by field_simp [hθ_pos.ne']
      _ ≤ θ⁻¹ * (-Real.log (thermalNormalization (d := 1) hg hV hθ)) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hθ_pos.le)
      _ = -θ⁻¹ * Real.log (thermalNormalization (d := 1) hg hV hθ) := by ring

/-- **Counterexample to Corollary 2.5 (eq. `(2.8)`)**: in `d = 1` with `g(x) = exp(-‖x‖^2)` and
`V(x) = ‖x‖^2 + 1`, the printed quantity `V(x) + h^{μ_V}(x) - c_∞` is strictly bounded below by
`1 / 2 > 0` on the complement of the empty compact set `K = ∅`, yet the confinement probability
`ℙ_{N,β}(emp_N(ℝ^1 \ ∅) ≥ 1/N)` equals `1` for every `N ≥ 1`. -/
theorem erratum_corollary_2_6_counterexample :
    let hg := isWeaklyInteracting_stdGaussKernel
    let hV := isAdmissiblePotential_shiftedQuadPotential
    let K : Set (Space 1) := ∅
    IsCompact K ∧
      ∃ δ > 0, (∀ x ∈ Kᶜ, δ ≤ shiftedQuadPotential x +
        potentialField stdGaussKernel
          (equilibriumMeasure (d := 1) hg hV : Measure (Space 1)) x -
        equilibriumConstant (d := 1) hg hV) ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {β : ℝ}, 0 < β → (1 / 8 : ℝ) ≤ (N : ℝ) * β →
        (gibbsMeasure (d := 1) stdGaussKernel shiftedQuadPotential N β)
          {X : Fin N → Space 1 | (1 / (N : ℝ)) ≤ ((empiricalMeasure X) Kᶜ).toReal} = 1 := by
  dsimp only
  set hg := isWeaklyInteracting_stdGaussKernel
  set hV := isAdmissiblePotential_shiftedQuadPotential
  refine ⟨isCompact_empty, 1 / 2, by norm_num, fun x _ ↦ ?_, fun {N} hN {β} hβ hθ ↦ ?_⟩
  · have hel := equilibrium_euler_lagrange_ge (d := 1) hg hV x
    have hV_ge1 : 1 ≤ shiftedQuadPotential x := by
      unfold shiftedQuadPotential
      linarith [sq_nonneg ‖x‖]
    linarith
  · have hprob := isProbabilityMeasure_gibbsMeasure (d := 1) hg hV (N := N) (β := β) hβ hθ
    have huniv : {X : Fin N → Space 1 |
        (1 / (N : ℝ)) ≤ ((empiricalMeasure X) (∅ : Set (Space 1))ᶜ).toReal} = Set.univ := by
      ext X
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [Set.mem_ofPred_eq, Set.compl_empty, Set.mem_univ, iff_true,
        empiricalMeasure_def, one_div, smul_apply, sum_apply, measure_univ,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ge_iff_le]
      rw [inv_mul_cancel₀ hN_pos.ne']
      exact inv_le_one_of_one_le₀ ((Nat.one_le_cast (α := ℝ)).mpr hN)
    rw [huniv, measure_univ]

private lemma volume_Icc_single_zero (r : ℝ) :
    volume (Set.Icc (0 : Space 1) (EuclideanSpace.single (0 : Fin 1) r)) = ENNReal.ofReal r := by
  let e : Space 1 ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hpre : e ⁻¹' Set.Icc (0 : ℝ) r =
      Set.Icc (0 : Space 1) (EuclideanSpace.single (0 : Fin 1) r) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc, e, MeasurableEquiv.trans_apply,
      MeasurableEquiv.funUnique_apply]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
      · exact h0
      · simpa [EuclideanSpace.single, PiLp.single_apply] using h1
    · rintro ⟨h0, h1⟩
      refine ⟨?_, ?_⟩
      · simpa using h0 (0 : Fin 1)
      · simpa [EuclideanSpace.single, PiLp.single_apply] using h1 (0 : Fin 1)
  rw [← hpre, measurePreserving_space1_real.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc, sub_zero]

/-- **Counterexample to Lemma 7.7 (`\label{lem:weakconv}` / `\label{lem:weakconv2}`)**: in `d = 1`,
the single-particle point processes `𝔓_N` with `1`-point correlation function
`R_1^N(x) = (N + 1) 1_{[0, 1/(N+1)]}(x)` and `R_k^N = 0` (`k ≥ 2`) satisfy `R_k^N → 0` pointwise
almost everywhere and `sup_N ∑_{k ≥ 1} (1/k!) ∫_{Ω^k} R_k^N ≤ 1 < ∞` for every compact `Ω`, yet
`𝔓_N` does not converge weakly to the empty point process `δ_0` (missing local uniform
integrability of `{R_k^N}`). -/
theorem erratum_lemma_7_7_counterexample :
    let law_N (N : ℕ) : Measure (Measure (Space 1)) :=
      ((volume.restrict (Set.Icc (0 : Space 1)
          (EuclideanSpace.single (0 : Fin 1) (((N + 1 : ℕ) : ℝ)⁻¹)))).withDensity
        fun _ ↦ ENNReal.ofReal ((N + 1 : ℕ) : ℝ)).map
        (fun x : Space 1 ↦ Measure.dirac x)
    let R_N (N k : ℕ) (X : Fin k → Space 1) : ℝ :=
      if hk : k = 1 then
        if (X ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one hk.symm⟩) (0 : Fin 1) ∈
            Set.Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ)⁻¹) then
          ((N + 1 : ℕ) : ℝ)
        else 0
      else 0
    (∀ (k : ℕ), 1 ≤ k → ∀ᵐ X : Fin k → Space 1 ∂Measure.pi (fun _ ↦ volume),
      Tendsto (fun N ↦ R_N N k X) atTop (𝓝 0)) ∧
    (∀ (Ω : Set (Space 1)), IsCompact Ω →
      ∀ N : ℕ,
        (∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ *
          ∫ X : Fin (k + 1) → Space 1 in Set.pi Set.univ (fun _ : Fin (k + 1) ↦ Ω),
            R_N N (k + 1) X ∂Measure.pi (fun _ ↦ volume)) ≤ 1) ∧
    ¬ TendstoPointProcessWeakly law_N (fun _ ↦ id) (Measure.dirac (0 : Measure (Space 1))) id := by
  dsimp only
  set law_N : ℕ → Measure (Measure (Space 1)) := fun N ↦
    ((volume.restrict (Set.Icc (0 : Space 1)
        (EuclideanSpace.single (0 : Fin 1) (((N + 1 : ℕ) : ℝ)⁻¹)))).withDensity
      fun _ ↦ ENNReal.ofReal ((N + 1 : ℕ) : ℝ)).map
      (fun x : Space 1 ↦ Measure.dirac x)
  set R_N : ℕ → ∀ k : ℕ, (Fin k → Space 1) → ℝ := fun N k X ↦
    if hk : k = 1 then
      if (X ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (hk.symm : 1 = k)⟩) (0 : Fin 1) ∈
          Set.Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ)⁻¹) then
        ((N + 1 : ℕ) : ℝ)
      else 0
    else 0
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    by_cases hk1 : k = 1
    · subst hk1
      have hae_ne : ∀ᵐ X : Fin 1 → Space 1 ∂Measure.pi (fun _ ↦ volume),
          (X ⟨0, Nat.zero_lt_one⟩) (0 : Fin 1) ≠ 0 := by
        have hmp := MeasureTheory.measurePreserving_piUnique
          (fun _ : Fin 1 ↦ (volume : Measure (Space 1)))
        have hpre : {X : Fin 1 → Space 1 | ¬ (X ⟨0, Nat.zero_lt_one⟩) (0 : Fin 1) ≠ 0} =
            (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ Space 1)) ⁻¹' {(0 : Space 1)} := by
          ext X
          simp only [ne_eq, not_not, Set.mem_ofPred_eq, Set.mem_preimage,
            MeasurableEquiv.piUnique_apply, Set.mem_singleton_iff]
          refine ⟨fun h ↦ by ext i; fin_cases i; exact h, fun h ↦ ?_⟩
          have h0 : X 0 = 0 := h
          simp [h0]
        rw [ae_iff, hpre,
          hmp.measure_preimage (measurableSet_singleton (0 : Space 1)).nullMeasurableSet,
          measure_singleton]
      filter_upwards [hae_ne] with X hX0
      by_cases hpos : 0 < (X ⟨0, Nat.zero_lt_one⟩) (0 : Fin 1)
      · obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((X ⟨0, Nat.zero_lt_one⟩) (0 : Fin 1))⁻¹
        have hN₀' : ((X (0 : Fin 1)) (0 : Fin 1))⁻¹ < (N₀ : ℝ) := hN₀
        refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
        simp only [↓reduceDIte, ite_eq_right_iff]
        intro hmem
        have hle : (X (0 : Fin 1)).ofLp 0 ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := hmem.2
        have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        have hlt : ((N + 1 : ℕ) : ℝ)⁻¹ < (X (0 : Fin 1)).ofLp 0 := by
          change ((N + 1 : ℕ) : ℝ)⁻¹ < (X ⟨0, Nat.zero_lt_one⟩).ofLp 0
          rw [inv_lt_comm₀ hN_pos hpos]
          have h1 : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
          push_cast
          linarith
        push_cast at hle
        push_cast at hlt
        linarith
      · push Not at hpos
        have hneg : (X ⟨0, Nat.zero_lt_one⟩) (0 : Fin 1) < 0 := lt_of_le_of_ne hpos hX0
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ ?_
        simp only [↓reduceDIte, ite_eq_right_iff]
        intro hmem
        have hge : 0 ≤ (X ⟨0, Nat.zero_lt_one⟩) (0 : Fin 1) := hmem.1
        linarith
    · refine ae_of_all _ fun X ↦ ?_
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ ?_
      simp [hk1]
  · intro Ω hΩ N
    have htsum :
        (∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ *
          ∫ X : Fin (k + 1) → Space 1 in Set.pi Set.univ (fun _ : Fin (k + 1) ↦ Ω),
            R_N N (k + 1) X ∂Measure.pi (fun _ ↦ volume)) =
        ∫ X : Fin 1 → Space 1 in Set.pi Set.univ (fun _ : Fin 1 ↦ Ω),
          R_N N 1 X ∂Measure.pi (fun _ ↦ volume) := by
      rw [tsum_eq_single 0]
      · simp
      · intro b hb
        simp [R_N, hb]
    rw [htsum]
    have hpi_rest : (Measure.pi (fun _ : Fin 1 ↦ (volume : Measure (Space 1)))).restrict
        (Set.pi Set.univ (fun _ : Fin 1 ↦ Ω)) =
        Measure.pi (fun _ : Fin 1 ↦ volume.restrict Ω) := by
      rw [Measure.restrict_pi_pi]
    rw [hpi_rest]
    have hmp_Ω := MeasureTheory.measurePreserving_piUnique
      (fun _ : Fin 1 ↦ volume.restrict Ω)
    have hrew0 : (fun X : Fin 1 → Space 1 ↦ R_N N 1 X) =
        fun X : Fin 1 → Space 1 ↦
          (fun x : Space 1 ↦ R_N N 1 (fun _ : Fin 1 ↦ x))
            (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ Space 1) X) := by
      ext X; congr 1
    have hint_Ω := hmp_Ω.integral_comp' (fun x : Space 1 ↦ R_N N 1 (fun _ : Fin 1 ↦ x))
    rw [hrew0, hint_Ω]
    let I_N : Set (Space 1) :=
      Set.Icc (0 : Space 1) (EuclideanSpace.single (0 : Fin 1) (((N + 1 : ℕ) : ℝ)⁻¹))
    have hIN_meas : MeasurableSet I_N := measurableSet_Icc
    have hvol_IN : volume I_N = ENNReal.ofReal (((N + 1 : ℕ) : ℝ)⁻¹) :=
      volume_Icc_single_zero _
    have hrew : (fun x : Space 1 ↦ R_N N 1 (fun _ : Fin 1 ↦ x)) =
        I_N.indicator (fun _ ↦ ((N + 1 : ℕ) : ℝ)) := by
      ext x
      simp only [R_N, ↓reduceDIte]
      by_cases hx : x ∈ I_N
      · have hcond : (0 : ℝ) ≤ x.ofLp 0 ∧
            x.ofLp 0 ≤ ((N + 1 : ℕ) : ℝ)⁻¹ :=
          ⟨hx.1 (0 : Fin 1), by
            simpa [EuclideanSpace.single, PiLp.single_apply] using hx.2 (0 : Fin 1)⟩
        push_cast at hcond
        simp [hx, hcond]
      · have hcond : ¬ ((0 : ℝ) ≤ x.ofLp 0 ∧
            x.ofLp 0 ≤ ((N + 1 : ℕ) : ℝ)⁻¹) := by
          intro hmem
          apply hx
          refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
          · exact hmem.1
          · simpa [EuclideanSpace.single, PiLp.single_apply] using hmem.2
        push_cast at hcond
        simp [hx, hcond]
    rw [hrew, integral_indicator hIN_meas, Measure.restrict_restrict hIN_meas]
    have hle_vol : (volume (I_N ∩ Ω)).toReal ≤ (volume I_N).toReal :=
      ENNReal.toReal_mono (by rw [hvol_IN]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_left)
    rw [hvol_IN, ENNReal.toReal_ofReal (by positivity)] at hle_vol
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
    have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    calc (volume (I_N ∩ Ω)).toReal * ((N + 1 : ℕ) : ℝ)
        ≤ (((N + 1 : ℕ) : ℝ)⁻¹) * ((N + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hle_vol hN_pos.le
      _ = 1 := inv_mul_cancel₀ hN_pos.ne'
  · intro hweak
    let f : Space 1 → ℝ≥0 := fun x ↦ ⟨max 0 (1 - ‖x‖), le_max_left 0 _⟩
    have hf_cont : Continuous f := by
      refine Continuous.subtype_mk ?_ _
      fun_prop
    have hf_supp : HasCompactSupport f := by
      rw [hasCompactSupport_def]
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Space 1) 1)
        isClosed_closure ?_
      refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
      by_contra hx_not
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx_not
      have hf0 : f x = 0 := by
        ext
        simp [f, max_eq_left (by linarith : 1 - ‖x‖ ≤ 0)]
        rfl
      exact hx hf0
    have ht := hweak f hf_cont hf_supp
    have hφ_meas : Measurable (fun ω : Measure (Space 1) ↦
        (ENNReal.expNeg (∫⁻ x : Space 1, (f x : ℝ≥0∞) ∂id ω) : ℝ)) := by
      fun_prop
    have h_dirac_val : pointProcessLaplace (Measure.dirac (0 : Measure (Space 1))) id f = 1 := by
      rw [pointProcessLaplace_def, integral_dirac' _ _ hφ_meas.stronglyMeasurable]
      simp
    have h_law_le (N : ℕ) (hN : 1 ≤ N) :
        pointProcessLaplace (law_N N) id f ≤ Real.exp (-(1 / 2 : ℝ)) := by
      rw [pointProcessLaplace_def]
      let I_N : Set (Space 1) :=
        Set.Icc (0 : Space 1) (EuclideanSpace.single (0 : Fin 1) (((N + 1 : ℕ) : ℝ)⁻¹))
      have hIN_meas : MeasurableSet I_N := measurableSet_Icc
      have hvol_IN : volume I_N = ENNReal.ofReal (((N + 1 : ℕ) : ℝ)⁻¹) :=
        volume_Icc_single_zero _
      let μ_N : Measure (Space 1) :=
        (volume.restrict I_N).withDensity (fun _ ↦ ENNReal.ofReal ((N + 1 : ℕ) : ℝ))
      have hμN_univ : μ_N Set.univ = 1 := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, setLIntegral_const,
          hvol_IN, ← ENNReal.ofReal_mul (by positivity)]
        have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        rw [mul_inv_cancel₀ hN_pos.ne', ENNReal.ofReal_one]
      have hμN_prob : IsProbabilityMeasure μ_N := ⟨hμN_univ⟩
      dsimp only [law_N]
      change ∫ ω : Measure (Space 1),
          (ENNReal.expNeg (∫⁻ x : Space 1, (f x : ℝ≥0∞) ∂id ω) : ℝ)
          ∂(μ_N.map Measure.dirac) ≤ _
      rw [integral_map Measure.measurable_dirac.aemeasurable hφ_meas.aestronglyMeasurable]
      have hpt : ∀ᵐ x : Space 1 ∂μ_N,
          (ENNReal.expNeg (∫⁻ y : Space 1, (f y : ℝ≥0∞) ∂id (Measure.dirac x)) : ℝ) ≤
            Real.exp (-(1 / 2 : ℝ)) := by
        have hae_IN : ∀ᵐ x : Space 1 ∂μ_N, x ∈ I_N := by
          rw [ae_iff, ← Set.compl_def, withDensity_apply _ hIN_meas.compl,
            Measure.restrict_restrict hIN_meas.compl, Set.compl_inter_self,
            Measure.restrict_empty, lintegral_zero_measure]
        have hf_enn : Measurable (fun y : Space 1 ↦ (f y : ℝ≥0∞)) := by fun_prop
        filter_upwards [hae_IN] with x hx
        rw [id_eq, lintegral_dirac' _ hf_enn]
        have hx_norm : ‖x‖ ≤ 1 / 2 := by
          have hx0_nn : 0 ≤ x.ofLp 0 := hx.1 (0 : Fin 1)
          rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _),
            abs_of_nonneg hx0_nn]
          have hle : x.ofLp 0 ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := by
            simpa [EuclideanSpace.single] using hx.2 (0 : Fin 1)
          have hinv_le : (((N + 1 : ℕ) : ℝ)⁻¹) ≤ 1 / 2 := by
            rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]
            exact_mod_cast Nat.succ_le_succ hN
          linarith
        have hfx : (1 / 2 : ℝ) ≤ (f x : ℝ) := le_max_of_le_right (by linarith)
        rw [ENNReal.expNeg_coe, Real.coe_toNNReal _ (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (by linarith)
      calc ∫ x : Space 1,
              (ENNReal.expNeg (∫⁻ y : Space 1, (f y : ℝ≥0∞) ∂id (Measure.dirac x)) : ℝ) ∂μ_N
          ≤ ∫ _ : Space 1, Real.exp (-(1 / 2 : ℝ)) ∂μ_N :=
            integral_mono_ae
              (Integrable.of_bound (hφ_meas.comp Measure.measurable_dirac).aestronglyMeasurable 1
                (ae_of_all _ fun _ ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
                  exact_mod_cast ENNReal.expNeg_le_one _))
              (integrable_const _) hpt
        _ = Real.exp (-(1 / 2 : ℝ)) := by simp
    rw [h_dirac_val] at ht
    have hlim_le := le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨1, h_law_le⟩)
    have hexp_lt1 : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith

end ErrataCounterexamples

end Papers.arxiv_2405_02625
