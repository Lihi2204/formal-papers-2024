module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis McDonald, Andrew R. Barron, "Rapid
   Bayesian Computation and Estimation for Neural Networks via Log-Concave Coupling",
   arXiv:2411.17667, https://arxiv.org/abs/2411.17667, DOI: https://doi.org/10.4171/MSL/59.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17667.ModelPriors

/-!
# Gibbs Posterior, Model Bounds, and Doubling Representation

Formalizes the Gibbs posterior density, measure, posterior mean, residual bound `C_N`, base and
doubled coupling precisions `ρ₀` and `ρ = 2 ρ₀`, and the `2K`-neuron doubling embedding of
Sections 2 and 3 of `arXiv:2411.17667` (`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`,
lines 245--319).

## Main declarations

- `Papers.«arxiv-2411.17667».posteriorUnnormDensity`,
  `Papers.«arxiv-2411.17667».posteriorNormConst`,
  `Papers.«arxiv-2411.17667».posteriorDensity`,
  `Papers.«arxiv-2411.17667».posteriorMeasure`,
  `Papers.«arxiv-2411.17667».posteriorMean`.
- `Papers.«arxiv-2411.17667».residualBound`,
  `Papers.«arxiv-2411.17667».rhoBase`,
  `Papers.«arxiv-2411.17667».rhoChoice`,
  `Papers.«arxiv-2411.17667».doublingOuterWeights`,
  `Papers.«arxiv-2411.17667».doublingWeights`.

## Source correspondence

- Equations (280), (284), (300), (395) and line 249: Gibbs posterior, residual and precision
  constants, and doubling embedding.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2411_17667

section Posterior

variable {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
  (c : Fin K → ℝ)

/-- Unnormalized posterior density `p₀(w) * exp (-β * ℓ(w))`. -/
def posteriorUnnormDensity (ψ : ℝ → ℝ) (β : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) : ℝ :=
  continuousPriorDensity K d w * Real.exp (-β * sqLoss x y c ψ w)

theorem posteriorUnnormDensity_def (ψ : ℝ → ℝ) (β : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    posteriorUnnormDensity x y c ψ β w =
      continuousPriorDensity K d w * Real.exp (-β * sqLoss x y c ψ w) := rfl

@[simp, grind =] theorem posteriorUnnormDensity_of_mem (ψ : ℝ → ℝ) (β : ℝ)
    {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∈ productL1Ball K d) :
    posteriorUnnormDensity x y c ψ β w =
      (volume.real (productL1Ball K d))⁻¹ * Real.exp (-β * sqLoss x y c ψ w) := by
  rw [posteriorUnnormDensity_def, continuousPriorDensity_of_mem hw]

@[simp, grind =] theorem posteriorUnnormDensity_of_notMem (ψ : ℝ → ℝ) (β : ℝ)
    {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∉ productL1Ball K d) :
    posteriorUnnormDensity x y c ψ β w = 0 := by
  rw [posteriorUnnormDensity_def, continuousPriorDensity_of_notMem hw, zero_mul]

theorem posteriorUnnormDensity_nonneg (ψ : ℝ → ℝ) (β : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    0 ≤ posteriorUnnormDensity x y c ψ β w :=
  mul_nonneg (continuousPriorDensity_nonneg K d w) (Real.exp_pos _).le

theorem integrable_exp_neg_mul_sqLoss {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) :
    Integrable (fun w ↦ Real.exp (-β * sqLoss x y c ψ w)) (continuousPriorMeasure K d) := by
  have hc : Continuous (fun w ↦ Real.exp (-β * sqLoss x y c ψ w)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_sqLoss x y c hψ))
  rw [continuousPriorMeasure_def, Convex.uniformBodyMeasure_def]
  exact (hc.continuousOn.integrableOn_compact (isCompact_productL1Ball K d)).smul_measure
    (ENNReal.inv_ne_top.mpr (volume_pos_productL1Ball K d).ne')

theorem integrable_posteriorUnnormDensity {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) :
    Integrable (posteriorUnnormDensity x y c ψ β) volume := by
  have hind : posteriorUnnormDensity x y c ψ β = (productL1Ball K d).indicator
      (fun w ↦ (volume.real (productL1Ball K d))⁻¹ * Real.exp (-β * sqLoss x y c ψ w)) := by
    ext w; by_cases hw : w ∈ productL1Ball K d
    · rw [posteriorUnnormDensity_of_mem x y c ψ β hw, Set.indicator_of_mem hw]
    · rw [posteriorUnnormDensity_of_notMem x y c ψ β hw, Set.indicator_of_notMem hw]
  rw [hind, integrable_indicator_iff (measurableSet_productL1Ball K d)]
  have hc : Continuous (fun w ↦
      (volume.real (productL1Ball K d))⁻¹ * Real.exp (-β * sqLoss x y c ψ w)) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_sqLoss x y c hψ)))
  exact hc.continuousOn.integrableOn_compact (isCompact_productL1Ball K d)

/-- Posterior normalizing constant `∫ p₀(w) exp (-β * ℓ(w)) dw` (denominator of eq. 264). -/
def posteriorNormConst (ψ : ℝ → ℝ) (β : ℝ) : ℝ := ∫ w, posteriorUnnormDensity x y c ψ β w

theorem posteriorNormConst_def (ψ : ℝ → ℝ) (β : ℝ) :
    posteriorNormConst x y c ψ β = ∫ w, posteriorUnnormDensity x y c ψ β w := rfl

theorem posteriorNormConst_eq_integral_prior (ψ : ℝ → ℝ) (β : ℝ) :
    posteriorNormConst x y c ψ β =
      ∫ w, Real.exp (-β * sqLoss x y c ψ w) ∂(continuousPriorMeasure K d) := by
  rw [posteriorNormConst_def, continuousPriorMeasure_def, Convex.integral_uniformBodyMeasure_eq,
    smul_eq_mul, ← integral_const_mul, ← integral_indicator (measurableSet_productL1Ball K d)]
  congr 1; ext w
  by_cases hw : w ∈ productL1Ball K d
  · rw [posteriorUnnormDensity_of_mem x y c ψ β hw, Set.indicator_of_mem hw]
  · rw [posteriorUnnormDensity_of_notMem x y c ψ β hw, Set.indicator_of_notMem hw]

theorem posteriorNormConst_pos {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) :
    0 < posteriorNormConst x y c ψ β := by
  rw [posteriorNormConst_eq_integral_prior]
  exact integral_exp_pos (integrable_exp_neg_mul_sqLoss x y c hψ β)

/-- Normalized posterior density `p(w)` with respect to Lebesgue measure (eq. 264). -/
def posteriorDensity (ψ : ℝ → ℝ) (β : ℝ) (w : EuclideanSpace ℝ (Fin K × Fin d)) : ℝ :=
  posteriorUnnormDensity x y c ψ β w / posteriorNormConst x y c ψ β

theorem posteriorDensity_def (ψ : ℝ → ℝ) (β : ℝ) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    posteriorDensity x y c ψ β w =
      posteriorUnnormDensity x y c ψ β w / posteriorNormConst x y c ψ β := rfl

@[simp, grind =] theorem posteriorDensity_of_notMem (ψ : ℝ → ℝ) (β : ℝ)
    {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∉ productL1Ball K d) :
    posteriorDensity x y c ψ β w = 0 := by
  rw [posteriorDensity_def, posteriorUnnormDensity_of_notMem x y c ψ β hw, zero_div]

theorem posteriorDensity_of_mem (ψ : ℝ → ℝ) (β : ℝ)
    {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∈ productL1Ball K d) :
    posteriorDensity x y c ψ β w =
      ((volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β) *
        Real.exp (-β * sqLoss x y c ψ w) := by
  rw [posteriorDensity_def, posteriorUnnormDensity_of_mem x y c ψ β hw, mul_div_right_comm]

theorem posteriorDensity_nonneg (ψ : ℝ → ℝ) (β : ℝ) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    0 ≤ posteriorDensity x y c ψ β w := by
  rw [posteriorDensity_def]
  exact div_nonneg (posteriorUnnormDensity_nonneg x y c ψ β w)
    (integral_nonneg (posteriorUnnormDensity_nonneg x y c ψ β))

theorem measurable_posteriorDensity {ψ : ℝ → ℝ} (hψ : Measurable ψ) (β : ℝ) :
    Measurable (posteriorDensity x y c ψ β) := by
  rw [show posteriorDensity x y c ψ β = fun w ↦ (continuousPriorDensity K d w *
      Real.exp (-β * sqLoss x y c ψ w)) / posteriorNormConst x y c ψ β by
    ext w; rw [posteriorDensity_def, posteriorUnnormDensity_def]]
  exact ((measurable_continuousPriorDensity K d).mul
    (measurable_exp.comp (measurable_const.mul (measurable_sqLoss x y c hψ)))).div_const _

theorem integral_posteriorDensity_eq_one {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) :
    ∫ w, posteriorDensity x y c ψ β w = 1 := by
  rw [show posteriorDensity x y c ψ β = fun w ↦
      posteriorUnnormDensity x y c ψ β w / posteriorNormConst x y c ψ β from
    funext (posteriorDensity_def x y c ψ β), integral_div, ← posteriorNormConst_def]
  exact div_self (posteriorNormConst_pos x y c hψ β).ne'

/-- Posterior probability measure obtained by tilting `continuousPriorMeasure K d`. -/
def posteriorMeasure (ψ : ℝ → ℝ) (β : ℝ) : Measure (EuclideanSpace ℝ (Fin K × Fin d)) :=
  (continuousPriorMeasure K d).tilted (fun w ↦ -β * sqLoss x y c ψ w)

theorem posteriorMeasure_def (ψ : ℝ → ℝ) (β : ℝ) : posteriorMeasure x y c ψ β =
    (continuousPriorMeasure K d).tilted (fun w ↦ -β * sqLoss x y c ψ w) := rfl

theorem posteriorMeasure_eq_withDensity {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) :
    posteriorMeasure x y c ψ β =
      volume.withDensity (fun w ↦ ENNReal.ofReal (posteriorDensity x y c ψ β w)) := by
  rw [posteriorMeasure_def, Measure.tilted]
  simp_rw [← posteriorNormConst_eq_integral_prior]
  rw [continuousPriorMeasure_eq_withDensity]
  have hm1 : Measurable (fun w ↦ ENNReal.ofReal (continuousPriorDensity K d w)) :=
    (measurable_continuousPriorDensity K d).ennreal_ofReal
  have hm2 : Measurable (fun w ↦ ENNReal.ofReal
      (Real.exp (-β * sqLoss x y c ψ w) / posteriorNormConst x y c ψ β)) :=
    ((measurable_exp.comp (measurable_const.mul
      (measurable_sqLoss x y c hψ.measurable))).div_const _).ennreal_ofReal
  rw [← withDensity_mul volume hm1 hm2]
  congr 1; ext w
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (continuousPriorDensity_nonneg K d w),
    posteriorDensity_def, posteriorUnnormDensity_def, mul_div_assoc']

theorem isProbabilityMeasure_posteriorMeasure {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) :
    IsProbabilityMeasure (posteriorMeasure x y c ψ β) :=
  MeasureTheory.isProbabilityMeasure_tilted (integrable_exp_neg_mul_sqLoss x y c hψ β)

theorem ae_mem_productL1Ball_posteriorMeasure (ψ : ℝ → ℝ) (β : ℝ) :
    ∀ᵐ w ∂posteriorMeasure x y c ψ β, w ∈ productL1Ball K d :=
  (tilted_absolutelyContinuous _ _).ae_le (ae_mem_productL1Ball_continuousPriorMeasure K d)

/-- Posterior mean prediction `μ(z) = E_P[f(w, z)]` (eq. 268). -/
def posteriorMean (ψ : ℝ → ℝ) (β : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ w, neuralNetEval c ψ w z ∂posteriorMeasure x y c ψ β

theorem posteriorMean_def (ψ : ℝ → ℝ) (β : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    posteriorMean x y c ψ β z = ∫ w, neuralNetEval c ψ w z ∂posteriorMeasure x y c ψ β := rfl

theorem integrable_neuralNetEval_posteriorMeasure {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w ↦ neuralNetEval c ψ w z) (posteriorMeasure x y c ψ β) := by
  have := isProbabilityMeasure_posteriorMeasure x y c hψ β
  obtain ⟨M, hM⟩ := (isCompact_productL1Ball K d).exists_bound_of_continuousOn
    (continuous_neuralNetEval c hψ z).continuousOn
  refine Integrable.of_mem_Icc (-M) M (continuous_neuralNetEval c hψ z).measurable.aemeasurable ?_
  filter_upwards [ae_mem_productL1Ball_posteriorMeasure x y c ψ β] with w hw
  exact abs_le.mp (by simpa [Real.norm_eq_abs] using hM w hw)

theorem posteriorMean_eq_div (ψ : ℝ → ℝ) (β : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    posteriorMean x y c ψ β z =
      (∫ w, neuralNetEval c ψ w z * posteriorUnnormDensity x y c ψ β w) /
        posteriorNormConst x y c ψ β := by
  rw [posteriorMean_def, posteriorMeasure_def, integral_tilted]
  simp_rw [smul_eq_mul, ← posteriorNormConst_eq_integral_prior]
  rw [continuousPriorMeasure_def, Convex.integral_uniformBodyMeasure_eq, smul_eq_mul,
    ← integral_const_mul, ← integral_indicator (measurableSet_productL1Ball K d),
    div_eq_mul_inv (a := ∫ _, _), ← integral_mul_const]
  congr 1; ext w
  by_cases hw : w ∈ productL1Ball K d
  · rw [Set.indicator_of_mem hw, posteriorUnnormDensity_of_mem x y c ψ β hw]; ring
  · rw [Set.indicator_of_notMem hw, posteriorUnnormDensity_of_notMem x y c ψ β hw]; simp

end Posterior

/-! ### 3. Constants, Bounds, and Doubling Representation -/

section ConstantsAndBounds

/-- Residual upper bound `C_N = max_i |y_i| + a₀ * V` (eq. 300 / 338). -/
def residualBound {N : ℕ} (y : Fin N → ℝ) (a₀ V : ℝ) : ℝ :=
  (Finset.univ.fold max (0 : ℝ) fun i ↦ |y i|) + a₀ * V

theorem residualBound_def {N : ℕ} (y : Fin N → ℝ) (a₀ V : ℝ) :
    residualBound y a₀ V = (Finset.univ.fold max (0 : ℝ) fun i ↦ |y i|) + a₀ * V := rfl

@[simp, grind =] theorem residualBound_zero_dim (y : Fin 0 → ℝ) (a₀ V : ℝ) :
    residualBound y a₀ V = a₀ * V := by simp [residualBound_def]

@[simp, grind =] theorem residualBound_eq_sup' {N : ℕ} (hN : 1 ≤ N) (y : Fin N → ℝ) (a₀ V : ℝ) :
    residualBound y a₀ V =
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun i ↦ |y i|) + a₀ * V := by
  rw [residualBound_def]; congr 1
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦
    (Finset.le_fold_max |y i|).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩))
  rw [Finset.fold_max_le]
  exact ⟨(abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |y j|) (Finset.mem_univ ⟨0, hN⟩)),
    fun i _ ↦ Finset.le_sup' (fun j ↦ |y j|) (Finset.mem_univ i)⟩

@[grind =] theorem residualBound_eq_sup'_succ {N : ℕ} (y : Fin (N + 1) → ℝ) (a₀ V : ℝ) :
    residualBound y a₀ V = (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |y i|) + a₀ * V :=
  residualBound_eq_sup' (Nat.succ_pos N) y a₀ V

theorem abs_le_fold_max {N : ℕ} (y : Fin N → ℝ) (i : Fin N) :
    |y i| ≤ Finset.univ.fold max (0 : ℝ) fun j ↦ |y j| :=
  (Finset.le_fold_max |y i|).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)

theorem residualBound_nonneg {N : ℕ} (y : Fin N → ℝ) {a₀ V : ℝ} (ha₀ : 0 ≤ a₀) (hV : 0 ≤ V) :
    0 ≤ residualBound y a₀ V := by
  rw [residualBound_def]
  exact add_nonneg ((Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl)) (mul_nonneg ha₀ hV)

theorem residualBound_pos {N : ℕ} (y : Fin N → ℝ) {a₀ V : ℝ} (ha₀ : 0 < a₀) (hV : 0 < V) :
    0 < residualBound y a₀ V := by
  rw [residualBound_def]
  exact add_pos_of_nonneg_of_pos ((Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl))
    (mul_pos ha₀ hV)

theorem abs_neuralNetEval_le {K d : ℕ} {c : Fin K → ℝ} {ψ : ℝ → ℝ} {a₀ V : ℝ}
    {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∈ productL1Ball K d)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ∀ j : Fin d, |z j| ≤ 1)
    (hV : 0 ≤ V) (hc : ∀ k : Fin K, |c k| ≤ V / (K : ℝ))
    (hψ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |ψ t| ≤ a₀) : |neuralNetEval c ψ w z| ≤ a₀ * V := by
  have ha₀ : 0 ≤ a₀ := (abs_nonneg (ψ 0)).trans (hψ 0 ⟨by norm_num, by norm_num⟩)
  rw [neuralNetEval_def]
  calc |∑ k : Fin K, c k * ψ ⟪neuronBlock k w, z⟫|
      ≤ ∑ k : Fin K, |c k * ψ ⟪neuronBlock k w, z⟫| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin K, |c k| * |ψ ⟪neuronBlock k w, z⟫| := by simp_rw [abs_mul]
    _ ≤ ∑ k : Fin K, (V / (K : ℝ)) * a₀ := Finset.sum_le_sum fun k _ ↦
        mul_le_mul (hc k) (hψ _ (abs_le.mp (abs_inner_le_one_of_mem_productL1Ball hw k hz)))
          (abs_nonneg _) (by positivity)
    _ ≤ a₀ * V := by
        rcases Nat.eq_zero_or_pos K with rfl | hK
        · simpa using mul_nonneg ha₀ hV
        · have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, mul_div_cancel₀ _ hK0, mul_comm]

theorem abs_residual_le_residualBound {N K d : ℕ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (y : Fin N → ℝ)
    {c : Fin K → ℝ} {ψ : ℝ → ℝ} {a₀ V : ℝ}
    {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∈ productL1Ball K d)
    (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1) (hV : 0 ≤ V)
    (hc : ∀ k : Fin K, |c k| ≤ V / (K : ℝ))
    (hψ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |ψ t| ≤ a₀) (i : Fin N) :
    |residual x y c ψ w i| ≤ residualBound y a₀ V := by
  rw [residual_def, residualBound_def]
  exact (abs_sub _ _).trans (add_le_add (abs_le_fold_max y i)
    (abs_neuralNetEval_le hw (hx i) hV hc hψ))

/-- Baseline inverse-variance threshold `ρ₀ = a₂ * (β * C_N * V / K)` (eq. 339). -/
def rhoBase (a₂ β C_N V : ℝ) (K : ℕ) : ℝ := a₂ * (β * C_N * V / (K : ℝ))

theorem rhoBase_def (a₂ β C_N V : ℝ) (K : ℕ) :
    rhoBase a₂ β C_N V K = a₂ * (β * C_N * V / (K : ℝ)) := rfl

@[simp, grind =] theorem rhoBase_zero_beta (a₂ C_N V : ℝ) (K : ℕ) :
    rhoBase a₂ 0 C_N V K = 0 := by simp [rhoBase_def]

@[simp, grind =] theorem rhoBase_zero_K (a₂ β C_N V : ℝ) :
    rhoBase a₂ β C_N V 0 = 0 := by simp [rhoBase_def]

theorem rhoBase_nonneg {a₂ β C_N V : ℝ} (ha₂ : 0 ≤ a₂) (hβ : 0 ≤ β) (hC : 0 ≤ C_N)
    (hV : 0 ≤ V) (K : ℕ) : 0 ≤ rhoBase a₂ β C_N V K := by rw [rhoBase_def]; positivity

theorem rhoBase_pos {a₂ β C_N V : ℝ} (ha₂ : 0 < a₂) (hβ : 0 < β) (hC : 0 < C_N)
    (hV : 0 < V) {K : ℕ} (hK : 1 ≤ K) : 0 < rhoBase a₂ β C_N V K := by
  rw [rhoBase_def]; have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK; positivity

/-- Canonical inverse-variance choice `ρ = 2 * ρ₀` (eq. 395). -/
def rhoChoice (a₂ β C_N V : ℝ) (K : ℕ) : ℝ := 2 * rhoBase a₂ β C_N V K

theorem rhoChoice_def (a₂ β C_N V : ℝ) (K : ℕ) :
    rhoChoice a₂ β C_N V K = 2 * rhoBase a₂ β C_N V K := rfl

theorem rhoChoice_eq (a₂ β C_N V : ℝ) (K : ℕ) :
    rhoChoice a₂ β C_N V K = 2 * a₂ * (β * C_N * V / (K : ℝ)) := by
  rw [rhoChoice_def, rhoBase_def]; ring

@[simp, grind =] theorem rhoChoice_zero_beta (a₂ C_N V : ℝ) (K : ℕ) :
    rhoChoice a₂ 0 C_N V K = 0 := by simp [rhoChoice_def]

@[simp, grind =] theorem rhoChoice_zero_K (a₂ β C_N V : ℝ) :
    rhoChoice a₂ β C_N V 0 = 0 := by simp [rhoChoice_def]

theorem rhoChoice_nonneg {a₂ β C_N V : ℝ} (ha₂ : 0 ≤ a₂) (hβ : 0 ≤ β) (hC : 0 ≤ C_N)
    (hV : 0 ≤ V) (K : ℕ) : 0 ≤ rhoChoice a₂ β C_N V K :=
  mul_nonneg zero_le_two (rhoBase_nonneg ha₂ hβ hC hV K)

theorem rhoChoice_pos {a₂ β C_N V : ℝ} (ha₂ : 0 < a₂) (hβ : 0 < β) (hC : 0 < C_N)
    (hV : 0 < V) {K : ℕ} (hK : 1 ≤ K) : 0 < rhoChoice a₂ β C_N V K :=
  mul_pos two_pos (rhoBase_pos ha₂ hβ hC hV hK)

theorem rhoBase_le_rhoChoice {a₂ β C_N V : ℝ} (ha₂ : 0 ≤ a₂) (hβ : 0 ≤ β) (hC : 0 ≤ C_N)
    (hV : 0 ≤ V) (K : ℕ) : rhoBase a₂ β C_N V K ≤ rhoChoice a₂ β C_N V K := by
  rw [rhoChoice_def]; linarith [rhoBase_nonneg ha₂ hβ hC hV K]

/-- Outer weights for the $2K$-neuron doubling representation (Section 3, line 249). -/
def doublingOuterWeights (K : ℕ) (V : ℝ) (k : Fin (2 * K)) : ℝ :=
  if (k : ℕ) < K then V / (K : ℝ) else -(V / (K : ℝ))

theorem doublingOuterWeights_def (K : ℕ) (V : ℝ) (k : Fin (2 * K)) :
    doublingOuterWeights K V k = if (k : ℕ) < K then V / (K : ℝ) else -(V / (K : ℝ)) := rfl

@[simp, grind =] theorem doublingOuterWeights_of_lt {K : ℕ} (V : ℝ) {k : Fin (2 * K)}
    (hk : (k : ℕ) < K) : doublingOuterWeights K V k = V / (K : ℝ) := by
  rw [doublingOuterWeights_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hk h

@[simp, grind =] theorem doublingOuterWeights_of_ge {K : ℕ} (V : ℝ) {k : Fin (2 * K)}
    (hk : K ≤ (k : ℕ)) : doublingOuterWeights K V k = -(V / (K : ℝ)) := by
  rw [doublingOuterWeights_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk)

theorem doublingOuterWeights_mem {K : ℕ} (V : ℝ) (k : Fin (2 * K)) :
    doublingOuterWeights K V k = (2 * V) / ((2 * K : ℕ) : ℝ) ∨
      doublingOuterWeights K V k = -((2 * V) / ((2 * K : ℕ) : ℝ)) := by
  have hdiv : V / (K : ℝ) = (2 * V) / ((2 * K : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos K with rfl | hK; · simp
    · push_cast; field_simp
  rcases lt_or_ge (k : ℕ) K with hk | hk
  · left; rw [doublingOuterWeights_of_lt V hk, hdiv]
  · right; rw [doublingOuterWeights_of_ge V hk, hdiv]

theorem abs_doublingOuterWeights_le {K : ℕ} {V : ℝ} (hV : 0 ≤ V) (k : Fin (2 * K)) :
    |doublingOuterWeights K V k| ≤ (2 * V) / ((2 * K : ℕ) : ℝ) := by
  rcases doublingOuterWeights_mem V k with h | h <;> rw [h]
  · exact (abs_of_nonneg (by positivity)).le
  · rw [abs_neg]; exact (abs_of_nonneg (by positivity)).le

/-- Weight embedding for the $2K$-neuron doubling representation (Section 3, line 249). -/
def doublingWeights {K d : ℕ} (c : Fin K → ℝ) (V : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) : EuclideanSpace ℝ (Fin (2 * K) × Fin d) :=
  WithLp.toLp 2 fun p : Fin (2 * K) × Fin d ↦
    if hlt : (p.1 : ℕ) < K then
      if c ⟨p.1, hlt⟩ = V / (K : ℝ) then w (⟨p.1, hlt⟩, p.2) else 0
    else
      have hsub : (p.1 : ℕ) - K < K := by omega
      if c ⟨(p.1 : ℕ) - K, hsub⟩ = V / (K : ℝ) then 0 else w (⟨(p.1 : ℕ) - K, hsub⟩, p.2)

theorem doublingWeights_def {K d : ℕ} (c : Fin K → ℝ) (V : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) (p : Fin (2 * K) × Fin d) :
    doublingWeights c V w p =
      if hlt : (p.1 : ℕ) < K then
        if c ⟨p.1, hlt⟩ = V / (K : ℝ) then w (⟨p.1, hlt⟩, p.2) else 0
      else
        have hsub : (p.1 : ℕ) - K < K := by omega
        if c ⟨(p.1 : ℕ) - K, hsub⟩ = V / (K : ℝ) then 0 else w (⟨(p.1 : ℕ) - K, hsub⟩, p.2) := rfl

@[simp, grind =] theorem neuronBlock_doublingWeights_lt {K d : ℕ} (c : Fin K → ℝ) (V : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) {k : Fin (2 * K)} (hk : (k : ℕ) < K) :
    neuronBlock k (doublingWeights c V w) =
      if c ⟨k, hk⟩ = V / (K : ℝ) then neuronBlock ⟨k, hk⟩ w else 0 := by
  ext j; simp [doublingWeights_def, hk]; split_ifs <;> rfl

@[simp, grind =] theorem neuronBlock_doublingWeights_ge {K d : ℕ} (c : Fin K → ℝ) (V : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) {k : Fin (2 * K)} (hk : K ≤ (k : ℕ)) :
    neuronBlock k (doublingWeights c V w) =
      if c ⟨(k : ℕ) - K, by omega⟩ = V / (K : ℝ) then 0
      else neuronBlock ⟨(k : ℕ) - K, by omega⟩ w := by
  ext j; simp [doublingWeights_def, not_lt.mpr hk]; split_ifs <;> rfl

theorem doublingWeights_mem_productL1Ball {K d : ℕ} (c : Fin K → ℝ) (V : ℝ)
    {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∈ productL1Ball K d) :
    doublingWeights c V w ∈ productL1Ball (2 * K) d := by
  intro k
  rcases lt_or_ge (k : ℕ) K with hk | hk
  · rw [neuronBlock_doublingWeights_lt c V w hk]
    split_ifs; exacts [hw _, zero_mem_unitLpBall d zero_lt_one]
  · rw [neuronBlock_doublingWeights_ge c V w hk]
    split_ifs; exacts [zero_mem_unitLpBall d zero_lt_one, hw _]

theorem neuralNetEval_doublingWeights {K d : ℕ} {c : Fin K → ℝ} {V : ℝ} {ψ : ℝ → ℝ}
    (hψ0 : ψ 0 = 0) (hc : ∀ k : Fin K, c k = V / (K : ℝ) ∨ c k = -(V / (K : ℝ)))
    (w : EuclideanSpace ℝ (Fin K × Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    neuralNetEval (doublingOuterWeights K V) ψ (doublingWeights c V w) z =
      neuralNetEval c ψ w z := by
  rw [neuralNetEval_def, neuralNetEval_def]
  let f : Fin (2 * K) → ℝ := fun k ↦
    doublingOuterWeights K V k * ψ ⟪neuronBlock k (doublingWeights c V w), z⟫
  let e : Fin K ⊕ Fin K ≃ Fin (2 * K) :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _)).trans
      (finSumFinEquiv.trans (Fin.castOrderIso (by omega : K + K = 2 * K)).toEquiv)
  have hsplit : ∑ k : Fin (2 * K), f k =
      (∑ k : Fin K, f ⟨k.1, by omega⟩) + ∑ k : Fin K, f ⟨K + k.1, by omega⟩ := by
    rw [← e.sum_comp f, Fintype.sum_sum_type]; rfl
  change ∑ k : Fin (2 * K), f k = _
  rw [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (⟨k.1, by omega⟩ : Fin (2 * K)).1 < K := k.2
  have h2 : K ≤ (⟨K + k.1, by omega⟩ : Fin (2 * K)).1 := Nat.le_add_right K k.1
  have hfin1 : (⟨(⟨k.1, by omega⟩ : Fin (2 * K)).1, h1⟩ : Fin K) = k := Fin.ext rfl
  have hfin2 : (⟨(⟨K + k.1, by omega⟩ : Fin (2 * K)).1 - K, by omega⟩ : Fin K) = k :=
    Fin.ext (Nat.add_sub_cancel_left K k.1)
  simp only [f, doublingOuterWeights_of_lt V h1, doublingOuterWeights_of_ge V h2,
    neuronBlock_doublingWeights_lt c V w h1, neuronBlock_doublingWeights_ge c V w h2, hfin1, hfin2]
  by_cases hck : c k = V / (K : ℝ)
  · simp [hck, hψ0]
  · have hck' : c k = -(V / (K : ℝ)) := (hc k).resolve_left hck
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hck, ite_eq_right_iff.mpr fun h ↦ absurd h hck, hck']
    simp [hψ0]

end ConstantsAndBounds

end Papers.arxiv_2411_17667

end
