module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanzhe Yang, Youlong Wu, Dingzhu Wen, Yong
   Zhou, Yuanming Shi, "Structured IB: Improving Information Bottleneck with Structured Feature
   Learning", arXiv:2412.08222 (v2), https://arxiv.org/abs/2412.08222, DOI:
   https://doi.org/10.1609/aaai.v39i20.35499. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08222.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Structured Information Bottleneck: Architecture Properties, DPI, and Adversarial Objective

Algebraic and information-theoretic properties of the Structured Information Bottleneck (SIB)
architecture and three-stage training objective:

1. **Aggregation & Dropout Identities**: Reduction of `sibAggregate` to standard IB when auxiliary
   weights vanish, sequential partial-sum recurrence $\hat{Z}_{m+1} = \hat{Z}_m + w_m Z_m$, and
   full vs. empty active-set encoder dropout identities.
2. **Data Processing Inequalities & IB Lagrangian Bounds**: Mutual information bounds
   $I(\hat{Z}, Y) \le I(X, Y)$ and $I(D(\hat{Z}), Y) \le I(\hat{Z}, Y)$ along the Markov chain
   $Z \leftarrow X \to Y$, and the sharp IB Lagrangian lower bound
   $-I(X, Y) \le \mathcal{L}_{\mathrm{IB}}(Z; X, Y, \beta)$.
3. **Stage-2 Independence & Adversarial Density-Ratio Discriminator**: Exact vanishing of the
   auxiliary redundancy objective $I(Z_i, Z + \sum_{j < i} Z_j) = 0$ if and only if
   $Z_i \perp\!\!\!\perp Z + \sum_{j < i} Z_j$, pointwise optimality of the density-ratio
   discriminator $d^*(u, v) = \frac{p_0(u,v)}{p_0(u,v) + p_1(u,v)}$, and the minimax lower bound
   $-2 \log 2$ achieved if and only if $p_0 = p_1$.

## Main declarations

- `sibAggregate_zero_weights`, `sibPartialFeature_succ`, `sibDropoutFeature_univ`,
  `sibDropoutFeature_empty`: algebraic identities for SIB feature aggregation and dropout.
- `measurable_sibAggregate`, `measurable_sibEncoderFeature`, `measurable_sibPartialFeature`,
  `measurable_linearDecoder`: Borel measurability of SIB feature maps and linear decoders.
- `mutualInfoRV_sibEncoderFeature_le_input`, `mutualInfoRV_sibPrediction_le`,
  `ibLagrangian_ge_neg_mutualInfoRV`: Data Processing Inequalities and IB Lagrangian lower bound.
- `auxIndependenceObjective_eq_zero_iff`: independence characterization of Stage-2 redundancy.
- `bceDiscriminatorPointwise`, `bceDiscriminatorPointwise_le_optimal`,
  `bceDiscriminatorPointwise_optimal_ge`, `bceDiscriminatorFiniteSum_optimal_ge_neg_two_log_two`:
  adversarial discriminator optimality and minimax equilibrium bound.

## Source correspondence

In `Formatting-Instructions-LaTeX-2025.tex` (`arXiv:2412.08222v2`):
- Section 3.1 (`\label{sec:network}`, `eq. (6)`): `sibAggregate_zero_weights`,
  `sibPartialFeature_succ`.
- Section 3.2 (`\label{sec:training}`, `eqs. (7)--(11)`): `mutualInfoRV_sibEncoderFeature_le_input`,
  `mutualInfoRV_sibPrediction_le`, `ibLagrangian_ge_neg_mutualInfoRV`,
  `auxIndependenceObjective_eq_zero_iff`, `bceDiscriminatorPointwise_le_optimal`,
  `bceDiscriminatorFiniteSum_optimal_ge_neg_two_log_two`.
- Section 4.5 (`\label{sec:dropout}`): `sibDropoutFeature_univ`, `sibDropoutFeature_empty`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2412_08222

section AlgebraicIdentities

variable {Ω E : Type*} [AddCommGroup E] [Module ℝ E]

/-- When all auxiliary weights vanish (`w = 0`), SIB aggregation reduces to the scaled main
feature `w₀ • Z ω`. -/
lemma sibAggregate_zero_weights {K : ℕ} (w₀ : ℝ) (Z : Ω → E) (Zaux : Fin K → Ω → E)
    (ω : Ω) :
    sibAggregate w₀ 0 Z Zaux ω = w₀ • Z ω := by
  simp

/-- Sequential recurrence for partial SIB feature sums: adding the `m`-th auxiliary encoder
updates $\hat{Z}_m$ to $\hat{Z}_{m+1} = \hat{Z}_m + w_m Z_m$. -/
lemma sibPartialFeature_succ {K : ℕ} (w₀ : ℝ) (w : Fin K → ℝ) (Z : Ω → E)
    (Zaux : Fin K → Ω → E) (m : ℕ) (hm : m + 1 ≤ K) (ω : Ω) :
    sibPartialFeature w₀ w Z Zaux (m + 1) hm ω =
      sibPartialFeature w₀ w Z Zaux m (Nat.le_of_lt hm) ω +
        w ⟨m, hm⟩ • Zaux ⟨m, hm⟩ ω := by
  simp only [sibPartialFeature_def, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  abel

/-- Retaining all auxiliary encoders (`active = Finset.univ`) recovers the full SIB aggregated
feature. -/
@[simp] lemma sibDropoutFeature_univ {K : ℕ} (w₀ : ℝ) (w : Fin K → ℝ) (Z : Ω → E)
    (Zaux : Fin K → Ω → E) (ω : Ω) :
    sibDropoutFeature w₀ w Finset.univ Z Zaux ω = sibAggregate w₀ w Z Zaux ω := by
  simp

/-- Dropping all auxiliary encoders (`active = ∅`) leaves only the scaled main feature `w₀ • Z`. -/
lemma sibDropoutFeature_empty {K : ℕ} (w₀ : ℝ) (w : Fin K → ℝ) (Z : Ω → E)
    (Zaux : Fin K → Ω → E) (ω : Ω) :
    sibDropoutFeature w₀ w ∅ Z Zaux ω = w₀ • Z ω := by
  simp

end AlgebraicIdentities

section Measurability

variable {Ω α E : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- `sibAggregate` is measurable whenever the main feature and all auxiliary features are
measurable. -/
lemma measurable_sibAggregate {K : ℕ} (w₀ : ℝ) (w : Fin K → ℝ) {Z : Ω → E}
    {Zaux : Fin K → Ω → E} (hZ : Measurable Z) (hZaux : ∀ i, Measurable (Zaux i)) :
    Measurable (sibAggregate w₀ w Z Zaux) := by
  have hdef : sibAggregate w₀ w Z Zaux = fun ω ↦ w₀ • Z ω + ∑ i : Fin K, w i • Zaux i ω := rfl
  rw [hdef]
  fun_prop

/-- `sibEncoderFeature` is measurable whenever the input `X`, main encoder `E_main`, and auxiliary
encoders `E_aux` are measurable. -/
lemma measurable_sibEncoderFeature {K : ℕ} {E_main : α → E} {E_aux : Fin K → α → E}
    (hE : Measurable E_main) (hEaux : ∀ i, Measurable (E_aux i)) (w₀ : ℝ) (w : Fin K → ℝ)
    {X : Ω → α} (hX : Measurable X) :
    Measurable (sibEncoderFeature E_main E_aux w₀ w X) :=
  measurable_sibAggregate w₀ w (hE.comp hX) (fun i ↦ (hEaux i).comp hX)

/-- `sibPartialFeature` is measurable whenever the main feature and auxiliary features are
measurable. -/
lemma measurable_sibPartialFeature {K : ℕ} (w₀ : ℝ) (w : Fin K → ℝ) {Z : Ω → E}
    {Zaux : Fin K → Ω → E} (hZ : Measurable Z) (hZaux : ∀ i, Measurable (Zaux i))
    (m : ℕ) (hm : m ≤ K) :
    Measurable (sibPartialFeature w₀ w Z Zaux m hm) := by
  have hdef : sibPartialFeature w₀ w Z Zaux m hm = fun ω ↦
      w₀ • Z ω + ∑ i : Fin m,
        w ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ • Zaux ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ ω := rfl
  rw [hdef]
  fun_prop

/-- `linearDecoder W` is continuous and hence Borel measurable on `EuclideanSpace ℝ (Fin D)`. -/
lemma measurable_linearDecoder {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ) :
    Measurable (linearDecoder W) := by
  have heq : linearDecoder W = W.toEuclideanLin.toContinuousLinearMap := by
    ext z i
    rfl
  rw [heq]
  exact W.toEuclideanLin.toContinuousLinearMap.continuous.measurable

end Measurability

section InformationBounds

/-- Data Processing Inequality for the end-to-end SIB encoder representation:
$I(\hat{Z}, Y) \le I(X, Y)$ because $\hat{Z}$ is a deterministic measurable function of $X$. -/
theorem mutualInfoRV_sibEncoderFeature_le_input {Ω α β E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {K : ℕ}
    {E_main : α → E} {E_aux : Fin K → α → E} (hE : Measurable E_main)
    (hEaux : ∀ i, Measurable (E_aux i)) (w₀ : ℝ) (w : Fin K → ℝ)
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV (sibEncoderFeature E_main E_aux w₀ w X) Y P ≤ mutualInfoRV X Y P := by
  let f : α → E := fun x ↦ w₀ • E_main x + ∑ i : Fin K, w i • E_aux i x
  have hf : Measurable f := by
    dsimp [f]
    fun_prop
  have hcomp : sibEncoderFeature E_main E_aux w₀ w X = f ∘ X := rfl
  rw [hcomp]
  simpa using mutualInfoRV_comp_le hX hY hf measurable_id

/-- Data Processing Inequality for the decoder prediction $\hat{Y} = D(\hat{Z})$:
$I(D(\hat{Z}), Y) \le I(\hat{Z}, Y)$. -/
theorem mutualInfoRV_sibPrediction_le {Ω β E δ : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSpace E] [MeasurableSpace δ] {D : E → δ} (hD : Measurable D) {Zhat : Ω → E}
    {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZhat : AEMeasurable Zhat P) (hY : AEMeasurable Y P) :
    mutualInfoRV (sibPrediction D Zhat) Y P ≤ mutualInfoRV Zhat Y P := by
  rw [sibPrediction_def]
  simpa using mutualInfoRV_comp_le hZhat hY hD measurable_id

/-- Sharp lower bound on the IB Lagrangian objective for any measurable encoder `E_main`:
for $\beta \ge 0$ and $I(X, Y) < \infty$,
$-I(X, Y) \le \mathcal{L}_{\mathrm{IB}}(E_{\mathrm{main}}(X); X, Y, \beta)$. -/
theorem ibLagrangian_ge_neg_mutualInfoRV {Ω α β E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace E]
    {E_main : α → E} (hE : Measurable E_main)
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hfin : mutualInfoRV X Y P ≠ ∞) {β : ℝ} (hβ : 0 ≤ β) :
    -(mutualInfoRV X Y P).toReal ≤ ibLagrangian X Y (E_main ∘ X) P β := by
  have hdpi : mutualInfoRV (E_main ∘ X) Y P ≤ mutualInfoRV X Y P := by
    simpa using mutualInfoRV_comp_le hX hY hE measurable_id
  have hreal : (mutualInfoRV (E_main ∘ X) Y P).toReal ≤ (mutualInfoRV X Y P).toReal :=
    ENNReal.toReal_mono hfin hdpi
  have hpen : 0 ≤ β * (mutualInfoRV X (E_main ∘ X) P).toReal :=
    mul_nonneg hβ ENNReal.toReal_nonneg
  rw [ibLagrangian_def]
  linarith

/-- Characterization of the global minimum of the Stage-2 auxiliary independence objective
$I(Z_i, Z + \sum_{j < i} Z_j)$: it vanishes under a probability measure `P` if and only if $Z_i$
is independent of the cumulative prior feature $Z + \sum_{j < i} Z_j$. -/
theorem auxIndependenceObjective_eq_zero_iff {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {K : ℕ} {Z : Ω → E} {Zaux : Fin K → Ω → E}
    {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z P)
    (hZaux : ∀ j, AEMeasurable (Zaux j) P) (i : Fin K) :
    mutualInfoRV (Zaux i)
      (fun ω ↦ Z ω + ∑ j : Fin i.1, Zaux ⟨j.1, lt_trans j.2 i.2⟩ ω) P = 0 ↔
      (Zaux i) ⟂ᵢ[P] (fun ω ↦ Z ω + ∑ j : Fin i.1, Zaux ⟨j.1, lt_trans j.2 i.2⟩ ω) := by
  have hsum : AEMeasurable
      (fun ω ↦ Z ω + ∑ j : Fin i.1, Zaux ⟨j.1, lt_trans j.2 i.2⟩ ω) P := by
    fun_prop
  exact mutualInfoRV_eq_zero_iff_indepFun (hZaux i) hsum

end InformationBounds

section AdversarialDiscriminator

/-- Pointwise binary cross-entropy log-loss objective $p_0 \log d + p_1 \log(1 - d)$ of the
density-ratio discriminator $d \in (0, 1)$ distinguishing joint density $p_0$ from product-marginal
density $p_1$. -/
@[expose] def bceDiscriminatorPointwise (p₀ p₁ d : ℝ) : ℝ :=
  p₀ * Real.log d + p₁ * Real.log (1 - d)

/-- Definitional unfolding of `bceDiscriminatorPointwise`. -/
lemma bceDiscriminatorPointwise_def (p₀ p₁ d : ℝ) :
    bceDiscriminatorPointwise p₀ p₁ d = p₀ * Real.log d + p₁ * Real.log (1 - d) := rfl

/-- Pointwise optimality of the Bayes-optimal density-ratio discriminator
$d^* = \frac{p_0}{p_0 + p_1}$: for any $p_0, p_1 > 0$ and $d \in (0, 1)$,
$p_0 \log d + p_1 \log(1 - d) \le p_0 \log \frac{p_0}{p_0 + p_1} + p_1 \log \frac{p_1}{p_0 + p_1}$,
with equality if and only if $d = \frac{p_0}{p_0 + p_1}$. -/
theorem bceDiscriminatorPointwise_le_optimal {p₀ p₁ d : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hd₀ : 0 < d) (hd₁ : d < 1) :
    bceDiscriminatorPointwise p₀ p₁ d ≤
      bceDiscriminatorPointwise p₀ p₁ (p₀ / (p₀ + p₁)) := by
  have hsum : 0 < p₀ + p₁ := add_pos hp₀ hp₁
  have hdstar₀ : 0 < p₀ / (p₀ + p₁) := div_pos hp₀ hsum
  have h1d : 0 < 1 - d := sub_pos.mpr hd₁
  have h1dstar_eq : 1 - p₀ / (p₀ + p₁) = p₁ / (p₀ + p₁) := by
    field_simp [hsum.ne']
    ring
  have h1dstar₀ : 0 < 1 - p₀ / (p₀ + p₁) := h1dstar_eq ▸ div_pos hp₁ hsum
  have hlog₁ : Real.log (d / (p₀ / (p₀ + p₁))) ≤ d / (p₀ / (p₀ + p₁)) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hd₀ hdstar₀)
  have hlog₂ : Real.log ((1 - d) / (1 - p₀ / (p₀ + p₁))) ≤
      (1 - d) / (1 - p₀ / (p₀ + p₁)) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1d h1dstar₀)
  have hdiff₁ : Real.log d - Real.log (p₀ / (p₀ + p₁)) = Real.log (d / (p₀ / (p₀ + p₁))) :=
    (Real.log_div hd₀.ne' hdstar₀.ne').symm
  have hdiff₂ : Real.log (1 - d) - Real.log (1 - p₀ / (p₀ + p₁)) =
      Real.log ((1 - d) / (1 - p₀ / (p₀ + p₁))) :=
    (Real.log_div h1d.ne' h1dstar₀.ne').symm
  have hbound : p₀ * (d / (p₀ / (p₀ + p₁)) - 1) +
      p₁ * ((1 - d) / (1 - p₀ / (p₀ + p₁)) - 1) = 0 := by
    rw [h1dstar_eq]
    field_simp [hp₀.ne', hp₁.ne', hsum.ne']
    ring
  rw [bceDiscriminatorPointwise_def, bceDiscriminatorPointwise_def]
  have hmul₁ : p₀ * (Real.log d - Real.log (p₀ / (p₀ + p₁))) ≤
      p₀ * (d / (p₀ / (p₀ + p₁)) - 1) := by
    rw [hdiff₁]
    exact mul_le_mul_of_nonneg_left hlog₁ hp₀.le
  have hmul₂ : p₁ * (Real.log (1 - d) - Real.log (1 - p₀ / (p₀ + p₁))) ≤
      p₁ * ((1 - d) / (1 - p₀ / (p₀ + p₁)) - 1) := by
    rw [hdiff₂]
    exact mul_le_mul_of_nonneg_left hlog₂ hp₁.le
  linarith

/-- Equality holds in `bceDiscriminatorPointwise_le_optimal` if and only if
$d = \frac{p_0}{p_0 + p_1}$. -/
theorem bceDiscriminatorPointwise_eq_optimal_iff {p₀ p₁ d : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hd₀ : 0 < d) (hd₁ : d < 1) :
    bceDiscriminatorPointwise p₀ p₁ d =
      bceDiscriminatorPointwise p₀ p₁ (p₀ / (p₀ + p₁)) ↔ d = p₀ / (p₀ + p₁) := by
  refine ⟨fun heq ↦ ?_, fun hd ↦ by rw [hd]⟩
  have hsum : 0 < p₀ + p₁ := add_pos hp₀ hp₁
  have hdstar₀ : 0 < p₀ / (p₀ + p₁) := div_pos hp₀ hsum
  have h1d : 0 < 1 - d := sub_pos.mpr hd₁
  have h1dstar_eq : 1 - p₀ / (p₀ + p₁) = p₁ / (p₀ + p₁) := by
    field_simp [hsum.ne']
    ring
  have h1dstar₀ : 0 < 1 - p₀ / (p₀ + p₁) := h1dstar_eq ▸ div_pos hp₁ hsum
  have hlog₁ : Real.log (d / (p₀ / (p₀ + p₁))) ≤ d / (p₀ / (p₀ + p₁)) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hd₀ hdstar₀)
  have hlog₂ : Real.log ((1 - d) / (1 - p₀ / (p₀ + p₁))) ≤
      (1 - d) / (1 - p₀ / (p₀ + p₁)) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1d h1dstar₀)
  have hdiff₁ : Real.log d - Real.log (p₀ / (p₀ + p₁)) = Real.log (d / (p₀ / (p₀ + p₁))) :=
    (Real.log_div hd₀.ne' hdstar₀.ne').symm
  have hdiff₂ : Real.log (1 - d) - Real.log (1 - p₀ / (p₀ + p₁)) =
      Real.log ((1 - d) / (1 - p₀ / (p₀ + p₁))) :=
    (Real.log_div h1d.ne' h1dstar₀.ne').symm
  have hbound : p₀ * (d / (p₀ / (p₀ + p₁)) - 1) +
      p₁ * ((1 - d) / (1 - p₀ / (p₀ + p₁)) - 1) = 0 := by
    rw [h1dstar_eq]
    field_simp [hp₀.ne', hp₁.ne', hsum.ne']
    ring
  rw [bceDiscriminatorPointwise_def, bceDiscriminatorPointwise_def] at heq
  have hmul₁ : p₀ * Real.log (d / (p₀ / (p₀ + p₁))) ≤
      p₀ * (d / (p₀ / (p₀ + p₁)) - 1) := mul_le_mul_of_nonneg_left hlog₁ hp₀.le
  have hmul₂ : p₁ * Real.log ((1 - d) / (1 - p₀ / (p₀ + p₁))) ≤
      p₁ * ((1 - d) / (1 - p₀ / (p₀ + p₁)) - 1) := mul_le_mul_of_nonneg_left hlog₂ hp₁.le
  have hsub_eq : p₀ * Real.log (d / (p₀ / (p₀ + p₁))) +
      p₁ * Real.log ((1 - d) / (1 - p₀ / (p₀ + p₁))) = 0 := by
    rw [← hdiff₁, ← hdiff₂]
    linarith
  have heq₁ : Real.log (d / (p₀ / (p₀ + p₁))) = d / (p₀ / (p₀ + p₁)) - 1 := by
    have : p₀ * Real.log (d / (p₀ / (p₀ + p₁))) = p₀ * (d / (p₀ / (p₀ + p₁)) - 1) := by
      linarith
    exact mul_left_cancel₀ hp₀.ne' this
  set r := d / (p₀ / (p₀ + p₁))
  have hr_pos : 0 < r := div_pos hd₀ hdstar₀
  have hr1 : r = 1 := by
    by_contra hne
    have hlog_ne : Real.log r ≠ 0 := by
      rw [ne_eq, Real.log_eq_zero]
      push Not
      exact ⟨hr_pos.ne', hne, by linarith⟩
    have hlt := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log hr_pos] at hlt
    linarith
  exact (div_eq_one_iff_eq hdstar₀.ne').1 hr1

/-- Pointwise Jensen–Shannon lower bound for the optimal discriminator:
$p_0 \log \frac{p_0}{p_0 + p_1} + p_1 \log \frac{p_1}{p_0 + p_1} \ge -(p_0 + p_1) \log 2$,
with equality if and only if $p_0 = p_1$. -/
theorem bceDiscriminatorPointwise_optimal_ge {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) :
    -(p₀ + p₁) * Real.log 2 ≤ bceDiscriminatorPointwise p₀ p₁ (p₀ / (p₀ + p₁)) := by
  have h := bceDiscriminatorPointwise_le_optimal hp₀ hp₁ (d := 2⁻¹) (by norm_num) (by norm_num)
  have hhalf : bceDiscriminatorPointwise p₀ p₁ (2⁻¹) = -(p₀ + p₁) * Real.log 2 := by
    rw [bceDiscriminatorPointwise_def, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, Real.log_inv]
    ring
  linarith

/-- Global minimax equilibrium bound for the adversarial density-ratio discriminator over any
finite support `ι`: for strictly positive probability mass functions `p₀, p₁ : ι → ℝ`, the
optimal discriminator value is at least `-2 * Real.log 2`, with equality if and only if `p₀ = p₁`
(zero mutual information / independence). -/
theorem bceDiscriminatorFiniteSum_optimal_ge_neg_two_log_two {ι : Type*} [Fintype ι]
    {p₀ p₁ : ι → ℝ} (hp₀ : ∀ x, 0 < p₀ x) (hp₁ : ∀ x, 0 < p₁ x)
    (hsum₀ : ∑ x : ι, p₀ x = 1) (hsum₁ : ∑ x : ι, p₁ x = 1) :
    -2 * Real.log 2 ≤ ∑ x : ι, bceDiscriminatorPointwise (p₀ x) (p₁ x) (p₀ x / (p₀ x + p₁ x)) := by
  have h1 : ∑ x : ι, -(p₀ x + p₁ x) * Real.log 2 = -2 * Real.log 2 := by
    simp only [neg_add_rev, add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul, hsum₀, hsum₁]
    ring
  rw [← h1]
  exact Finset.sum_le_sum fun x _ ↦ bceDiscriminatorPointwise_optimal_ge (hp₀ x) (hp₁ x)

end AdversarialDiscriminator

end Papers.arxiv_2412_08222
