module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Tracking the Mean of
   a Piecewise Stationary Sequence", arXiv:2404.02266, https://arxiv.org/abs/2404.02266.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2404_02266.Concentration

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration

/-!
# Finite Product Bernoulli Spaces and Rademacher Paley–Zygmund Lower Bound

This module constructs finite product probability spaces of independent Bernoulli random variables
`(X_1, ..., X_t, Z_1, ..., Z_t)` and proves a fourth-moment Paley–Zygmund lower tail bound for
sums of independent symmetric `{0, 1}`-valued random variables.

## Main declarations

- `Papers.arxiv_2404_02266.prodProb`, `Papers.arxiv_2404_02266.sampleX`,
  `Papers.arxiv_2404_02266.sampleZ`: product Bernoulli measure on `(Fin t ⊕ Fin t) → Bool` and
  coordinate projections `X_j`, `Z_j`.
- `Papers.arxiv_2404_02266.paley_zygmund_rademacher`: fourth-moment Paley–Zygmund lower bound
  for centered sums of independent mean-`1/2` Bernoulli random variables.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2404_02266

/-! ### Finite Product Bernoulli Spaces -/

section ProductBernoulli

private noncomputable def bernBool (p : unitInterval) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false p

private lemma bernBool_isProbabilityMeasure (p : unitInterval) :
    IsProbabilityMeasure (bernBool p) := by
  dsimp [bernBool]
  infer_instance

private lemma bernBool_real_true (p : unitInterval) :
    (bernBool p).real {true} = (p : ℝ) := by
  dsimp [bernBool]
  exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem p
    (measurableSet_singleton true) rfl (by decide)

private lemma bernBool_real_false (p : unitInterval) :
    (bernBool p).real {false} = 1 - (p : ℝ) := by
  dsimp [bernBool]
  exact ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem p
    (measurableSet_singleton false) (by decide) rfl

private noncomputable def coordMeas {t : ℕ} (pX pZ : Fin t → unitInterval) :
    Fin t ⊕ Fin t → Measure Bool
  | Sum.inl j => bernBool (pX j)
  | Sum.inr j => bernBool (pZ j)

private lemma coordMeas_isProbabilityMeasure {t : ℕ} (pX pZ : Fin t → unitInterval)
    (i : Fin t ⊕ Fin t) : IsProbabilityMeasure (coordMeas pX pZ i) := by
  rcases i with j | j
  · exact bernBool_isProbabilityMeasure (pX j)
  · exact bernBool_isProbabilityMeasure (pZ j)

/-- Product Bernoulli measure on `(Fin t ⊕ Fin t) → Bool` with coordinate success probabilities
`pX` and `pZ`. -/
noncomputable def prodProb (t : ℕ) (pX pZ : Fin t → unitInterval) :
    Measure ((Fin t ⊕ Fin t) → Bool) :=
  Measure.pi (coordMeas pX pZ)

lemma prodProb_isProbabilityMeasure (t : ℕ) (pX pZ : Fin t → unitInterval) :
    IsProbabilityMeasure (prodProb t pX pZ) := by
  let hinst : ∀ i, IsProbabilityMeasure (coordMeas pX pZ i) :=
    coordMeas_isProbabilityMeasure pX pZ
  dsimp [prodProb]
  infer_instance

private def boolToReal (b : Bool) : ℝ := if b then 1 else 0

private lemma measurable_boolToReal : Measurable boolToReal :=
  measurable_from_top

private lemma boolToReal_eq_one_iff (b : Bool) : boolToReal b = 1 ↔ b = true := by
  cases b <;> simp [boolToReal]

/-- Coordinate reward projection `X_j` on `(Fin t ⊕ Fin t) → Bool` (`0` for `j ∉ [1, t]`). -/
def sampleX (t j : ℕ) (ω : (Fin t ⊕ Fin t) → Bool) : ℝ :=
  if hj : 1 ≤ j ∧ j ≤ t then boolToReal (ω (Sum.inl ⟨j - 1, by omega⟩)) else 0

/-- Coordinate sampling projection `Z_j` on `(Fin t ⊕ Fin t) → Bool` (`0` for `j ∉ [1, t]`). -/
def sampleZ (t j : ℕ) (ω : (Fin t ⊕ Fin t) → Bool) : ℝ :=
  if hj : 1 ≤ j ∧ j ≤ t then boolToReal (ω (Sum.inr ⟨j - 1, by omega⟩)) else 0

lemma sampleX_apply {t j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ t)
    (ω : (Fin t ⊕ Fin t) → Bool) :
    sampleX t j ω = if ω (Sum.inl ⟨j - 1, by omega⟩) then 1 else 0 := by
  simp [sampleX, dite_eq_left (⟨hj1, hj2⟩ : 1 ≤ j ∧ j ≤ t), boolToReal]

lemma sampleZ_apply {t j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ t)
    (ω : (Fin t ⊕ Fin t) → Bool) :
    sampleZ t j ω = if ω (Sum.inr ⟨j - 1, by omega⟩) then 1 else 0 := by
  simp [sampleZ, dite_eq_left (⟨hj1, hj2⟩ : 1 ≤ j ∧ j ≤ t), boolToReal]

lemma sampleX_measurable {t j : ℕ} (hj : j ∈ Finset.Icc 1 t) :
    Measurable (sampleX t j) := by
  have hj' := Finset.mem_Icc.mp hj
  have heq : sampleX t j =
      fun ω : (Fin t ⊕ Fin t) → Bool ↦ boolToReal (ω (Sum.inl ⟨j - 1, by omega⟩)) := by
    ext ω
    exact dite_eq_left hj'
  rw [heq]
  exact measurable_boolToReal.comp (measurable_pi_apply _)

lemma sampleZ_measurable {t j : ℕ} (hj : j ∈ Finset.Icc 1 t) :
    Measurable (sampleZ t j) := by
  have hj' := Finset.mem_Icc.mp hj
  have heq : sampleZ t j =
      fun ω : (Fin t ⊕ Fin t) → Bool ↦ boolToReal (ω (Sum.inr ⟨j - 1, by omega⟩)) := by
    ext ω
    exact dite_eq_left hj'
  rw [heq]
  exact measurable_boolToReal.comp (measurable_pi_apply _)

lemma sampleX_bounds (t j : ℕ) (ω : (Fin t ⊕ Fin t) → Bool) :
    0 ≤ sampleX t j ω ∧ sampleX t j ω ≤ 1 := by
  dsimp [sampleX, boolToReal]
  split_ifs <;> norm_num

lemma sampleX_zero_or_one (t j : ℕ) (ω : (Fin t ⊕ Fin t) → Bool) :
    sampleX t j ω = 0 ∨ sampleX t j ω = 1 := by
  dsimp [sampleX, boolToReal]
  split_ifs <;> simp

lemma sampleZ_bern (t j : ℕ) (ω : (Fin t ⊕ Fin t) → Bool) :
    sampleZ t j ω = 0 ∨ sampleZ t j ω = 1 := by
  dsimp [sampleZ, boolToReal]
  split_ifs <;> simp

lemma sampleXZ_indep (t : ℕ) (pX pZ : Fin t → unitInterval) :
    iIndepFun
      (Sum.elim (fun j : Fin t ↦ sampleX t (j.1 + 1))
        (fun j : Fin t ↦ sampleZ t (j.1 + 1)))
      (prodProb t pX pZ) := by
  let hinst : ∀ i, IsProbabilityMeasure (coordMeas pX pZ i) :=
    coordMeas_isProbabilityMeasure pX pZ
  have hpi : iIndepFun (fun (i : Fin t ⊕ Fin t) (ω : (Fin t ⊕ Fin t) → Bool) ↦
      boolToReal (ω i)) (prodProb t pX pZ) := by
    dsimp [prodProb]
    exact iIndepFun_pi (fun _ ↦ measurable_boolToReal.aemeasurable)
  have heq : Sum.elim (fun j : Fin t ↦ sampleX t (j.1 + 1))
      (fun j : Fin t ↦ sampleZ t (j.1 + 1)) =
      fun (i : Fin t ⊕ Fin t) (ω : (Fin t ⊕ Fin t) → Bool) ↦ boolToReal (ω i) := by
    ext (j | j) ω
    · have hj : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ t := ⟨by omega, j.2⟩
      simp only [Sum.elim_inl, sampleX]
      exact dite_eq_left hj
    · have hj : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ t := ⟨by omega, j.2⟩
      simp only [Sum.elim_inr, sampleZ]
      exact dite_eq_left hj
  rwa [heq]

lemma prodProb_real_cylinder (t : ℕ) (pX pZ : Fin t → unitInterval)
    (A : Finset (Fin t ⊕ Fin t)) (b : Fin t ⊕ Fin t → Bool) :
    (prodProb t pX pZ).real {ω | ∀ i ∈ A, ω i = b i} =
      ∏ i ∈ A, Sum.elim
        (fun j ↦ if b (Sum.inl j) then (pX j : ℝ) else 1 - (pX j : ℝ))
        (fun j ↦ if b (Sum.inr j) then (pZ j : ℝ) else 1 - (pZ j : ℝ)) i := by
  let hinst : ∀ i, IsProbabilityMeasure (coordMeas pX pZ i) :=
    coordMeas_isProbabilityMeasure pX pZ
  have hset : {ω : (Fin t ⊕ Fin t) → Bool | ∀ i ∈ A, ω i = b i} =
      Set.univ.pi (fun i ↦ if i ∈ A then {b i} else Set.univ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
    · by_cases hi : i ∈ A
      · simp [hi, h i hi]
      · simp [hi]
    · have := h i
      simpa [hi] using this
  rw [Measure.real, hset, prodProb, Measure.pi_pi]
  have hprod_eq : (∏ i : Fin t ⊕ Fin t, coordMeas pX pZ i (if i ∈ A then {b i} else Set.univ)) =
      ∏ i ∈ A, coordMeas pX pZ i {b i} := by
    simp only [apply_ite, measure_univ, Finset.prod_ite_mem, Finset.univ_inter]
  rw [hprod_eq, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases i with j | j <;> cases hb : b _ <;>
    simp [coordMeas, hb, ← Measure.real_def, bernBool_real_true, bernBool_real_false]

lemma prodProb_real_sampleZ_eq_one (t : ℕ) (pX pZ : Fin t → unitInterval) (j : Fin t) :
    (prodProb t pX pZ).real {ω | sampleZ t (j.1 + 1) ω = 1} = (pZ j : ℝ) := by
  have hj : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ t := ⟨by omega, j.2⟩
  have hset : {ω : (Fin t ⊕ Fin t) → Bool | sampleZ t (j.1 + 1) ω = 1} =
      {ω : (Fin t ⊕ Fin t) → Bool |
        ∀ i ∈ ({Sum.inr j} : Finset (Fin t ⊕ Fin t)), ω i = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, sampleZ]
    rw [dite_eq_left hj, boolToReal_eq_one_iff]
    simp
  rw [hset, prodProb_real_cylinder, Finset.prod_singleton]
  simp

lemma prodProb_integral_sampleX (t : ℕ) (pX pZ : Fin t → unitInterval) (j : Fin t) :
    ∫ ω, sampleX t (j.1 + 1) ω ∂(prodProb t pX pZ) = (pX j : ℝ) := by
  have hj_mem : j.1 + 1 ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨by omega, j.2⟩
  change ∫ ω, sampleX t (j.1 + 1) ω ∂(@volume _ ⟨prodProb t pX pZ⟩) = (pX j : ℝ)
  rw [@integral_eq_measureReal_of_zero_or_one ((Fin t ⊕ Fin t) → Bool) ⟨prodProb t pX pZ⟩
    (sampleX t (j.1 + 1)) (sampleX_measurable hj_mem) (sampleX_zero_or_one t (j.1 + 1))]
  have hj : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ t := ⟨by omega, j.2⟩
  have hset : {ω : (Fin t ⊕ Fin t) → Bool | sampleX t (j.1 + 1) ω = 1} =
      {ω : (Fin t ⊕ Fin t) → Bool |
        ∀ i ∈ ({Sum.inl j} : Finset (Fin t ⊕ Fin t)), ω i = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, sampleX]
    rw [dite_eq_left hj, boolToReal_eq_one_iff]
    simp
  change (prodProb t pX pZ).real {ω | sampleX t (j.1 + 1) ω = 1} = (pX j : ℝ)
  rw [hset, prodProb_real_cylinder, Finset.prod_singleton]
  simp

end ProductBernoulli

/-! ### Fourth-Moment Paley–Zygmund Lower Bound -/

section PaleyZygmund

private lemma prob_measureReal_univ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : μ.real Set.univ = 1 := by
  simp [Measure.real]

private lemma sq_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    {Cf Cg : ℝ} (hf_bd : ∀ ω, |f ω| ≤ Cf) (hg_bd : ∀ ω, |g ω| ≤ Cg) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * (∫ ω, g ω ^ 2 ∂μ) := by
  have hint_f2 : Integrable (fun ω ↦ f ω ^ 2) μ := by
    refine Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable (Cf ^ 2)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    obtain ⟨h1, h2⟩ := abs_le.mp (hf_bd ω)
    exact sq_le_sq' h1 h2
  have hint_fg : Integrable (fun ω ↦ f ω * g ω) μ := by
    refine Integrable.of_bound (hf_meas.mul hg_meas).aestronglyMeasurable (Cf * Cg)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hf_bd ω) (hg_bd ω) (abs_nonneg _) (le_trans (abs_nonneg _) (hf_bd ω))
  have hint_g2 : Integrable (fun ω ↦ g ω ^ 2) μ := by
    refine Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable (Cg ^ 2)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    obtain ⟨h1, h2⟩ := abs_le.mp (hg_bd ω)
    exact sq_le_sq' h1 h2
  set a : ℝ := ∫ ω, f ω ^ 2 ∂μ
  set b : ℝ := ∫ ω, f ω * g ω ∂μ
  set c : ℝ := ∫ ω, g ω ^ 2 ∂μ
  have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * a - 2 * r * b + c := by
    intro r
    have hnn : 0 ≤ ∫ ω, (r * f ω - g ω) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    have hexp : (fun ω ↦ (r * f ω - g ω) ^ 2) =
        (fun ω ↦ r ^ 2 * f ω ^ 2 - 2 * r * (f ω * g ω) + g ω ^ 2) := by
      ext ω
      ring
    have h1 : Integrable (fun ω ↦ r ^ 2 * f ω ^ 2) μ := hint_f2.const_mul (r ^ 2)
    have h2 : Integrable (fun ω ↦ 2 * r * (f ω * g ω)) μ := hint_fg.const_mul (2 * r)
    have hadd := integral_add (h1.sub h2) hint_g2
    have hsub := integral_sub h1 h2
    dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
    rw [hexp, hadd, hsub, integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have ha_nn : 0 ≤ a := integral_nonneg fun ω ↦ sq_nonneg _
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by
      by_contra hb_ne
      have hq := hquad ((c + 1) / (2 * b))
      rw [ha0, mul_zero, zero_sub] at hq
      have hcancel : 2 * ((c + 1) / (2 * b)) * b = c + 1 := by
        field_simp
      linarith
    rw [hb0, ha0]
    norm_num
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    have hq := hquad (b / a)
    have halg : (b / a) ^ 2 * a - 2 * (b / a) * b + c = c - b ^ 2 / a := by
      field_simp
      ring
    rw [halg] at hq
    have hdiv : b ^ 2 / a ≤ c := by linarith
    exact mul_comm c a ▸ (div_le_iff₀ ha_pos).mp hdiv

private lemma rademacher_second_and_fourth_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {E : Finset ℕ} {Y : E → Ω → ℝ}
    (hY_meas : ∀ j : E, Measurable (Y j))
    (hY_indep : iIndepFun Y μ)
    (hY_sq : ∀ j : E, ∀ ω, Y j ω ^ 2 = 1)
    (hY_mean : ∀ j : E, ∫ ω, Y j ω ∂μ = 0) :
    ∀ F : Finset E,
      (∫ ω, (∑ j ∈ F, Y j ω) ^ 2 ∂μ = (F.card : ℝ)) ∧
      (∫ ω, (∑ j ∈ F, Y j ω) ^ 4 ∂μ ≤ 3 * (F.card : ℝ) ^ 2) := by
  have hY_bd : ∀ j : E, ∀ ω, |Y j ω| ≤ 1 := by
    intro j ω
    have h1 : Y j ω = 1 ∨ Y j ω = -1 := sq_eq_one_iff.mp (hY_sq j ω)
    rcases h1 with h | h <;> simp [h]
  intro F
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    let S : Ω → ℝ := ∑ j ∈ F, Y j
    have hS_eq : ∀ ω, S ω = ∑ j ∈ F, Y j ω := fun ω ↦ Finset.sum_apply ω F Y
    have hS_meas : Measurable S := by
      have heq : S = fun ω ↦ ∑ j ∈ F, Y j ω := by ext ω; exact hS_eq ω
      rw [heq]
      exact Finset.measurable_sum F fun j _ ↦ hY_meas j
    have hS_bd : ∀ ω, |S ω| ≤ (F.card : ℝ) := by
      intro ω
      rw [hS_eq ω]
      calc
        |∑ j ∈ F, Y j ω| ≤ ∑ j ∈ F, |Y j ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ F, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hY_bd j ω
        _ = (F.card : ℝ) := by simp
    have hYa_bd : ∀ ω, |Y a ω| ≤ 1 := hY_bd a
    have hS2_int : Integrable (fun ω ↦ S ω ^ 2) μ := by
      refine Integrable.of_bound (hS_meas.pow_const 2).aestronglyMeasurable
        ((F.card : ℝ) ^ 2) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_sq]
      obtain ⟨h1, h2⟩ := abs_le.mp (hS_bd ω)
      exact sq_le_sq' h1 h2
    have hS3_int : Integrable (fun ω ↦ S ω ^ 3) μ := by
      refine Integrable.of_bound (hS_meas.pow_const 3).aestronglyMeasurable
        ((F.card : ℝ) ^ 3) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hS_bd ω) 3
    have hS4_int : Integrable (fun ω ↦ S ω ^ 4) μ := by
      refine Integrable.of_bound (hS_meas.pow_const 4).aestronglyMeasurable
        ((F.card : ℝ) ^ 4) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hS_bd ω) 4
    have hSY_int : Integrable (fun ω ↦ S ω * Y a ω) μ := by
      refine Integrable.of_bound (hS_meas.mul (hY_meas a)).aestronglyMeasurable
        ((F.card : ℝ) * 1) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hS_bd ω) (hYa_bd ω) (abs_nonneg _) (Nat.cast_nonneg _)
    have hS3Y_int : Integrable (fun ω ↦ S ω ^ 3 * Y a ω) μ := by
      refine Integrable.of_bound ((hS_meas.pow_const 3).mul (hY_meas a)).aestronglyMeasurable
        ((F.card : ℝ) ^ 3 * 1) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hS_bd ω) 3) (hYa_bd ω)
        (abs_nonneg _) (by positivity)
    have hind : IndepFun S (Y a) μ :=
      hY_indep.indepFun_finsetSum_of_notMem hY_meas ha
    have hSY_mean : ∫ ω, S ω * Y a ω ∂μ = 0 := by
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind
        hS_meas.aestronglyMeasurable (hY_meas a).aestronglyMeasurable, hY_mean a, mul_zero]
    have hS3Y_mean : ∫ ω, S ω ^ 3 * Y a ω ∂μ = 0 := by
      have hind3 : IndepFun ((fun x : ℝ ↦ x ^ 3) ∘ S) (Y a) μ :=
        hind.comp (measurable_id.pow_const 3) measurable_id
      change ∫ ω, ((fun x : ℝ ↦ x ^ 3) ∘ S) ω * Y a ω ∂μ = 0
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind3
        (hS_meas.pow_const 3).aestronglyMeasurable (hY_meas a).aestronglyMeasurable,
        hY_mean a, mul_zero]
    have hsum_ins : ∀ ω, ∑ j ∈ insert a F, Y j ω = S ω + Y a ω := by
      intro ω
      rw [Finset.sum_insert ha, hS_eq ω]
      ring
    have ih1 : ∫ ω, S ω ^ 2 ∂μ = (F.card : ℝ) := by
      simpa only [hS_eq] using ih.1
    have ih2 : ∫ ω, S ω ^ 4 ∂μ ≤ 3 * (F.card : ℝ) ^ 2 := by
      simpa only [hS_eq] using ih.2
    constructor
    · have hexp2 : (fun ω ↦ (∑ j ∈ insert a F, Y j ω) ^ 2) =
          (fun ω ↦ S ω ^ 2 + 2 * (S ω * Y a ω) + 1) := by
        ext ω
        rw [hsum_ins ω]
        have h1 := hY_sq a ω
        linear_combination h1
      have h2SY : Integrable (fun ω ↦ 2 * (S ω * Y a ω)) μ := hSY_int.const_mul 2
      have hadd := integral_add (hS2_int.add h2SY) (integrable_const 1)
      have hsub := integral_add hS2_int h2SY
      dsimp only [Pi.add_apply] at hadd hsub
      rw [hexp2, hadd, hsub, integral_const_mul,
        ih1, hSY_mean, integral_const, prob_measureReal_univ μ, smul_eq_mul, mul_one,
        Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      ring
    · have hexp4 : (fun ω ↦ (∑ j ∈ insert a F, Y j ω) ^ 4) =
          (fun ω ↦ S ω ^ 4 + 4 * (S ω ^ 3 * Y a ω) +
            6 * S ω ^ 2 + 4 * (S ω * Y a ω) + 1) := by
        ext ω
        rw [hsum_ins ω]
        have h1 := hY_sq a ω
        linear_combination (6 * S ω ^ 2 + 4 * S ω * Y a ω + Y a ω ^ 2 + 1) * h1
      have h4S3Y : Integrable (fun ω ↦ 4 * (S ω ^ 3 * Y a ω)) μ := hS3Y_int.const_mul 4
      have h6S2 : Integrable (fun ω ↦ 6 * S ω ^ 2) μ := hS2_int.const_mul 6
      have h4SY : Integrable (fun ω ↦ 4 * (S ω * Y a ω)) μ := hSY_int.const_mul 4
      have ha4 := integral_add (((hS4_int.add h4S3Y).add h6S2).add h4SY) (integrable_const 1)
      have ha3 := integral_add ((hS4_int.add h4S3Y).add h6S2) h4SY
      have ha2 := integral_add (hS4_int.add h4S3Y) h6S2
      have ha1 := integral_add hS4_int h4S3Y
      dsimp only [Pi.add_apply] at ha4 ha3 ha2 ha1
      rw [hexp4, ha4, ha3, ha2, ha1,
        integral_const_mul, integral_const_mul, integral_const_mul,
        hS3Y_mean, ih1, hSY_mean, integral_const, prob_measureReal_univ μ, smul_eq_mul, mul_one,
        Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      have hk_nn : (0 : ℝ) ≤ (F.card : ℝ) := Nat.cast_nonneg _
      nlinarith

/-- Fourth-moment Paley–Zygmund lower bound: for independent `{0, 1}`-valued random variables
`{U_j}_{j ∈ E}` with `𝔼[U_j] = 1/2` and `|E| ≥ 1`,
`ℙ((2 ∑_{j ∈ E} U_j - |E|)^2 > |E| / 4) ≥ 3 / 16`. -/
lemma paley_zygmund_rademacher {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {E : Finset ℕ} (hE : 1 ≤ E.card)
    {U : ℕ → Ω → ℝ}
    (hU_meas : ∀ j ∈ E, Measurable (U j))
    (hU_indep : iIndepFun (fun j : E ↦ U j.1) μ)
    (hU_bern : ∀ j ∈ E, ∀ ω, U j ω = 0 ∨ U j ω = 1)
    (hU_mean : ∀ j ∈ E, ∫ ω, U j ω ∂μ = 1 / 2) :
    (3 / 16 : ℝ) ≤
      μ.real {ω | (E.card : ℝ) / 4 < (2 * (∑ j ∈ E, U j ω) - (E.card : ℝ)) ^ 2} := by
  let Y : E → Ω → ℝ := fun j ω ↦ 2 * U j.1 ω - 1
  have hY_meas : ∀ j : E, Measurable (Y j) :=
    fun j ↦ ((hU_meas j.1 j.2).const_mul 2).sub measurable_const
  have hY_indep : iIndepFun Y μ := by
    convert hU_indep.comp (fun _ u ↦ 2 * u - 1)
      (fun _ ↦ (measurable_const.mul measurable_id).sub measurable_const)
    ext ω
    rfl
  have hY_sq : ∀ j : E, ∀ ω, Y j ω ^ 2 = 1 := by
    intro j ω
    rcases hU_bern j.1 j.2 ω with h0 | h1
    · simp [Y, h0]
    · simp [Y, h1]
      norm_num
  have hY_mean : ∀ j : E, ∫ ω, Y j ω ∂μ = 0 := by
    intro j
    have hint : Integrable (U j.1) μ := by
      refine Integrable.of_bound (hU_meas j.1 j.2).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      rcases hU_bern j.1 j.2 ω with h0 | h1
      · simp [h0]
      · simp [h1]
    dsimp [Y]
    rw [integral_sub (hint.const_mul 2) (integrable_const 1), integral_const_mul,
      hU_mean j.1 j.2, integral_const, prob_measureReal_univ μ, smul_eq_mul, mul_one]
    ring
  obtain ⟨hm2, hm4⟩ := rademacher_second_and_fourth_moments μ hY_meas hY_indep hY_sq hY_mean
    Finset.univ
  have hD_eq : ∀ ω, (∑ j : E, Y j ω) = 2 * (∑ j ∈ E, U j ω) - (E.card : ℝ) := by
    intro ω
    dsimp [Y]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_attach,
      nsmul_eq_mul, mul_one, Finset.sum_attach E (fun j ↦ U j ω)]
  simp only [Finset.card_univ, Fintype.card_coe] at hm2 hm4
  let D : Ω → ℝ := fun ω ↦ ∑ j : E, Y j ω
  have hD_meas : Measurable D := Finset.measurable_sum Finset.univ fun j _ ↦ hY_meas j
  have hD_bd : ∀ ω, |D ω| ≤ (E.card : ℝ) := by
    intro ω
    calc
      |D ω| ≤ ∑ j : E, |Y j ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : E, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        rcases sq_eq_one_iff.mp (hY_sq j ω) with h | h <;> simp [h]
      _ = (E.card : ℝ) := by simp
  let B : Set Ω := {ω | (E.card : ℝ) / 4 < D ω ^ 2}
  have hB_meas : MeasurableSet B := (hD_meas.pow_const 2) measurableSet_Ioi
  have hD2_int : Integrable (fun ω ↦ D ω ^ 2) μ := by
    refine Integrable.of_bound (hD_meas.pow_const 2).aestronglyMeasurable
      ((E.card : ℝ) ^ 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    obtain ⟨h1, h2⟩ := abs_le.mp (hD_bd ω)
    exact sq_le_sq' h1 h2
  let indB : Ω → ℝ := B.indicator (fun _ ↦ 1)
  have hindB_meas : Measurable indB := measurable_const.indicator hB_meas
  have hindB_bd : ∀ ω, |indB ω| ≤ 1 := by
    intro ω
    by_cases hω : ω ∈ B <;> simp [indB, hω]
  have hindB_sq : (fun ω ↦ indB ω ^ 2) = indB := by
    ext ω
    by_cases hω : ω ∈ B <;> simp [indB, hω]
  have hD2_bd : ∀ ω, |D ω ^ 2| ≤ (E.card : ℝ) ^ 2 := by
    intro ω
    rw [abs_sq]
    obtain ⟨h1, h2⟩ := abs_le.mp (hD_bd ω)
    exact sq_le_sq' h1 h2
  have hcs := sq_integral_mul_le μ (hD_meas.pow_const 2) hindB_meas hD2_bd hindB_bd
  have hD4_eq : (fun ω ↦ (D ω ^ 2) ^ 2) = (fun ω ↦ D ω ^ 4) := by ext ω; ring
  have hindB_int_eq : (∫ ω, indB ω ^ 2 ∂μ) = μ.real B := by
    rw [hindB_sq]
    exact integral_indicator_one hB_meas
  rw [hD4_eq, hindB_int_eq] at hcs
  have h_split : (∫ ω, D ω ^ 2 ∂μ) =
      (∫ ω, D ω ^ 2 * indB ω ∂μ) + (∫ ω, Bᶜ.indicator (fun ω' ↦ D ω' ^ 2) ω ∂μ) := by
    have hmul : (fun ω ↦ D ω ^ 2 * indB ω) = B.indicator (fun ω ↦ D ω ^ 2) := by
      ext ω
      by_cases hω : ω ∈ B <;> simp [indB, hω]
    rw [hmul, integral_indicator hB_meas, integral_indicator hB_meas.compl,
      integral_add_compl hB_meas hD2_int]
  have hcompl_le : (∫ ω, Bᶜ.indicator (fun ω' ↦ D ω' ^ 2) ω ∂μ) ≤ (E.card : ℝ) / 4 := by
    have hint_c : Integrable (Bᶜ.indicator (fun ω' ↦ D ω' ^ 2)) μ :=
      hD2_int.indicator hB_meas.compl
    calc
      (∫ ω, Bᶜ.indicator (fun ω' ↦ D ω' ^ 2) ω ∂μ)
        ≤ ∫ _ω, (E.card : ℝ) / 4 ∂μ := by
          refine integral_mono hint_c (integrable_const _) fun ω ↦ ?_
          by_cases hω : ω ∈ B
          · have hnot : ω ∉ Bᶜ := by simp [hω]
            rw [Set.indicator_of_notMem hnot]
            positivity
          · have hmem : ω ∈ Bᶜ := hω
            rw [Set.indicator_of_mem hmem]
            simp only [B, Set.mem_ofPred_eq, not_lt] at hω
            exact hω
      _ = (E.card : ℝ) / 4 := by simp
  have hB_ge : (3 / 4 : ℝ) * (E.card : ℝ) ≤ ∫ ω, D ω ^ 2 * indB ω ∂μ := by
    have hD2_eq : (∫ ω, D ω ^ 2 ∂μ) = (E.card : ℝ) := hm2
    linarith
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE
  have hsq_ge : (9 / 16 : ℝ) * (E.card : ℝ) ^ 2 ≤ (∫ ω, D ω ^ 2 * indB ω ∂μ) ^ 2 := by
    calc
      (9 / 16 : ℝ) * (E.card : ℝ) ^ 2 = ((3 / 4 : ℝ) * (E.card : ℝ)) ^ 2 := by ring
      _ ≤ (∫ ω, D ω ^ 2 * indB ω ∂μ) ^ 2 :=
          sq_le_sq' (by linarith) hB_ge
  have hchain : (9 / 16 : ℝ) * (E.card : ℝ) ^ 2 ≤ 3 * (E.card : ℝ) ^ 2 * μ.real B := by
    calc
      (9 / 16 : ℝ) * (E.card : ℝ) ^ 2 ≤ (∫ ω, D ω ^ 2 * indB ω ∂μ) ^ 2 := hsq_ge
      _ ≤ (∫ ω, D ω ^ 4 ∂μ) * μ.real B := hcs
      _ ≤ (3 * (E.card : ℝ) ^ 2) * μ.real B := by gcongr
      _ = 3 * (E.card : ℝ) ^ 2 * μ.real B := by ring
  have h3E_pos : (0 : ℝ) < 3 * (E.card : ℝ) ^ 2 := by positivity
  have hdiv : (9 / 16 : ℝ) * (E.card : ℝ) ^ 2 / (3 * (E.card : ℝ) ^ 2) ≤ μ.real B := by
    rw [div_le_iff₀ h3E_pos]
    linarith
  have hfrac : (9 / 16 : ℝ) * (E.card : ℝ) ^ 2 / (3 * (E.card : ℝ) ^ 2) = 3 / 16 := by
    field_simp
    norm_num
  rw [hfrac] at hdiv
  have hset_eq : B = {ω | (E.card : ℝ) / 4 < (2 * (∑ j ∈ E, U j ω) - (E.card : ℝ)) ^ 2} := by
    ext ω
    simp only [B, Set.mem_ofPred_eq, D, hD_eq ω]
  rwa [← hset_eq]

end PaleyZygmund

end Papers.arxiv_2404_02266
