module

/- Source paper attribution (adapted work):
Authors: Michael Evans.
Title: The Concept of Statistical Evidence: Historical Roots and Current Developments.
Source: https://arxiv.org/abs/2406.05843v1 (arXiv:2406.05843v1, source dated 2024-06-09).
Copyright © 2024 Michael Evans.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Disclaimer: provided as-is without warranties (CC BY 4.0 Section 5).
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: no endorsement by the original author or arXiv is implied. -/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Birnbaum on Statistical Evidence: Likelihood, Sufficiency, Conditionality, and Confidence

Formalization of Section 3.2 (*Birnbaum on Statistical Evidence*, lines 421–511) of
Michael Evans, *The Concept of Statistical Evidence: Historical Roots and Current Developments*
(`arXiv:2406.05843`, source dated 2024-06-09), in the discrete setting using Mathlib's `PMF`
(with stable ancillaries formalized in `Papers/arxiv_2406_05843/StableAncillaries.lean`).

## Main declarations

- **Discrete inference bases and concrete models**:
  `Papers.arxiv_2406_05843.DiscreteInferenceBase`,
  `Papers.arxiv_2406_05843.bernoulliPMF`,
  `Papers.arxiv_2406_05843.bernoulliBase`,
  `Papers.arxiv_2406_05843.finPMF`,
  `Papers.arxiv_2406_05843.basuTwoAncillaryBase`.
- **Likelihood principle**:
  `Papers.arxiv_2406_05843.RelL`,
  `Papers.arxiv_2406_05843.equivalence_relL`.
- **Sufficiency, minimal sufficiency, and sufficiency principle**:
  `Papers.arxiv_2406_05843.IsSufficient`,
  `Papers.arxiv_2406_05843.IsMinimalSufficient`,
  `Papers.arxiv_2406_05843.minSuffRel`,
  `Papers.arxiv_2406_05843.minSuffSetoid`,
  `Papers.arxiv_2406_05843.MinSuffQuot`,
  `Papers.arxiv_2406_05843.minSuffQuot`,
  `Papers.arxiv_2406_05843.isMinimalSufficient_minSuffQuot`,
  `Papers.arxiv_2406_05843.RelS`,
  `Papers.arxiv_2406_05843.equivalence_relS`,
  `Papers.arxiv_2406_05843.relL_of_relS`.
- **Ancillarity, conditioning, and conditionality principle**:
  `Papers.arxiv_2406_05843.IsAncillary`,
  `Papers.arxiv_2406_05843.condFiberModel`,
  `Papers.arxiv_2406_05843.condBase`,
  `Papers.arxiv_2406_05843.IsModelIso`,
  `Papers.arxiv_2406_05843.RelCDir`,
  `Papers.arxiv_2406_05843.RelC`,
  `Papers.arxiv_2406_05843.relL_of_relC`.
- **Birnbaum (1962), Evans (2013), and Evans–Fraser–Monette (1986)**:
  `Papers.arxiv_2406_05843.relC_not_transitive`,
  `Papers.arxiv_2406_05843.relS_or_relC_not_transitive`,
  `Papers.arxiv_2406_05843.eqvGen_relS_sup_relC_iff_relL`,
  `Papers.arxiv_2406_05843.eqvGen_relC_iff_relL`.
- **Birnbaum (1977) confidence concept**:
  `Papers.arxiv_2406_05843.typeIError`,
  `Papers.arxiv_2406_05843.typeIIError`,
  `Papers.arxiv_2406_05843.typeIError_add_typeIIError_ge_tsum_min`,
  `Papers.arxiv_2406_05843.relL_different_error_probabilities`.

## Source correspondence

Corresponds to `Evansarticle.tex`, Section 3.2 (lines 421–511):
- Lines 431–442 (inference bases and $(L)$): `DiscreteInferenceBase`, `RelL`, `equivalence_relL`.
- Lines 443–446 (minimal sufficiency and $(S)$): `IsSufficient`, `IsMinimalSufficient`,
  `minSuffQuot`, `isMinimalSufficient_minSuffQuot`, `RelS`, `equivalence_relS`, `relL_of_relS`.
- Lines 446–450 (ancillarity and $(C)$): `IsAncillary`, `condBase`, `IsModelIso`, `RelCDir`,
  `RelC`, `relL_of_relC`.
- Lines 453–476 (Evans 2013, Birnbaum 1962, Evans–Fraser–Monette 1986): `relC_not_transitive`,
  `relS_or_relC_not_transitive`, `eqvGen_relS_sup_relC_iff_relL`, `eqvGen_relC_iff_relL`.
- Lines 485–501 (Birnbaum 1977 confidence concept $(\alpha, \beta)$): `typeIError`,
  `typeIIError`, `typeIError_add_typeIIError_ge_tsum_min`, `relL_different_error_probabilities`.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2406_05843

/-! ### Private PMF and ENNReal helpers -/

private lemma pmf_map_apply_eq_of_injective {α β : Type*} (p : PMF α) {f : α → β}
    (hf : Function.Injective f) (a : α) : PMF.map f p (f a) = p a := by
  classical
  rw [PMF.map_apply]
  refine (tsum_eq_single a fun x hx ↦ ?_).trans (by simp)
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hx (hf h.symm))

private lemma pmf_map_injective_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) : Function.Injective (PMF.map f) := by
  intro p q hpq; ext a
  simpa [pmf_map_apply_eq_of_injective _ hf] using congr_arg (fun r : PMF β ↦ r (f a)) hpq

private lemma pmf_map_congr_support {α β : Type*} (p : PMF α) {f g : α → β}
    (h : ∀ a ∈ p.support, f a = g a) : PMF.map f p = PMF.map g p := by
  classical
  ext b; rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((p.mem_support_iff a).mpr ha)]

private lemma pmf_map_apply_eq_tsum_subtype {α β : Type*} (p : PMF α) (f : α → β) (b : β) :
    PMF.map f p b = ∑' x : {a : α // f a = b}, p x.1 := by
  classical
  rw [PMF.map_apply]
  symm
  refine (tsum_subtype {a : α | f a = b} p).trans (tsum_congr fun a ↦ ?_)
  by_cases h : f a = b <;> simp [Set.indicator_apply, h, eq_comm]

private lemma pmf_map_of_factor {α β γ : Type*} (p : PMF α) (g : α → β) (f : β → γ) :
    PMF.map (f ∘ g) p = PMF.map f (PMF.map g p) := (PMF.map_comp g p f).symm

private lemma ennreal_eq_mul_of_toReal_eq {a b : ℝ≥0∞} {c : ℝ} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (hc : 0 ≤ c) (h : a.toReal = c * b.toReal) : a = ENNReal.ofReal c * b := by
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, h, ENNReal.ofReal_mul hc]

/-! ### Discrete inference bases and concrete models -/

/-- A discrete inference base `I = ({f_θ : θ ∈ Θ}, obs)` consisting of a countable sample space
`Sample`, a parameterized family of probability mass functions `model : Θ → PMF Sample`, and an
observed outcome `obs` that has positive probability under at least one parameter value. -/
structure DiscreteInferenceBase.{u, v} (Θ : Type v) where
  /-- The discrete sample space of the experiment. -/
  Sample : Type u
  /-- Witness that the sample space is countable. -/
  [countableSample : Countable Sample]
  /-- The statistical model assigning a `PMF` on `Sample` to each parameter `θ : Θ`. -/
  model : Θ → PMF Sample
  /-- The observed sample point. -/
  obs : Sample
  /-- Positivity of the model at `obs` for at least one parameter value. -/
  obs_pos : ∃ θ, model θ obs ≠ 0

attribute [local instance] DiscreteInferenceBase.countableSample

universe u v w w'

section InferenceBaseAPI

variable {Θ : Type v}

/-- Any discrete inference base induces `Nonempty Θ` from `obs_pos`. -/
lemma DiscreteInferenceBase.nonempty_theta (I : DiscreteInferenceBase.{u, v} Θ) : Nonempty Θ :=
  ⟨I.obs_pos.choose⟩

/-- Any discrete inference base has a nonempty sample space inhabited by `I.obs`. -/
lemma DiscreteInferenceBase.nonempty_sample (I : DiscreteInferenceBase.{u, v} Θ) :
    Nonempty I.Sample :=
  ⟨I.obs⟩

/-- There exists `θ : Θ` at which `(I.model θ I.obs).toReal` is strictly positive. -/
lemma DiscreteInferenceBase.toReal_obs_pos (I : DiscreteInferenceBase.{u, v} Θ) :
    ∃ θ, 0 < (I.model θ I.obs).toReal := by
  obtain ⟨θ, hθ⟩ := I.obs_pos
  exact ⟨θ, ENNReal.toReal_pos hθ ((I.model θ).apply_ne_top I.obs)⟩

end InferenceBaseAPI

section ConcreteModels

/-- Bernoulli `PMF Bool` assigning probability `p` to `true` and `1 - p` to `false`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    rw [Fintype.sum_bool]
    simp [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)])

/-- Unfolding formula for `Papers.arxiv_2406_05843.bernoulliPMF`. -/
lemma bernoulliPMF_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 =
      PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
        rw [Fintype.sum_bool]; simp [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]) := rfl

/-- Evaluation of `Papers.arxiv_2406_05843.bernoulliPMF`. -/
@[simp, grind =]
lemma bernoulliPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    bernoulliPMF p hp0 hp1 b = if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := rfl

/-- Real-valued probability of `true` under `bernoulliPMF`. -/
lemma bernoulliPMF_toReal_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 true).toReal = p := by simp [hp0]

/-- Real-valued probability of `false` under `bernoulliPMF`. -/
lemma bernoulliPMF_toReal_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 false).toReal = 1 - p := by simp [sub_nonneg.mpr hp1]

/-- A concrete two-parameter Bernoulli discrete inference base with success probabilities
`p₀, p₁ ∈ (0, 1)`. -/
noncomputable def bernoulliBase (p₀ p₁ : ℝ) (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hp₁ : p₁ ∈ Set.Ioo (0 : ℝ) 1) (obs : Bool) : DiscreteInferenceBase.{0, 0} Bool where
  Sample := Bool
  model θ := if θ then bernoulliPMF p₁ hp₁.1.le hp₁.2.le else bernoulliPMF p₀ hp₀.1.le hp₀.2.le
  obs := obs
  obs_pos := by
    refine ⟨false, ?_⟩
    cases obs
    · simp; linarith [hp₀.2]
    · simp [hp₀.1]

/-- Evaluation of `bernoulliBase.model`. -/
@[simp, grind =]
lemma bernoulliBase_model_apply (p₀ p₁ : ℝ) (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hp₁ : p₁ ∈ Set.Ioo (0 : ℝ) 1) (obs θ : Bool) :
    (bernoulliBase p₀ p₁ hp₀ hp₁ obs).model θ =
      if θ then bernoulliPMF p₁ hp₁.1.le hp₁.2.le else bernoulliPMF p₀ hp₀.1.le hp₀.2.le := rfl

/-- Finite rational `PMF (Fin n)` with integer weights `w : Fin n → ℕ` summing to `d > 0`. -/
noncomputable def finPMF {n : ℕ} (w : Fin n → ℕ) (d : ℕ) (hd : 0 < d)
    (hsum : ∑ i : Fin n, w i = d) : PMF (Fin n) :=
  PMF.ofFintype (fun i ↦ (w i : ℝ≥0∞) / (d : ℝ≥0∞)) (by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, hsum,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hd.ne') (ENNReal.natCast_ne_top d)])

/-- Unfolding formula for `Papers.arxiv_2406_05843.finPMF`. -/
lemma finPMF_def {n : ℕ} (w : Fin n → ℕ) (d : ℕ) (hd : 0 < d) (hsum : ∑ i, w i = d) :
    finPMF w d hd hsum = PMF.ofFintype (fun i ↦ (w i : ℝ≥0∞) / (d : ℝ≥0∞)) (by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, hsum,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hd.ne') (ENNReal.natCast_ne_top d)]) := rfl

/-- Evaluation of `Papers.arxiv_2406_05843.finPMF`. -/
@[simp, grind =]
lemma finPMF_apply {n : ℕ} (w : Fin n → ℕ) (d : ℕ) (hd : 0 < d) (hsum : ∑ i, w i = d)
    (i : Fin n) : finPMF w d hd hsum i = (w i : ℝ≥0∞) / (d : ℝ≥0∞) := rfl

/-- Real-valued evaluation of `Papers.arxiv_2406_05843.finPMF`. -/
lemma finPMF_toReal_apply {n : ℕ} (w : Fin n → ℕ) (d : ℕ) (hd : 0 < d) (hsum : ∑ i, w i = d)
    (i : Fin n) : (finPMF w d hd hsum i).toReal = (w i : ℝ) / (d : ℝ) := by
  rw [finPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Integer weights for the five-point two-ancillary experiment `basuTwoAncillaryBase`. -/
def basuWeights (θ : Bool) : Fin 5 → ℕ := if θ then ![3, 3, 1, 2, 3] else ![2, 4, 3, 1, 2]

/-- Weight sum identity for `basuWeights`. -/
lemma basuWeights_sum (θ : Bool) : ∑ i : Fin 5, basuWeights θ i = 12 := by cases θ <;> decide

/-- Five-point `PMF (Fin 5)` family of the Basu-type two-ancillary experiment. -/
noncomputable def basuModel (θ : Bool) : PMF (Fin 5) :=
  finPMF (basuWeights θ) 12 (by decide) (basuWeights_sum θ)

/-- Basu-type five-point two-ancillary discrete inference base on `Fin 5` with `Θ = Bool`. -/
noncomputable def basuTwoAncillaryBase : DiscreteInferenceBase.{0, 0} Bool where
  Sample := Fin 5
  model := basuModel
  obs := 0
  obs_pos := by refine ⟨false, ?_⟩; simp [basuModel, basuWeights]

/-- Pointwise evaluation of `basuModel`. -/
@[simp, grind =]
lemma basuModel_apply (θ : Bool) (i : Fin 5) :
    basuModel θ i = (basuWeights θ i : ℝ≥0∞) / (12 : ℝ≥0∞) := rfl

end ConcreteModels

/-! ### Likelihood principle (`RelL`) -/

section LikelihoodPrinciple

variable {Θ : Type v}

/-- The likelihood principle relation $(I_1, I_2) \in L$: there exists $c > 0$ such that
$f_{1\theta}(x_1) = c \, f_{2\theta}(x_2)$ for all $\theta \in \Theta$. -/
def RelL (I₁ I₂ : DiscreteInferenceBase.{u, v} Θ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ θ, (I₁.model θ I₁.obs).toReal = c * (I₂.model θ I₂.obs).toReal

/-- Unfolding formula for `Papers.arxiv_2406_05843.RelL`. -/
lemma relL_def (I₁ I₂ : DiscreteInferenceBase.{u, v} Θ) :
    RelL I₁ I₂ =
      (∃ c : ℝ, 0 < c ∧ ∀ θ, (I₁.model θ I₁.obs).toReal = c * (I₂.model θ I₂.obs).toReal) := rfl

/-- Equivalence characterization of `Papers.arxiv_2406_05843.RelL`. -/
@[simp, grind =]
lemma relL_iff {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ} :
    RelL I₁ I₂ ↔
      ∃ c : ℝ, 0 < c ∧ ∀ θ, (I₁.model θ I₁.obs).toReal = c * (I₂.model θ I₂.obs).toReal :=
  Iff.rfl

/-- Reflexivity of `RelL`. -/
lemma relL_self (I : DiscreteInferenceBase.{u, v} Θ) : RelL I I :=
  ⟨1, one_pos, fun _ ↦ (one_mul _).symm⟩

/-- Symmetry of `RelL`. -/
lemma RelL.symm {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ} (h : RelL I₁ I₂) : RelL I₂ I₁ := by
  rcases h with ⟨c, hc, hEq⟩
  exact ⟨c⁻¹, inv_pos.mpr hc, fun θ ↦ by rw [hEq θ, inv_mul_cancel_left₀ hc.ne']⟩

/-- Transitivity of `RelL`. -/
lemma RelL.trans {I₁ I₂ I₃ : DiscreteInferenceBase.{u, v} Θ}
    (h₁₂ : RelL I₁ I₂) (h₂₃ : RelL I₂ I₃) : RelL I₁ I₃ := by
  rcases h₁₂ with ⟨c₁, hc₁, hEq₁⟩; rcases h₂₃ with ⟨c₂, hc₂, hEq₂⟩
  exact ⟨c₁ * c₂, mul_pos hc₁ hc₂, fun θ ↦ by rw [hEq₁ θ, hEq₂ θ, mul_assoc]⟩

/-- The likelihood principle `RelL` is an equivalence relation on discrete inference bases. -/
theorem equivalence_relL : Equivalence (RelL (Θ := Θ)) :=
  ⟨relL_self, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

end LikelihoodPrinciple

/-! ### Sufficiency, minimal sufficiency, and sufficiency principle (`RelS`) -/

section Sufficiency

variable {Θ : Type v}

/-- A statistic `T : α → β` is sufficient for `model : Θ → PMF α` if there exists
`h : α → ℝ≥0∞` such that `model θ x = (PMF.map T (model θ)) (T x) * h x` for all `θ` and `x`. -/
def IsSufficient {α : Type u} {β : Type w} (model : Θ → PMF α) (T : α → β) : Prop :=
  ∃ h : α → ℝ≥0∞, ∀ θ x, model θ x = (PMF.map T (model θ)) (T x) * h x

/-- Unfolding formula for `Papers.arxiv_2406_05843.IsSufficient`. -/
lemma isSufficient_def {α : Type u} {β : Type w} (model : Θ → PMF α) (T : α → β) :
    IsSufficient model T =
      (∃ h : α → ℝ≥0∞, ∀ θ x, model θ x = (PMF.map T (model θ)) (T x) * h x) := rfl

/-- Characterization of `Papers.arxiv_2406_05843.IsSufficient`. -/
@[simp, grind =]
lemma isSufficient_iff {α : Type u} {β : Type w} {model : Θ → PMF α} {T : α → β} :
    IsSufficient model T ↔
      ∃ h : α → ℝ≥0∞, ∀ θ x, model θ x = (PMF.map T (model θ)) (T x) * h x := Iff.rfl

/-- The identity statistic is sufficient for every model. -/
lemma isSufficient_id {α : Type u} (model : Θ → PMF α) : IsSufficient model (id : α → α) :=
  ⟨fun _ ↦ 1, fun θ x ↦ by simp [PMF.map_id]⟩

/-- Post-composing a sufficient statistic with an equivalence yields a sufficient statistic. -/
lemma IsSufficient.comp_equiv {α : Type u} {β : Type w} {γ : Type w'}
    {model : Θ → PMF α} {T : α → β} (hT : IsSufficient model T) (e : β ≃ γ) :
    IsSufficient model (e ∘ T) := by
  rcases hT with ⟨h, hh⟩
  refine ⟨h, fun θ x ↦ ?_⟩
  rw [pmf_map_of_factor, Function.comp_apply, pmf_map_apply_eq_of_injective _ e.injective]
  exact hh θ x

/-- A statistic `m : α → β` is minimal sufficient for `model : Θ → PMF α` if it is sufficient and
is a function of every sufficient statistic on the union of the supports of `model`. -/
def IsMinimalSufficient {α : Type u} {β : Type w} (model : Θ → PMF α) (m : α → β) : Prop :=
  IsSufficient model m ∧
    ∀ {γ : Type u} (T : α → γ), IsSufficient model T →
      ∀ x y, (∃ θ₁, model θ₁ x ≠ 0) → (∃ θ₂, model θ₂ y ≠ 0) → T x = T y → m x = m y

/-- Unfolding formula for `Papers.arxiv_2406_05843.IsMinimalSufficient`. -/
lemma isMinimalSufficient_def {α : Type u} {β : Type w} (model : Θ → PMF α) (m : α → β) :
    IsMinimalSufficient model m =
      (IsSufficient model m ∧
        ∀ {γ : Type u} (T : α → γ), IsSufficient model T →
          ∀ x y, (∃ θ₁, model θ₁ x ≠ 0) → (∃ θ₂, model θ₂ y ≠ 0) → T x = T y → m x = m y) := rfl

/-- Characterization of `Papers.arxiv_2406_05843.IsMinimalSufficient`. -/
@[simp, grind =]
lemma isMinimalSufficient_iff {α : Type u} {β : Type w} {model : Θ → PMF α} {m : α → β} :
    IsMinimalSufficient model m ↔
      IsSufficient model m ∧
        ∀ {γ : Type u} (T : α → γ), IsSufficient model T →
          ∀ x y, (∃ θ₁, model θ₁ x ≠ 0) → (∃ θ₂, model θ₂ y ≠ 0) → T x = T y → m x = m y :=
  Iff.rfl

/-- Every minimal sufficient statistic is sufficient. -/
lemma IsMinimalSufficient.isSufficient {α : Type u} {β : Type w}
    {model : Θ → PMF α} {m : α → β} (hm : IsMinimalSufficient model m) :
    IsSufficient model m := hm.1

/-- Likelihood-ratio proportionality relation on `α` for a discrete model `model : Θ → PMF α`. -/
def minSuffRel {α : Type u} (model : Θ → PMF α) (x y : α) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ θ, (model θ x).toReal = c * (model θ y).toReal

/-- Equivalence relation (`Setoid`) induced by likelihood-ratio proportionality `minSuffRel`. -/
def minSuffSetoid {α : Type u} (model : Θ → PMF α) : Setoid α where
  r := minSuffRel model
  iseqv :=
    { refl := fun _ ↦ ⟨1, one_pos, fun _ ↦ (one_mul _).symm⟩
      symm := fun ⟨c, hc, h⟩ ↦ ⟨c⁻¹, inv_pos.mpr hc, fun θ ↦ by
        rw [h θ, inv_mul_cancel_left₀ hc.ne']⟩
      trans := fun ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩ ↦ ⟨c₁ * c₂, mul_pos hc₁ hc₂, fun θ ↦ by
        rw [h₁ θ, h₂ θ, mul_assoc]⟩ }

/-- Carrier of the canonical minimal sufficient quotient statistic. -/
def MinSuffQuot {α : Type u} (model : Θ → PMF α) : Type u := Quotient (minSuffSetoid model)

/-- The canonical likelihood-ratio minimal sufficient statistic `α → MinSuffQuot model`. -/
def minSuffQuot {α : Type u} (model : Θ → PMF α) : α → MinSuffQuot model :=
  Quotient.mk (minSuffSetoid model)

/-- Fiber equality characterization of `minSuffQuot`. -/
@[simp, grind =]
lemma minSuffQuot_eq_iff {α : Type u} (model : Θ → PMF α) (x y : α) :
    minSuffQuot model x = minSuffQuot model y ↔ minSuffRel model x y := Quotient.eq

private lemma minSuffRel_ennreal {α : Type u} {model : Θ → PMF α} {x y : α}
    (h : minSuffRel model x y) {θ₀ : Θ} (hθ₀ : model θ₀ x ≠ 0) :
    ∀ θ, model θ y = (model θ₀ y / model θ₀ x) * model θ x := by
  rcases h with ⟨c, hc, hEq⟩
  have hmul : ∀ θ, model θ y = ENNReal.ofReal c⁻¹ * model θ x := fun θ ↦
    ennreal_eq_mul_of_toReal_eq ((model θ).apply_ne_top y) ((model θ).apply_ne_top x)
      (inv_pos.mpr hc).le (by rw [hEq θ, inv_mul_cancel_left₀ hc.ne'])
  have hratio : model θ₀ y / model θ₀ x = ENNReal.ofReal c⁻¹ := by
    rw [hmul θ₀, ENNReal.mul_div_cancel_right hθ₀ ((model θ₀).apply_ne_top x)]
  exact fun θ ↦ by rw [hratio, hmul θ]

private lemma suff_factor_ne_zero_ne_top {α : Type u} {β : Type*} {model : Θ → PMF α}
    {T : α → β} {h : α → ℝ≥0∞} (hh : ∀ θ x, model θ x = (PMF.map T (model θ)) (T x) * h x)
    {x : α} {θ : Θ} (hθ : model θ x ≠ 0) :
    (PMF.map T (model θ)) (T x) ≠ 0 ∧ h x ≠ 0 ∧ h x ≠ ⊤ := by
  have hM : (PMF.map T (model θ)) (T x) ≠ 0 := fun h0 ↦ hθ (by rw [hh θ x, h0, zero_mul])
  have hx0 : h x ≠ 0 := fun h0 ↦ hθ (by rw [hh θ x, h0, mul_zero])
  have hxt : h x ≠ ⊤ := fun htop ↦ by
    have hle : (PMF.map T (model θ)) (T x) * h x ≤ 1 := by
      rw [← hh θ x]; exact (model θ).coe_le_one x
    rw [htop, ENNReal.mul_top hM] at hle
    exact not_le_of_gt ENNReal.one_lt_top hle
  exact ⟨hM, hx0, hxt⟩

/-- The canonical likelihood-ratio quotient statistic `minSuffQuot model` is minimal sufficient. -/
theorem isMinimalSufficient_minSuffQuot {α : Type u} (model : Θ → PMF α) :
    IsMinimalSufficient model (minSuffQuot model) := by
  classical
  refine ⟨?_, ?_⟩
  · let h : α → ℝ≥0∞ := fun x ↦
      if hx : ∃ θ, model θ x ≠ 0 then
        (∑' y : α, if minSuffQuot model x = minSuffQuot model y then
          model hx.choose y / model hx.choose x else 0)⁻¹
      else 0
    refine ⟨h, fun θ x ↦ ?_⟩
    by_cases hx : ∃ θ₀, model θ₀ x ≠ 0
    · set θ₀ := hx.choose; have hθ₀ : model θ₀ x ≠ 0 := hx.choose_spec
      set K : ℝ≥0∞ := ∑' y : α,
        if minSuffQuot model x = minSuffQuot model y then model θ₀ y / model θ₀ x else 0
      have hmap_eq : ∀ φ, PMF.map (minSuffQuot model) (model φ) (minSuffQuot model x) =
          K * model φ x := fun φ ↦ by
        rw [PMF.map_apply]
        calc ∑' a : α, (if minSuffQuot model x = minSuffQuot model a then model φ a else 0)
            = ∑' y : α, (if minSuffQuot model x = minSuffQuot model y then
                model θ₀ y / model θ₀ x else 0) * model φ x := by
              refine tsum_congr fun y ↦ ?_
              by_cases hxy : minSuffQuot model x = minSuffQuot model y
              · simp [hxy, minSuffRel_ennreal ((minSuffQuot_eq_iff model x y).mp hxy) hθ₀ φ]
              · simp [hxy]
          _ = K * model φ x := by rw [ENNReal.tsum_mul_right]
      have hK_ge_one : 1 ≤ K := by
        have hself : model θ₀ x / model θ₀ x = 1 :=
          ENNReal.div_self hθ₀ ((model θ₀).apply_ne_top x)
        have hle := le_tsum (f := fun y ↦
          if minSuffQuot model x = minSuffQuot model y then model θ₀ y / model θ₀ x else 0) x
        simpa [K, hself] using hle
      have hK0 : K ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hK_ge_one)
      have hKt : K ≠ ⊤ := fun htop ↦ by
        have hle : K * model θ₀ x ≤ 1 := by
          rw [← hmap_eq θ₀]; exact (PMF.map (minSuffQuot model) (model θ₀)).coe_le_one _
        rw [htop, ENNReal.top_mul hθ₀] at hle
        exact not_le_of_gt ENNReal.one_lt_top hle
      have hx_eq : h x = K⁻¹ := by simp [h, hx, K, θ₀]
      rw [hx_eq, hmap_eq θ, mul_assoc, mul_comm (model θ x) K⁻¹, ← mul_assoc,
        ENNReal.mul_inv_cancel hK0 hKt, one_mul]
    · push Not at hx; simp [h, hx]
  · intro γ T ⟨hT, hhT⟩ x y ⟨θ₁, h₁⟩ ⟨θ₂, h₂⟩ hTxy
    obtain ⟨_, hx0, hxt⟩ := suff_factor_ne_zero_ne_top hhT h₁
    obtain ⟨_, hy0, hyt⟩ := suff_factor_ne_zero_ne_top hhT h₂
    have hx_pos := ENNReal.toReal_pos hx0 hxt
    have hy_pos := ENNReal.toReal_pos hy0 hyt
    rw [minSuffQuot_eq_iff]
    refine ⟨(hT x).toReal / (hT y).toReal, div_pos hx_pos hy_pos, fun θ ↦ ?_⟩
    rw [hhT θ x, hhT θ y, hTxy, ENNReal.toReal_mul, ENNReal.toReal_mul]
    field_simp [hy_pos.ne']

/-- Subset of canonical minimal sufficient equivalence classes intersecting the model support. -/
def NonNullMinSuffQuot (I : DiscreteInferenceBase.{u, v} Θ) : Type u :=
  {q : MinSuffQuot I.model // ∃ x, minSuffQuot I.model x = q ∧ ∃ θ, I.model θ x ≠ 0}

/-- Canonical minimal sufficient statistic valued strictly in support classes. -/
noncomputable def nonNullMinSuffStat (I : DiscreteInferenceBase.{u, v} Θ) :
    I.Sample → NonNullMinSuffQuot I := fun x ↦ by
  classical
  exact if hx : ∃ θ, I.model θ x ≠ 0 then
    ⟨minSuffQuot I.model x, x, rfl, hx⟩
  else ⟨minSuffQuot I.model I.obs, I.obs, rfl, I.obs_pos⟩

private lemma nonNullMinSuffStat_val_of_pos (I : DiscreteInferenceBase.{u, v} Θ) {x : I.Sample}
    (hx : ∃ θ, I.model θ x ≠ 0) : (nonNullMinSuffStat I x).1 = minSuffQuot I.model x := by
  have h : nonNullMinSuffStat I x = ⟨minSuffQuot I.model x, x, rfl, hx⟩ := by
    unfold nonNullMinSuffStat
    cases Classical.propDecidable (∃ θ, I.model θ x ≠ 0) with
    | isFalse hneg => exact False.elim (hneg hx)
    | isTrue _ => rfl
  rw [h]

/-- `nonNullMinSuffStat I` is minimal sufficient for `I.model`. -/
theorem isMinimalSufficient_nonNullMinSuffStat (I : DiscreteInferenceBase.{u, v} Θ) :
    IsMinimalSufficient I.model (nonNullMinSuffStat I) := by
  classical
  have hm := isMinimalSufficient_minSuffQuot I.model
  rcases hm.isSufficient with ⟨h, hh⟩
  have hiff : ∀ {x y : I.Sample}, (∃ θ, I.model θ x ≠ 0) → (∃ θ, I.model θ y ≠ 0) →
      (nonNullMinSuffStat I x = nonNullMinSuffStat I y ↔
        minSuffQuot I.model x = minSuffQuot I.model y) := fun {x y} hx hy ↦ by
    have hext : (nonNullMinSuffStat I x = nonNullMinSuffStat I y) ↔
        ((nonNullMinSuffStat I x).1 = (nonNullMinSuffStat I y).1) := Subtype.ext_iff
    rw [hext, nonNullMinSuffStat_val_of_pos I hx, nonNullMinSuffStat_val_of_pos I hy]
  refine ⟨⟨fun x ↦ if ∃ θ, I.model θ x ≠ 0 then h x else 0, fun θ x ↦ ?_⟩, ?_⟩
  · by_cases hx : ∃ θ₀, I.model θ₀ x ≠ 0
    · have hmap : PMF.map (nonNullMinSuffStat I) (I.model θ) (nonNullMinSuffStat I x) =
          PMF.map (minSuffQuot I.model) (I.model θ) (minSuffQuot I.model x) := by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun y ↦ ?_
        by_cases hy0 : I.model θ y = 0
        · simp [hy0]
        · rw [hiff hx ⟨θ, hy0⟩]
      dsimp only; split_ifs; rw [hmap, hh θ x]
    · push Not at hx; simp [hx]
  · intro γ T hT x y hx hy hTxy
    exact (hiff hx hy).mpr (hm.2 T hT x y hx hy hTxy)

/-- The sufficiency principle relation $(I_1, I_2) \in S$: the two models have equivalent
minimal sufficient statistics $m_1, m_2$ taking equivalent values at the observed data. -/
def RelS (I₁ I₂ : DiscreteInferenceBase.{u, v} Θ) : Prop :=
  ∃ (β₁ β₂ : Type u) (m₁ : I₁.Sample → β₁) (m₂ : I₂.Sample → β₂) (e : β₁ ≃ β₂),
    IsMinimalSufficient I₁.model m₁ ∧ IsMinimalSufficient I₂.model m₂ ∧
    (∀ θ, PMF.map (e ∘ m₁) (I₁.model θ) = PMF.map m₂ (I₂.model θ)) ∧
    e (m₁ I₁.obs) = m₂ I₂.obs

/-- Unfolding formula for `Papers.arxiv_2406_05843.RelS`. -/
lemma relS_def (I₁ I₂ : DiscreteInferenceBase.{u, v} Θ) :
    RelS I₁ I₂ = (∃ (β₁ β₂ : Type u) (m₁ : I₁.Sample → β₁) (m₂ : I₂.Sample → β₂) (e : β₁ ≃ β₂),
      IsMinimalSufficient I₁.model m₁ ∧ IsMinimalSufficient I₂.model m₂ ∧
      (∀ θ, PMF.map (e ∘ m₁) (I₁.model θ) = PMF.map m₂ (I₂.model θ)) ∧
      e (m₁ I₁.obs) = m₂ I₂.obs) := rfl

/-- Characterization of `Papers.arxiv_2406_05843.RelS`. -/
@[simp, grind =]
lemma relS_iff {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ} :
    RelS I₁ I₂ ↔ ∃ (β₁ β₂ : Type u) (m₁ : I₁.Sample → β₁) (m₂ : I₂.Sample → β₂) (e : β₁ ≃ β₂),
      IsMinimalSufficient I₁.model m₁ ∧ IsMinimalSufficient I₂.model m₂ ∧
      (∀ θ, PMF.map (e ∘ m₁) (I₁.model θ) = PMF.map m₂ (I₂.model θ)) ∧
      e (m₁ I₁.obs) = m₂ I₂.obs := Iff.rfl

/-- Reflexivity of `RelS`. -/
lemma relS_self (I : DiscreteInferenceBase.{u, v} Θ) : RelS I I :=
  ⟨MinSuffQuot I.model, MinSuffQuot I.model, minSuffQuot I.model, minSuffQuot I.model,
    Equiv.refl _, isMinimalSufficient_minSuffQuot I.model, isMinimalSufficient_minSuffQuot I.model,
    fun _ ↦ rfl, rfl⟩

/-- Symmetry of `RelS`. -/
lemma RelS.symm {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ} (h : RelS I₁ I₂) : RelS I₂ I₁ := by
  rcases h with ⟨β₁, β₂, m₁, m₂, e, hm₁, hm₂, hmap, hobs⟩
  refine ⟨β₂, β₁, m₂, m₁, e.symm, hm₂, hm₁, fun θ ↦ ?_, by rw [← hobs, e.symm_apply_apply]⟩
  have hcomp := congr_arg (PMF.map e.symm) (hmap θ)
  rw [← pmf_map_of_factor, ← pmf_map_of_factor] at hcomp
  simpa [Function.comp_def] using hcomp.symm

private noncomputable def minSuffFiberEquiv (I : DiscreteInferenceBase.{u, v} Θ)
    {β : Type u} {m : I.Sample → β} (hm : IsMinimalSufficient I.model m) :
    NonNullMinSuffQuot I ≃ {b : β // ∃ x, (∃ θ, I.model θ x ≠ 0) ∧ m x = b} := by
  classical
  have hm_canon := isMinimalSufficient_minSuffQuot I.model
  have hiff : ∀ {x y : I.Sample}, (∃ θ, I.model θ x ≠ 0) → (∃ θ, I.model θ y ≠ 0) →
      (minSuffQuot I.model x = minSuffQuot I.model y ↔ m x = m y) := fun hx hy ↦
    ⟨fun h ↦ hm.2 (minSuffQuot I.model) hm_canon.isSufficient _ _ hx hy h,
      fun h ↦ hm_canon.2 m hm.isSufficient _ _ hx hy h⟩
  refine
    { toFun := fun q ↦ ⟨m q.2.choose, q.2.choose, q.2.choose_spec.2, rfl⟩
      invFun := fun b ↦ nonNullMinSuffStat I b.2.choose
      left_inv := fun q ↦ Subtype.ext ?_
      right_inv := fun b ↦ Subtype.ext ?_ }
  · set x₁ := q.2.choose; have hx₁ := q.2.choose_spec
    have hb : ∃ x, (∃ θ, I.model θ x ≠ 0) ∧ m x = m x₁ := ⟨x₁, hx₁.2, rfl⟩
    rw [nonNullMinSuffStat_val_of_pos I hb.choose_spec.1, ← hx₁.1]
    exact (hiff hb.choose_spec.1 hx₁.2).mpr hb.choose_spec.2
  · set x₁ := b.2.choose; have hx₁ := b.2.choose_spec
    set q := nonNullMinSuffStat I x₁
    exact ((hiff q.2.choose_spec.2 hx₁.1).mp
      (q.2.choose_spec.1.trans (nonNullMinSuffStat_val_of_pos I hx₁.1))).trans hx₁.2

private lemma minSuffFiberEquiv_apply_stat (I : DiscreteInferenceBase.{u, v} Θ)
    {β : Type u} {m : I.Sample → β} (hm : IsMinimalSufficient I.model m)
    {x : I.Sample} (hx : ∃ θ, I.model θ x ≠ 0) :
    (minSuffFiberEquiv I hm (nonNullMinSuffStat I x)).1 = m x := by
  classical
  set q := nonNullMinSuffStat I x
  exact hm.2 (minSuffQuot I.model) (isMinimalSufficient_minSuffQuot I.model).isSufficient _ x
    q.2.choose_spec.2 hx (q.2.choose_spec.1.trans (nonNullMinSuffStat_val_of_pos I hx))

private lemma relS_canonical_equiv {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ} (h : RelS I₁ I₂) :
    ∃ e : NonNullMinSuffQuot I₁ ≃ NonNullMinSuffQuot I₂,
      (∀ θ, PMF.map (e ∘ nonNullMinSuffStat I₁) (I₁.model θ) =
        PMF.map (nonNullMinSuffStat I₂) (I₂.model θ)) ∧
      e (nonNullMinSuffStat I₁ I₁.obs) = nonNullMinSuffStat I₂ I₂.obs := by
  rcases h with ⟨β₁, β₂, m₁, m₂, e, hm₁, hm₂, hmap, hobs⟩
  let S₁ := {b : β₁ // ∃ x, (∃ θ, I₁.model θ x ≠ 0) ∧ m₁ x = b}
  let S₂ := {b : β₂ // ∃ y, (∃ θ, I₂.model θ y ≠ 0) ∧ m₂ y = b}
  have he_mem : ∀ b : β₁, (∃ x, (∃ θ, I₁.model θ x ≠ 0) ∧ m₁ x = b) ↔
      (∃ y, (∃ θ, I₂.model θ y ≠ 0) ∧ m₂ y = e b) := by
    intro b
    have hsupp : ∀ θ, ((PMF.map m₁ (I₁.model θ)) b ≠ 0 ↔
        (PMF.map m₂ (I₂.model θ)) (e b) ≠ 0) := fun θ ↦ by
      have heq := congr_arg (fun r : PMF β₂ ↦ r (e b)) (hmap θ)
      rw [pmf_map_of_factor, pmf_map_apply_eq_of_injective _ e.injective] at heq
      rw [heq]
    constructor
    · rintro ⟨x, ⟨θ, hθ⟩, rfl⟩
      have h1 : (PMF.map m₁ (I₁.model θ)) (m₁ x) ≠ 0 := (PMF.mem_support_iff _ _).mp
        ((PMF.mem_support_map_iff _ _ _).mpr ⟨x, (I₁.model θ).mem_support_iff x |>.mpr hθ, rfl⟩)
      obtain ⟨y, hy, hy_eq⟩ := (PMF.mem_support_map_iff _ _ _).mp
        ((PMF.mem_support_iff _ _).mpr ((hsupp θ).mp h1))
      exact ⟨y, ⟨θ, ((I₂.model θ).mem_support_iff y).mp hy⟩, hy_eq⟩
    · rintro ⟨y, ⟨θ, hθ⟩, hy_eq⟩
      have h2 : (PMF.map m₂ (I₂.model θ)) (e b) ≠ 0 := (PMF.mem_support_iff _ _).mp
        ((PMF.mem_support_map_iff _ _ _).mpr ⟨y, (I₂.model θ).mem_support_iff y |>.mpr hθ, hy_eq⟩)
      obtain ⟨x, hx, hx_eq⟩ := (PMF.mem_support_map_iff _ _ _).mp
        ((PMF.mem_support_iff _ _).mpr ((hsupp θ).mpr h2))
      exact ⟨x, ⟨θ, ((I₁.model θ).mem_support_iff x).mp hx⟩, hx_eq⟩
  let eS : S₁ ≃ S₂ :=
    { toFun := fun b ↦ ⟨e b.1, (he_mem b.1).mp b.2⟩
      invFun := fun b ↦ ⟨e.symm b.1, (he_mem (e.symm b.1)).mpr (by simpa using b.2)⟩
      left_inv := fun b ↦ Subtype.ext (e.symm_apply_apply b.1)
      right_inv := fun b ↦ Subtype.ext (e.apply_symm_apply b.1) }
  let φ₁ := minSuffFiberEquiv I₁ hm₁
  let φ₂ := minSuffFiberEquiv I₂ hm₂
  let ψ : NonNullMinSuffQuot I₁ ≃ NonNullMinSuffQuot I₂ := (φ₁.trans eS).trans φ₂.symm
  refine ⟨ψ, fun θ ↦ ?_, ?_⟩
  · apply pmf_map_injective_of_injective (Subtype.val_injective.comp φ₂.injective)
    rw [← pmf_map_of_factor, ← pmf_map_of_factor]
    have hLHS : PMF.map ((Subtype.val ∘ φ₂) ∘ ψ ∘ nonNullMinSuffStat I₁) (I₁.model θ) =
        PMF.map (e ∘ m₁) (I₁.model θ) := by
      apply pmf_map_congr_support; intro x hx
      dsimp only [Function.comp_def, ψ, Equiv.trans_apply]
      rw [φ₂.apply_symm_apply]
      change e (minSuffFiberEquiv I₁ hm₁ (nonNullMinSuffStat I₁ x)).1 = e (m₁ x)
      rw [minSuffFiberEquiv_apply_stat I₁ hm₁ ⟨θ, ((I₁.model θ).mem_support_iff x).mp hx⟩]
    have hRHS : PMF.map ((Subtype.val ∘ φ₂) ∘ nonNullMinSuffStat I₂) (I₂.model θ) =
        PMF.map m₂ (I₂.model θ) := by
      apply pmf_map_congr_support; intro y hy
      change (minSuffFiberEquiv I₂ hm₂ (nonNullMinSuffStat I₂ y)).1 = m₂ y
      exact minSuffFiberEquiv_apply_stat I₂ hm₂ ⟨θ, ((I₂.model θ).mem_support_iff y).mp hy⟩
    rw [hLHS, hRHS, hmap θ]
  · apply φ₂.injective; apply Subtype.ext
    dsimp only [ψ, Equiv.trans_apply]
    rw [φ₂.apply_symm_apply]
    change e (minSuffFiberEquiv I₁ hm₁ (nonNullMinSuffStat I₁ I₁.obs)).1 =
      (minSuffFiberEquiv I₂ hm₂ (nonNullMinSuffStat I₂ I₂.obs)).1
    rw [minSuffFiberEquiv_apply_stat I₁ hm₁ I₁.obs_pos,
      minSuffFiberEquiv_apply_stat I₂ hm₂ I₂.obs_pos, hobs]

/-- Transitivity of `RelS`. -/
lemma RelS.trans {I₁ I₂ I₃ : DiscreteInferenceBase.{u, v} Θ}
    (h₁₂ : RelS I₁ I₂) (h₂₃ : RelS I₂ I₃) : RelS I₁ I₃ := by
  obtain ⟨e₁₂, hmap₁₂, hobs₁₂⟩ := relS_canonical_equiv h₁₂
  obtain ⟨e₂₃, hmap₂₃, hobs₂₃⟩ := relS_canonical_equiv h₂₃
  refine ⟨NonNullMinSuffQuot I₁, NonNullMinSuffQuot I₃, nonNullMinSuffStat I₁,
    nonNullMinSuffStat I₃, e₁₂.trans e₂₃,
    isMinimalSufficient_nonNullMinSuffStat I₁, isMinimalSufficient_nonNullMinSuffStat I₃,
    fun θ ↦ ?_, by simp [hobs₁₂, hobs₂₃]⟩
  change PMF.map (e₂₃ ∘ e₁₂ ∘ nonNullMinSuffStat I₁) (I₁.model θ) = _
  rw [pmf_map_of_factor, hmap₁₂ θ, ← pmf_map_of_factor, hmap₂₃ θ]

/-- The sufficiency principle `RelS` is an equivalence relation on discrete inference bases. -/
theorem equivalence_relS : Equivalence (RelS (Θ := Θ)) :=
  ⟨relS_self, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The sufficiency principle `RelS` implies the likelihood principle `RelL`. -/
theorem relL_of_relS {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ} (h : RelS I₁ I₂) :
    RelL I₁ I₂ := by
  rcases h with ⟨β₁, β₂, m₁, m₂, e, hm₁, hm₂, hmap, hobs⟩
  rcases hm₁.isSufficient with ⟨h₁, hh₁⟩; rcases hm₂.isSufficient with ⟨h₂, hh₂⟩
  have hM : ∀ θ, PMF.map m₁ (I₁.model θ) (m₁ I₁.obs) = PMF.map m₂ (I₂.model θ) (m₂ I₂.obs) :=
    fun θ ↦ by
      have heq := congr_arg (fun r : PMF β₂ ↦ r (m₂ I₂.obs)) (hmap θ)
      nth_rw 1 [← hobs] at heq
      rwa [pmf_map_of_factor, pmf_map_apply_eq_of_injective _ e.injective] at heq
  obtain ⟨θ₁, hθ₁⟩ := I₁.obs_pos; obtain ⟨θ₂, hθ₂⟩ := I₂.obs_pos
  obtain ⟨_, h₁_ne, h₁_top⟩ := suff_factor_ne_zero_ne_top hh₁ hθ₁
  obtain ⟨_, h₂_ne, h₂_top⟩ := suff_factor_ne_zero_ne_top hh₂ hθ₂
  have h₁_pos := ENNReal.toReal_pos h₁_ne h₁_top; have h₂_pos := ENNReal.toReal_pos h₂_ne h₂_top
  refine ⟨(h₁ I₁.obs).toReal / (h₂ I₂.obs).toReal, div_pos h₁_pos h₂_pos, fun θ ↦ ?_⟩
  rw [hh₁ θ I₁.obs, hh₂ θ I₂.obs, hM θ, ENNReal.toReal_mul, ENNReal.toReal_mul]
  field_simp [h₂_pos.ne']

end Sufficiency

/-! ### Ancillarity, conditioning, and conditionality principle (`RelC`) -/

section Conditionality

variable {Θ : Type v}

/-- A statistic `a : α → γ` is ancillary for `model : Θ → PMF α` if the marginal `PMF` of `a`
is independent of `θ : Θ`. -/
def IsAncillary {α : Type u} {γ : Type w} (model : Θ → PMF α) (a : α → γ) : Prop :=
  ∀ θ₁ θ₂, PMF.map a (model θ₁) = PMF.map a (model θ₂)

/-- Unfolding formula for `Papers.arxiv_2406_05843.IsAncillary`. -/
lemma isAncillary_def {α : Type u} {γ : Type w} (model : Θ → PMF α) (a : α → γ) :
    IsAncillary model a = (∀ θ₁ θ₂, PMF.map a (model θ₁) = PMF.map a (model θ₂)) := rfl

/-- Characterization of `Papers.arxiv_2406_05843.IsAncillary`. -/
@[simp, grind =]
lemma isAncillary_iff {α : Type u} {γ : Type w} {model : Θ → PMF α} {a : α → γ} :
    IsAncillary model a ↔ ∀ θ₁ θ₂, PMF.map a (model θ₁) = PMF.map a (model θ₂) := Iff.rfl

/-- Every constant statistic is ancillary. -/
lemma isAncillary_const {α : Type u} {γ : Type w} (model : Θ → PMF α) (c : γ) :
    IsAncillary model (fun _ ↦ c) := fun θ₁ θ₂ ↦ by
  change PMF.map (Function.const α c) (model θ₁) = PMF.map (Function.const α c) (model θ₂)
  rw [PMF.map_const, PMF.map_const]

/-- Any function of an ancillary statistic is ancillary. -/
lemma IsAncillary.comp {α : Type u} {γ : Type w} {δ : Type w'}
    {model : Θ → PMF α} {a : α → γ} (ha : IsAncillary model a) (f : γ → δ) :
    IsAncillary model (f ∘ a) := fun θ₁ θ₂ ↦ by rw [pmf_map_of_factor, pmf_map_of_factor, ha θ₁ θ₂]

/-- Conditional `PMF` family obtained by conditioning `model : Θ → PMF α` on the fiber
`{x : α // a x = a x₀}`, defaulting to `PMF.pure ⟨x₀, rfl⟩` when the fiber has mass `0`. -/
noncomputable def condFiberModel {α : Type u} {γ : Type w} (model : Θ → PMF α)
    (a : α → γ) (x₀ : α) (θ : Θ) : PMF {x : α // a x = a x₀} := by
  classical
  exact if h : ∑' x : {x : α // a x = a x₀}, model θ x.1 ≠ 0 then
    PMF.normalize (fun x : {x : α // a x = a x₀} ↦ model θ x.1) h (by
      have hle : (∑' x : {x : α // a x = a x₀}, model θ x.1) ≤ 1 := by
        rw [← (model θ).tsum_coe]
        exact tsum_comp_le_tsum_of_injective Subtype.val_injective (model θ)
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle)
  else PMF.pure ⟨x₀, rfl⟩

/-- Evaluation of `condFiberModel` when the fiber `{x // a x = a x₀}` has nonzero mass. -/
lemma condFiberModel_apply_of_ne_zero {α : Type u} {γ : Type w} (model : Θ → PMF α)
    (a : α → γ) (x₀ : α) (θ : Θ) (hθ : ∑' x : {x : α // a x = a x₀}, model θ x.1 ≠ 0)
    (x : {x : α // a x = a x₀}) :
    condFiberModel model a x₀ θ x = model θ x.1 * (PMF.map a (model θ) (a x₀))⁻¹ := by
  have hsum : (∑' y : {y : α // a y = a x₀}, model θ y.1) = PMF.map a (model θ) (a x₀) :=
    (pmf_map_apply_eq_tsum_subtype (model θ) a (a x₀)).symm
  dsimp only [condFiberModel]
  split_ifs
  rw [PMF.normalize_apply, hsum]

/-- When `a` is ancillary and `model θ₀ x₀ ≠ 0`, `condFiberModel` rescales `model θ` by the
constant positive factor `(PMF.map a (model θ₀) (a x₀))⁻¹`. -/
lemma condFiberModel_apply_of_ancillary {α : Type u} {γ : Type w} {model : Θ → PMF α}
    {a : α → γ} (ha : IsAncillary model a) {x₀ : α} {θ₀ : Θ} (hθ₀ : model θ₀ x₀ ≠ 0)
    (θ : Θ) (x : {x : α // a x = a x₀}) :
    condFiberModel model a x₀ θ x = model θ x.1 * (PMF.map a (model θ₀) (a x₀))⁻¹ := by
  have hanc : PMF.map a (model θ) (a x₀) = PMF.map a (model θ₀) (a x₀) := by rw [ha θ θ₀]
  have hpos : PMF.map a (model θ₀) (a x₀) ≠ 0 := by
    rw [← PMF.mem_support_iff, PMF.mem_support_map_iff]
    exact ⟨x₀, ((model θ₀).mem_support_iff x₀).mpr hθ₀, rfl⟩
  have hsum : ∑' y : {y : α // a y = a x₀}, model θ y.1 ≠ 0 := by
    rw [← pmf_map_apply_eq_tsum_subtype, hanc]; exact hpos
  rw [condFiberModel_apply_of_ne_zero model a x₀ θ hsum x, hanc]

/-- The discrete inference base obtained by conditioning `I` on the event `a x = a I.obs`. -/
noncomputable def condBase {γ : Type w} (I : DiscreteInferenceBase.{u, v} Θ)
    (a : I.Sample → γ) : DiscreteInferenceBase.{u, v} Θ where
  Sample := {x : I.Sample // a x = a I.obs}
  model := condFiberModel I.model a I.obs
  obs := ⟨I.obs, rfl⟩
  obs_pos := by
    classical
    obtain ⟨θ₀, hθ₀⟩ := I.obs_pos
    have hsum : ∑' x : {x : I.Sample // a x = a I.obs}, I.model θ₀ x.1 ≠ 0 := by
      rw [← pmf_map_apply_eq_tsum_subtype, ← PMF.mem_support_iff, PMF.mem_support_map_iff]
      exact ⟨I.obs, ((I.model θ₀).mem_support_iff I.obs).mpr hθ₀, rfl⟩
    refine ⟨θ₀, ?_⟩
    rw [condFiberModel_apply_of_ne_zero I.model a I.obs θ₀ hsum ⟨I.obs, rfl⟩]
    exact mul_ne_zero hθ₀
      (ENNReal.inv_ne_zero.mpr ((PMF.map a (I.model θ₀)).apply_ne_top (a I.obs)))

/-- Isomorphism of discrete inference bases via a bijection of sample spaces preserving all
parameterized distributions and the observed outcome. -/
def IsModelIso (I₁ I₂ : DiscreteInferenceBase.{u, v} Θ) : Prop :=
  ∃ e : I₁.Sample ≃ I₂.Sample, (∀ θ, PMF.map e (I₁.model θ) = I₂.model θ) ∧ e I₁.obs = I₂.obs

/-- Unfolding formula for `Papers.arxiv_2406_05843.IsModelIso`. -/
lemma isModelIso_def (I₁ I₂ : DiscreteInferenceBase.{u, v} Θ) :
    IsModelIso I₁ I₂ =
      (∃ e : I₁.Sample ≃ I₂.Sample,
        (∀ θ, PMF.map e (I₁.model θ) = I₂.model θ) ∧ e I₁.obs = I₂.obs) := rfl

/-- Characterization of `Papers.arxiv_2406_05843.IsModelIso`. -/
@[simp, grind =]
lemma isModelIso_iff {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ} :
    IsModelIso I₁ I₂ ↔
      ∃ e : I₁.Sample ≃ I₂.Sample,
        (∀ θ, PMF.map e (I₁.model θ) = I₂.model θ) ∧ e I₁.obs = I₂.obs := Iff.rfl

/-- `IsModelIso` is an equivalence relation on discrete inference bases. -/
theorem equivalence_isModelIso : Equivalence (IsModelIso (Θ := Θ)) := by
  refine ⟨fun I ↦ ⟨Equiv.refl _, fun θ ↦ PMF.map_id (I.model θ), rfl⟩, ?_, ?_⟩
  · rintro I₁ I₂ ⟨e, hmap, hobs⟩
    refine ⟨e.symm, fun θ ↦ ?_, by rw [← hobs, e.symm_apply_apply]⟩
    rw [← hmap θ, ← pmf_map_of_factor, Equiv.symm_comp_self, PMF.map_id]
  · rintro I₁ I₂ I₃ ⟨e₁₂, hmap₁₂, hobs₁₂⟩ ⟨e₂₃, hmap₂₃, hobs₂₃⟩
    refine ⟨e₁₂.trans e₂₃, fun θ ↦ ?_, by simp [hobs₁₂, hobs₂₃]⟩
    change PMF.map (e₂₃ ∘ e₁₂) (I₁.model θ) = I₃.model θ
    rw [pmf_map_of_factor, hmap₁₂ θ, hmap₂₃ θ]

/-- Model isomorphism implies the likelihood principle `RelL`. -/
lemma relL_of_isModelIso {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ} (h : IsModelIso I₁ I₂) :
    RelL I₁ I₂ := by
  rcases h with ⟨e, hmap, hobs⟩
  refine ⟨1, one_pos, fun θ ↦ ?_⟩
  rw [one_mul, ← hmap θ, ← hobs, pmf_map_apply_eq_of_injective _ e.injective]

/-- Directed conditionality relation: `I₂` is obtained from `I₁` by conditioning on an
ancillary statistic `a : I₁.Sample → γ`. -/
def RelCDir (I₁ I₂ : DiscreteInferenceBase.{u, v} Θ) : Prop :=
  ∃ (γ : Type u) (a : I₁.Sample → γ), IsAncillary I₁.model a ∧ IsModelIso (condBase I₁ a) I₂

/-- The conditionality principle relation `(I₁, I₂) ∈ C` (symmetric closure of `RelCDir`). -/
def RelC (I₁ I₂ : DiscreteInferenceBase.{u, v} Θ) : Prop :=
  RelCDir I₁ I₂ ∨ RelCDir I₂ I₁

/-- Unfolding formula for `Papers.arxiv_2406_05843.RelCDir`. -/
lemma relCDir_def (I₁ I₂ : DiscreteInferenceBase.{u, v} Θ) :
    RelCDir I₁ I₂ =
      (∃ (γ : Type u) (a : I₁.Sample → γ),
        IsAncillary I₁.model a ∧ IsModelIso (condBase I₁ a) I₂) := rfl

/-- Unfolding formula for `Papers.arxiv_2406_05843.RelC`. -/
lemma relC_def (I₁ I₂ : DiscreteInferenceBase.{u, v} Θ) :
    RelC I₁ I₂ = (RelCDir I₁ I₂ ∨ RelCDir I₂ I₁) := rfl

/-- Reflexivity of `RelCDir`. -/
lemma relCDir_self (I : DiscreteInferenceBase.{u, v} Θ) : RelCDir I I := by
  let a : I.Sample → ULift.{u} Unit := fun _ ↦ ULift.up ()
  refine ⟨ULift.{u} Unit, a, isAncillary_const I.model _, ?_⟩
  let e : (condBase I a).Sample ≃ I.Sample :=
    { toFun := fun x ↦ x.1, invFun := fun x ↦ ⟨x, rfl⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine ⟨e, fun θ ↦ ?_, rfl⟩
  apply PMF.ext; intro x; obtain ⟨θ₀, hθ₀⟩ := I.obs_pos
  have hconst : PMF.map a (I.model θ₀) (a I.obs) = 1 := by
    change PMF.map (Function.const I.Sample (ULift.up.{u} ())) (I.model θ₀) (ULift.up ()) = 1
    rw [PMF.map_const, PMF.pure_apply_self]
  rw [← e.apply_symm_apply x, pmf_map_apply_eq_of_injective _ e.injective]
  change condFiberModel I.model a I.obs θ ⟨x, rfl⟩ = I.model θ x
  rw [condFiberModel_apply_of_ancillary (isAncillary_const I.model _) hθ₀ θ ⟨x, rfl⟩,
    hconst, inv_one, mul_one]

/-- Reflexivity of `RelC`. -/
lemma relC_self (I : DiscreteInferenceBase.{u, v} Θ) : RelC I I := Or.inl (relCDir_self I)

/-- Symmetry of `RelC`. -/
lemma RelC.symm {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ} (h : RelC I₁ I₂) : RelC I₂ I₁ := Or.symm h

private lemma relL_of_relCDir {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ} (h : RelCDir I₁ I₂) :
    RelL I₁ I₂ := by
  rcases h with ⟨γ, a, ha, e, hmap, hobs⟩
  obtain ⟨θ₀, hθ₀⟩ := I₁.obs_pos
  set p₀ := PMF.map a (I₁.model θ₀) (a I₁.obs)
  have hp₀_ne : p₀ ≠ 0 := (PMF.mem_support_iff _ _).mp
    ((PMF.mem_support_map_iff _ _ _).mpr
      ⟨I₁.obs, ((I₁.model θ₀).mem_support_iff I₁.obs).mpr hθ₀, rfl⟩)
  have hp₀_pos := ENNReal.toReal_pos hp₀_ne ((PMF.map a (I₁.model θ₀)).apply_ne_top (a I₁.obs))
  refine ⟨p₀.toReal, hp₀_pos, fun θ ↦ ?_⟩
  have hI₂ : I₂.model θ I₂.obs = (condBase I₁ a).model θ (condBase I₁ a).obs := by
    rw [← hobs, ← hmap θ, pmf_map_apply_eq_of_injective _ e.injective]
  have hcond : (condBase I₁ a).model θ (condBase I₁ a).obs = I₁.model θ I₁.obs * p₀⁻¹ :=
    condFiberModel_apply_of_ancillary ha hθ₀ θ ⟨I₁.obs, rfl⟩
  rw [hI₂, hcond, ENNReal.toReal_mul, ENNReal.toReal_inv]; field_simp [hp₀_pos.ne']

/-- The conditionality principle `RelC` implies the likelihood principle `RelL`. -/
theorem relL_of_relC {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ} (h : RelC I₁ I₂) : RelL I₁ I₂ :=
  h.elim relL_of_relCDir fun h' ↦ (relL_of_relCDir h').symm

end Conditionality

/-! ### Non-transitivity of `C` and `S ∪ C`, Birnbaum (1962), and Evans–Fraser–Monette (1986) -/

section BirnbaumAndEFM

/-- First ancillary statistic on `basuTwoAncillaryBase`: indicator of `{0, 1}`. -/
def basuAncFst (i : Fin 5) : Bool := decide (i = 0 ∨ i = 1)

/-- Second ancillary statistic on `basuTwoAncillaryBase`: indicator of `{0, 2, 3}`. -/
def basuAncSnd (i : Fin 5) : Bool := decide (i = 0 ∨ i = 2 ∨ i = 3)

private lemma pmf_map_bool_fin_sum {n : ℕ} (p : PMF (Fin n)) (f : Fin n → Bool) (b : Bool) :
    PMF.map f p b = ∑ i : Fin n, if b = f i then p i else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  congr!

private lemma isAncillary_fin_bool {n : ℕ} (model : Bool → PMF (Fin n)) (f : Fin n → Bool)
    (h : ∀ b, (∑ i : Fin n, if b = f i then (model true i).toReal else 0) =
      ∑ i : Fin n, if b = f i then (model false i).toReal else 0) :
    IsAncillary model f := by
  intro θ₁ θ₂; apply PMF.ext; intro b
  rw [pmf_map_bool_fin_sum, pmf_map_bool_fin_sum]
  have hto : ∀ θ, (∑ i : Fin n, if b = f i then model θ i else 0).toReal =
      ∑ i : Fin n, if b = f i then (model θ i).toReal else 0 := fun θ ↦ by
    rw [ENNReal.toReal_sum (fun i _ ↦ by split_ifs <;> simp [(model θ).apply_ne_top i])]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have heq : (∑ i : Fin n, if b = f i then model θ₁ i else 0).toReal =
      (∑ i : Fin n, if b = f i then model θ₂ i else 0).toReal := by
    rw [hto, hto]; cases θ₁ <;> cases θ₂ <;> [rfl; exact (h b).symm; exact h b; rfl]
  exact (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.sum_ne_top.mpr fun i _ ↦ by split_ifs <;> simp [(model θ₁).apply_ne_top i])
    (ENNReal.sum_ne_top.mpr fun i _ ↦ by split_ifs <;> simp [(model θ₂).apply_ne_top i])).mp heq

/-- `basuAncFst` is ancillary for `basuModel`. -/
lemma isAncillary_basuAncFst : IsAncillary basuModel basuAncFst :=
  isAncillary_fin_bool basuModel basuAncFst fun b ↦ by
    cases b <;> norm_num [Fin.sum_univ_five, basuModel, basuWeights, basuAncFst]

/-- `basuAncSnd` is ancillary for `basuModel`. -/
lemma isAncillary_basuAncSnd : IsAncillary basuModel basuAncSnd :=
  isAncillary_fin_bool basuModel basuAncSnd fun b ↦ by
    cases b <;> norm_num [Fin.sum_univ_five, basuModel, basuWeights, basuAncSnd]

/-- Integer weights for the conditioned 2-point experiment `basuCondFst`. -/
def basuLeftWeights (θ : Bool) : Fin 2 → ℕ := if θ then ![3, 3] else ![2, 4]

/-- Weight sum identity for `basuLeftWeights`. -/
lemma basuLeftWeights_sum (θ : Bool) : ∑ i : Fin 2, basuLeftWeights θ i = 6 := by
  cases θ <;> decide

/-- Conditioned 2-point `PMF (Fin 2)` family obtained from `basuModel`. -/
noncomputable def basuLeftModel (θ : Bool) : PMF (Fin 2) :=
  finPMF (basuLeftWeights θ) 6 (by decide) (basuLeftWeights_sum θ)

/-- Integer weights for the conditioned 3-point experiment `basuCondSnd`. -/
def basuRightWeights (θ : Bool) : Fin 3 → ℕ := if θ then ![3, 1, 2] else ![2, 3, 1]

/-- Weight sum identity for `basuRightWeights`. -/
lemma basuRightWeights_sum (θ : Bool) : ∑ i : Fin 3, basuRightWeights θ i = 6 := by
  cases θ <;> decide

/-- Conditioned 3-point `PMF (Fin 3)` family obtained from `basuModel`. -/
noncomputable def basuRightModel (θ : Bool) : PMF (Fin 3) :=
  finPMF (basuRightWeights θ) 6 (by decide) (basuRightWeights_sum θ)

/-- Conditioned 2-point experiment equivalent to conditioning `basuTwoAncillaryBase` on
`basuAncFst`. -/
noncomputable def basuCondFst : DiscreteInferenceBase.{0, 0} Bool where
  Sample := Fin 2
  model := basuLeftModel
  obs := 0
  obs_pos := by refine ⟨false, ?_⟩; simp [basuLeftModel, basuLeftWeights]

/-- Conditioned 3-point experiment equivalent to conditioning `basuTwoAncillaryBase` on
`basuAncSnd`. -/
noncomputable def basuCondSnd : DiscreteInferenceBase.{0, 0} Bool where
  Sample := Fin 3
  model := basuRightModel
  obs := 0
  obs_pos := by refine ⟨false, ?_⟩; simp [basuRightModel, basuRightWeights]

private lemma relC_basuCondFst_basu : RelC basuCondFst basuTwoAncillaryBase := by
  dsimp only [RelC, RelCDir, basuCondFst, basuTwoAncillaryBase, condBase]
  refine Or.inr ⟨Bool, basuAncFst, isAncillary_basuAncFst, ?_⟩
  let e : {x : Fin 5 // basuAncFst x = basuAncFst 0} ≃ Fin 2 :=
    { toFun := fun x ↦ if x.1 = 0 then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨0, rfl⟩ else ⟨1, rfl⟩
      left_inv := fun ⟨i, hi⟩ ↦ by
        fin_cases i <;> first | rfl | exact False.elim (by revert hi; decide)
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  refine ⟨e, fun θ ↦ ?_, rfl⟩
  apply PMF.ext; intro i
  nth_rw 1 [← e.apply_symm_apply i]
  rw [pmf_map_apply_eq_of_injective _ e.injective]
  have h0 : basuModel false 0 ≠ 0 := by simp [basuModel, basuWeights]
  change condFiberModel basuModel basuAncFst 0 θ (e.symm i) = basuLeftModel θ i
  rw [condFiberModel_apply_of_ancillary isAncillary_basuAncFst h0 θ (e.symm i),
    pmf_map_bool_fin_sum]
  have hhalf : (∑ k : Fin 5, if basuAncFst 0 = basuAncFst k then basuModel false k else 0) =
      (1 : ℝ≥0∞) / 2 := by
    have hne : ∀ k : Fin 5, (if basuAncFst 0 = basuAncFst k then basuModel false k else 0) ≠ ⊤ :=
      fun k ↦ by split_ifs <;> [exact (basuModel false).apply_ne_top k; exact ENNReal.zero_ne_top]
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.sum_ne_top.mpr fun k _ ↦ hne k) (by simp)).mp
    rw [ENNReal.toReal_sum fun k _ ↦ hne k]
    norm_num [Fin.sum_univ_five, basuModel, basuWeights, basuAncFst]
  rw [hhalf, ENNReal.inv_div (by norm_num) (by norm_num)]
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top ((basuModel θ).apply_ne_top _) (by norm_num))
    ((basuLeftModel θ).apply_ne_top i)).mp
  fin_cases i <;> cases θ <;>
    norm_num [e, basuModel, basuWeights, basuLeftModel, basuLeftWeights]

private lemma relC_basu_basuCondSnd : RelC basuTwoAncillaryBase basuCondSnd := by
  dsimp only [RelC, RelCDir, basuCondSnd, basuTwoAncillaryBase, condBase]
  refine Or.inl ⟨Bool, basuAncSnd, isAncillary_basuAncSnd, ?_⟩
  let e : {x : Fin 5 // basuAncSnd x = basuAncSnd 0} ≃ Fin 3 :=
    { toFun := fun x ↦ if x.1 = 0 then 0 else if x.1 = 2 then 1 else 2
      invFun := fun i ↦ if i = 0 then ⟨0, rfl⟩ else if i = 1 then ⟨2, rfl⟩ else ⟨3, rfl⟩
      left_inv := fun ⟨i, hi⟩ ↦ by
        fin_cases i <;> first | rfl | exact False.elim (by revert hi; decide)
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  refine ⟨e, fun θ ↦ ?_, rfl⟩
  apply PMF.ext; intro i
  nth_rw 1 [← e.apply_symm_apply i]
  rw [pmf_map_apply_eq_of_injective _ e.injective]
  have h0 : basuModel false 0 ≠ 0 := by simp [basuModel, basuWeights]
  change condFiberModel basuModel basuAncSnd 0 θ (e.symm i) = basuRightModel θ i
  rw [condFiberModel_apply_of_ancillary isAncillary_basuAncSnd h0 θ (e.symm i),
    pmf_map_bool_fin_sum]
  have hhalf : (∑ k : Fin 5, if basuAncSnd 0 = basuAncSnd k then basuModel false k else 0) =
      (1 : ℝ≥0∞) / 2 := by
    have hne : ∀ k : Fin 5, (if basuAncSnd 0 = basuAncSnd k then basuModel false k else 0) ≠ ⊤ :=
      fun k ↦ by split_ifs <;> [exact (basuModel false).apply_ne_top k; exact ENNReal.zero_ne_top]
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.sum_ne_top.mpr fun k _ ↦ hne k) (by simp)).mp
    rw [ENNReal.toReal_sum fun k _ ↦ hne k]
    norm_num [Fin.sum_univ_five, basuModel, basuWeights, basuAncSnd]
  rw [hhalf, ENNReal.inv_div (by norm_num) (by norm_num)]
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top ((basuModel θ).apply_ne_top _) (by norm_num))
    ((basuRightModel θ).apply_ne_top i)).mp
  fin_cases i <;> cases θ <;>
    norm_num [e, basuModel, basuWeights, basuRightModel, basuRightWeights]

private lemma not_relC_fin2_fin3_dir1 {γ : Type} (a : Fin 2 → γ)
    (e : {x : Fin 2 // a x = a 0} ≃ Fin 3) : False := by
  classical
  have h1 : Fintype.card {x : Fin 2 // a x = a 0} = Fintype.card (Fin 3) := Fintype.card_congr e
  have h2 : Fintype.card {x : Fin 2 // a x = a 0} ≤ Fintype.card (Fin 2) :=
    Fintype.card_subtype_le _
  simp at h1 h2; omega

private lemma not_relC_fin2_fin3_dir2 {γ : Type} (b : Fin 3 → γ)
    (hb : IsAncillary basuRightModel b) (e : {y : Fin 3 // b y = b 0} ≃ Fin 2) : False := by
  classical
  have hcard : Fintype.card {y : Fin 3 // b y = b 0} = 2 := by simpa using Fintype.card_congr e
  have hCompl : Fintype.card {y : Fin 3 // b y ≠ b 0} = 1 := by
    have htot := Fintype.card_subtype_compl (fun y : Fin 3 ↦ b y = b 0)
    rw [Fintype.card_fin, hcard] at htot; omega
  obtain ⟨z, hz⟩ := Fintype.card_eq_one_iff.mp hCompl
  have hsum_compl : ∀ θ, PMF.map b (basuRightModel θ) (b 0) + basuRightModel θ z.1 = 1 := by
    intro θ
    have hpt : ∀ y : Fin 3, basuRightModel θ y =
        (if b 0 = b y then basuRightModel θ y else 0) +
          (if y = z.1 then basuRightModel θ y else 0) := fun y ↦ by
      by_cases hy : b y = b 0
      · have hyz : y ≠ z.1 := fun h ↦ z.2 (h ▸ hy)
        simp [hy, hyz]
      · have hyz : y = z.1 := congr_arg Subtype.val (hz ⟨y, hy⟩)
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hy h.symm)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hyz)), zero_add]
    have hsum : (∑ y : Fin 3, basuRightModel θ y) =
        (∑ y : Fin 3, if b 0 = b y then basuRightModel θ y else 0) +
          (∑ y : Fin 3, if y = z.1 then basuRightModel θ y else 0) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ ↦ hpt y
    have h1 : (∑ y : Fin 3, basuRightModel θ y) = 1 := by
      rw [← (basuRightModel θ).tsum_coe, tsum_fintype]
    have hmap : PMF.map b (basuRightModel θ) (b 0) =
        ∑ y : Fin 3, if b 0 = b y then basuRightModel θ y else 0 := by
      rw [PMF.map_apply, tsum_fintype]
    have hz_sum : (∑ y : Fin 3, if y = z.1 then basuRightModel θ y else 0) =
        basuRightModel θ z.1 := by simp
    rw [h1, ← hmap, hz_sum] at hsum
    exact hsum.symm
  have hanc := congr_arg (fun r : PMF γ ↦ r (b 0)) (hb false true)
  have hlt : PMF.map b (basuRightModel true) (b 0) ≠ ⊤ :=
    (PMF.map b (basuRightModel true)).apply_ne_top _
  have hz_eq : basuRightModel false z.1 = basuRightModel true z.1 := by
    have hf := hsum_compl false; rw [hanc] at hf
    exact (ENNReal.add_right_inj hlt).mp (hf.trans (hsum_compl true).symm)
  rcases z with ⟨zi, hzi⟩
  fin_cases zi
  · exact hzi rfl
  · have h := congr_arg ENNReal.toReal hz_eq; norm_num [basuRightModel, basuRightWeights] at h
  · have h := congr_arg ENNReal.toReal hz_eq; norm_num [basuRightModel, basuRightWeights] at h

private lemma not_relC_basuCondFst_basuCondSnd : ¬ RelC basuCondFst basuCondSnd := by
  dsimp only [RelC, RelCDir, basuCondFst, basuCondSnd, condBase]
  rintro (⟨γ, a, _, e, _, _⟩ | ⟨γ, b, hb, e, _, _⟩)
  · exact not_relC_fin2_fin3_dir1 a e
  · exact not_relC_fin2_fin3_dir2 b hb e

private lemma not_relS_aux {β₁ β₂ : Type} (m₁ : Fin 2 → β₁) (m₂ : Fin 3 → β₂) (e : β₁ ≃ β₂)
    (hm₂ : IsMinimalSufficient basuRightModel m₂)
    (hmap : ∀ θ, PMF.map (e ∘ m₁) (basuLeftModel θ) = PMF.map m₂ (basuRightModel θ)) : False := by
  rcases hm₂.isSufficient with ⟨h, hh⟩
  have hm₂_inj : Function.Injective m₂ := by
    intro x y hxy
    have hratio : (basuRightModel false x).toReal * (basuRightModel true y).toReal =
        (basuRightModel false y).toReal * (basuRightModel true x).toReal := by
      have h1 := congr_arg ENNReal.toReal (hh false x)
      have h2 := congr_arg ENNReal.toReal (hh false y)
      have h3 := congr_arg ENNReal.toReal (hh true x)
      have h4 := congr_arg ENNReal.toReal (hh true y)
      rw [hxy] at h1 h3; simp only [ENNReal.toReal_mul] at h1 h2 h3 h4; rw [h1, h2, h3, h4]; ring
    fin_cases x <;> fin_cases y <;> (try rfl) <;>
      norm_num [basuRightModel, basuRightWeights] at hratio
  have hsupp₂ : Set.range m₂ ⊆ Set.range (e ∘ m₁) := by
    rintro b ⟨y, rfl⟩
    have hy : y ∈ (basuRightModel false).support := by
      rw [PMF.mem_support_iff]; fin_cases y <;> simp [basuRightModel, basuRightWeights]
    have hb : m₂ y ∈ (PMF.map m₂ (basuRightModel false)).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy, rfl⟩
    rw [← hmap false, PMF.mem_support_map_iff] at hb
    exact ⟨hb.choose, hb.choose_spec.2⟩
  classical
  have hcard_le : Fintype.card (Set.range (e ∘ m₁)) ≤ 2 :=
    (Fintype.card_range_le (e ∘ m₁)).trans_eq (Fintype.card_fin 2)
  have hcard_ge : 3 ≤ Fintype.card (Set.range m₂) := by
    have hinj : Function.Injective (fun y : Fin 3 ↦ (⟨m₂ y, y, rfl⟩ : Set.range m₂)) :=
      fun x y h ↦ hm₂_inj (Subtype.ext_iff.mp h)
    exact (Fintype.card_fin 3).symm.trans_le (Fintype.card_le_of_injective _ hinj)
  have hcard_mono : Fintype.card (Set.range m₂) ≤ Fintype.card (Set.range (e ∘ m₁)) :=
    Fintype.card_le_of_injective (Set.inclusion hsupp₂) (Set.inclusion_injective hsupp₂)
  omega

private lemma not_relS_basuCondFst_basuCondSnd : ¬ RelS basuCondFst basuCondSnd := by
  dsimp only [RelS, basuCondFst, basuCondSnd]
  rintro ⟨β₁, β₂, m₁, m₂, e, _, hm₂, hmap, _⟩
  exact not_relS_aux m₁ m₂ e hm₂ hmap

/-- **Evans (2013)**: The conditionality relation `RelC` is not transitive, hence not an
equivalence relation on discrete inference bases. -/
theorem relC_not_transitive :
    ∃ I₁ I₀ I₂ : DiscreteInferenceBase.{0, 0} Bool,
      RelC I₁ I₀ ∧ RelC I₀ I₂ ∧ ¬ RelC I₁ I₂ :=
  ⟨basuCondFst, basuTwoAncillaryBase, basuCondSnd,
    relC_basuCondFst_basu, relC_basu_basuCondSnd, not_relC_basuCondFst_basuCondSnd⟩

/-- **Evans (2013)**: The union `RelS ∪ RelC` of the sufficiency and conditionality principles is
not transitive, hence not an equivalence relation on discrete inference bases. -/
theorem relS_or_relC_not_transitive :
    ∃ I₁ I₀ I₂ : DiscreteInferenceBase.{0, 0} Bool,
      (RelS I₁ I₀ ∨ RelC I₁ I₀) ∧ (RelS I₀ I₂ ∨ RelC I₀ I₂) ∧ ¬ (RelS I₁ I₂ ∨ RelC I₁ I₂) :=
  ⟨basuCondFst, basuTwoAncillaryBase, basuCondSnd,
    Or.inr relC_basuCondFst_basu, Or.inr relC_basu_basuCondSnd,
    fun h ↦ h.elim not_relS_basuCondFst_basuCondSnd not_relC_basuCondFst_basuCondSnd⟩

section MixtureConstruction

variable {Θ : Type v}

/-- The $p = 1/(1 + c)$ mixture inference base of `I₁` and `I₂` on `I₁.Sample ⊕ I₂.Sample`,
with observed value `Sum.inl I₁.obs`. -/
noncomputable def efmMixtureBase (I₁ I₂ : DiscreteInferenceBase.{u, v} Θ)
    {c : ℝ} (hc : 0 < c) : DiscreteInferenceBase.{u, v} Θ where
  Sample := I₁.Sample ⊕ I₂.Sample
  model θ :=
    (bernoulliPMF (1 / (1 + c)) (by positivity)
      (div_le_one_of_le₀ (by linarith) (by positivity))).bind fun b ↦
      if b then PMF.map Sum.inl (I₁.model θ) else PMF.map Sum.inr (I₂.model θ)
  obs := Sum.inl I₁.obs
  obs_pos := by
    obtain ⟨θ, hθ⟩ := I₁.obs_pos; refine ⟨θ, ?_⟩
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    have h1c : 0 < 1 + c := by linarith
    simp only [bernoulliPMF_apply, ↓reduceIte, Bool.false_eq_true,
      pmf_map_apply_eq_of_injective _ (@Sum.inl_injective I₁.Sample I₂.Sample)]
    have h2 : PMF.map (@Sum.inr I₁.Sample I₂.Sample) (I₂.model θ) (Sum.inl I₁.obs) = 0 := by
      classical
      rw [PMF.map_apply]; simp
    rw [h2, mul_zero, add_zero]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' hθ

private lemma efmMixtureBase_apply_inl (I₁ I₂ : DiscreteInferenceBase.{u, v} Θ)
    {c : ℝ} (hc : 0 < c) (θ : Θ) (x : I₁.Sample) :
    (efmMixtureBase I₁ I₂ hc).model θ (Sum.inl x) =
      ENNReal.ofReal (1 / (1 + c)) * I₁.model θ x := by
  classical
  change ((bernoulliPMF (1 / (1 + c)) _ _).bind _) (Sum.inl x) = _
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have h1 := pmf_map_apply_eq_of_injective (I₁.model θ) (@Sum.inl_injective I₁.Sample I₂.Sample) x
  have h2 : PMF.map (@Sum.inr I₁.Sample I₂.Sample) (I₂.model θ) (Sum.inl x) = 0 := by
    rw [PMF.map_apply]; simp
  simp [h1, h2]

private lemma efmMixtureBase_apply_inr (I₁ I₂ : DiscreteInferenceBase.{u, v} Θ)
    {c : ℝ} (hc : 0 < c) (θ : Θ) (y : I₂.Sample) :
    (efmMixtureBase I₁ I₂ hc).model θ (Sum.inr y) =
      ENNReal.ofReal (1 - 1 / (1 + c)) * I₂.model θ y := by
  classical
  change ((bernoulliPMF (1 / (1 + c)) _ _).bind _) (Sum.inr y) = _
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have h1 : PMF.map (@Sum.inl I₁.Sample I₂.Sample) (I₁.model θ) (Sum.inr y) = 0 := by
    rw [PMF.map_apply]; simp
  have h2 := pmf_map_apply_eq_of_injective (I₂.model θ) (@Sum.inr_injective I₁.Sample I₂.Sample) y
  simp [h1, h2]

private lemma relC_efmMixtureBase_left (I₁ I₂ : DiscreteInferenceBase.{u, v} Θ)
    {c : ℝ} (hc : 0 < c) : RelC (efmMixtureBase I₁ I₂ hc) I₁ := by
  classical
  let a₀ : I₁.Sample ⊕ I₂.Sample → ULift.{u} Bool := fun z ↦ match z with
    | Sum.inl _ => ULift.up true
    | Sum.inr _ => ULift.up false
  have ha₀_map : ∀ θ, PMF.map a₀
      ((bernoulliPMF (1 / (1 + c)) (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity))).bind fun b ↦
        if b then PMF.map Sum.inl (I₁.model θ) else PMF.map Sum.inr (I₂.model θ)) =
      (bernoulliPMF (1 / (1 + c)) (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity))).map ULift.up := fun θ ↦ by
    rw [PMF.map_bind, PMF.map]; congr 1; funext b; cases b
    · have h : (a₀ ∘ (@Sum.inr I₁.Sample I₂.Sample)) = Function.const _ (ULift.up false) := rfl
      change PMF.map a₀ (PMF.map Sum.inr (I₂.model θ)) = pure (ULift.up false)
      rw [← pmf_map_of_factor, h, PMF.map_const]
      rfl
    · have h : (a₀ ∘ (@Sum.inl I₁.Sample I₂.Sample)) = Function.const _ (ULift.up true) := rfl
      change PMF.map a₀ (PMF.map Sum.inl (I₁.model θ)) = pure (ULift.up true)
      rw [← pmf_map_of_factor, h, PMF.map_const]
      rfl
  let M₀ : Θ → PMF (I₁.Sample ⊕ I₂.Sample) := (efmMixtureBase I₁ I₂ hc).model
  have ha₀ : IsAncillary M₀ a₀ := fun θ₁ θ₂ ↦ by
    dsimp only [M₀, efmMixtureBase]; rw [ha₀_map θ₁, ha₀_map θ₂]
  let e₁ : {z : I₁.Sample ⊕ I₂.Sample // a₀ z = a₀ (Sum.inl I₁.obs)} ≃ I₁.Sample :=
    { toFun := fun ⟨z, hz⟩ ↦ match z, hz with
        | Sum.inl x, _ => x
        | Sum.inr _, hz => False.elim (by simp [a₀] at hz)
      invFun := fun x ↦ ⟨Sum.inl x, rfl⟩
      left_inv := fun ⟨z, hz⟩ ↦ by
        rcases z with x | y
        · rfl
        · simp [a₀] at hz
      right_inv := fun _ ↦ rfl }
  refine Or.inl ⟨ULift.{u} Bool, a₀, ha₀, e₁, fun θ ↦ ?_, rfl⟩
  apply PMF.ext; intro x
  change PMF.map e₁ (condFiberModel M₀ a₀ (Sum.inl I₁.obs) θ) x = I₁.model θ x
  nth_rw 1 [← e₁.apply_symm_apply x]; rw [pmf_map_apply_eq_of_injective _ e₁.injective]
  obtain ⟨θ₀, hθ₀⟩ := I₁.obs_pos
  have hMθ₀ : M₀ θ₀ (Sum.inl I₁.obs) ≠ 0 := by
    change (efmMixtureBase I₁ I₂ hc).model θ₀ (Sum.inl I₁.obs) ≠ 0
    rw [efmMixtureBase_apply_inl]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' hθ₀
  have hp_val : PMF.map a₀ (M₀ θ₀) (a₀ (Sum.inl I₁.obs)) = ENNReal.ofReal (1 / (1 + c)) := by
    dsimp only [M₀, efmMixtureBase]; rw [ha₀_map θ₀]
    change (PMF.map ULift.up _) (ULift.up true) = _
    rw [pmf_map_apply_eq_of_injective _ ULift.up_injective, bernoulliPMF_apply]; simp
  rw [condFiberModel_apply_of_ancillary ha₀ hMθ₀ θ (e₁.symm x), hp_val]
  change (efmMixtureBase I₁ I₂ hc).model θ (Sum.inl x) * _ = I₁.model θ x
  rw [efmMixtureBase_apply_inl, mul_comm (ENNReal.ofReal (1 / (1 + c))) _, mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
    mul_one]

private lemma relC_efmMixtureBase_right {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ}
    {c : ℝ} (hc : 0 < c) (hL : ∀ θ, (I₁.model θ I₁.obs).toReal = c * (I₂.model θ I₂.obs).toReal) :
    RelC (efmMixtureBase I₁ I₂ hc) I₂ := by
  classical
  let p := 1 / (1 + c); have hp0 : 0 < p := by positivity
  have h1p_eq : 1 - p = c / (1 + c) := by dsimp [p]; field_simp; ring
  have h1p0 : 0 < 1 - p := by rw [h1p_eq]; positivity
  let pE := ENNReal.ofReal p; let qE := ENNReal.ofReal (1 - p)
  have hqE_ne : qE ≠ 0 := (ENNReal.ofReal_pos.mpr h1p0).ne'
  have hqE_top : qE ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_mul_c : pE * ENNReal.ofReal c = qE := by
    dsimp [pE, qE]; rw [← ENNReal.ofReal_mul hp0.le, h1p_eq]; congr 1; dsimp [p]; field_simp
  have hlik_eq : ∀ θ, pE * I₁.model θ I₁.obs = qE * I₂.model θ I₂.obs := fun θ ↦ by
    have h12 := ennreal_eq_mul_of_toReal_eq ((I₁.model θ).apply_ne_top I₁.obs)
      ((I₂.model θ).apply_ne_top I₂.obs) hc.le (hL θ)
    rw [h12, ← mul_assoc, hp_mul_c]
  let a₁ : I₁.Sample ⊕ I₂.Sample → ULift.{u} Bool := fun z ↦ match z with
    | Sum.inl x => ULift.up (decide (x = I₁.obs))
    | Sum.inr y => ULift.up (decide (y ≠ I₂.obs))
  let M₀ : Θ → PMF (I₁.Sample ⊕ I₂.Sample) := (efmMixtureBase I₁ I₂ hc).model
  have ha₁_true : ∀ θ, PMF.map a₁ (M₀ θ) (ULift.up true) = qE := by
    intro θ; dsimp only [M₀, efmMixtureBase]
    rw [PMF.map_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    have h_inl : PMF.map (a₁ ∘ (@Sum.inl I₁.Sample I₂.Sample)) (I₁.model θ) (ULift.up true) =
        I₁.model θ I₁.obs := by
      rw [PMF.map_apply]
      refine (tsum_eq_single I₁.obs fun x hx ↦ ?_).trans (by simp [a₁]); simp [a₁, hx]
    have h_inr : PMF.map (a₁ ∘ (@Sum.inr I₁.Sample I₂.Sample)) (I₂.model θ) (ULift.up true) +
        I₂.model θ I₂.obs = 1 := by
      rw [PMF.map_apply]
      have htsum : (∑' y : I₂.Sample, if ULift.up true = (a₁ ∘ (@Sum.inr I₁.Sample I₂.Sample)) y
          then I₂.model θ y else 0) + I₂.model θ I₂.obs = ∑' y : I₂.Sample, I₂.model θ y := by
        have hadd := tsum_add (f := fun y : I₂.Sample ↦
          if ULift.up true = (a₁ ∘ (@Sum.inr I₁.Sample I₂.Sample)) y then I₂.model θ y else 0)
          (g := fun y : I₂.Sample ↦ if y = I₂.obs then I₂.model θ y else 0)
        rw [tsum_ite_eq I₂.obs (fun y ↦ I₂.model θ y)] at hadd
        rw [← hadd]; exact tsum_congr fun y ↦ by by_cases hy : y = I₂.obs <;> simp [a₁, hy]
      convert htsum.trans (I₂.model θ).tsum_coe
    have h_inr_sub : PMF.map (a₁ ∘ (@Sum.inr I₁.Sample I₂.Sample)) (I₂.model θ) (ULift.up true) =
        1 - I₂.model θ I₂.obs := by
      rw [← h_inr, ENNReal.add_sub_cancel_right ((I₂.model θ).apply_ne_top I₂.obs)]
    simp only [bernoulliPMF_apply, ↓reduceIte, Bool.false_eq_true, ← pmf_map_of_factor]
    change pE * PMF.map (a₁ ∘ Sum.inl) (I₁.model θ) (ULift.up true) +
        qE * PMF.map (a₁ ∘ Sum.inr) (I₂.model θ) (ULift.up true) = qE
    rw [h_inl, h_inr_sub, hlik_eq θ, ← mul_add,
      add_tsub_cancel_of_le ((I₂.model θ).coe_le_one I₂.obs), mul_one]
  have ha₁ : IsAncillary M₀ a₁ := by
    intro θ₁ θ₂; apply PMF.ext; rintro ⟨b⟩; cases b
    · have hsum_one : ∀ θ, PMF.map a₁ (M₀ θ) (ULift.up true) +
          PMF.map a₁ (M₀ θ) (ULift.up false) = 1 := fun θ ↦ by
        have h := (PMF.map a₁ (M₀ θ)).tsum_coe
        rw [tsum_fintype, ← (Equiv.ulift (α := Bool)).symm.sum_comp, Fintype.sum_bool] at h
        simpa using h
      have h1 := hsum_one θ₁; have h2 := hsum_one θ₂
      rw [ha₁_true θ₁] at h1; rw [ha₁_true θ₂] at h2
      exact (ENNReal.add_right_inj hqE_top).mp (h1.trans h2.symm)
    · exact (ha₁_true θ₁).trans (ha₁_true θ₂).symm
  let e₂ : {z : I₁.Sample ⊕ I₂.Sample // a₁ z = a₁ (Sum.inl I₁.obs)} ≃ I₂.Sample :=
    { toFun := fun ⟨z, _⟩ ↦ z.elim (fun _ ↦ I₂.obs) id
      invFun := fun y ↦ ⟨if y = I₂.obs then Sum.inl I₁.obs else Sum.inr y,
        by split_ifs with hy <;> simp [a₁, hy]⟩
      left_inv := fun ⟨z, hz⟩ ↦ by
        cases z with
        | inl x =>
          have hx : x = I₁.obs := by simpa [a₁] using hz
          subst hx; apply Subtype.ext; simp
        | inr y =>
          have hy : y ≠ I₂.obs := by simpa [a₁] using hz
          apply Subtype.ext; simp [hy]
      right_inv := fun y ↦ by dsimp only; split_ifs with hy <;> [exact hy.symm; rfl] }
  refine Or.inl ⟨ULift.{u} Bool, a₁, ha₁, e₂, fun θ ↦ ?_, rfl⟩
  apply PMF.ext; intro y
  change PMF.map e₂ (condFiberModel M₀ a₁ (Sum.inl I₁.obs) θ) y = I₂.model θ y
  nth_rw 1 [← e₂.apply_symm_apply y]; rw [pmf_map_apply_eq_of_injective _ e₂.injective]
  obtain ⟨θ₀, hθ₀⟩ := I₁.obs_pos
  have hMθ₀ : M₀ θ₀ (Sum.inl I₁.obs) ≠ 0 := by
    change (efmMixtureBase I₁ I₂ hc).model θ₀ (Sum.inl I₁.obs) ≠ 0
    rw [efmMixtureBase_apply_inl]; exact mul_ne_zero (ENNReal.ofReal_pos.mpr hp0).ne' hθ₀
  have hp_val : PMF.map a₁ (M₀ θ₀) (a₁ (Sum.inl I₁.obs)) = qE := by
    have hobs : a₁ (Sum.inl I₁.obs) = ULift.up true := by simp [a₁]
    rw [hobs]; exact ha₁_true θ₀
  rw [condFiberModel_apply_of_ancillary ha₁ hMθ₀ θ (e₂.symm y), hp_val]
  by_cases hy : y = I₂.obs
  · subst hy; rw [show (e₂.symm I₂.obs).1 = Sum.inl I₁.obs by simp [e₂]]
    change (efmMixtureBase I₁ I₂ hc).model θ (Sum.inl I₁.obs) * qE⁻¹ = I₂.model θ I₂.obs
    rw [efmMixtureBase_apply_inl]; change (pE * I₁.model θ I₁.obs) * qE⁻¹ = I₂.model θ I₂.obs
    rw [hlik_eq θ, mul_assoc, mul_comm (I₂.model θ I₂.obs) qE⁻¹, ← mul_assoc,
      ENNReal.mul_inv_cancel hqE_ne hqE_top, one_mul]
  · rw [show (e₂.symm y).1 = Sum.inr y by simp [e₂, hy]]
    change (efmMixtureBase I₁ I₂ hc).model θ (Sum.inr y) * qE⁻¹ = I₂.model θ y
    rw [efmMixtureBase_apply_inr]; change (qE * I₂.model θ y) * qE⁻¹ = I₂.model θ y
    rw [mul_assoc, mul_comm (I₂.model θ y) qE⁻¹, ← mul_assoc,
      ENNReal.mul_inv_cancel hqE_ne hqE_top, one_mul]

/-- **Evans–Fraser–Monette (1986) / Evans (2013)**: The smallest equivalence relation on
discrete inference bases containing `RelC` is the likelihood principle `RelL`. -/
theorem eqvGen_relC_iff_relL {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ} :
    Relation.EqvGen RelC I₁ I₂ ↔ RelL I₁ I₂ := by
  constructor
  · intro h
    induction h with
    | rel _ _ hC => exact relL_of_relC hC
    | refl _ => exact relL_self _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro ⟨c, hc, hEq⟩
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ (relC_efmMixtureBase_left I₁ I₂ hc).symm)
      (Relation.EqvGen.rel _ _ (relC_efmMixtureBase_right hc hEq))

/-- **Birnbaum (1962) / Evans (2013)**: The smallest equivalence relation on discrete inference
bases containing `RelS ∪ RelC` is the likelihood principle `RelL`. -/
theorem eqvGen_relS_sup_relC_iff_relL {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ} :
    Relation.EqvGen (fun A B ↦ RelS A B ∨ RelC A B) I₁ I₂ ↔ RelL I₁ I₂ := by
  constructor
  · intro h
    induction h with
    | rel _ _ hSC => exact hSC.elim relL_of_relS relL_of_relC
    | refl _ => exact relL_self _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro hL
    exact (eqvGen_relC_iff_relL.mpr hL).rec
      (fun _ _ h ↦ Relation.EqvGen.rel _ _ (Or.inr h)) Relation.EqvGen.refl
      (fun _ _ _ ih ↦ Relation.EqvGen.symm _ _ ih)
      (fun _ _ _ _ _ ih₁ ih₂ ↦ Relation.EqvGen.trans _ _ _ ih₁ ih₂)

end MixtureConstruction

end BirnbaumAndEFM

/-! ### Birnbaum (1977) confidence concept $(\alpha, \beta)$ -/

section ConfidenceConcept

/-- Type I error probability $\alpha = P_0(R)$ of rejecting $H_0$ when $H_0$ is true. -/
noncomputable def typeIError {α : Type*} (P₀ : PMF α) (R : Set α) : ℝ :=
  (P₀.toOuterMeasure R).toReal

/-- Type II error probability $\beta = P_1(R^c)$ of accepting $H_0$ when $H_1$ is true. -/
noncomputable def typeIIError {α : Type*} (P₁ : PMF α) (R : Set α) : ℝ :=
  (P₁.toOuterMeasure Rᶜ).toReal

/-- Unfolding formula for `Papers.arxiv_2406_05843.typeIError`. -/
lemma typeIError_def {α : Type*} (P₀ : PMF α) (R : Set α) :
    typeIError P₀ R = (P₀.toOuterMeasure R).toReal := rfl

/-- Unfolding formula for `Papers.arxiv_2406_05843.typeIIError`. -/
lemma typeIIError_def {α : Type*} (P₁ : PMF α) (R : Set α) :
    typeIIError P₁ R = (P₁.toOuterMeasure Rᶜ).toReal := rfl

private lemma pmf_toOuterMeasure_le_one {α : Type*} (P : PMF α) (s : Set α) :
    P.toOuterMeasure s ≤ 1 :=
  (P.toOuterMeasure.mono (Set.subset_univ s)).trans_eq
    ((P.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _))

private lemma pmf_toOuterMeasure_ne_top {α : Type*} (P : PMF α) (s : Set α) :
    P.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one P s)

/-- `typeIError` lies in `[0, 1]`. -/
lemma typeIError_mem_Icc {α : Type*} (P₀ : PMF α) (R : Set α) :
    typeIError P₀ R ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using pmf_toOuterMeasure_le_one P₀ R)⟩

/-- `typeIIError` lies in `[0, 1]`. -/
lemma typeIIError_mem_Icc {α : Type*} (P₁ : PMF α) (R : Set α) :
    typeIIError P₁ R ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using pmf_toOuterMeasure_le_one P₁ Rᶜ)⟩

/-- `typeIError` as a real series of point masses over the rejection region `R`. -/
lemma typeIError_eq_tsum {α : Type*} (P₀ : PMF α) (R : Set α) :
    typeIError P₀ R = ∑' x, R.indicator (fun y ↦ (P₀ y).toReal) x := by
  rw [typeIError_def, P₀.toOuterMeasure_apply]
  have hne : ∀ x, R.indicator P₀ x ≠ ⊤ := fun x ↦ by
    by_cases hx : x ∈ R <;> simp [hx, P₀.apply_ne_top x]
  rw [ENNReal.tsum_toReal_eq hne]
  exact tsum_congr fun x ↦ by by_cases hx : x ∈ R <;> simp [hx]

/-- `typeIIError` as a real series of point masses over the acceptance region `Rᶜ`. -/
lemma typeIIError_eq_tsum {α : Type*} (P₁ : PMF α) (R : Set α) :
    typeIIError P₁ R = ∑' x, Rᶜ.indicator (fun y ↦ (P₁ y).toReal) x := typeIError_eq_tsum P₁ Rᶜ

/-- Under any distribution `P`, `typeIError P R + typeIIError P R = 1`. -/
lemma typeIError_add_typeIIError_eq_one_of_eq {α : Type*} (P : PMF α) (R : Set α) :
    typeIError P R + typeIIError P R = 1 := by
  have hsum : P.toOuterMeasure R + P.toOuterMeasure Rᶜ = 1 := by
    rw [P.toOuterMeasure_apply, P.toOuterMeasure_apply, ← tsum_add]
    have hcongr : (∑' x, (R.indicator P x + Rᶜ.indicator P x)) = ∑' x, P x :=
      tsum_congr fun x ↦ by by_cases hx : x ∈ R <;> simp [hx]
    rw [hcongr, P.tsum_coe]
  rw [typeIError_def, typeIIError_def,
    ← ENNReal.toReal_add (pmf_toOuterMeasure_ne_top P R) (pmf_toOuterMeasure_ne_top P Rᶜ),
    hsum, ENNReal.toReal_one]

/-- Type II error equals one minus power: `typeIIError P₁ R = 1 - typeIError P₁ R`. -/
lemma typeIIError_eq_one_sub {α : Type*} (P₁ : PMF α) (R : Set α) :
    typeIIError P₁ R = 1 - typeIError P₁ R := by
  linarith [typeIError_add_typeIIError_eq_one_of_eq P₁ R]

/-- Type I error is monotone in the rejection region `R`. -/
lemma typeIError_mono {α : Type*} (P₀ : PMF α) {R₁ R₂ : Set α} (h : R₁ ⊆ R₂) :
    typeIError P₀ R₁ ≤ typeIError P₀ R₂ :=
  ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top P₀ R₂) (P₀.toOuterMeasure.mono h)

/-- Type II error is antitone in the rejection region `R`. -/
lemma typeIIError_antitone {α : Type*} (P₁ : PMF α) {R₁ R₂ : Set α} (h : R₁ ⊆ R₂) :
    typeIIError P₁ R₂ ≤ typeIIError P₁ R₁ := typeIError_mono P₁ (Set.compl_subset_compl.mpr h)

/-- Fundamental error-sum lower bound for simple-vs-simple testing: for every rejection region `R`,
$\alpha + \beta \ge \sum_x \min(P_0(x), P_1(x))$. -/
theorem typeIError_add_typeIIError_ge_tsum_min {α : Type*} (P₀ P₁ : PMF α) (R : Set α) :
    (∑' x, min (P₀ x).toReal (P₁ x).toReal) ≤ typeIError P₀ R + typeIIError P₁ R := by
  have hs₀ : Summable fun x ↦ R.indicator (fun y ↦ (P₀ y).toReal) x := by
    have h : ∀ x, R.indicator (fun y ↦ (P₀ y).toReal) x = (R.indicator P₀ x).toReal :=
      fun x ↦ by by_cases hx : x ∈ R <;> simp [hx]
    simp_rw [h]; apply ENNReal.summable_toReal
    simpa [← P₀.toOuterMeasure_apply] using pmf_toOuterMeasure_ne_top P₀ R
  have hs₁ : Summable fun x ↦ Rᶜ.indicator (fun y ↦ (P₁ y).toReal) x := by
    have h : ∀ x, Rᶜ.indicator (fun y ↦ (P₁ y).toReal) x = (Rᶜ.indicator P₁ x).toReal :=
      fun x ↦ by by_cases hx : x ∈ R <;> simp [hx]
    simp_rw [h]; apply ENNReal.summable_toReal
    simpa [← P₁.toOuterMeasure_apply] using pmf_toOuterMeasure_ne_top P₁ Rᶜ
  have hs_min : Summable fun x ↦ min (P₀ x).toReal (P₁ x).toReal := by
    refine Summable.of_nonneg_of_le (fun _ ↦ le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun x ↦ ?_) (hs₀.add hs₁)
    by_cases hx : x ∈ R <;> simp [hx]
  rw [typeIError_eq_tsum, typeIIError_eq_tsum, ← hs₀.tsum_add hs₁]
  refine hs_min.tsum_le_tsum (fun x ↦ ?_) (hs₀.add hs₁)
  by_cases hx : x ∈ R <;> simp [hx]

/-- Witness showing Birnbaum's `(α, β)` error probabilities are not invariant under `RelL`. -/
theorem relL_different_error_probabilities :
    ∃ (I₁ I₂ : DiscreteInferenceBase.{0, 0} Bool) (R₁ : Set I₁.Sample) (R₂ : Set I₂.Sample),
      RelL I₁ I₂ ∧ R₁ = {I₁.obs} ∧ R₂ = {I₂.obs} ∧
        typeIError (I₁.model false) R₁ ≠ typeIError (I₂.model false) R₂ := by
  let I₁ := bernoulliBase (1 / 2) (1 / 4) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ true
  let I₂ := bernoulliBase (1 / 4) (1 / 8) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ true
  refine ⟨I₁, I₂, {I₁.obs}, {I₂.obs}, ⟨2, by norm_num, fun θ ↦ ?_⟩, rfl, rfl, ?_⟩
  · cases θ
    · change ((bernoulliPMF (1 / 2) (by norm_num) (by norm_num) true).toReal) =
        2 * ((bernoulliPMF (1 / 4) (by norm_num) (by norm_num) true).toReal)
      rw [bernoulliPMF_toReal_true, bernoulliPMF_toReal_true]; norm_num
    · change ((bernoulliPMF (1 / 4) (by norm_num) (by norm_num) true).toReal) =
        2 * ((bernoulliPMF (1 / 8) (by norm_num) (by norm_num) true).toReal)
      rw [bernoulliPMF_toReal_true, bernoulliPMF_toReal_true]; norm_num
  · change typeIError (bernoulliPMF (1 / 2) (by norm_num) (by norm_num)) {true} ≠
      typeIError (bernoulliPMF (1 / 4) (by norm_num) (by norm_num)) {true}
    rw [typeIError_eq_tsum, typeIError_eq_tsum, tsum_fintype, tsum_fintype, Fintype.sum_bool,
      Fintype.sum_bool]; norm_num

end ConfidenceConcept

end Papers.arxiv_2406_05843
