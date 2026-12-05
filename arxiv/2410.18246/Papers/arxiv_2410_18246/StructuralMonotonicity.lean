module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Verleijsdonk, Collin Drent, Stella
   Kapodistria, Willem van Jaarsveld, "Maintenance Optimization for Asset Networks with Unknown
   Degradation Parameters", arXiv:2410.18246, https://arxiv.org/abs/2410.18246. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18246.UnderlyingMDPOpt
public import PaperLib.Probability.Coupling.CompoundPoissonOrder
public import PaperLib.Probability.Distributions.NaturalExpFamily
public import Mathlib.Probability.Distributions.Gamma

import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Structural Monotonicity of Optimal Maintenance Policies

Formalizes Section 3.5 and Appendix A of `arXiv:2410.18246` (2026-04-20 revision) for the
full-information ($\mathbf{L}_2$) multi-asset condition-based maintenance MDP under standard Lean
axioms: usual stochastic order bridge (`usualStochasticOrder_iff_isStochasticallyDominated`,
`usualStochasticOrder_rv_iff`), joint severity preorder `ParamMoreSevere`, coordinatewise product
telescoping (`integral_measurePi_le_of_coord`), value-iteration monotonicity
(`mdpOptimalValue_mono_degMoreSevere`, `mdpOptimalValue_mono_paramMoreSevere`), explicit `M = 2`
four-case Bellman equations (`mdpBellmanRaw_two_eq_cases`, `mdpOptimalValue_two_eq_cases`),
Theorem 1 (`isMinOn_mdpOptimalQ_of_degMoreSevere`, `singleAsset_threshold_policy`), Theorem 2
(`isMinOn_mdpOptimalQ_of_le_params`), geometric-shock specialization
(`isMinOn_mdpOptimalQ_geometric`), and a concrete `M = 2` Table 1 Instance I.1 non-vacuity witness
(`geometric_twoAsset_monotonicity_witness`).

## Source correspondence

* `3_model_formulation.tex` (`\label{subsec:structural_properties}`, lines 122–171):
  `usualStochasticOrder_iff_isStochasticallyDominated`, `usualStochasticOrder_rv_iff`,
  `isMinOn_mdpOptimalQ_of_degMoreSevere`, `singleAsset_threshold_policy`,
  `isMinOn_mdpOptimalQ_of_le_params`, `isMinOn_mdpOptimalQ_geometric`.
* `appendix.tex` (`\label{app:proofs}`, lines 7–181): `mdpBellmanRaw_two_eq_cases`,
  `mdpOptimalValue_two_eq_cases`, `mdpOptimalValue_mono_degMoreSevere`,
  `mdpOptimalValue_mono_paramMoreSevere`, `mdpOptimalQ_sub_le_of_degMoreSevere`,
  `mdpOptimalQ_eq_of_degMoreSevere`, `mdpOptimalQ_sub_le_of_paramMoreSevere`,
  `mdpOptimalQ_eq_of_le_params`.
* `5_numerical_study.tex` (Table 1, Instance I.1, line 19):
  `geometric_twoAsset_monotonicity_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_18246

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Papers.arxiv_2410_18246

/-! ### 1. Usual Stochastic Order Bridge -/

/-- Characterization of the usual stochastic order `≤_st` via strict upper-tail probabilities. -/
theorem usualStochasticOrder_iff_isStochasticallyDominated (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∀ x : ℝ, μ (Set.Ioi x) ≤ ν (Set.Ioi x)) ↔ IsStochasticallyDominated μ ν :=
  (isStochasticallyDominated_iff_Ioi_le μ ν).symm

/-- Usual stochastic order for measurable real-valued random variables `X` and `Y`. -/
theorem usualStochasticOrder_rv_iff {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : Measure Ω₁} {Q : Measure Ω₂} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    (∀ x : ℝ, P {ω | x < X ω} ≤ Q {ω | x < Y ω}) ↔
      IsStochasticallyDominated (P.map X) (Q.map Y) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have : IsProbabilityMeasure (Q.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr ‹_›
  rw [← usualStochasticOrder_iff_isStochasticallyDominated]
  refine forall_congr' fun x ↦ ?_
  rw [Measure.map_apply hX measurableSet_Ioi, Measure.map_apply hY measurableSet_Ioi]; rfl

/-! ### 2. Joint Severity Preorder and Product-Kernel Expectation Monotonicity -/

private lemma integrable_of_bounded_measurable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) : Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hb x)

section ParamPreorder

variable {M : ℕ} {Φ : Fin M → Set ℝ}

/-- Joint degradation-level and degradation-parameter severity preorder on `AssetState Φ`. -/
def ParamMoreSevere (ν : ∀ m, Kernel (Φ m) ℝ) (x y : AssetState Φ) : Prop :=
  ∀ m, (x m).1 ≤ (y m).1 ∧ (x m).2.1 ≤ (y m).2.1 ∧
    IsStochasticallyDominated (ν m (x m).2.2) (ν m (y m).2.2)

/-- Equational unfolding of `ParamMoreSevere`. -/
theorem paramMoreSevere_def (ν : ∀ m, Kernel (Φ m) ℝ) (x y : AssetState Φ) :
    ParamMoreSevere ν x y = (∀ m, (x m).1 ≤ (y m).1 ∧ (x m).2.1 ≤ (y m).2.1 ∧
      IsStochasticallyDominated (ν m (x m).2.2) (ν m (y m).2.2)) := by rfl

/-- Coordinatewise characterization of `ParamMoreSevere`. -/
@[simp, grind =] theorem paramMoreSevere_iff {ν : ∀ m, Kernel (Φ m) ℝ} {x y : AssetState Φ} :
    ParamMoreSevere ν x y ↔ ∀ m, (x m).1 ≤ (y m).1 ∧ (x m).2.1 ≤ (y m).2.1 ∧
      IsStochasticallyDominated (ν m (x m).2.2) (ν m (y m).2.2) := by rfl

/-- Reflexivity of `ParamMoreSevere`. -/
@[refl] theorem ParamMoreSevere.refl (ν : ∀ m, Kernel (Φ m) ℝ) (x : AssetState Φ) :
    ParamMoreSevere ν x x := fun _ ↦ ⟨le_rfl, le_rfl, IsStochasticallyDominated.refl _⟩

/-- Transitivity of `ParamMoreSevere`. -/
theorem ParamMoreSevere.trans {ν : ∀ m, Kernel (Φ m) ℝ} {x y z : AssetState Φ}
    (hxy : ParamMoreSevere ν x y) (hyz : ParamMoreSevere ν y z) : ParamMoreSevere ν x z :=
  fun m ↦ ⟨(hxy m).1.trans (hyz m).1, (hxy m).2.1.trans (hyz m).2.1,
    (hxy m).2.2.trans (hyz m).2.2⟩

/-- Degradation-only severity implies joint parameter-degradation severity. -/
theorem DegMoreSevere.paramMoreSevere (ν : ∀ m, Kernel (Φ m) ℝ) {x y : AssetState Φ}
    (h : DegMoreSevere x y) : ParamMoreSevere ν x y := fun m ↦ by
  obtain ⟨hd, hp⟩ := degMoreSevere_iff.mp h m
  exact ⟨hd, by rw [hp], by rw [hp]; exact IsStochasticallyDominated.refl _⟩

end ParamPreorder

private lemma integral_measurePi_update_le {N : ℕ} {E : Fin (N + 1) → Type*}
    [∀ m, MeasurableSpace (E m)] (μ : ∀ m, Measure (E m)) [∀ m, IsProbabilityMeasure (μ m)]
    (m : Fin (N + 1)) (η₁ η₂ : Measure (E m)) [IsProbabilityMeasure η₁] [IsProbabilityMeasure η₂]
    {v : (∀ i, E i) → ℝ} (hv : Measurable v) {B : ℝ} (hb : ∀ h, |v h| ≤ B)
    (hcoord : ∀ h : ∀ i, E i,
      ∫ s, v (Function.update h m s) ∂η₁ ≤ ∫ s, v (Function.update h m s) ∂η₂) :
    ∫ h, v h ∂Measure.pi (Function.update μ m η₁) ≤
      ∫ h, v h ∂Measure.pi (Function.update μ m η₂) := by
  let e := (MeasurableEquiv.piFinSuccAbove E m).symm
  let νrest : Measure (∀ j : Fin N, E (m.succAbove j)) := Measure.pi fun j ↦ μ (m.succAbove j)
  have hint : ∀ (η : Measure (E m)) [IsProbabilityMeasure η],
      Integrable (fun p : E m × (∀ j : Fin N, E (m.succAbove j)) ↦ v (e p)) (η.prod νrest) :=
    fun η _ ↦ integrable_of_bounded_measurable (η.prod νrest) (hv.comp e.measurable) fun _ ↦ hb _
  have hsplit : ∀ (η : Measure (E m)) [IsProbabilityMeasure η],
      ∫ h, v h ∂Measure.pi (Function.update μ m η) = ∫ y, (∫ s, v (e (s, y)) ∂η) ∂νrest := by
    intro η _
    have : ∀ i, IsProbabilityMeasure (Function.update μ m η i) := fun i ↦ by
      by_cases hi : i = m <;> [subst hi; skip]
      · rw [Function.update_self]; infer_instance
      · rw [Function.update_of_ne hi]; infer_instance
    have hmp := (measurePreserving_piFinSuccAbove (Function.update μ m η) m).symm
    have hrest : (fun j : Fin N ↦ Function.update μ m η (m.succAbove j)) =
        fun j ↦ μ (m.succAbove j) :=
      funext fun j ↦ Function.update_of_ne (Fin.succAbove_ne m j) η μ
    rw [Function.update_self, hrest] at hmp
    rw [← hmp.integral_comp' v, integral_prod_symm _ (hint η)]
  rw [hsplit η₁, hsplit η₂]
  refine integral_mono (hint η₁).integral_prod_right (hint η₂).integral_prod_right fun y ↦ ?_
  obtain ⟨s₀⟩ := Measure.nonempty_of_neZero η₁
  let h₀ : ∀ i, E i := e (s₀, y)
  have hupd : ∀ s : E m, e (s, y) = Function.update h₀ m s := fun s ↦ funext fun i ↦ by
    change (Fin.insertNthEquiv E m (s, y)) i = _
    refine Fin.succAboveCases (i := m) (by simp [Fin.insertNthEquiv]) (fun j ↦ ?_) i
    rw [Function.update_of_ne (Fin.succAbove_ne m j)]
    change (Fin.insertNthEquiv E m (s, y)) (m.succAbove j) =
      (Fin.insertNthEquiv E m (s₀, y)) (m.succAbove j)
    simp [Fin.insertNthEquiv]
  simpa only [hupd] using hcoord h₀

/-- Coordinatewise telescoping expectation comparison for finite product probability measures. -/
theorem integral_measurePi_le_of_coord {M : ℕ} {E : Fin M → Type*} [∀ m, MeasurableSpace (E m)]
    (μ₁ μ₂ : ∀ m, Measure (E m)) [∀ m, IsProbabilityMeasure (μ₁ m)]
    [∀ m, IsProbabilityMeasure (μ₂ m)] {v : (∀ m, E m) → ℝ} (hv : Measurable v)
    {B : ℝ} (hb : ∀ h, |v h| ≤ B)
    (hcoord : ∀ (m : Fin M) (h : ∀ i, E i),
      ∫ s, v (Function.update h m s) ∂μ₁ m ≤ ∫ s, v (Function.update h m s) ∂μ₂ m) :
    ∫ h, v h ∂Measure.pi μ₁ ≤ ∫ h, v h ∂Measure.pi μ₂ := by
  cases M with
  | zero => rw [show μ₁ = μ₂ from funext fun m ↦ Fin.elim0 m]
  | succ N =>
    let hybrid : ℕ → ∀ m : Fin (N + 1), Measure (E m) := fun k m ↦ if m.1 < k then μ₂ m else μ₁ m
    have hprob : ∀ k m, IsProbabilityMeasure (hybrid k m) := fun k m ↦ by
      dsimp only [hybrid]; split_ifs <;> infer_instance
    have hstep : ∀ k ≤ N + 1, ∫ h, v h ∂Measure.pi μ₁ ≤ ∫ h, v h ∂Measure.pi (hybrid k) := by
      intro k hk; induction k with
      | zero => rw [show hybrid 0 = μ₁ from funext fun m ↦ by simp [hybrid]]
      | succ k ih =>
        have hklt : k < N + 1 := Nat.lt_of_succ_le hk
        let m : Fin (N + 1) := ⟨k, hklt⟩
        have h1 : Function.update (hybrid k) m (μ₁ m) = hybrid k := funext fun i ↦ by
          by_cases hi : i = m <;> [subst hi; skip] <;> simp [hybrid, m, Function.update_of_ne, *]
        have h2 : Function.update (hybrid k) m (μ₂ m) = hybrid (k + 1) := funext fun i ↦ by
          by_cases hi : i = m
          · subst hi; simp [hybrid, m]
          · have hiff : i.1 < k + 1 ↔ i.1 < k :=
              ⟨fun h ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (fun e ↦ hi (Fin.ext e)),
                Nat.lt_succ_of_lt⟩
            simp [hybrid, Function.update_of_ne hi, hiff]
        have : ∀ i, IsProbabilityMeasure (hybrid k i) := hprob k
        have hle := integral_measurePi_update_le (hybrid k) m (μ₁ m) (μ₂ m) hv hb (hcoord m)
        rw [h1, h2] at hle; exact (ih hklt.le).trans hle
    simpa only [show hybrid (N + 1) = μ₂ from funext fun m ↦ by simp [hybrid, m.2]] using
      hstep (N + 1) le_rfl

section StepKernels

variable {M : ℕ} {Φ : Fin M → Set ℝ}
variable (ν : ∀ m, Kernel (Φ m) ℝ) [∀ m, IsMarkovKernel (ν m)]
variable (Λ : Fin M → Measure ℝ≥0) [∀ m, IsProbabilityMeasure (Λ m)]
variable (priorPhi : ∀ m, Measure (Φ m)) [∀ m, IsProbabilityMeasure (priorPhi m)]

/-- Single-asset transition expectation is monotone in degradation level `x`, without requiring
nonnegative shock sizes. -/
theorem integral_machineStepKernel_le_of_degMoreSevere
    (m : Fin M) (a_m : Bool) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (p : ℝ≥0 × Φ m)
    {g : ℝ × ℝ≥0 × Φ m → ℝ} (hg : Measurable g) {B : ℝ} (hb : ∀ s, |g s| ≤ B)
    (hmono : ∀ ⦃u₁ u₂ : ℝ⦄, u₁ ≤ u₂ → g (u₁, p) ≤ g (u₂, p)) :
    ∫ s, g s ∂machineStepKernel ν Λ priorPhi m a_m (x₁, p) ≤
      ∫ s, g s ∂machineStepKernel ν Λ priorPhi m a_m (x₂, p) := by
  cases a_m with
  | true => rw [machineStepKernel_apply_true, machineStepKernel_apply_true]
  | false =>
    rw [machineStepKernel_apply_false, machineStepKernel_apply_false]
    have hm : ∀ x : ℝ, Measurable (fun z : ℝ ↦ (x + z, p)) :=
      fun _ ↦ (measurable_const.add measurable_id).prodMk measurable_const
    let μ := TauCeti.Probability.compoundPoissonMeasure p.1 (ν m p.2)
    have : IsProbabilityMeasure μ :=
      TauCeti.Probability.isProbabilityMeasure_compoundPoissonMeasure p.1 (ν m p.2)
    rw [integral_map (hm x₁).aemeasurable hg.aestronglyMeasurable,
      integral_map (hm x₂).aemeasurable hg.aestronglyMeasurable]
    exact integral_mono (integrable_of_bounded_measurable μ (hg.comp (hm x₁)) fun _ ↦ hb _)
      (integrable_of_bounded_measurable μ (hg.comp (hm x₂)) fun _ ↦ hb _)
      fun z ↦ hmono (add_le_add_left hx z)

/-- Single-asset transition expectation is monotone in `(x, λ, ν m ϕ)` when shocks at `ϕ₂` are
almost surely nonnegative. -/
theorem integral_machineStepKernel_le_of_paramMoreSevere
    (m : Fin M) (a_m : Bool) {s₁ s₂ : ℝ × ℝ≥0 × Φ m}
    (hx : s₁.1 ≤ s₂.1) (hr : s₁.2.1 ≤ s₂.2.1)
    (hν : IsStochasticallyDominated (ν m s₁.2.2) (ν m s₂.2.2))
    (hnonneg : ν m s₂.2.2 (Set.Iio 0) = 0)
    {g : ℝ × ℝ≥0 × Φ m → ℝ} (hg : Measurable g) {B : ℝ} (hb : ∀ s, |g s| ≤ B)
    (hmono : ∀ ⦃u₁ u₂ : ℝ × ℝ≥0 × Φ m⦄, u₁.1 ≤ u₂.1 → u₁.2.1 ≤ u₂.2.1 →
      IsStochasticallyDominated (ν m u₁.2.2) (ν m u₂.2.2) → g u₁ ≤ g u₂) :
    ∫ s, g s ∂machineStepKernel ν Λ priorPhi m a_m s₁ ≤
      ∫ s, g s ∂machineStepKernel ν Λ priorPhi m a_m s₂ := by
  cases a_m with
  | true => rw [machineStepKernel_apply_true, machineStepKernel_apply_true]
  | false =>
    rw [machineStepKernel_apply_false, machineStepKernel_apply_false]
    have hm : ∀ s : ℝ × ℝ≥0 × Φ m, Measurable (fun z : ℝ ↦ (s.1 + z, s.2)) :=
      fun _ ↦ (measurable_const.add measurable_id).prodMk measurable_const
    let μ₁ := TauCeti.Probability.compoundPoissonMeasure s₁.2.1 (ν m s₁.2.2)
    let μ₂ := TauCeti.Probability.compoundPoissonMeasure s₂.2.1 (ν m s₂.2.2)
    have : IsProbabilityMeasure μ₁ :=
      TauCeti.Probability.isProbabilityMeasure_compoundPoissonMeasure s₁.2.1 (ν m s₁.2.2)
    have : IsProbabilityMeasure μ₂ :=
      TauCeti.Probability.isProbabilityMeasure_compoundPoissonMeasure s₂.2.1 (ν m s₂.2.2)
    rw [integral_map (hm s₁).aemeasurable hg.aestronglyMeasurable,
      integral_map (hm s₂).aemeasurable hg.aestronglyMeasurable]
    refine (integral_mono (integrable_of_bounded_measurable μ₁ (hg.comp (hm s₁)) fun _ ↦ hb _)
      (integrable_of_bounded_measurable μ₁ (hg.comp (hm s₂)) fun _ ↦ hb _)
      fun z ↦ hmono (add_le_add_left hx z) hr hν).trans ?_
    exact (isStochasticallyDominated_compoundPoissonMeasure hr hν hnonneg).integral_le_of_monotone
      (fun _ _ hz ↦ hmono (add_le_add_right hz s₂.1) le_rfl (IsStochasticallyDominated.refl _))
      (hg.comp (hm s₂)) (integrable_of_bounded_measurable μ₁ (hg.comp (hm s₂)) fun _ ↦ hb _)
      (integrable_of_bounded_measurable μ₂ (hg.comp (hm s₂)) fun _ ↦ hb _)

private lemma measurable_update_coord (h : AssetState Φ) (m : Fin M) :
    Measurable (Function.update h m) := by
  rw [measurable_pi_iff]; intro i; by_cases hi : i = m
  · subst hi; simp only [Function.update_self]; exact measurable_id
  · simp only [Function.update_of_ne hi]; exact measurable_const

/-- Network one-epoch transition expectation is monotone under `DegMoreSevere`. -/
theorem integral_mdpStepKernel_le_of_degMoreSevere
    (a : Fin M → Bool) {x y : AssetState Φ} (hxy : DegMoreSevere x y)
    {v : AssetState Φ → ℝ} (hv : Measurable v) {B : ℝ} (hb : ∀ h, |v h| ≤ B)
    (hv_mono : ∀ ⦃h₁ h₂ : AssetState Φ⦄, DegMoreSevere h₁ h₂ → v h₁ ≤ v h₂) :
    ∫ h', v h' ∂mdpStepKernel ν Λ priorPhi a x ≤ ∫ h', v h' ∂mdpStepKernel ν Λ priorPhi a y := by
  rw [mdpStepKernel_apply, mdpStepKernel_apply]
  refine integral_measurePi_le_of_coord _ _ hv hb fun m h ↦ ?_
  obtain ⟨hx, hp⟩ := degMoreSevere_iff.mp hxy m
  rw [show x m = ((x m).1, (x m).2) from rfl,
    show y m = ((y m).1, (x m).2) from Prod.ext rfl hp.symm]
  refine integral_machineStepKernel_le_of_degMoreSevere ν Λ priorPhi m (a m) hx (x m).2
    (hv.comp (measurable_update_coord h m)) (fun _ ↦ hb _) fun _ _ hu ↦
      hv_mono (degMoreSevere_iff.mpr fun i ↦ ?_)
  by_cases hi : i = m <;> [subst hi; skip] <;> simp [Function.update_of_ne, *]

/-- Network one-epoch transition expectation is monotone under `ParamMoreSevere` when shock sizes
are almost surely nonnegative. -/
theorem integral_mdpStepKernel_le_of_paramMoreSevere
    (hnonneg : ∀ m (ϕ : Φ m), ν m ϕ (Set.Iio 0) = 0)
    (a : Fin M → Bool) {x y : AssetState Φ} (hxy : ParamMoreSevere ν x y)
    {v : AssetState Φ → ℝ} (hv : Measurable v) {B : ℝ} (hb : ∀ h, |v h| ≤ B)
    (hv_mono : ∀ ⦃h₁ h₂ : AssetState Φ⦄, ParamMoreSevere ν h₁ h₂ → v h₁ ≤ v h₂) :
    ∫ h', v h' ∂mdpStepKernel ν Λ priorPhi a x ≤ ∫ h', v h' ∂mdpStepKernel ν Λ priorPhi a y := by
  rw [mdpStepKernel_apply, mdpStepKernel_apply]
  refine integral_measurePi_le_of_coord _ _ hv hb fun m h ↦ ?_
  obtain ⟨hx, hr, hν⟩ := hxy m
  refine integral_machineStepKernel_le_of_paramMoreSevere ν Λ priorPhi m (a m) hx hr hν
    (hnonneg m (y m).2.2) (hv.comp (measurable_update_coord h m)) (fun _ ↦ hb _)
    fun _ _ hu₁ hu₂ hu₃ ↦ hv_mono (paramMoreSevere_iff.mpr fun i ↦ ?_)
  by_cases hi : i = m
  · subst hi; simp only [Function.update_self]; exact ⟨hu₁, hu₂, hu₃⟩
  · simp only [Function.update_of_ne hi]; exact ⟨le_rfl, le_rfl, IsStochasticallyDominated.refl _⟩

end StepKernels

/-! ### 3. Value-Iteration Monotonicity and Explicit M = 2 Bellman Display -/

section ValueMonotonicity

variable {M : ℕ} {Φ : Fin M → Set ℝ}
variable (ξ cPM cCM : Fin M → ℝ) (cST γ : ℝ)
variable (ν : ∀ m, Kernel (Φ m) ℝ) [∀ m, IsMarkovKernel (ν m)]
variable (Λ : Fin M → Measure ℝ≥0) [∀ m, IsProbabilityMeasure (Λ m)]
variable (priorPhi : ∀ m, Measure (Φ m)) [∀ m, IsProbabilityMeasure (priorPhi m)]

private lemma mdpBellmanRaw_mono_of_step {R : AssetState Φ → AssetState Φ → Prop}
    (hγ₀ : 0 ≤ γ) (hcost : ∀ m, cPM m ≤ cCM m)
    (hdeg : ∀ ⦃x y⦄, R x y → ∀ m, (x m).1 ≤ (y m).1)
    {v : AssetState Φ → ℝ}
    (hk : ∀ a ⦃x y⦄, R x y →
      ∫ h', v h' ∂mdpStepKernel ν Λ priorPhi a x ≤ ∫ h', v h' ∂mdpStepKernel ν Λ priorPhi a y)
    {x y : AssetState Φ} (hxy : R x y) :
    mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v x ≤
      mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v y := by
  rw [mdpBellmanRaw_apply, mdpBellmanRaw_apply]; refine Finset.le_inf' _ _ fun a ha ↦ ?_
  refine (Finset.inf'_le _ (networkActionFinset_anti (hdeg hxy) ha)).trans ?_
  rw [mdpActionValue_apply, mdpActionValue_apply]
  exact add_le_add (maintenanceCost_mono_deg (hdeg hxy) hcost a)
    (mul_le_mul_of_nonneg_left (hk a hxy) hγ₀)

private lemma measurable_and_bounded_iterate_zero (n : ℕ) :
    Measurable ((mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi)^[n] 0) ∧
      ∃ B : ℝ, ∀ h, |((mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi)^[n] 0) h| ≤ B := by
  induction n with
  | zero => exact ⟨measurable_const, 0, fun _ ↦ by simp⟩
  | succ n ih =>
    obtain ⟨hm, B, hB⟩ := ih; rw [Function.iterate_succ_apply']
    exact ⟨measurable_mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi hm hB,
      (|cST| + ∑ m : Fin M, max |cPM m| |cCM m|) + |γ| * B,
      fun h ↦ abs_mdpBellmanRaw_le ξ cPM cCM cST γ ν Λ priorPhi hm hB h⟩

private lemma iterate_mdpBellmanRaw_zero_mono_of_step {R : AssetState Φ → AssetState Φ → Prop}
    (hstep : ∀ {v : AssetState Φ → ℝ}, Measurable v → (∃ B, ∀ h, |v h| ≤ B) →
      (∀ ⦃h₁ h₂⦄, R h₁ h₂ → v h₁ ≤ v h₂) →
      ∀ ⦃x y⦄, R x y → mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v x ≤
        mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v y)
    (n : ℕ) {x y : AssetState Φ} (hxy : R x y) :
    (mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi)^[n] 0 x ≤
      (mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi)^[n] 0 y := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    obtain ⟨hm, hB⟩ := measurable_and_bounded_iterate_zero ξ cPM cCM cST γ ν Λ priorPhi n
    simpa only [Function.iterate_succ_apply'] using hstep hm hB (fun _ _ h ↦ ih h) hxy

/-- The Bellman operator preserves monotonicity under `DegMoreSevere` (`0 ≤ γ`, `cPM ≤ cCM`). -/
theorem mdpBellmanRaw_mono_degMoreSevere (hγ₀ : 0 ≤ γ) (hcost : ∀ m, cPM m ≤ cCM m)
    {v : AssetState Φ → ℝ} (hv : Measurable v) {B : ℝ} (hb : ∀ h, |v h| ≤ B)
    (hv_mono : ∀ ⦃h₁ h₂ : AssetState Φ⦄, DegMoreSevere h₁ h₂ → v h₁ ≤ v h₂)
    {x y : AssetState Φ} (hxy : DegMoreSevere x y) :
    mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v x ≤
      mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v y :=
  mdpBellmanRaw_mono_of_step ξ cPM cCM cST γ ν Λ priorPhi hγ₀ hcost
    (fun _ _ h m ↦ (degMoreSevere_iff.mp h m).1)
    (fun a _ _ h ↦ integral_mdpStepKernel_le_of_degMoreSevere ν Λ priorPhi a h hv hb hv_mono) hxy

/-- Every zero-initialized value-iteration iterate `V^n` is monotone under `DegMoreSevere`. -/
theorem iterate_mdpBellmanRaw_zero_mono_degMoreSevere (hγ₀ : 0 ≤ γ) (hcost : ∀ m, cPM m ≤ cCM m)
    (n : ℕ) {x y : AssetState Φ} (hxy : DegMoreSevere x y) :
    (mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi)^[n] 0 x ≤
      (mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi)^[n] 0 y :=
  iterate_mdpBellmanRaw_zero_mono_of_step ξ cPM cCM cST γ ν Λ priorPhi
    (fun hm ⟨_, hB⟩ hmono _ _ h ↦
      mdpBellmanRaw_mono_degMoreSevere ξ cPM cCM cST γ ν Λ priorPhi hγ₀ hcost hm hB hmono h) n hxy

/-- The optimal value function `V*` is monotone under `DegMoreSevere`. -/
theorem mdpOptimalValue_mono_degMoreSevere {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hcost : ∀ m, cPM m ≤ cCM m) {x y : AssetState Φ} (hxy : DegMoreSevere x y) :
    mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x ≤
      mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi y :=
  le_of_tendsto_of_tendsto
    (tendsto_valueIteration_zero_mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x)
    (tendsto_valueIteration_zero_mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi y)
    (Eventually.of_forall fun n ↦
      iterate_mdpBellmanRaw_zero_mono_degMoreSevere ξ cPM cCM cST γ ν Λ priorPhi hγ₀ hcost n hxy)

/-- The Bellman operator preserves monotonicity under `ParamMoreSevere`. -/
theorem mdpBellmanRaw_mono_paramMoreSevere (hγ₀ : 0 ≤ γ) (hcost : ∀ m, cPM m ≤ cCM m)
    (hnonneg : ∀ m (ϕ : Φ m), ν m ϕ (Set.Iio 0) = 0)
    {v : AssetState Φ → ℝ} (hv : Measurable v) {B : ℝ} (hb : ∀ h, |v h| ≤ B)
    (hv_mono : ∀ ⦃h₁ h₂ : AssetState Φ⦄, ParamMoreSevere ν h₁ h₂ → v h₁ ≤ v h₂)
    {x y : AssetState Φ} (hxy : ParamMoreSevere ν x y) :
    mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v x ≤
      mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v y :=
  mdpBellmanRaw_mono_of_step ξ cPM cCM cST γ ν Λ priorPhi hγ₀ hcost (fun _ _ h m ↦ (h m).1)
    (fun a _ _ h ↦
      integral_mdpStepKernel_le_of_paramMoreSevere ν Λ priorPhi hnonneg a h hv hb hv_mono) hxy

/-- Every zero-initialized value-iteration iterate `V^n` is monotone under `ParamMoreSevere`. -/
theorem iterate_mdpBellmanRaw_zero_mono_paramMoreSevere (hγ₀ : 0 ≤ γ) (hcost : ∀ m, cPM m ≤ cCM m)
    (hnonneg : ∀ m (ϕ : Φ m), ν m ϕ (Set.Iio 0) = 0)
    (n : ℕ) {x y : AssetState Φ} (hxy : ParamMoreSevere ν x y) :
    (mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi)^[n] 0 x ≤
      (mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi)^[n] 0 y :=
  iterate_mdpBellmanRaw_zero_mono_of_step ξ cPM cCM cST γ ν Λ priorPhi
    (fun hm ⟨_, hB⟩ hmono _ _ h ↦
      mdpBellmanRaw_mono_paramMoreSevere ξ cPM cCM cST γ ν Λ priorPhi hγ₀ hcost hnonneg hm hB
        hmono h) n hxy

/-- The optimal value function `V*` is monotone under `ParamMoreSevere`. -/
theorem mdpOptimalValue_mono_paramMoreSevere {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hcost : ∀ m, cPM m ≤ cCM m) (hnonneg : ∀ m (ϕ : Φ m), ν m ϕ (Set.Iio 0) = 0)
    {x y : AssetState Φ} (hxy : ParamMoreSevere ν x y) :
    mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x ≤
      mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi y :=
  le_of_tendsto_of_tendsto
    (tendsto_valueIteration_zero_mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x)
    (tendsto_valueIteration_zero_mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi y)
    (Eventually.of_forall fun n ↦
      iterate_mdpBellmanRaw_zero_mono_paramMoreSevere ξ cPM cCM cST γ ν Λ priorPhi hγ₀ hcost
        hnonneg n hxy)

end ValueMonotonicity

section TwoAssetBellman

variable {Φ : Fin 2 → Set ℝ} (ξ cPM cCM : Fin 2 → ℝ) (cST γ : ℝ)
variable (ν : ∀ m, Kernel (Φ m) ℝ) [∀ m, IsMarkovKernel (ν m)]
variable (Λ : Fin 2 → Measure ℝ≥0) [∀ m, IsProbabilityMeasure (Λ m)]
variable (priorPhi : ∀ m, Measure (Φ m)) [∀ m, IsProbabilityMeasure (priorPhi m)]

private lemma fin2_action_eq (a : Fin 2 → Bool) : a = ![a 0, a 1] := by
  funext i; fin_cases i <;> rfl

/-- Explicit four-case Bellman operator formula for a two-asset network (`M = 2`). -/
theorem mdpBellmanRaw_two_eq_cases (v : AssetState Φ → ℝ) (h : AssetState Φ) :
    let E : (Fin 2 → Bool) → ℝ := fun a ↦ ∫ h', v h' ∂mdpStepKernel ν Λ priorPhi a h
    mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v h =
      if ξ 0 ≤ (h 0).1 then
        if ξ 1 ≤ (h 1).1 then cST + cCM 0 + cCM 1 + γ * E ![true, true]
        else cST + cCM 0 + min (γ * E ![true, false]) (cPM 1 + γ * E ![true, true])
      else if ξ 1 ≤ (h 1).1 then
        cST + cCM 1 + min (γ * E ![false, true]) (cPM 0 + γ * E ![true, true])
      else min (γ * E ![false, false]) (min (cST + cPM 0 + γ * E ![true, false])
        (min (cST + cPM 1 + γ * E ![false, true])
          (cST + cPM 0 + cPM 1 + γ * E ![true, true]))) := by
  intro E
  have hQ : ∀ b₀ b₁ : Bool, mdpActionValue ξ cPM cCM cST γ ν Λ priorPhi v h ![b₀, b₁] =
      (if b₀ = true ∨ b₁ = true then cST else 0) +
        ((if b₀ = true then if ξ 0 ≤ (h 0).1 then cCM 0 else cPM 0 else 0) +
          (if b₁ = true then if ξ 1 ≤ (h 1).1 then cCM 1 else cPM 1 else 0)) +
        γ * E ![b₀, b₁] := fun b₀ b₁ ↦ by
    rw [mdpActionValue_apply, maintenanceCost_apply, Fin.sum_univ_two]
    have hex : (∃ m : Fin 2, (![b₀, b₁] : Fin 2 → Bool) m = true) ↔ b₀ = true ∨ b₁ = true := by
      simp [Fin.exists_fin_two]
    simp only [hex, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; rfl
  rw [mdpBellmanRaw_apply]; split_ifs with h0 h1 h1'
  · have hS : networkActionFinset ξ h = {![true, true]} := by
      ext a; rw [mem_networkActionFinset_iff, Finset.mem_singleton, Fin.forall_fin_two]
      exact ⟨fun ha ↦ by rw [fin2_action_eq a, ha.1 h0, ha.2 h1], by rintro rfl; simp⟩
    rw [Finset.inf'_congr _ hS (fun _ _ ↦ rfl), Finset.inf'_singleton, hQ]
    simp only [h0, h1, ↓reduceIte, or_self]; ring
  · have hS : networkActionFinset ξ h = {![true, false], ![true, true]} := by
      ext a; rw [mem_networkActionFinset_iff, Finset.mem_insert, Finset.mem_singleton,
        Fin.forall_fin_two]
      exact ⟨fun ha ↦ by rw [fin2_action_eq a, ha.1 h0]; cases a 1 <;> simp, by
        rintro (rfl | rfl) <;> simp [h1]⟩
    rw [Finset.inf'_congr _ hS (fun _ _ ↦ rfl), Finset.inf'_insert (Finset.singleton_nonempty _),
      Finset.inf'_singleton, hQ, hQ]
    simp only [h0, h1, ↓reduceIte, Bool.false_eq_true, or_false, or_self, add_zero]
    change min (cST + cCM 0 + γ * E ![true, false])
      (cST + (cCM 0 + cPM 1) + γ * E ![true, true]) = _
    rw [add_min]; congr 1; ring
  · have hS : networkActionFinset ξ h = {![false, true], ![true, true]} := by
      ext a; rw [mem_networkActionFinset_iff, Finset.mem_insert, Finset.mem_singleton,
        Fin.forall_fin_two]
      exact ⟨fun ha ↦ by rw [fin2_action_eq a, ha.2 h1']; cases a 0 <;> simp, by
        rintro (rfl | rfl) <;> simp [h0]⟩
    rw [Finset.inf'_congr _ hS (fun _ _ ↦ rfl), Finset.inf'_insert (Finset.singleton_nonempty _),
      Finset.inf'_singleton, hQ, hQ]
    simp only [h0, h1', ↓reduceIte, Bool.false_eq_true, false_or, or_self, zero_add]
    change min (cST + cCM 1 + γ * E ![false, true])
      (cST + (cPM 0 + cCM 1) + γ * E ![true, true]) = _
    rw [add_min]; congr 1; ring
  · have hS : networkActionFinset ξ h =
        {![false, false], ![true, false], ![false, true], ![true, true]} := by
      ext a; rw [mem_networkActionFinset_iff, Fin.forall_fin_two]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ ↦ by rw [fin2_action_eq a]; cases a 0 <;> cases a 1 <;> simp,
        fun _ ↦ ⟨fun h0'' ↦ absurd h0'' h0, fun h1'' ↦ absurd h1'' h1'⟩⟩
    rw [Finset.inf'_congr _ hS (fun _ _ ↦ rfl), Finset.inf'_insert (Finset.insert_nonempty _ _),
      Finset.inf'_insert (Finset.insert_nonempty _ _),
      Finset.inf'_insert (Finset.singleton_nonempty _), Finset.inf'_singleton, hQ, hQ, hQ, hQ]
    simp only [h0, h1', ↓reduceIte, Bool.false_eq_true, or_false, false_or, or_self, add_zero,
      zero_add]
    congr 1; congr 1; congr 1; ring

/-- Explicit four-case Bellman optimality equation for `mdpOptimalValue` with `M = 2` assets. -/
theorem mdpOptimalValue_two_eq_cases {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (h : AssetState Φ) :
    let V := mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi
    let E : (Fin 2 → Bool) → ℝ := fun a ↦ ∫ h', V h' ∂mdpStepKernel ν Λ priorPhi a h
    V h =
      if ξ 0 ≤ (h 0).1 then
        if ξ 1 ≤ (h 1).1 then cST + cCM 0 + cCM 1 + γ * E ![true, true]
        else cST + cCM 0 + min (γ * E ![true, false]) (cPM 1 + γ * E ![true, true])
      else if ξ 1 ≤ (h 1).1 then
        cST + cCM 1 + min (γ * E ![false, true]) (cPM 0 + γ * E ![true, true])
      else min (γ * E ![false, false]) (min (cST + cPM 0 + γ * E ![true, false])
        (min (cST + cPM 1 + γ * E ![false, true])
          (cST + cPM 0 + cPM 1 + γ * E ![true, true]))) := by
  dsimp only
  have hraw := mdpBellmanRaw_two_eq_cases ξ cPM cCM cST γ ν Λ priorPhi
    (mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi) h
  dsimp only at hraw; rw [mdpBellmanRaw_apply] at hraw
  exact (mdpOptimalValue_eq_bellman ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h).trans
    ((Finset.inf'_congr _ rfl fun a _ ↦
      mdpOptimalQ_def ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h a).trans hraw)

end TwoAssetBellman

/-! ### 4. Structural Monotonicity in Degradation Levels and Parameters -/

section MainTheorems

variable {M : ℕ} {Φ : Fin M → Set ℝ}
variable (ξ cPM cCM : Fin M → ℝ) (cST : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
variable (ν : ∀ m, Kernel (Φ m) ℝ) [∀ m, IsMarkovKernel (ν m)]
variable (Λ : Fin M → Measure ℝ≥0) [∀ m, IsProbabilityMeasure (Λ m)]
variable (priorPhi : ∀ m, Measure (Φ m)) [∀ m, IsProbabilityMeasure (priorPhi m)]

private lemma optimalQ_eq_value_of_isMinOn {h : AssetState Φ} {aStar : Fin M → Bool}
    (hmem : aStar ∈ networkActionSet ξ h)
    (hmin : IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h)
      (networkActionSet ξ h) aStar) :
    mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h aStar =
      mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h := by
  obtain ⟨⟨aY, haY_mem, haY_eq⟩, _⟩ := isLeast_mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h
  exact le_antisymm ((isMinOn_iff.mp hmin aY haY_mem).trans_eq haY_eq)
    (mdpOptimalValue_le_mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi hmem)

private lemma isMinOn_mdpOptimalAction (h : AssetState Φ) :
    IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h) (networkActionSet ξ h)
      (mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h) :=
  isMinOn_iff.mpr fun _ ha ↦ by
    rw [mdpOptimalQ_mdpOptimalAction]
    exact mdpOptimalValue_le_mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi ha

/-- One-step `Q`-difference inequality under increased degradation on maintained assets. -/
theorem mdpOptimalQ_sub_le_of_degMoreSevere (hcost : ∀ m, cPM m ≤ cCM m)
    {x y : AssetState Φ} {aStar a : Fin M → Bool} (hparams : ∀ m, (x m).2 = (y m).2)
    (htrue : ∀ m, aStar m = true → (x m).1 ≤ (y m).1)
    (hfalse : ∀ m, aStar m = false → (y m).1 = (x m).1) (ha : a ∈ networkActionSet ξ y) :
    mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x a -
        mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x aStar ≤
      mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi y a -
        mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi y aStar := by
  have hxy : DegMoreSevere x y := degMoreSevere_iff.mpr fun m ↦ by
    cases hb : aStar m <;> [exact ⟨(hfalse m hb).ge, hparams m⟩; exact ⟨htrue m hb, hparams m⟩]
  have hcost_eq := maintenanceCost_sub_eq_of_eq_of_false cST (cPM := cPM) (cCM := cCM)
    (fun m ↦ (degMoreSevere_iff.mp hxy m).1) (fun m hb ↦ (hfalse m hb).symm) ha
  have hstep_eq := mdpStepKernel_congr_of_false ν Λ priorPhi (a := aStar) (x := y) (y := x)
    fun m hb ↦ Prod.ext (hfalse m hb) (hparams m).symm
  obtain ⟨B, _, hB⟩ := exists_abs_mdpOptimalValue_le ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi
  have hval_le := integral_mdpStepKernel_le_of_degMoreSevere ν Λ priorPhi a hxy
    (measurable_mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi) hB
    (fun _ _ h ↦ mdpOptimalValue_mono_degMoreSevere ξ cPM cCM cST ν Λ priorPhi hγ₀ hγ₁ hcost h)
  rw [mdpOptimalQ_apply, mdpOptimalQ_apply, mdpOptimalQ_apply, mdpOptimalQ_apply, hstep_eq]
  have hmul := mul_le_mul_of_nonneg_left hval_le hγ₀; linarith

/-- Monotonicity of optimal maintenance actions in degradation levels: if `aStar` is optimal at
`x` and `y` increases degradation only on maintained coordinates (`aStar m = true`) with unchanged
parameters, then `aStar` remains feasible and optimal at `y`. -/
theorem isMinOn_mdpOptimalQ_of_degMoreSevere (hcost : ∀ m, cPM m ≤ cCM m)
    {x y : AssetState Φ} {aStar : Fin M → Bool} (haStar_mem : aStar ∈ networkActionSet ξ x)
    (haStar_min : IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x)
      (networkActionSet ξ x) aStar) (hparams : ∀ m, (x m).2 = (y m).2)
    (htrue : ∀ m, aStar m = true → (x m).1 ≤ (y m).1)
    (hfalse : ∀ m, aStar m = false → (y m).1 = (x m).1) :
    aStar ∈ networkActionSet ξ y ∧
      IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi y)
        (networkActionSet ξ y) aStar ∧
      mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi y aStar =
        mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi y := by
  have hdeg : ∀ m, (x m).1 ≤ (y m).1 := fun m ↦ by
    cases hb : aStar m <;> [exact (hfalse m hb).ge; exact htrue m hb]
  have haStar_y : aStar ∈ networkActionSet ξ y := mem_networkActionSet_iff.mpr fun m hmy ↦ by
    cases hb : aStar m
    · rw [hfalse m hb] at hmy; exact hb ▸ (mem_networkActionSet_iff.mp haStar_mem) m hmy
    · rfl
  have hmin_y : IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi y)
      (networkActionSet ξ y) aStar := isMinOn_iff.mpr fun a ha ↦ by
    have hopt := isMinOn_iff.mp haStar_min a (networkActionSet_anti hdeg ha)
    have hdiff := mdpOptimalQ_sub_le_of_degMoreSevere ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi hcost
      hparams htrue hfalse ha
    linarith
  exact ⟨haStar_y, hmin_y,
    optimalQ_eq_value_of_isMinOn ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi haStar_y hmin_y⟩

/-- Equality `Q*(y, a*(x)) = Q*(y, a*(y))` for any optimal action `aStarY` at `y`. -/
theorem mdpOptimalQ_eq_of_degMoreSevere (hcost : ∀ m, cPM m ≤ cCM m)
    {x y : AssetState Φ} {aStar aStarY : Fin M → Bool} (haStar_mem : aStar ∈ networkActionSet ξ x)
    (haStar_min : IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x)
      (networkActionSet ξ x) aStar) (haStarY_mem : aStarY ∈ networkActionSet ξ y)
    (haStarY_min : IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi y)
      (networkActionSet ξ y) aStarY) (hparams : ∀ m, (x m).2 = (y m).2)
    (htrue : ∀ m, aStar m = true → (x m).1 ≤ (y m).1)
    (hfalse : ∀ m, aStar m = false → (y m).1 = (x m).1) :
    mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi y aStar =
      mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi y aStarY := by
  obtain ⟨haStar_y, hmin_y, _⟩ := isMinOn_mdpOptimalQ_of_degMoreSevere ξ cPM cCM cST hγ₀ hγ₁ ν Λ
    priorPhi hcost haStar_mem haStar_min hparams htrue hfalse
  exact le_antisymm (isMinOn_iff.mp hmin_y aStarY haStarY_mem)
    (isMinOn_iff.mp haStarY_min aStar haStar_y)

/-- Degradation-level monotonicity specialized to `mdpOptimalAction`. -/
theorem mdpOptimalAction_isMinOn_of_degMoreSevere (hcost : ∀ m, cPM m ≤ cCM m)
    {x y : AssetState Φ} (hparams : ∀ m, (x m).2 = (y m).2)
    (htrue : ∀ m, mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x m = true →
      (x m).1 ≤ (y m).1)
    (hfalse : ∀ m, mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x m = false →
      (y m).1 = (x m).1) :
    mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x ∈ networkActionSet ξ y ∧
      IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi y) (networkActionSet ξ y)
        (mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x) ∧
      mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi y
          (mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x) =
        mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi y :=
  isMinOn_mdpOptimalQ_of_degMoreSevere ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi hcost
    (mdpOptimalAction_mem_networkActionSet ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x)
    (isMinOn_mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x) hparams htrue hfalse

/-- State-dependent threshold structure along any maintained coordinate `m` (`aStar m = true`). -/
theorem isUpperSet_optimalAction_coord (hcost : ∀ m, cPM m ≤ cCM m)
    (x : AssetState Φ) (m : Fin M) (aStar : Fin M → Bool) (hm : aStar m = true) :
    IsUpperSet {u : ℝ | let x' := Function.update x m (u, (x m).2)
      aStar ∈ networkActionSet ξ x' ∧ IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x')
        (networkActionSet ξ x') aStar} := by
  intro u₁ u₂ hu hmem; dsimp only [Set.mem_ofPred_eq] at hmem ⊢
  have hres := isMinOn_mdpOptimalQ_of_degMoreSevere ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi hcost
    hmem.1 hmem.2 (y := Function.update x m (u₂, (x m).2))
    (fun i ↦ by by_cases hi : i = m <;> [subst hi; skip] <;> simp [Function.update_of_ne, *])
    (fun i _ ↦ by by_cases hi : i = m <;> [subst hi; skip] <;> simp [Function.update_of_ne, *])
    (fun i hif ↦ by
      have hi : i ≠ m := fun e ↦ by subst e; simp [hm] at hif
      simp [Function.update_of_ne hi])
  exact ⟨hres.1, hres.2.1⟩

/-- Single-asset (`M = 1`) control-limit structure: the maintenance region is an upper set in `ℝ`
containing `Set.Ici (ξ 0)`. -/
theorem singleAsset_threshold_policy {Φ : Fin 1 → Set ℝ}
    (ξ cPM cCM : Fin 1 → ℝ) (cST : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ν : ∀ m, Kernel (Φ m) ℝ) [∀ m, IsMarkovKernel (ν m)]
    (Λ : Fin 1 → Measure ℝ≥0) [∀ m, IsProbabilityMeasure (Λ m)]
    (priorPhi : ∀ m, Measure (Φ m)) [∀ m, IsProbabilityMeasure (priorPhi m)]
    (hcost : ∀ m, cPM m ≤ cCM m) (p : ℝ≥0 × Φ 0) :
    let st : ℝ → AssetState Φ := fun u m ↦ by rw [Fin.eq_zero m]; exact (u, p)
    let S : Set ℝ := {u : ℝ | IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi (st u))
      (networkActionSet ξ (st u)) (fun _ ↦ true)}
    IsUpperSet S ∧ Set.Ici (ξ 0) ⊆ S := by
  intro st S; refine ⟨fun u₁ u₂ hu hmem ↦ ?_, fun u hu ↦ ?_⟩
  · exact (isMinOn_mdpOptimalQ_of_degMoreSevere ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi hcost
      (x := st u₁) (y := st u₂) (aStar := fun _ ↦ true) (true_mem_networkActionSet ξ _) hmem
      (fun m ↦ by fin_cases m; rfl) (fun m _ ↦ by fin_cases m; exact hu)
      (fun _ hf ↦ by cases hf)).2.1
  · rw [Set.mem_ofPred_eq, isMinOn_iff]; intro a ha
    rw [show a = fun _ ↦ true from funext fun m ↦ by
      fin_cases m; exact (mem_networkActionSet_iff.mp ha) 0 hu]

/-- One-step `Q`-difference inequality under stochastically more severe shock parameters on
maintained assets. -/
theorem mdpOptimalQ_sub_le_of_paramMoreSevere (hcost : ∀ m, cPM m ≤ cCM m)
    (hnonneg : ∀ m (ϕ : Φ m), ν m ϕ (Set.Iio 0) = 0)
    {x x' : AssetState Φ} {aStar a : Fin M → Bool} (hdeg : ∀ m, (x' m).1 = (x m).1)
    (htrue : ∀ m, aStar m = true →
      (x m).2.1 ≤ (x' m).2.1 ∧ IsStochasticallyDominated (ν m (x m).2.2) (ν m (x' m).2.2))
    (hfalse : ∀ m, aStar m = false → x' m = x m) :
    mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x a -
        mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x aStar ≤
      mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x' a -
        mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x' aStar := by
  have hxx' : ParamMoreSevere ν x x' := fun m ↦ by
    cases hb : aStar m
    · rw [hfalse m hb]; exact ⟨le_rfl, le_rfl, IsStochasticallyDominated.refl _⟩
    · obtain ⟨hr, hν⟩ := htrue m hb; exact ⟨(hdeg m).ge, hr, hν⟩
  have hcost_a := maintenanceCost_congr_deg ξ cPM cCM cST hdeg a
  have hcost_aStar := maintenanceCost_congr_deg ξ cPM cCM cST hdeg aStar
  have hstep_eq := mdpStepKernel_congr_of_false ν Λ priorPhi hfalse
  obtain ⟨B, _, hB⟩ := exists_abs_mdpOptimalValue_le ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi
  have hval_le := integral_mdpStepKernel_le_of_paramMoreSevere ν Λ priorPhi hnonneg a hxx'
    (measurable_mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi) hB
    (fun _ _ h ↦ mdpOptimalValue_mono_paramMoreSevere ξ cPM cCM cST ν Λ priorPhi hγ₀ hγ₁ hcost
      hnonneg h)
  rw [mdpOptimalQ_apply, mdpOptimalQ_apply, mdpOptimalQ_apply, mdpOptimalQ_apply,
    hcost_a, hcost_aStar, hstep_eq]
  have hmul := mul_le_mul_of_nonneg_left hval_le hγ₀; linarith

/-- Monotonicity of optimal maintenance actions in degradation parameters (stochastic-dominance
form): increasing arrival rates and shock distributions in the usual stochastic order on
maintained assets preserves optimality of `aStar`. -/
theorem isMinOn_mdpOptimalQ_of_paramMoreSevere (hcost : ∀ m, cPM m ≤ cCM m)
    (hnonneg : ∀ m (ϕ : Φ m), ν m ϕ (Set.Iio 0) = 0)
    {x x' : AssetState Φ} {aStar : Fin M → Bool} (haStar_mem : aStar ∈ networkActionSet ξ x)
    (haStar_min : IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x)
      (networkActionSet ξ x) aStar) (hdeg : ∀ m, (x' m).1 = (x m).1)
    (htrue : ∀ m, aStar m = true →
      (x m).2.1 ≤ (x' m).2.1 ∧ IsStochasticallyDominated (ν m (x m).2.2) (ν m (x' m).2.2))
    (hfalse : ∀ m, aStar m = false → x' m = x m) :
    aStar ∈ networkActionSet ξ x' ∧
      IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x')
        (networkActionSet ξ x') aStar ∧
      mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x' aStar =
        mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x' := by
  have hact_eq : networkActionSet ξ x' = networkActionSet ξ x := networkActionSet_congr_deg hdeg
  have haStar_x' : aStar ∈ networkActionSet ξ x' := hact_eq.symm ▸ haStar_mem
  have hmin_x' : IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x')
      (networkActionSet ξ x') aStar := isMinOn_iff.mpr fun a ha ↦ by
    have hopt := isMinOn_iff.mp haStar_min a (hact_eq ▸ ha)
    have hdiff := mdpOptimalQ_sub_le_of_paramMoreSevere ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi
      hcost hnonneg hdeg htrue hfalse (a := a)
    linarith
  exact ⟨haStar_x', hmin_x',
    optimalQ_eq_value_of_isMinOn ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi haStar_x' hmin_x'⟩

/-- Monotonicity of optimal maintenance actions in ordered degradation parameters `λ` and `ϕ`
when the shock-size kernel `ν m` is stochastically monotone in `ϕ`. -/
theorem isMinOn_mdpOptimalQ_of_le_params (hcost : ∀ m, cPM m ≤ cCM m)
    (hnonneg : ∀ m (ϕ : Φ m), ν m ϕ (Set.Iio 0) = 0)
    (hstoch : ∀ m (ϕ₁ ϕ₂ : Φ m), ϕ₁ ≤ ϕ₂ → IsStochasticallyDominated (ν m ϕ₁) (ν m ϕ₂))
    {x x' : AssetState Φ} {aStar : Fin M → Bool} (haStar_mem : aStar ∈ networkActionSet ξ x)
    (haStar_min : IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x)
      (networkActionSet ξ x) aStar) (hdeg : ∀ m, (x' m).1 = (x m).1)
    (htrue : ∀ m, aStar m = true → (x m).2.1 ≤ (x' m).2.1 ∧ (x m).2.2 ≤ (x' m).2.2)
    (hfalse : ∀ m, aStar m = false → x' m = x m) :
    aStar ∈ networkActionSet ξ x' ∧
      IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x')
        (networkActionSet ξ x') aStar ∧
      mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x' aStar =
        mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x' :=
  isMinOn_mdpOptimalQ_of_paramMoreSevere ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi hcost hnonneg
    haStar_mem haStar_min hdeg
    (fun m hm ↦ ⟨(htrue m hm).1, hstoch m _ _ (htrue m hm).2⟩) hfalse

/-- Equality `Q*(x', a*(x)) = Q*(x', a*(x'))` for any optimal action `aStarX'` at `x'`. -/
theorem mdpOptimalQ_eq_of_le_params (hcost : ∀ m, cPM m ≤ cCM m)
    (hnonneg : ∀ m (ϕ : Φ m), ν m ϕ (Set.Iio 0) = 0)
    (hstoch : ∀ m (ϕ₁ ϕ₂ : Φ m), ϕ₁ ≤ ϕ₂ → IsStochasticallyDominated (ν m ϕ₁) (ν m ϕ₂))
    {x x' : AssetState Φ} {aStar aStarX' : Fin M → Bool}
    (haStar_mem : aStar ∈ networkActionSet ξ x)
    (haStar_min : IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x)
      (networkActionSet ξ x) aStar) (haStarX'_mem : aStarX' ∈ networkActionSet ξ x')
    (haStarX'_min : IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x')
      (networkActionSet ξ x') aStarX') (hdeg : ∀ m, (x' m).1 = (x m).1)
    (htrue : ∀ m, aStar m = true → (x m).2.1 ≤ (x' m).2.1 ∧ (x m).2.2 ≤ (x' m).2.2)
    (hfalse : ∀ m, aStar m = false → x' m = x m) :
    mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x' aStar =
      mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x' aStarX' := by
  obtain ⟨haStar_x', hmin_x', _⟩ := isMinOn_mdpOptimalQ_of_le_params ξ cPM cCM cST hγ₀ hγ₁ ν Λ
    priorPhi hcost hnonneg hstoch haStar_mem haStar_min hdeg htrue hfalse
  exact le_antisymm (isMinOn_iff.mp hmin_x' aStarX' haStarX'_mem)
    (isMinOn_iff.mp haStarX'_min aStar haStar_x')

/-- Parameter monotonicity specialized to `mdpOptimalAction`. -/
theorem mdpOptimalAction_isMinOn_of_le_params (hcost : ∀ m, cPM m ≤ cCM m)
    (hnonneg : ∀ m (ϕ : Φ m), ν m ϕ (Set.Iio 0) = 0)
    (hstoch : ∀ m (ϕ₁ ϕ₂ : Φ m), ϕ₁ ≤ ϕ₂ → IsStochasticallyDominated (ν m ϕ₁) (ν m ϕ₂))
    {x x' : AssetState Φ} (hdeg : ∀ m, (x' m).1 = (x m).1)
    (htrue : ∀ m, mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x m = true →
      (x m).2.1 ≤ (x' m).2.1 ∧ (x m).2.2 ≤ (x' m).2.2)
    (hfalse : ∀ m, mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x m = false →
      x' m = x m) :
    mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x ∈ networkActionSet ξ x' ∧
      IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x') (networkActionSet ξ x')
        (mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x) ∧
      mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x'
          (mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x) =
        mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x' :=
  isMinOn_mdpOptimalQ_of_le_params ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi hcost hnonneg hstoch
    (mdpOptimalAction_mem_networkActionSet ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x)
    (isMinOn_mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x) hdeg htrue hfalse

end MainTheorems

/-! ### 5. Geometric-Shock Specialization and Concrete M = 2 Witness -/

/-- Success probability `p(ϕ) = 1 - exp ϕ ∈ (0, 1)` for a geometric natural parameter `ϕ < 0`. -/
noncomputable def geomProbOfNatParam (ϕ : Set.Iio (0 : ℝ)) : unitInterval :=
  ⟨1 - Real.exp ϕ.1, sub_nonneg.mpr (Real.exp_le_one_iff.mpr ϕ.2.le),
    sub_le_self 1 (Real.exp_pos ϕ.1).le⟩

/-- Equational unfolding of `geomProbOfNatParam`. -/
theorem geomProbOfNatParam_def (ϕ : Set.Iio (0 : ℝ)) :
    (geomProbOfNatParam ϕ : ℝ) = 1 - Real.exp ϕ.1 := by rfl

/-- Real coercion formula for `geomProbOfNatParam`. -/
@[simp, grind =] theorem geomProbOfNatParam_coe (ϕ : Set.Iio (0 : ℝ)) :
    (geomProbOfNatParam ϕ : ℝ) = 1 - Real.exp ϕ.1 := by rfl

/-- Strict positivity `0 < geomProbOfNatParam ϕ` for every `ϕ < 0`. -/
theorem geomProbOfNatParam_pos (ϕ : Set.Iio (0 : ℝ)) : 0 < (geomProbOfNatParam ϕ : ℝ) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr ϕ.2)

/-- Strict upper bound `geomProbOfNatParam ϕ < 1` for every `ϕ < 0`. -/
theorem geomProbOfNatParam_lt_one (ϕ : Set.Iio (0 : ℝ)) : (geomProbOfNatParam ϕ : ℝ) < 1 :=
  sub_lt_self 1 (Real.exp_pos ϕ.1)

/-- Geometric shock-size Markov kernel on `Set.Iio (0 : ℝ)`, sending `ϕ` to the `Nat.cast`
pushforward of `geometricMeasure (1 - exp ϕ)`. -/
noncomputable def geomShockKernel : Kernel (Set.Iio (0 : ℝ)) ℝ where
  toFun ϕ := (geometricMeasure (geomProbOfNatParam ϕ)).map (Nat.cast : ℕ → ℝ)
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun ϕ : Set.Iio (0 : ℝ) ↦
          ((geometricMeasure (geomProbOfNatParam ϕ)).map (Nat.cast : ℕ → ℝ)) s) =
        fun ϕ ↦ ∑' n : ℕ, if (n : ℝ) ∈ s then
            ENNReal.ofReal ((Real.exp ϕ.1) ^ n * (1 - Real.exp ϕ.1)) else 0 := funext fun ϕ ↦ by
      have hp : geomProbOfNatParam ϕ ≠ 0 :=
        fun h0 ↦ (geomProbOfNatParam_pos ϕ).ne' (congrArg Subtype.val h0)
      rw [Measure.map_apply (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)) hs,
        geometricMeasure_eq hp, Measure.sum_apply _ (hs.preimage measurable_from_top)]
      refine tsum_congr fun n ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hs.preimage measurable_from_top),
        Set.indicator]
      simp only [Set.mem_preimage, geomProbOfNatParam_coe, sub_sub_cancel, Pi.one_apply]
      split_ifs <;> simp
    rw [heq]; refine Measurable.tsum fun n ↦ ?_
    by_cases hn : (n : ℝ) ∈ s
    · simp only [hn, ↓reduceIte]
      have hexp := Real.measurable_exp.comp
        (measurable_subtype_coe : Measurable (Subtype.val : Set.Iio (0 : ℝ) → ℝ))
      exact ENNReal.measurable_ofReal.comp ((hexp.pow_const n).mul (measurable_const.sub hexp))
    · simp only [hn, ↓reduceIte]; exact measurable_const

/-- Equational unfolding of `geomShockKernel`. -/
theorem geomShockKernel_def (ϕ : Set.Iio (0 : ℝ)) :
    geomShockKernel ϕ = (geometricMeasure (geomProbOfNatParam ϕ)).map (Nat.cast : ℕ → ℝ) := by rfl

/-- Evaluation formula for `geomShockKernel`. -/
@[simp, grind =] theorem geomShockKernel_apply (ϕ : Set.Iio (0 : ℝ)) :
    geomShockKernel ϕ = (geometricMeasure (geomProbOfNatParam ϕ)).map (Nat.cast : ℕ → ℝ) := by rfl

/-- `geomShockKernel` is a Markov kernel on `Set.Iio (0 : ℝ)`. -/
instance instIsMarkovKernelGeomShockKernel : IsMarkovKernel geomShockKernel :=
  ⟨fun _ ↦ (Measure.isProbabilityMeasure_map_iff
    (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable).mpr inferInstance⟩

/-- Geometric shocks supported on `ℕ` assign zero probability to `(-∞, 0)`. -/
theorem geomShockKernel_Iio_zero_eq_zero (ϕ : Set.Iio (0 : ℝ)) :
    geomShockKernel ϕ (Set.Iio 0) = 0 := by
  rw [geomShockKernel_apply,
    Measure.map_apply (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)) measurableSet_Iio,
    show (Nat.cast : ℕ → ℝ) ⁻¹' Set.Iio 0 = ∅ from by ext n; simp, measure_empty]

/-- Stochastic monotonicity of `geomShockKernel` in the natural parameter `ϕ ∈ (-∞, 0)`. -/
theorem isStochasticallyDominated_geomShockKernel {ϕ₁ ϕ₂ : Set.Iio (0 : ℝ)} (hϕ : ϕ₁ ≤ ϕ₂) :
    IsStochasticallyDominated (geomShockKernel ϕ₁) (geomShockKernel ϕ₂) :=
  isStochasticallyDominated_map_natCast_geometricMeasure (geomProbOfNatParam_pos ϕ₂)
    (sub_le_sub_left (Real.exp_le_exp.mpr hϕ) 1)

/-- Parameter monotonicity specialized to geometric shock sizes on `Set.Iio (0 : ℝ)`, discharging
nonnegativity and stochastic dominance automatically. -/
theorem isMinOn_mdpOptimalQ_geometric {M : ℕ}
    (ξ cPM cCM : Fin M → ℝ) (cST : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Λ : Fin M → Measure ℝ≥0) [∀ m, IsProbabilityMeasure (Λ m)]
    (priorPhi : Fin M → Measure (Set.Iio (0 : ℝ))) [∀ m, IsProbabilityMeasure (priorPhi m)]
    (hcost : ∀ m, cPM m ≤ cCM m)
    {x x' : AssetState (fun _ : Fin M ↦ Set.Iio (0 : ℝ))} {aStar : Fin M → Bool}
    (haStar_mem : aStar ∈ networkActionSet ξ x)
    (haStar_min : IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁
        (fun _ ↦ geomShockKernel) Λ priorPhi x) (networkActionSet ξ x) aStar)
    (hdeg : ∀ m, (x' m).1 = (x m).1)
    (htrue : ∀ m, aStar m = true → (x m).2.1 ≤ (x' m).2.1 ∧ (x m).2.2 ≤ (x' m).2.2)
    (hfalse : ∀ m, aStar m = false → x' m = x m) :
    aStar ∈ networkActionSet ξ x' ∧
      IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ (fun _ ↦ geomShockKernel) Λ priorPhi x')
        (networkActionSet ξ x') aStar ∧
      mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ (fun _ ↦ geomShockKernel) Λ priorPhi x' aStar =
        mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ (fun _ ↦ geomShockKernel) Λ priorPhi x' :=
  isMinOn_mdpOptimalQ_of_le_params ξ cPM cCM cST hγ₀ hγ₁ (fun _ ↦ geomShockKernel) Λ priorPhi
    hcost (fun _ ↦ geomShockKernel_Iio_zero_eq_zero)
    (fun _ _ _ h ↦ isStochasticallyDominated_geomShockKernel h)
    haStar_mem haStar_min hdeg htrue hfalse

/-- Gamma rate prior `Gamma(11.11, 1 / 0.09)` pushed forward to `ℝ≥0`. -/
noncomputable def instanceI1RatePrior : Measure ℝ≥0 :=
  (gammaMeasure (1111 / 100) (100 / 9)).map Real.toNNReal

/-- Equational unfolding of `instanceI1RatePrior`. -/
theorem instanceI1RatePrior_def :
    instanceI1RatePrior = (gammaMeasure (1111 / 100) (100 / 9)).map Real.toNNReal := by rfl

/-- `instanceI1RatePrior` is a probability measure. -/
instance instIsProbabilityMeasureInstanceI1RatePrior : IsProbabilityMeasure instanceI1RatePrior :=
  (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr
    (isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num))

/-- Conjugate natural-parameter geometric shock prior on `Set.Iio (0 : ℝ)` with hyperparameters
`(a₀, b₀) = (4999.5, 4998.5)`, whose pushforward under `ϕ ↦ 1 - Real.exp ϕ` is Table 1's
`Beta(4999.5, 4999.5)` prior. -/
noncomputable def instanceI1ShockPrior : Measure (Set.Iio (0 : ℝ)) :=
  Measure.comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ)
    ((volume.restrict (Set.Iio (0 : ℝ))).withDensity (fun ϕ ↦ ENNReal.ofReal
      (geomExpFamilyPriorDensity (9999 / 2) (9997 / 2) ϕ / beta (9997 / 2 + 1) (9999 / 2))))

/-- Equational unfolding of `instanceI1ShockPrior`. -/
theorem instanceI1ShockPrior_def :
    instanceI1ShockPrior = Measure.comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ)
      ((volume.restrict (Set.Iio (0 : ℝ))).withDensity (fun ϕ ↦ ENNReal.ofReal
        (geomExpFamilyPriorDensity (9999 / 2) (9997 / 2) ϕ /
          beta (9997 / 2 + 1) (9999 / 2)))) := by rfl

/-- `instanceI1ShockPrior` is a probability measure. -/
instance instIsProbabilityMeasureInstanceI1ShockPrior :
    IsProbabilityMeasure instanceI1ShockPrior := by
  let μ : Measure ℝ := (volume.restrict (Set.Iio (0 : ℝ))).withDensity (fun ϕ ↦ ENNReal.ofReal
    (geomExpFamilyPriorDensity (9999 / 2) (9997 / 2) ϕ / beta (9997 / 2 + 1) (9999 / 2)))
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_withDensity_geomExpFamilyPriorDensity (by norm_num) (by norm_num)
  refine ⟨?_⟩
  rw [instanceI1ShockPrior_def, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Iio).measurableSet_image.mpr hs)
    μ MeasurableSet.univ, show (Subtype.val : Set.Iio (0 : ℝ) → ℝ) '' Set.univ = Set.Iio (0 : ℝ)
      from by ext r; simp]
  have hcompl : μ (Set.Iio (0 : ℝ))ᶜ = 0 := by
    change ((volume.restrict (Set.Iio (0 : ℝ))).withDensity _) (Set.Iio (0 : ℝ))ᶜ = 0
    rw [withDensity_apply _ measurableSet_Iio.compl,
      Measure.restrict_restrict measurableSet_Iio.compl, Set.compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have huniv := measure_add_measure_compl (μ := μ) (s := Set.Iio (0 : ℝ)) measurableSet_Iio
  rwa [hcompl, add_zero, hprob.measure_univ] at huniv

/-- Intended-domain non-vacuity witness on a two-asset geometric-shock MDP (`ξ = (20, 20)`,
`cPM = (1, 1)`, `cCM = (5, 5)`, `cST = 1`, `γ = 99 / 100`, Gamma rate priors, natural-parameter
geometric shock priors): exhibits distinct states `x ≠ y` and `x ≠ x'` where asset `0` is
actively maintained (`aStar 0 = true`) and both degradation-level and parameter monotonicity apply
nontrivially. -/
theorem geometric_twoAsset_monotonicity_witness :
    let Φ : Fin 2 → Set ℝ := fun _ ↦ Set.Iio (0 : ℝ)
    let ξ : Fin 2 → ℝ := fun _ ↦ 20
    let cPM : Fin 2 → ℝ := fun _ ↦ 1
    let cCM : Fin 2 → ℝ := fun _ ↦ 5
    let cST : ℝ := 1
    let γ : ℝ := 99 / 100
    let hγ₀ : 0 ≤ γ := by norm_num
    let hγ₁ : γ < 1 := by norm_num
    let Λ : Fin 2 → Measure ℝ≥0 := fun _ ↦ instanceI1RatePrior
    let priorPhi : Fin 2 → Measure (Set.Iio (0 : ℝ)) := fun _ ↦ instanceI1ShockPrior
    let ν : ∀ m : Fin 2, Kernel (Φ m) ℝ := fun _ ↦ geomShockKernel
    ∃ (x y x' : AssetState Φ),
      let aStar := mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x
      aStar 0 = true ∧ x ≠ y ∧ x ≠ x' ∧
        aStar ∈ networkActionSet ξ y ∧
        IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi y)
          (networkActionSet ξ y) aStar ∧
        aStar ∈ networkActionSet ξ x' ∧
        IsMinOn (mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x')
          (networkActionSet ξ x') aStar := by
  intro Φ ξ cPM cCM cST γ hγ₀ hγ₁ Λ priorPhi ν
  let ϕLow : Set.Iio (0 : ℝ) := ⟨-1, by norm_num⟩
  let ϕHigh : Set.Iio (0 : ℝ) := ⟨-1 / 2, by norm_num⟩
  let x : AssetState Φ := ![((20 : ℝ), (1 : ℝ≥0), ϕLow), ((0 : ℝ), (1 : ℝ≥0), ϕLow)]
  let y : AssetState Φ := ![((25 : ℝ), (1 : ℝ≥0), ϕLow), ((0 : ℝ), (1 : ℝ≥0), ϕLow)]
  let x' : AssetState Φ := ![((20 : ℝ), (2 : ℝ≥0), ϕHigh), ((0 : ℝ), (1 : ℝ≥0), ϕLow)]
  refine ⟨x, y, x', ?_⟩; dsimp only
  have ha0 : mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x 0 = true :=
    (mem_networkActionSet_iff.mp
      (mdpOptimalAction_mem_networkActionSet ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x)) 0
      (by simp [ξ, x])
  have hcost : ∀ m : Fin 2, cPM m ≤ cCM m := fun _ ↦ by norm_num [cPM, cCM]
  have hthm1 := mdpOptimalAction_isMinOn_of_degMoreSevere ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi
    hcost (x := x) (y := y) (fun m ↦ by fin_cases m <;> rfl)
    (fun m _ ↦ by fin_cases m <;> norm_num [x, y])
    (fun m hm ↦ by fin_cases m <;> [exact absurd (ha0.symm.trans hm) (by decide); rfl])
  have hthm2 := isMinOn_mdpOptimalQ_geometric ξ cPM cCM cST hγ₀ hγ₁ Λ priorPhi hcost
    (x := x) (x' := x')
    (mdpOptimalAction_mem_networkActionSet ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x)
    (isMinOn_mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi x)
    (fun m ↦ by fin_cases m <;> rfl)
    (fun m _ ↦ by
      fin_cases m
      · exact ⟨by norm_num [x, x'], show (-1 : ℝ) ≤ -1 / 2 by norm_num⟩
      · exact ⟨le_rfl, le_rfl⟩)
    (fun m hm ↦ by fin_cases m <;> [exact absurd (ha0.symm.trans hm) (by decide); rfl])
  exact ⟨ha0, fun h ↦ by
      have h0 := congrArg (fun s : AssetState Φ ↦ (s 0).1) h; norm_num [x, y] at h0,
    fun h ↦ by
      have h0 := congrArg (fun s : AssetState Φ ↦ (s 0).2.1) h; norm_num [x, x'] at h0,
    hthm1.1, hthm1.2.1, hthm2.1, hthm2.2.1⟩

end Papers.arxiv_2410_18246
