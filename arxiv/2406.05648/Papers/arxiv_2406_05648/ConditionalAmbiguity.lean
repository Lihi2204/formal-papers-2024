module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Shapiro, Yan Li,
   "Distributionally robust stochastic optimal control", arXiv:2406.05648,
   https://arxiv.org/abs/2406.05648. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Papers.arxiv_2406_05648.DynamicEquations
public import Papers.arxiv_2406_05648.RiskFoundations

import Mathlib.Topology.Compactness.Compact

/-!
# Conditional Probability Kernels, Conditional Risk Ambiguity Sets, and Continuity Regimes

Recursive regular probability kernels disintegrating a reference probability law on finite-horizon
disturbance trajectories, conditional cumulative distribution functions, conditional Value-at-Risk
and Average Value-at-Risk with dual representation, conditional Wasserstein ambiguity balls,
continuity regimes for history-independent ambiguity sets and finite disturbance supports, and a
two-stage counterexample showing that upper hemicontinuity alone does not ensure continuity or
semicontinuity of the dynamic programming value functions (`arXiv:2406.05648`), formalized under
standard Lean axioms.

## Main declarations

- `prefixDistLaw`, `jointPrefixStageLaw`, `fst_jointPrefixStageLaw`, `condDistKernel`,
  `condDistProbMeasure`, `condDistKernel_disintegration`, `condDistKernel_disintegration_real`.
- `sliceAppendRV`, `condRvCdf`, `condVarRisk`, `condAvarRisk`, `condAvarAmbiguitySet`,
  `condAvarRisk_eq_drRiskFunctional`, `condWassersteinAmbiguitySet`,
  `mem_condWassersteinAmbiguitySet_self`, `isClosed_condWassersteinAmbiguitySet`,
  `convex_condWassersteinAmbiguitySet`, `isConvexValuedAmbiguity_condWassersteinAmbiguitySet`.
- `isContinuousAmbiguity_of_const_ambiguity`, `continuous_pureValueFun_of_const_ambiguity`,
  `continuous_randValueFun_of_const_ambiguity`, `isContinuousAmbiguity_const_wasserstein`,
  `isContinuousAmbiguity_of_finite_distElem`, `continuous_pureValueFun_of_finite_distElem`,
  `continuous_randValueFun_of_finite_distElem`, `isContinuousAmbiguity_condAvar_of_finite_distElem`,
  `exists_counterexample_uhc_ambiguity_not_semicontinuous`.

## Source correspondence

- `\eqref{depen-3}`: `prefixDistLaw`, `jointPrefixStageLaw`, `condDistKernel`,
  `condDistProbMeasure`, `condDistKernel_disintegration`, `condDistKernel_disintegration_real`.
- `\eqref{funcrepres}`: `sliceAppendRV`, `condRvCdf`, `condVarRisk`, `condAvarRisk`,
  `condAvarAmbiguitySet`, `condAvarRisk_eq_drRiskFunctional`, `condWassersteinAmbiguitySet`,
  `mem_condWassersteinAmbiguitySet_self`, `isClosed_condWassersteinAmbiguitySet`,
  `convex_condWassersteinAmbiguitySet`.
- Continuity regimes and upper-hemicontinuous counterexample:
  `isContinuousAmbiguity_of_const_ambiguity`, `continuous_pureValueFun_of_const_ambiguity`,
  `continuous_randValueFun_of_const_ambiguity`, `isContinuousAmbiguity_of_finite_distElem`,
  `continuous_pureValueFun_of_finite_distElem`, `continuous_randValueFun_of_finite_distElem`,
  `exists_counterexample_uhc_ambiguity_not_semicontinuous`.
-/

@[expose] public section

namespace Papers.arxiv_2406_05648

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-! ### Recursive Regular Probability Kernels and Disintegration -/

namespace StochasticControlProblem

variable {T : ℕ} (P : StochasticControlProblem T)

/-- Marginal probability law $\mathbb{P}_{[k]}$ of the prefix disturbance history $\xi_{[k]}$
induced by a reference probability measure $\mathbb{P}$ on $\Xi_{[T]}$. -/
noncomputable def prefixDistLaw (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T)))
    (k : Fin (T + 1)) : ProbabilityMeasure (P.DistHistory k) :=
  ⟨(P_ref : Measure (P.DistHistory (Fin.last T))).map (P.truncateHistory (k := k)),
    (Measure.isProbabilityMeasure_map_iff (P.measurable_truncateHistory k).aemeasurable).mpr
      inferInstance⟩

/-- Definitional equality for `prefixDistLaw`. -/
lemma prefixDistLaw_def (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T)))
    (k : Fin (T + 1)) :
    P.prefixDistLaw P_ref k =
      ⟨(P_ref : Measure (P.DistHistory (Fin.last T))).map (P.truncateHistory (k := k)),
        (Measure.isProbabilityMeasure_map_iff (P.measurable_truncateHistory k).aemeasurable).mpr
          inferInstance⟩ := rfl

/-- Underlying measure of `prefixDistLaw P_ref k`. -/
@[simp, grind =]
lemma coe_prefixDistLaw (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T)))
    (k : Fin (T + 1)) :
    (P.prefixDistLaw P_ref k : Measure (P.DistHistory k)) =
      (P_ref : Measure (P.DistHistory (Fin.last T))).map (P.truncateHistory (k := k)) := rfl

/-- At the terminal stage `Fin.last T`, `prefixDistLaw` recovers `P_ref`. -/
@[simp, grind =]
theorem prefixDistLaw_last (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) :
    P.prefixDistLaw P_ref (Fin.last T) = P_ref := by
  ext1
  rw [coe_prefixDistLaw]
  have htr : P.truncateHistory (k := Fin.last T) = id := funext P.truncateHistory_last
  rw [htr, Measure.map_id]

/-- Joint marginal law of $(\xi_{[t-1]}, \xi_t)$ on `P.DistHistory t.castSucc × P.DistElem t`
obtained by pushing `prefixDistLaw P_ref t.succ` forward along
`(appendHistoryMeasurableEquiv t).symm`. -/
noncomputable def jointPrefixStageLaw (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T)))
    (t : Fin T) : ProbabilityMeasure (P.DistHistory t.castSucc × P.DistElem t) :=
  ⟨(P.prefixDistLaw P_ref t.succ : Measure (P.DistHistory t.succ)).map
      (P.appendHistoryMeasurableEquiv t).symm,
    (Measure.isProbabilityMeasure_map_iff
      (P.appendHistoryMeasurableEquiv t).symm.measurable.aemeasurable).mpr inferInstance⟩

/-- Definitional equality for `jointPrefixStageLaw`. -/
lemma jointPrefixStageLaw_def (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T)))
    (t : Fin T) :
    P.jointPrefixStageLaw P_ref t =
      ⟨(P.prefixDistLaw P_ref t.succ : Measure (P.DistHistory t.succ)).map
          (P.appendHistoryMeasurableEquiv t).symm,
        (Measure.isProbabilityMeasure_map_iff
          (P.appendHistoryMeasurableEquiv t).symm.measurable.aemeasurable).mpr inferInstance⟩ := rfl

/-- Underlying measure of `jointPrefixStageLaw P_ref t`. -/
@[simp, grind =]
lemma coe_jointPrefixStageLaw (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T)))
    (t : Fin T) :
    (P.jointPrefixStageLaw P_ref t :
        Measure (P.DistHistory t.castSucc × P.DistElem t)) =
      (P.prefixDistLaw P_ref t.succ : Measure (P.DistHistory t.succ)).map
        (P.appendHistoryMeasurableEquiv t).symm := rfl

/-- The first marginal of `jointPrefixStageLaw P_ref t` coincides with
`prefixDistLaw P_ref t.castSucc`. -/
theorem fst_jointPrefixStageLaw (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T)))
    (t : Fin T) :
    (P.jointPrefixStageLaw P_ref t :
        Measure (P.DistHistory t.castSucc × P.DistElem t)).fst =
      (P.prefixDistLaw P_ref t.castSucc : Measure (P.DistHistory t.castSucc)) := by
  rw [coe_jointPrefixStageLaw, Measure.fst,
    Measure.map_map measurable_fst (P.appendHistoryMeasurableEquiv t).symm.measurable,
    coe_prefixDistLaw,
    Measure.map_map (measurable_fst.comp (P.appendHistoryMeasurableEquiv t).symm.measurable)
      (P.measurable_truncateHistory t.succ)]
  rfl

/-- Regular conditional probability kernel $\mathbb{P}_t^{\xi_{[t-1]}}$ of $\xi_t$ given
$\xi_{[t-1]}$ extracted via standard Borel disintegration of `jointPrefixStageLaw P_ref t`. -/
noncomputable def condDistKernel (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (t : Fin T) :
    ProbabilityTheory.Kernel (P.DistHistory t.castSucc) (P.DistElem t) :=
  have : Nonempty (P.DistElem t) := hP.nonempty_distElem t
  have : PolishSpace (P.DistElem t) := hP.polishSpace_distElem t
  (P.jointPrefixStageLaw P_ref t :
    Measure (P.DistHistory t.castSucc × P.DistElem t)).condKernel

/-- Definitional equality for `condDistKernel`. -/
lemma condDistKernel_def (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (t : Fin T) :
    P.condDistKernel hP P_ref t =
      let _ : Nonempty (P.DistElem t) := hP.nonempty_distElem t
      let _ : PolishSpace (P.DistElem t) := hP.polishSpace_distElem t
      (P.jointPrefixStageLaw P_ref t :
        Measure (P.DistHistory t.castSucc × P.DistElem t)).condKernel := rfl

instance instIsMarkovKernelCondDistKernel (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (t : Fin T) :
    ProbabilityTheory.IsMarkovKernel (P.condDistKernel hP P_ref t) := by
  rw [condDistKernel_def]
  have : Nonempty (P.DistElem t) := hP.nonempty_distElem t
  have : PolishSpace (P.DistElem t) := hP.polishSpace_distElem t
  infer_instance

/-- Conditional probability measure $\mathbb{P}_t^{\xi_{[t-1]}} \in \mathcal{P}(\Xi_t)$ given
history $h = \xi_{[t-1]}$. -/
noncomputable def condDistProbMeasure (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (t : Fin T)
    (h : P.DistHistory t.castSucc) : ProbabilityMeasure (P.DistElem t) :=
  ⟨P.condDistKernel hP P_ref t h, inferInstance⟩

/-- Definitional equality for `condDistProbMeasure`. -/
lemma condDistProbMeasure_def (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (t : Fin T)
    (h : P.DistHistory t.castSucc) :
    P.condDistProbMeasure hP P_ref t h = ⟨P.condDistKernel hP P_ref t h, inferInstance⟩ := rfl

/-- Underlying measure of `condDistProbMeasure hP P_ref t h`. -/
@[simp, grind =]
lemma coe_condDistProbMeasure (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (t : Fin T)
    (h : P.DistHistory t.castSucc) :
    (P.condDistProbMeasure hP P_ref t h : Measure (P.DistElem t)) =
      P.condDistKernel hP P_ref t h := rfl

/-- **Disintegration identity for the recursive regular probability kernel**: for all measurable
sets $A \subseteq \Xi_{[t-1]}$ and $B \subseteq \Xi_t$,
$\mathbb{P}_{[t]}(A \times B) =
\int_A \mathbb{P}_t^{\xi_{[t-1]}}(B)\,d\mathbb{P}_{[t-1]}(\xi_{[t-1]})$. -/
theorem condDistKernel_disintegration (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (t : Fin T)
    {A : Set (P.DistHistory t.castSucc)} (hA : MeasurableSet A)
    {B : Set (P.DistElem t)} (hB : MeasurableSet B) :
    (P.jointPrefixStageLaw P_ref t :
        Measure (P.DistHistory t.castSucc × P.DistElem t)) (A ×ˢ B) =
      ∫⁻ h in A, P.condDistKernel hP P_ref t h B
        ∂(P.prefixDistLaw P_ref t.castSucc : Measure (P.DistHistory t.castSucc)) := by
  have : Nonempty (P.DistElem t) := hP.nonempty_distElem t
  have : PolishSpace (P.DistElem t) := hP.polishSpace_distElem t
  let ρ : Measure (P.DistHistory t.castSucc × P.DistElem t) :=
    (P.jointPrefixStageLaw P_ref t : Measure _)
  have hdis : ρ.fst ⊗ₘ ρ.condKernel = ρ := Measure.disintegrate ρ ρ.condKernel
  rw [condDistKernel_def, ← P.fst_jointPrefixStageLaw P_ref t]
  change ρ (A ×ˢ B) = ∫⁻ h in A, ρ.condKernel h B ∂ρ.fst
  conv_lhs => rw [← hdis]
  exact Measure.compProd_apply_prod hA hB

/-- Real-valued (`Measure.real`) disintegration identity for the recursive regular probability
kernel: for all measurable sets $A \subseteq \Xi_{[t-1]}$ and $B \subseteq \Xi_t$,
$\mathbb{P}_{[t]}(A \times B) =
\int_A \mathbb{P}_t^{\xi_{[t-1]}}(B)\,d\mathbb{P}_{[t-1]}(\xi_{[t-1]})$. -/
theorem condDistKernel_disintegration_real (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (t : Fin T)
    {A : Set (P.DistHistory t.castSucc)} (hA : MeasurableSet A)
    {B : Set (P.DistElem t)} (hB : MeasurableSet B) :
    (P.jointPrefixStageLaw P_ref t :
        Measure (P.DistHistory t.castSucc × P.DistElem t)).real (A ×ˢ B) =
      ∫ h in A, (P.condDistProbMeasure hP P_ref t h : Measure (P.DistElem t)).real B
        ∂(P.prefixDistLaw P_ref t.castSucc : Measure (P.DistHistory t.castSucc)) := by
  rw [Measure.real, P.condDistKernel_disintegration hP P_ref t hA hB]
  have hmeas : AEMeasurable (fun h : P.DistHistory t.castSucc ↦ P.condDistKernel hP P_ref t h B)
      ((P.prefixDistLaw P_ref t.castSucc : Measure (P.DistHistory t.castSucc)).restrict A) :=
    ((P.condDistKernel hP P_ref t).measurable_coe hB).aemeasurable
  have hfin : ∀ᵐ h ∂((P.prefixDistLaw P_ref t.castSucc :
      Measure (P.DistHistory t.castSucc)).restrict A),
      P.condDistKernel hP P_ref t h B < ∞ :=
    ae_of_all _ fun h ↦ measure_lt_top _ B
  rw [← integral_toReal hmeas hfin]
  rfl

/-! ### Conditional CDF, Conditional Risk Measures, and Conditional Ambiguity Sets -/

/-- Stage-`t` slice $\xi_t \mapsto Z(\mathrm{appendHistory}(h, \xi_t))$ of a bounded random variable
`Z : BoundedRV (P.DistHistory t.succ)` given history `h : P.DistHistory t.castSucc`. -/
def sliceAppendRV {t : Fin T} (h : P.DistHistory t.castSucc)
    (Z : BoundedRV (P.DistHistory t.succ)) : BoundedRV (P.DistElem t) :=
  ⟨fun ξ ↦ Z (P.appendHistory h ξ),
    Z.measurable.comp ((P.measurable_appendHistory t).comp (measurable_const.prodMk measurable_id)),
    let ⟨M, hM⟩ := Z.exists_abs_le
    ⟨M, fun ξ ↦ hM (P.appendHistory h ξ)⟩⟩

/-- Definitional equality for `sliceAppendRV`. -/
lemma sliceAppendRV_def {t : Fin T} (h : P.DistHistory t.castSucc)
    (Z : BoundedRV (P.DistHistory t.succ)) :
    P.sliceAppendRV h Z =
      ⟨fun ξ ↦ Z (P.appendHistory h ξ),
        Z.measurable.comp
          ((P.measurable_appendHistory t).comp (measurable_const.prodMk measurable_id)),
        let ⟨M, hM⟩ := Z.exists_abs_le
        ⟨M, fun ξ ↦ hM (P.appendHistory h ξ)⟩⟩ := rfl

/-- Pointwise evaluation of `sliceAppendRV`. -/
@[simp, grind =]
lemma sliceAppendRV_apply {t : Fin T} (h : P.DistHistory t.castSucc)
    (Z : BoundedRV (P.DistHistory t.succ)) (ξ : P.DistElem t) :
    P.sliceAppendRV h Z ξ = Z (P.appendHistory h ξ) := rfl

/-- Conditional cumulative distribution function
$H_{Z \mid \xi_{[t-1]}}(z) := \mathbb{P}_t^{\xi_{[t-1]}}(Z(\xi_{[t-1]}, \cdot) \le z)$. -/
noncomputable def condRvCdf (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (t : Fin T)
    (h : P.DistHistory t.castSucc) (Z : BoundedRV (P.DistHistory t.succ)) (z : ℝ) : ℝ :=
  rvCdf (P.condDistProbMeasure hP P_ref t h) (P.sliceAppendRV h Z) z

/-- Definitional equality for `condRvCdf`. -/
lemma condRvCdf_def (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (t : Fin T)
    (h : P.DistHistory t.castSucc) (Z : BoundedRV (P.DistHistory t.succ)) :
    P.condRvCdf hP P_ref t h Z =
      rvCdf (P.condDistProbMeasure hP P_ref t h) (P.sliceAppendRV h Z) := rfl

/-- Pointwise evaluation of `condRvCdf`. -/
@[simp, grind =]
lemma condRvCdf_apply (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (t : Fin T)
    (h : P.DistHistory t.castSucc) (Z : BoundedRV (P.DistHistory t.succ)) (z : ℝ) :
    P.condRvCdf hP P_ref t h Z z =
      rvCdf (P.condDistProbMeasure hP P_ref t h) (P.sliceAppendRV h Z) z := rfl

/-- Conditional Value-at-Risk $\mathrm{V@R}_{\tau \mid \xi_{[t-1]}}(Z)$ at level `τ`. -/
noncomputable def condVarRisk (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (t : Fin T)
    (h : P.DistHistory t.castSucc) (τ : ℝ) (Z : BoundedRV (P.DistHistory t.succ)) : ℝ :=
  varRisk (P.condDistProbMeasure hP P_ref t h) τ (P.sliceAppendRV h Z)

/-- Definitional equality for `condVarRisk`. -/
lemma condVarRisk_def (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (t : Fin T)
    (h : P.DistHistory t.castSucc) (τ : ℝ) :
    P.condVarRisk hP P_ref t h τ =
      fun Z : BoundedRV (P.DistHistory t.succ) ↦
        varRisk (P.condDistProbMeasure hP P_ref t h) τ (P.sliceAppendRV h Z) := rfl

/-- Pointwise evaluation of `condVarRisk`. -/
@[simp, grind =]
lemma condVarRisk_apply (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (t : Fin T)
    (h : P.DistHistory t.castSucc) (τ : ℝ) (Z : BoundedRV (P.DistHistory t.succ)) :
    P.condVarRisk hP P_ref t h τ Z =
      varRisk (P.condDistProbMeasure hP P_ref t h) τ (P.sliceAppendRV h Z) := rfl

/-- Conditional Average Value-at-Risk
$\mathrm{AV@R}_\alpha^{\xi_{[t-1]}}(Z) := (1 - \alpha)^{-1} \int_\alpha^1
\mathrm{V@R}_{\tau \mid \xi_{[t-1]}}(Z)\,d\tau$. -/
noncomputable def condAvarRisk (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (t : Fin T)
    (h : P.DistHistory t.castSucc) (α : ℝ) (Z : BoundedRV (P.DistHistory t.succ)) : ℝ :=
  avarRisk (P.condDistProbMeasure hP P_ref t h) α (P.sliceAppendRV h Z)

/-- Definitional equality for `condAvarRisk`. -/
lemma condAvarRisk_def (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (t : Fin T)
    (h : P.DistHistory t.castSucc) (α : ℝ) :
    P.condAvarRisk hP P_ref t h α =
      fun Z : BoundedRV (P.DistHistory t.succ) ↦
        avarRisk (P.condDistProbMeasure hP P_ref t h) α (P.sliceAppendRV h Z) := rfl

/-- Pointwise evaluation of `condAvarRisk`. -/
@[simp, grind =]
lemma condAvarRisk_apply (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (t : Fin T)
    (h : P.DistHistory t.castSucc) (α : ℝ) (Z : BoundedRV (P.DistHistory t.succ)) :
    P.condAvarRisk hP P_ref t h α Z =
      avarRisk (P.condDistProbMeasure hP P_ref t h) α (P.sliceAppendRV h Z) := rfl

/-- Interval-integral formula for `condAvarRisk` when `α ∈ Set.Ico 0 1`. -/
theorem condAvarRisk_eq_intervalIntegral (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (t : Fin T)
    (h : P.DistHistory t.castSucc) {α : ℝ} (hα : α ∈ Set.Ico 0 1)
    (Z : BoundedRV (P.DistHistory t.succ)) :
    P.condAvarRisk hP P_ref t h α Z =
      (1 - α)⁻¹ * ∫ τ in α..1, P.condVarRisk hP P_ref t h τ Z :=
  avarRisk_eq_intervalIntegral (P.condDistProbMeasure hP P_ref t h) hα (P.sliceAppendRV h Z)

/-- Conditional $\mathrm{AV@R}_\alpha$ ambiguity multifunction assigning to `(t, h)` the
Radon–Nikodym ambiguity ball around `P.condDistProbMeasure hP P_ref t h`. -/
noncomputable def condAvarAmbiguitySet (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (α : ℝ) :
    P.AmbiguityMultifunction :=
  fun t h ↦ avarAmbiguitySet (P.condDistProbMeasure hP P_ref t h) α

/-- Definitional equality for `condAvarAmbiguitySet`. -/
lemma condAvarAmbiguitySet_def (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (α : ℝ) :
    P.condAvarAmbiguitySet hP P_ref α =
      fun t h ↦ avarAmbiguitySet (P.condDistProbMeasure hP P_ref t h) α := rfl

/-- Evaluation of `condAvarAmbiguitySet` at stage `t` and history `h`. -/
@[simp, grind =]
lemma condAvarAmbiguitySet_apply (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (α : ℝ) (t : Fin T)
    (h : P.DistHistory t.castSucc) :
    P.condAvarAmbiguitySet hP P_ref α t h =
      avarAmbiguitySet (P.condDistProbMeasure hP P_ref t h) α := rfl

/-- For `α ∈ Set.Ico 0 1`, the conditional distribution `P.condDistProbMeasure hP P_ref t h` belongs
to `P.condAvarAmbiguitySet hP P_ref α t h`. -/
theorem mem_condAvarAmbiguitySet_self (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) {α : ℝ} (hα : α ∈ Set.Ico 0 1)
    (t : Fin T) (h : P.DistHistory t.castSucc) :
    P.condDistProbMeasure hP P_ref t h ∈ P.condAvarAmbiguitySet hP P_ref α t h :=
  mem_avarAmbiguitySet_self (P.condDistProbMeasure hP P_ref t h) hα

/-- `P.condAvarAmbiguitySet hP P_ref α t h` is nonempty for `α ∈ Set.Ico 0 1`. -/
theorem nonempty_condAvarAmbiguitySet (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) {α : ℝ} (hα : α ∈ Set.Ico 0 1)
    (t : Fin T) (h : P.DistHistory t.castSucc) :
    (P.condAvarAmbiguitySet hP P_ref α t h).Nonempty :=
  nonempty_avarAmbiguitySet (P.condDistProbMeasure hP P_ref t h) hα

/-- Convexity of the measure images of `P.condAvarAmbiguitySet hP P_ref α`. -/
theorem isConvexValuedAmbiguity_condAvarAmbiguitySet (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (α : ℝ) :
    P.IsConvexValuedAmbiguity (P.condAvarAmbiguitySet hP P_ref α) :=
  fun t h ↦ convex_avarAmbiguitySet (P.condDistProbMeasure hP P_ref t h) α

/-- **Conditional dual representation of Average Value-at-Risk**: for `α ∈ Set.Ico 0 1`,
`condAvarRisk` equals the distributionally robust risk functional over `condAvarAmbiguitySet`. -/
theorem condAvarRisk_eq_drRiskFunctional (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (t : Fin T)
    (h : P.DistHistory t.castSucc) {α : ℝ} (hα : α ∈ Set.Ico 0 1)
    (Z : BoundedRV (P.DistHistory t.succ)) :
    P.condAvarRisk hP P_ref t h α Z =
      drRiskFunctional (P.condAvarAmbiguitySet hP P_ref α t h) (P.sliceAppendRV h Z) :=
  avarRisk_eq_drRiskFunctional_avarAmbiguitySet
    (P.condDistProbMeasure hP P_ref t h) hα (P.sliceAppendRV h Z)

/-- Conditional Wasserstein ambiguity multifunction assigning to `(t, h)` the `p`-Wasserstein
ball of radius `r t : ℝ≥0` centered at `P.condDistProbMeasure hP P_ref t h`. -/
noncomputable def condWassersteinAmbiguitySet (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (p : ℝ≥0∞) (r : Fin T → ℝ≥0) :
    P.AmbiguityMultifunction :=
  fun t h ↦ wassersteinAmbiguitySet p (P.condDistProbMeasure hP P_ref t h) (r t)

/-- Definitional equality for `condWassersteinAmbiguitySet`. -/
lemma condWassersteinAmbiguitySet_def (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (p : ℝ≥0∞) (r : Fin T → ℝ≥0) :
    P.condWassersteinAmbiguitySet hP P_ref p r =
      fun t h ↦ wassersteinAmbiguitySet p (P.condDistProbMeasure hP P_ref t h) (r t) := rfl

/-- Evaluation of `condWassersteinAmbiguitySet` at stage `t` and history `h`. -/
@[simp, grind =]
lemma condWassersteinAmbiguitySet_apply (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (p : ℝ≥0∞) (r : Fin T → ℝ≥0)
    (t : Fin T) (h : P.DistHistory t.castSucc) :
    P.condWassersteinAmbiguitySet hP P_ref p r t h =
      wassersteinAmbiguitySet p (P.condDistProbMeasure hP P_ref t h) (r t) := rfl

/-- The conditional distribution `P.condDistProbMeasure hP P_ref t h` belongs to
`P.condWassersteinAmbiguitySet hP P_ref p r t h` for every `r : Fin T → ℝ≥0`. -/
theorem mem_condWassersteinAmbiguitySet_self (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (p : ℝ≥0∞) (r : Fin T → ℝ≥0)
    (t : Fin T) (h : P.DistHistory t.castSucc) :
    P.condDistProbMeasure hP P_ref t h ∈ P.condWassersteinAmbiguitySet hP P_ref p r t h :=
  mem_wassersteinAmbiguitySet_self p (P.condDistProbMeasure hP P_ref t h) (r t)

/-- `P.condWassersteinAmbiguitySet hP P_ref p r t h` is nonempty for every `r : Fin T → ℝ≥0`. -/
theorem nonempty_condWassersteinAmbiguitySet (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (p : ℝ≥0∞) (r : Fin T → ℝ≥0)
    (t : Fin T) (h : P.DistHistory t.castSucc) :
    (P.condWassersteinAmbiguitySet hP P_ref p r t h).Nonempty :=
  ⟨P.condDistProbMeasure hP P_ref t h, P.mem_condWassersteinAmbiguitySet_self hP P_ref p r t h⟩

/-- Weak closedness of every fiber of `P.condWassersteinAmbiguitySet hP P_ref p r`. -/
theorem isClosed_condWassersteinAmbiguitySet (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) (p : ℝ≥0∞)
    (r : Fin T → ℝ≥0) (t : Fin T) (h : P.DistHistory t.castSucc) :
    IsClosed (P.condWassersteinAmbiguitySet hP P_ref p r t h) := by
  have : PolishSpace (P.DistElem t) := hP.polishSpace_distElem t
  exact isClosed_wassersteinAmbiguitySet p (P.condDistProbMeasure hP P_ref t h) (r t)

/-- Convexity of the measure image of `P.condWassersteinAmbiguitySet hP P_ref p r t h` for
`1 ≤ p` and `p ≠ ∞`. -/
theorem convex_condWassersteinAmbiguitySet (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp_top : p ≠ ∞) (r : Fin T → ℝ≥0) (t : Fin T) (h : P.DistHistory t.castSucc) :
    Convex ℝ≥0 (((↑) : ProbabilityMeasure (P.DistElem t) → Measure (P.DistElem t)) ''
      P.condWassersteinAmbiguitySet hP P_ref p r t h) := by
  have : PolishSpace (P.DistElem t) := hP.polishSpace_distElem t
  exact convex_wassersteinAmbiguitySet hp1 hp_top (P.condDistProbMeasure hP P_ref t h) (r t)

/-- Convexity of `P.condWassersteinAmbiguitySet hP P_ref p r` across all stages and histories. -/
theorem isConvexValuedAmbiguity_condWassersteinAmbiguitySet (hP : P.IsCompactContinuousProblem)
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp_top : p ≠ ∞) (r : Fin T → ℝ≥0) :
    P.IsConvexValuedAmbiguity (P.condWassersteinAmbiguitySet hP P_ref p r) :=
  fun t h ↦ P.convex_condWassersteinAmbiguitySet hP P_ref hp1 hp_top r t h

/-! ### Continuity Regimes for Ambiguity Multifunctions -/

/-- **Regime 1 (History-independent ambiguity sets)**: any stagewise ambiguity multifunction
`fun t _ ↦ PSet t` with nonempty closed fibers `PSet t` satisfies `P.IsContinuousAmbiguity`. -/
theorem isContinuousAmbiguity_of_const_ambiguity
    {PSet : ∀ t : Fin T, Set (ProbabilityMeasure (P.DistElem t))}
    (hne : ∀ t : Fin T, (PSet t).Nonempty) (hcl : ∀ t : Fin T, IsClosed (PSet t)) :
    P.IsContinuousAmbiguity (fun t _ ↦ PSet t) :=
  fun t ↦ isContinuousMultifunction_const (hne t) (hcl t)

/-- Under `IsCompactContinuousProblem`, any history-independent ambiguity multifunction with
nonempty closed fibers yields jointly continuous pure Bellman value functions at every stage. -/
theorem continuous_pureValueFun_of_const_ambiguity (hP : P.IsCompactContinuousProblem)
    {PSet : ∀ t : Fin T, Set (ProbabilityMeasure (P.DistElem t))}
    (hne : ∀ t : Fin T, (PSet t).Nonempty) (hcl : ∀ t : Fin T, IsClosed (PSet t))
    (k : Fin (T + 1)) :
    Continuous (P.pureValueFun (fun t _ ↦ PSet t) k) :=
  continuous_pureValueFun hP (P.isContinuousAmbiguity_of_const_ambiguity hne hcl) k

/-- Under `IsCompactContinuousProblem`, any history-independent ambiguity multifunction with
nonempty closed fibers yields jointly continuous randomized Bellman value functions at every stage.
-/
theorem continuous_randValueFun_of_const_ambiguity (hP : P.IsCompactContinuousProblem)
    {PSet : ∀ t : Fin T, Set (ProbabilityMeasure (P.DistElem t))}
    (hne : ∀ t : Fin T, (PSet t).Nonempty) (hcl : ∀ t : Fin T, IsClosed (PSet t))
    (k : Fin (T + 1)) :
    Continuous (P.randValueFun (fun t _ ↦ PSet t) k) :=
  continuous_randValueFun hP (P.isContinuousAmbiguity_of_const_ambiguity hne hcl) k

/-- For a product reference law `Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t)`, the
stagewise Wasserstein ambiguity multifunction `fun t _ ↦ wassersteinAmbiguitySet p (Pₘ t) (r t)`
satisfies `P.IsContinuousAmbiguity` for every `p : ℝ≥0∞` and `r : Fin T → ℝ≥0`. -/
theorem isContinuousAmbiguity_const_wasserstein (hP : P.IsCompactContinuousProblem)
    (Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t)) (p : ℝ≥0∞) (r : Fin T → ℝ≥0) :
    P.IsContinuousAmbiguity (fun t _ ↦ wassersteinAmbiguitySet p (Pₘ t) (r t)) := by
  refine P.isContinuousAmbiguity_of_const_ambiguity
    (fun t ↦ nonempty_wassersteinAmbiguitySet p (Pₘ t) (r t)) (fun t ↦ ?_)
  have : PolishSpace (P.DistElem t) := hP.polishSpace_distElem t
  exact isClosed_wassersteinAmbiguitySet p (Pₘ t) (r t)

/-- **Regime 2 (Finite disturbance supports)**: when every stage disturbance support `P.DistElem t`
is finite, `P.DistHistory k` carries the discrete topology, so every ambiguity multifunction with
nonempty closed fibers satisfies `P.IsContinuousAmbiguity`. -/
theorem isContinuousAmbiguity_of_finite_distElem (hfin : ∀ t : Fin T, Finite (P.DistElem t))
    {M : P.AmbiguityMultifunction}
    (hne : ∀ (t : Fin T) (h : P.DistHistory t.castSucc), (M t h).Nonempty)
    (hcl : ∀ (t : Fin T) (h : P.DistHistory t.castSucc), IsClosed (M t h)) :
    P.IsContinuousAmbiguity M := by
  intro t
  have : ∀ s : Fin t.castSucc.1, Finite (P.DistElem (P.distIndex t.castSucc s)) :=
    fun s ↦ hfin (P.distIndex t.castSucc s)
  have : Finite (P.DistHistory t.castSucc) := Pi.finite
  exact isContinuousMultifunction_of_discreteTopology (hne t) (hcl t)

/-- Under `IsCompactContinuousProblem` and finite stage disturbance supports, the pure Bellman
value functions are jointly continuous for any ambiguity multifunction with nonempty closed fibers.
-/
theorem continuous_pureValueFun_of_finite_distElem (hP : P.IsCompactContinuousProblem)
    (hfin : ∀ t : Fin T, Finite (P.DistElem t)) {M : P.AmbiguityMultifunction}
    (hne : ∀ (t : Fin T) (h : P.DistHistory t.castSucc), (M t h).Nonempty)
    (hcl : ∀ (t : Fin T) (h : P.DistHistory t.castSucc), IsClosed (M t h))
    (k : Fin (T + 1)) :
    Continuous (P.pureValueFun M k) :=
  continuous_pureValueFun hP (P.isContinuousAmbiguity_of_finite_distElem hfin hne hcl) k

/-- Under `IsCompactContinuousProblem` and finite stage disturbance supports, the randomized
Bellman value functions are jointly continuous for any ambiguity multifunction with nonempty closed
fibers. -/
theorem continuous_randValueFun_of_finite_distElem (hP : P.IsCompactContinuousProblem)
    (hfin : ∀ t : Fin T, Finite (P.DistElem t)) {M : P.AmbiguityMultifunction}
    (hne : ∀ (t : Fin T) (h : P.DistHistory t.castSucc), (M t h).Nonempty)
    (hcl : ∀ (t : Fin T) (h : P.DistHistory t.castSucc), IsClosed (M t h))
    (k : Fin (T + 1)) :
    Continuous (P.randValueFun M k) :=
  continuous_randValueFun hP (P.isContinuousAmbiguity_of_finite_distElem hfin hne hcl) k

/-- When all stage disturbance supports are finite and `α ∈ Set.Ico 0 1`, the conditional
$\mathrm{AV@R}_\alpha$ ambiguity multifunction `P.condAvarAmbiguitySet hP P_ref α` satisfies
`P.IsContinuousAmbiguity`. -/
theorem isContinuousAmbiguity_condAvar_of_finite_distElem (hP : P.IsCompactContinuousProblem)
    (hfin : ∀ t : Fin T, Finite (P.DistElem t))
    (P_ref : ProbabilityMeasure (P.DistHistory (Fin.last T))) {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    P.IsContinuousAmbiguity (P.condAvarAmbiguitySet hP P_ref α) := by
  refine P.isContinuousAmbiguity_of_finite_distElem hfin
    (fun t h ↦ P.nonempty_condAvarAmbiguitySet hP P_ref hα t h) (fun t h ↦ ?_)
  have : Finite (P.DistElem t) := hfin t
  exact isClosed_avarAmbiguitySet_of_fintype (P.condDistProbMeasure hP P_ref t h) hα

end StochasticControlProblem

/-! ### Counterexample: Upper Hemicontinuity Alone Does Not Imply Value Semicontinuity -/

section UpperHemicontinuityCounterexample

private noncomputable def realToEucl1 : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
  ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (EuclideanSpace.equiv (Fin 1) ℝ).symm).toHomeomorph

@[simp] private lemma realToEucl1_apply_zero (r : ℝ) : realToEucl1 r 0 = r := rfl

private lemma continuous_eucl1_zero : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
  (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous

private lemma convex_univ_probabilityMeasure (X : Type*) [MeasurableSpace X] :
    Convex ℝ≥0 (((↑) : ProbabilityMeasure X → Measure X) '' Set.univ) := by
  rintro _ ⟨P₁, -, rfl⟩ _ ⟨P₂, -, rfl⟩ a b _ _ hab
  have hab' : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by exact_mod_cast hab
  exact ⟨ProbabilityMeasure.convexComb hab' P₁ P₂, mem_univ _,
    by rw [ProbabilityMeasure.toMeasure_convexComb, ENNReal.smul_def, ENNReal.smul_def]⟩

/-- **Counterexample showing upper hemicontinuity is insufficient for value semicontinuity**:
there exists a two-stage `StochasticControlProblem 2` satisfying `IsCompactContinuousProblem` and
an ambiguity multifunction `M` with nonempty, closed, convex values that has closed graph and is
upper hemicontinuous (`UpperHemicontinuous (M t)`) at every stage `t`, yet the stage-1 pure
Bellman value function $h \mapsto \mathcal{V}_2(0, h)$ is neither lower semicontinuous nor
continuous at $h_0 = 0$. -/
theorem exists_counterexample_uhc_ambiguity_not_semicontinuous :
    ∃ (P : StochasticControlProblem 2) (M : P.AmbiguityMultifunction),
      P.IsCompactContinuousProblem ∧
      (∀ t h, (M t h).Nonempty) ∧
      (∀ t h, IsClosed (M t h)) ∧
      (∀ t, IsClosedGraphMultifunction (M t)) ∧
      (∀ t, UpperHemicontinuous (M t)) ∧
      P.IsConvexValuedAmbiguity M ∧
      ¬ LowerSemicontinuous (fun h : P.DistHistory 1 ↦ P.pureValueFun M 1 (0, h)) ∧
      ¬ Continuous (fun h : P.DistHistory 1 ↦ P.pureValueFun M 1 (0, h)) ∧
      ¬ Continuous (P.pureValueFun M 1) := by
  let I11 : Set (EuclideanSpace ℝ (Fin 1)) := realToEucl1 '' Set.Icc (-1 : ℝ) 1
  have hI11_ne : I11.Nonempty := ⟨realToEucl1 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hI11_comp : IsCompact I11 := isCompact_Icc.image realToEucl1.continuous
  let P : StochasticControlProblem 2 :=
    { stateDim := fun _ ↦ 1, ctrlDim := fun _ ↦ 1, distDim := fun _ ↦ 1,
      ctrlSet := fun _ ↦ {0}, distSet := fun _ ↦ I11,
      stageCost := fun t _ _ ξ ↦ if t = 1 then ξ 0 else 0,
      terminalCost := fun _ ↦ 0, transition := fun _ _ _ _ ↦ 0 }
  have hP : P.IsCompactContinuousProblem := by
    refine ⟨fun _ ↦ singleton_nonempty 0, fun _ ↦ isCompact_singleton, fun _ ↦ hI11_ne,
      fun _ ↦ hI11_comp, fun t ↦ ?_, continuous_const, fun _ ↦ continuous_const⟩
    change Continuous (fun q : P.StateSpace t.castSucc × P.CtrlSpace t × P.DistSpace t ↦
      if t = 1 then (q.2.2 : EuclideanSpace ℝ (Fin 1)) 0 else 0)
    by_cases ht : t = 1
    · simp only [ht, ↓reduceIte]
      exact continuous_eucl1_zero.comp continuous_snd.snd
    · simp only [ht, ↓reduceIte]
      exact continuous_const
  let ξ₀ : P.DistElem 1 := ⟨realToEucl1 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  let ξPos : P.DistElem 1 := ⟨realToEucl1 1, 1, ⟨by norm_num, le_rfl⟩, rfl⟩
  let ξNeg : P.DistElem 1 := ⟨realToEucl1 (-1), -1, ⟨le_rfl, by norm_num⟩, rfl⟩
  let δPos : ProbabilityMeasure (P.DistElem 1) :=
    ⟨Measure.dirac ξPos, Measure.dirac.isProbabilityMeasure⟩
  let δNeg : ProbabilityMeasure (P.DistElem 1) :=
    ⟨Measure.dirac ξNeg, Measure.dirac.isProbabilityMeasure⟩
  let idx0 : Fin (1 : Fin 3).1 := ⟨0, Nat.zero_lt_one⟩
  let M : P.AmbiguityMultifunction := fun t ↦ match t with
    | ⟨0, _⟩ => fun _ ↦ Set.univ
    | ⟨1, _⟩ => fun h ↦
        if ((h idx0).1 0 : ℝ) = 0 then Set.univ
        else if (0 : ℝ) < ((h idx0).1 0 : ℝ) then {δNeg}
        else {δPos}
  have hM_ne (t : Fin 2) (h : P.DistHistory t.castSucc) : (M t h).Nonempty := by
    fin_cases t
    · exact ⟨⟨Measure.dirac (hP.nonempty_distElem 0).some, Measure.dirac.isProbabilityMeasure⟩,
        mem_univ _⟩
    · dsimp only [M]; split_ifs
      · exact ⟨δPos, mem_univ _⟩
      · exact singleton_nonempty _
      · exact singleton_nonempty _
  have hM_cg (t : Fin 2) : IsClosedGraphMultifunction (M t) := by
    fin_cases t
    · exact isClosed_univ.preimage continuous_snd
    · rw [isClosedGraphMultifunction_iff]
      change IsClosed {p : P.DistHistory 1 × ProbabilityMeasure (P.DistElem 1) | p.2 ∈ M 1 p.1}
      have heq : {p : P.DistHistory 1 × ProbabilityMeasure (P.DistElem 1) | p.2 ∈ M 1 p.1} =
          {p | ((p.1 idx0).1 0 : ℝ) = 0} ∪
          ({p | (0 : ℝ) ≤ ((p.1 idx0).1 0 : ℝ)} ∩ {p | p.2 = δNeg}) ∪
          ({p | ((p.1 idx0).1 0 : ℝ) ≤ 0} ∩ {p | p.2 = δPos}) := by
        ext ⟨h, Pt⟩
        simp only [M, mem_ofPred_eq, mem_union, mem_inter_iff]
        split_ifs with h0 hpos
        · exact ⟨fun _ ↦ Or.inl (Or.inl h0), fun _ ↦ mem_univ _⟩
        · exact ⟨fun hPt ↦ Or.inl (Or.inr ⟨hpos.le, hPt⟩), fun hmem ↦ by
            rcases hmem with (h0' | ⟨_, hPt⟩) | ⟨hle, _⟩
            · exact absurd h0' h0
            · exact hPt
            · linarith⟩
        · have hneg : ((h idx0).1 0 : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
          exact ⟨fun hPt ↦ Or.inr ⟨hneg.le, hPt⟩, fun hmem ↦ by
            rcases hmem with (h0' | ⟨hge, _⟩) | ⟨_, hPt⟩
            · exact absurd h0' h0
            · linarith
            · exact hPt⟩
      rw [heq]
      have hcoord : Continuous (fun p : P.DistHistory 1 × ProbabilityMeasure (P.DistElem 1) ↦
          ((p.1 idx0).1 0 : ℝ)) :=
        continuous_eucl1_zero.comp (continuous_subtype_val.comp
          ((continuous_apply idx0).comp continuous_fst))
      exact ((isClosed_eq hcoord continuous_const).union
        ((isClosed_le continuous_const hcoord).inter
          (isClosed_eq continuous_snd continuous_const))).union
        ((isClosed_le hcoord continuous_const).inter
          (isClosed_eq continuous_snd continuous_const))
  have hM_cl (t : Fin 2) (h : P.DistHistory t.castSucc) : IsClosed (M t h) :=
    (hM_cg t).isClosed_apply h
  have hM_uhc (t : Fin 2) : UpperHemicontinuous (M t) := by
    have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
    have : CompactSpace (ProbabilityMeasure (P.DistElem t)) :=
      compactSpace_probabilityMeasure (P.DistElem t)
    have : MetrizableSpace (ProbabilityMeasure (P.DistElem t)) :=
      metrizableSpace_probabilityMeasure (P.DistElem t)
    have : T2Space (ProbabilityMeasure (P.DistElem t)) := by
      let _ := metrizableSpaceMetric (ProbabilityMeasure (P.DistElem t)); infer_instance
    exact (isClosedGraphMultifunction_iff_isClosed_and_upperHemicontinuous.mp (hM_cg t)).2
  have hM_conv : P.IsConvexValuedAmbiguity M := by
    intro t h; fin_cases t
    · exact convex_univ_probabilityMeasure _
    · dsimp only [M]; split_ifs
      · exact convex_univ_probabilityMeasure _
      · simpa only [image_singleton] using convex_singleton _
      · simpa only [image_singleton] using convex_singleton _
  have hval_eval (h : P.DistHistory 1) :
      P.pureValueFun M 1 (0, h) =
        sSup ((fun Pt : ProbabilityMeasure (P.DistElem 1) ↦
          ∫ ξ : P.DistElem 1, ξ.1 0 ∂(Pt : Measure (P.DistElem 1))) '' M 1 h) := by
    change P.pureValueFun M (1 : Fin 2).castSucc (0, h) = _
    rw [pureValueFun_castSucc]
    have hfun : (fun u : P.CtrlElem 1 ↦ P.pureBellmanActionObj M 1 0 h u) =
        fun _ ↦ sSup ((fun Pt : ProbabilityMeasure (P.DistElem 1) ↦
          ∫ ξ : P.DistElem 1, ξ.1 0 ∂(Pt : Measure (P.DistElem 1))) '' M 1 h) := by
      ext u
      change sSup ((fun Pt : ProbabilityMeasure (P.DistElem 1) ↦
        ∫ ξ : P.DistElem 1, (P.stageCost 1 0 u.1 ξ.1 +
          P.pureValueFun M (1 : Fin 2).succ
            (P.transition 1 0 u.1 ξ.1, P.appendHistory h ξ))
          ∂(Pt : Measure (P.DistElem 1))) '' M 1 h) = _
      congr 1; ext y; simp only [mem_image]
      refine exists_congr fun Pt ↦ and_congr_right fun _ ↦ ?_
      have h0 (ξ : P.DistElem 1) : P.pureValueFun M (1 : Fin 2).succ
          (P.transition 1 0 u.1 ξ.1, P.appendHistory h ξ) = 0 := (pureValueFun_last P M _).trans rfl
      have h1 (ξ : P.DistElem 1) : P.stageCost 1 0 u.1 ξ.1 +
          P.pureValueFun M (1 : Fin 2).succ
            (P.transition 1 0 u.1 ξ.1, P.appendHistory h ξ) = ξ.1 0 := by
        rw [h0 ξ, add_zero]; rfl
      simp_rw [h1]
    rw [hfun, Set.Nonempty.image_const ⟨⟨0, rfl⟩, mem_univ _⟩, csInf_singleton]
  let h₀ : P.DistHistory 1 := fun _ ↦ ξ₀
  have hval_zero : P.pureValueFun M 1 (0, h₀) = 1 := by
    have hM0 : M 1 h₀ = Set.univ := by dsimp only [M, h₀, ξ₀]; simp
    rw [hval_eval h₀, hM0]
    have : CompactSpace (P.DistElem 1) := hP.compactSpace_distElem 1
    have hint1 : ∫ ξ : P.DistElem 1, ξ.1 0 ∂(δPos : Measure (P.DistElem 1)) = 1 := by
      change ∫ ξ : P.DistElem 1, ξ.1 0 ∂Measure.dirac ξPos = 1
      rw [integral_dirac' (fun ξ : P.DistElem 1 ↦ ξ.1 0) ξPos
        (continuous_eucl1_zero.comp continuous_subtype_val).stronglyMeasurable]
      rfl
    have hle1 (Pt : ProbabilityMeasure (P.DistElem 1)) :
        ∫ ξ : P.DistElem 1, ξ.1 0 ∂(Pt : Measure (P.DistElem 1)) ≤ 1 := by
      let fB := BoundedContinuousFunction.mkOfCompact (⟨fun ξ : P.DistElem 1 ↦ ξ.1 0,
        continuous_eucl1_zero.comp continuous_subtype_val⟩ : C(P.DistElem 1, ℝ))
      refine (integral_mono (fB.integrable _) (integrable_const 1) fun ξ ↦ ?_).trans_eq
        (by simp [probReal_univ])
      change (ξ.1 0 : ℝ) ≤ 1
      rcases ξ.2 with ⟨r, hr, hreq⟩; simpa [← hreq] using hr.2
    refine le_antisymm (csSup_le ⟨1, δPos, mem_univ _, hint1⟩ ?_)
      (le_csSup ⟨1, ?_⟩ ⟨δPos, mem_univ _, hint1⟩) <;>
      rintro _ ⟨Pt, -, rfl⟩ <;> exact hle1 Pt
  let hSeqPos : ℕ → P.DistHistory 1 := fun n _ ↦
    ⟨realToEucl1 (1 / ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1),
      ⟨(neg_nonpos.mpr zero_le_one).trans
          (div_nonneg zero_le_one (Nat.cast_add_one_pos n).le),
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (Nat.cast_add_one_pos n).le⟩, rfl⟩
  have hval_pos (n : ℕ) : P.pureValueFun M 1 (0, hSeqPos n) = -1 := by
    have hpos : (0 : ℝ) < ((hSeqPos n idx0).1 0 : ℝ) := by
      change (0 : ℝ) < 1 / ((n : ℝ) + 1); positivity
    have hMn : M 1 (hSeqPos n) = {δNeg} := by
      dsimp only [M]
      rw [ite_eq_right_iff (p := ((hSeqPos n idx0).1 0 : ℝ) = 0).mpr
            (fun h0 ↦ absurd h0 hpos.ne'),
          ite_eq_left_iff (p := (0 : ℝ) < ((hSeqPos n idx0).1 0 : ℝ)).mpr
            (fun hnot ↦ absurd hpos hnot)]
    rw [hval_eval (hSeqPos n), hMn, image_singleton, csSup_singleton]
    change ∫ ξ : P.DistElem 1, ξ.1 0 ∂Measure.dirac ξNeg = -1
    rw [integral_dirac' (fun ξ : P.DistElem 1 ↦ ξ.1 0) ξNeg
      (continuous_eucl1_zero.comp continuous_subtype_val).stronglyMeasurable]
    rfl
  have hSeqPos_lim : Tendsto hSeqPos atTop (𝓝 h₀) := by
    rw [tendsto_pi_nhds]; intro _; rw [tendsto_subtype_rng]
    exact (realToEucl1.continuous.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hnot_lsc : ¬ LowerSemicontinuous (fun h : P.DistHistory 1 ↦ P.pureValueFun M 1 (0, h)) := by
    intro hlsc
    have hev : ∀ᶠ h in 𝓝 h₀, (0 : ℝ) < P.pureValueFun M 1 (0, h) :=
      hlsc h₀ 0 (by linarith [hval_zero])
    obtain ⟨n, hn⟩ := (hSeqPos_lim.eventually hev).exists
    linarith [hval_pos n]
  have hnot_cont : ¬ Continuous (fun h : P.DistHistory 1 ↦ P.pureValueFun M 1 (0, h)) :=
    fun hcont ↦ hnot_lsc hcont.lowerSemicontinuous
  exact ⟨P, M, hP, hM_ne, hM_cl, hM_cg, hM_uhc, hM_conv, hnot_lsc, hnot_cont,
    fun hcont ↦ hnot_cont (hcont.comp (continuous_const.prodMk continuous_id))⟩

end UpperHemicontinuityCounterexample

end Papers.arxiv_2406_05648
