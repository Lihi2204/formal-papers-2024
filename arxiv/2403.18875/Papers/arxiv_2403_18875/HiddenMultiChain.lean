module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ibrahim Bouzalmat, Benoîte de Saporta,
and Solym M. Manou-Abi, "Estimating parameters of continuous-time multi-chain hidden Markov
models for infectious diseases", arXiv:2403.18875 (v1), https://arxiv.org/abs/2403.18875.
Original paper copyright (c) 2024 the author(s), licensed under Creative Commons Attribution
4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2403.18875/README.md.
-/

public import Papers.arxiv_2403_18875.MarginalSemigroup
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.MarkovChain.MarkovProperty
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Discrete-Time Skeleton Chains, Lemma 2, Formal Refutation, and Exact 4D HMM Reduction

Constructs the discrete-time skeleton Markov chains of $(E_{n\Delta t}, I_{n\Delta t})$ and
$(E_{n\Delta t}, I_{n\Delta t}, Y_{((n-1)\Delta t, n\Delta t]})$ via
`TauCeti.Probability.markovChainLaw`, proves Lemma 2 (`\label{lemme2}`) items (1)–(3) on general
countable and finite spaces as well as on the CTMC skeleton, proves a standard-Lean-axioms formal
refutation of Lemma 2's headline HMM claim for $X_n = (E_{n-1}, I_{n-1}, I_n)$, and proves the
exact 4D HMM realization for $Z_n = (E_{n-1}, I_{n-1}, E_n, I_n)$.
-/

public section

namespace Papers.arxiv_2403_18875

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

private theorem tsum_eq_of_ofReal {α : Type*} {f : α → ℝ} {c : ℝ}
    (hnn : ∀ a, 0 ≤ f a) (hc : 0 ≤ c) (henn : ∑' a, ENNReal.ofReal (f a) = ENNReal.ofReal c) :
    ∑' a, f a = c := by
  have hsum : Summable f := summable_of_sum_le (c := c) hnn fun F ↦
    (ENNReal.ofReal_le_ofReal_iff hc).mp <| by
      rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hnn a, ← henn]; exact sum_le_tsum F
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn) hc).mp <|
    by rw [ENNReal.ofReal_tsum_of_nonneg hnn hsum, henn]

theorem summable_of_tsum_eq_one {α : Type*} {f : α → ℝ} (h1 : ∑' a, f a = 1) : Summable f := by
  by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at h1; norm_num at h1

/-! ### Section 1: Discrete-Time Skeleton Chains via `TauCeti.Probability.markovChainLaw` -/

section DiscreteSkeleton

/-- One-step discrete transition kernel of $(E_t, I_t, Y_{(0,t]})$ at step size $\Delta t$. -/
noncomputable def eiyDiscreteKernel (lam mu alpha nu dt : ℝ) :
    Kernel (ℕ × ℕ × ℕ) (ℕ × ℕ × ℕ) := eiyKernel lam mu alpha nu dt

/-- One-step discrete transition kernel of $(E_t, I_t)$ at step size $\Delta t$. -/
noncomputable def eiDiscreteKernel (lam mu alpha nu dt : ℝ) :
    Kernel (ℕ × ℕ) (ℕ × ℕ) := eiKernel lam mu alpha nu dt

/-- Incremental-observation kernel on $\mathbb{N}^3$: resets the isolated accumulator to $0$
and samples $(E_{\Delta t}, I_{\Delta t}, Y_{(0,\Delta t]})$ from `eiyKernel`. -/
noncomputable def eiyStepKernel (lam mu alpha nu dt : ℝ) :
    Kernel (ℕ × ℕ × ℕ) (ℕ × ℕ × ℕ) :=
  (eiyKernel lam mu alpha nu dt).comap (fun s ↦ (s.1, s.2.1, 0)) (measurable_of_countable _)

theorem eiyStepKernel_apply (lam mu alpha nu dt : ℝ) (s : ℕ × ℕ × ℕ) :
    eiyStepKernel lam mu alpha nu dt s = eiyKernel lam mu alpha nu dt (s.1, s.2.1, 0) :=
  Kernel.comap_apply _ _ _

theorem eiyStepKernel_apply_singleton {lam mu alpha nu dt : ℝ} (hdt : 0 ≤ dt)
    (s s' : ℕ × ℕ × ℕ) :
    eiyStepKernel lam mu alpha nu dt s {s'} =
      ENNReal.ofReal (eiyTransitionProb lam mu alpha nu dt (s.1, s.2.1, 0) s') := by
  rw [eiyStepKernel_apply, eiyKernel_apply_singleton hdt]

/-- Measure on $\mathbb{N}^2$ associated with an initial mass function `pi`. -/
noncomputable def piMeasure (pi : ℕ × ℕ → ℝ) : Measure (ℕ × ℕ) :=
  Measure.sum fun s : ℕ × ℕ ↦ ENNReal.ofReal (pi s) • Measure.dirac s

theorem piMeasure_singleton (pi : ℕ × ℕ → ℝ) (s : ℕ × ℕ) :
    piMeasure pi {s} = ENNReal.ofReal (pi s) := by
  rw [piMeasure, Measure.sum_smul_dirac_singleton]

theorem isProbabilityMeasure_piMeasure {pi : ℕ × ℕ → ℝ}
    (hpi_nn : ∀ s, 0 ≤ pi s) (hpi_one : ∑' s, pi s = 1) : IsProbabilityMeasure (piMeasure pi) := by
  refine ⟨?_⟩; rw [piMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hpi_nn (summable_of_tsum_eq_one hpi_one), hpi_one,
    ENNReal.ofReal_one]

/-- Initial measure on $\mathbb{N}^3$ lifting `piMeasure pi` to $y = 0$. -/
noncomputable def eiyInitMeasure (pi : ℕ × ℕ → ℝ) : Measure (ℕ × ℕ × ℕ) :=
  (piMeasure pi).map fun s : ℕ × ℕ ↦ (s.1, s.2, 0)

theorem eiyInitMeasure_singleton (pi : ℕ × ℕ → ℝ) (s : ℕ × ℕ × ℕ) :
    eiyInitMeasure pi {s} = if s.2.2 = 0 then ENNReal.ofReal (pi (s.1, s.2.1)) else 0 := by
  rw [eiyInitMeasure, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton s)]
  rcases s with ⟨e, i, y⟩
  by_cases hy : y = 0
  · subst hy
    rw [show ((fun s : ℕ × ℕ ↦ (s.1, s.2, 0)) ⁻¹' {(e, i, 0)}) = {(e, i)} by ext ⟨a, b⟩; simp,
      piMeasure_singleton]; simp
  · rw [show ((fun s : ℕ × ℕ ↦ (s.1, s.2, 0)) ⁻¹' {(e, i, y)}) = ∅ by
      ext ⟨a, b⟩; simp [Ne.symm hy], measure_empty]; simp [hy]

theorem isProbabilityMeasure_eiyInitMeasure {pi : ℕ × ℕ → ℝ}
    (hpi_nn : ∀ s, 0 ≤ pi s) (hpi_one : ∑' s, pi s = 1) :
    IsProbabilityMeasure (eiyInitMeasure pi) := by
  have := isProbabilityMeasure_piMeasure hpi_nn hpi_one
  exact ⟨by rw [eiyInitMeasure, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

variable {lam mu alpha nu dt : ℝ}

theorem isMarkovKernel_eiyDiscreteKernel (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha)
    (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) : IsMarkovKernel (eiyDiscreteKernel lam mu alpha nu dt) :=
  (isMarkovSemigroup_eiyKernel hlam hmu halpha hnu).1 dt hdt

theorem isMarkovKernel_eiDiscreteKernel (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha)
    (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) : IsMarkovKernel (eiDiscreteKernel lam mu alpha nu dt) :=
  (isMarkovSemigroup_eiKernel hlam hmu halpha hnu).1 dt hdt

theorem isMarkovKernel_eiyStepKernel (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha)
    (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) : IsMarkovKernel (eiyStepKernel lam mu alpha nu dt) := by
  have : IsMarkovKernel (eiyKernel lam mu alpha nu dt) :=
    isMarkovKernel_eiyDiscreteKernel hlam hmu halpha hnu hdt
  unfold eiyStepKernel; infer_instance

/-- Canonical path law on $\mathbb{N} \to \mathbb{N}^2$ of $(E_{n\Delta t}, I_{n\Delta t})$. -/
noncomputable def eiChainLaw (lam mu alpha nu dt : ℝ)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) (hdt : 0 ≤ dt)
    (pi : ℕ × ℕ → ℝ) : Measure (ℕ → ℕ × ℕ) :=
  let _ : IsMarkovKernel (eiDiscreteKernel lam mu alpha nu dt) :=
    isMarkovKernel_eiDiscreteKernel hlam hmu halpha hnu hdt
  markovChainLaw (piMeasure pi) (eiDiscreteKernel lam mu alpha nu dt)

/-- Canonical path law on $\mathbb{N} \to \mathbb{N}^3$ of
$(E_0, I_0, 0), (E_{\Delta t}, I_{\Delta t}, Y_{(0,\Delta t]}), \dots$. -/
noncomputable def eiyChainLaw (lam mu alpha nu dt : ℝ)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) (hdt : 0 ≤ dt)
    (pi : ℕ × ℕ → ℝ) : Measure (ℕ → ℕ × ℕ × ℕ) :=
  let _ : IsMarkovKernel (eiyStepKernel lam mu alpha nu dt) :=
    isMarkovKernel_eiyStepKernel hlam hmu halpha hnu hdt
  markovChainLaw (eiyInitMeasure pi) (eiyStepKernel lam mu alpha nu dt)

theorem isProbabilityMeasure_eiChainLaw (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha)
    (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) {pi : ℕ × ℕ → ℝ} (hpi_nn : ∀ s, 0 ≤ pi s)
    (hpi_one : ∑' s, pi s = 1) :
    IsProbabilityMeasure (eiChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi) := by
  have := isProbabilityMeasure_piMeasure hpi_nn hpi_one
  have := isMarkovKernel_eiDiscreteKernel hlam hmu halpha hnu hdt
  unfold eiChainLaw; infer_instance

theorem isProbabilityMeasure_eiyChainLaw (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha)
    (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) {pi : ℕ × ℕ → ℝ} (hpi_nn : ∀ s, 0 ≤ pi s)
    (hpi_one : ∑' s, pi s = 1) :
    IsProbabilityMeasure (eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi) := by
  have := isProbabilityMeasure_eiyInitMeasure hpi_nn hpi_one
  have := isMarkovKernel_eiyStepKernel hlam hmu halpha hnu hdt
  unfold eiyChainLaw; infer_instance

private theorem eiyChainLaw_ae_y0_zero (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha)
    (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) (pi : ℕ × ℕ → ℝ) :
    ∀ᵐ ω ∂eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi, (ω 0).2.2 = 0 := by
  have := isMarkovKernel_eiyStepKernel hlam hmu halpha hnu hdt
  let P := eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi
  have hS : MeasurableSet ({s : ℕ × ℕ × ℕ | s.2.2 ≠ 0}) :=
    (measurable_snd.comp measurable_snd) (measurableSet_singleton 0).compl
  have h0 : P {ω | (ω 0).2.2 ≠ 0} = 0 := by
    have hmap : P.map (fun ω ↦ ω 0) = eiyInitMeasure pi := markovChainLaw_map_eval_zero _ _
    rw [show {ω : ℕ → ℕ × ℕ × ℕ | (ω 0).2.2 ≠ 0} = (fun ω ↦ ω 0) ⁻¹' {s | s.2.2 ≠ 0} from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) hS, hmap, eiyInitMeasure,
      Measure.map_apply (measurable_of_countable _) hS,
      show ((fun s : ℕ × ℕ ↦ (s.1, s.2, 0)) ⁻¹' {s : ℕ × ℕ × ℕ | s.2.2 ≠ 0}) = ∅ by
        ext ⟨a, b⟩; simp, measure_empty]
  exact ae_iff.mpr (by simpa using h0)

/-- Finite-dimensional path probabilities of `eiChainLaw`. -/
theorem eiChainLaw_prefixLaw_singleton (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha)
    (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) (pi : ℕ × ℕ → ℝ) (n : ℕ) (w : Fin (n + 1) → ℕ × ℕ) :
    prefixLaw (eiChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi)
        (fun i x ↦ x i) (n + 1) {w} =
      ENNReal.ofReal (pi (w 0)) *
        ∏ k : Fin n, ENNReal.ofReal
          (eiTransitionProb lam mu alpha nu dt (w k.castSucc) (w k.succ)) := by
  have := isMarkovKernel_eiDiscreteKernel hlam hmu halpha hnu hdt
  unfold eiChainLaw; rw [Measure.markovChainLaw_prefixLaw_singleton, piMeasure_singleton]
  exact congrArg _ (Finset.prod_congr rfl fun k _ ↦ eiKernel_apply_singleton hdt _ _)

/-- Finite-dimensional path probabilities of `eiyChainLaw`. -/
theorem eiyChainLaw_prefixLaw_singleton (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha)
    (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) (pi : ℕ × ℕ → ℝ) (n : ℕ) (w : Fin (n + 1) → ℕ × ℕ × ℕ) :
    prefixLaw (eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi)
        (fun i x ↦ x i) (n + 1) {w} =
      (if (w 0).2.2 = 0 then ENNReal.ofReal (pi ((w 0).1, (w 0).2.1)) else 0) *
        ∏ k : Fin n, ENNReal.ofReal
          (eiyTransitionProb lam mu alpha nu dt
            ((w k.castSucc).1, (w k.castSucc).2.1, 0) (w k.succ)) := by
  have := isMarkovKernel_eiyStepKernel hlam hmu halpha hnu hdt
  unfold eiyChainLaw; rw [Measure.markovChainLaw_prefixLaw_singleton, eiyInitMeasure_singleton]
  exact congrArg _ (Finset.prod_congr rfl fun k _ ↦ eiyStepKernel_apply_singleton hdt _ _)

/-- One-step Markov property of `eiChainLaw`. -/
theorem eiChainLaw_inter_preimage_eval_succ (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha)
    (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) {pi : ℕ × ℕ → ℝ} (hpi_nn : ∀ s, 0 ≤ pi s)
    (hpi_one : ∑' s, pi s = 1) (n : ℕ) {B : Set (ℕ → ℕ × ℕ)}
    (hB : MeasurableSet[Filtration.piLE n] B) {C : Set (ℕ × ℕ)} (hC : MeasurableSet C) :
    eiChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi (B ∩ (fun x ↦ x (n + 1)) ⁻¹' C) =
      ∫⁻ x in B, eiDiscreteKernel lam mu alpha nu dt (x n) C
        ∂eiChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi := by
  have := isProbabilityMeasure_piMeasure hpi_nn hpi_one
  have := isMarkovKernel_eiDiscreteKernel hlam hmu halpha hnu hdt
  exact Measure.markovChainLaw_inter_preimage_eval_succ _ _ n hB hC

/-- One-step Markov property of `eiyChainLaw`. -/
theorem eiyChainLaw_inter_preimage_eval_succ (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha)
    (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) {pi : ℕ × ℕ → ℝ} (hpi_nn : ∀ s, 0 ≤ pi s)
    (hpi_one : ∑' s, pi s = 1) (n : ℕ) {B : Set (ℕ → ℕ × ℕ × ℕ)}
    (hB : MeasurableSet[Filtration.piLE n] B) {C : Set (ℕ × ℕ × ℕ)} (hC : MeasurableSet C) :
    eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi (B ∩ (fun x ↦ x (n + 1)) ⁻¹' C) =
      ∫⁻ x in B, eiyStepKernel lam mu alpha nu dt (x n) C
        ∂eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi := by
  have := isProbabilityMeasure_eiyInitMeasure hpi_nn hpi_one
  have := isMarkovKernel_eiyStepKernel hlam hmu halpha hnu hdt
  exact Measure.markovChainLaw_inter_preimage_eval_succ _ _ n hB hC

/-- Forward marginal recursion for `eiChainLaw`. -/
theorem eiChainLaw_map_eval_succ (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha)
    (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) (pi : ℕ × ℕ → ℝ) (n : ℕ) :
    (eiChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi).map (fun x ↦ x (n + 1)) =
      eiDiscreteKernel lam mu alpha nu dt ∘ₘ
        ((eiChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi).map fun x ↦ x n) := by
  have := isMarkovKernel_eiDiscreteKernel hlam hmu halpha hnu hdt
  exact markovChainLaw_map_eval_succ _ _ n

/-- Projecting `eiyChainLaw` onto $(E_n, I_n)$ recovers `eiChainLaw` identically. -/
theorem eiyChainLaw_map_projEI (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha)
    (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) {pi : ℕ × ℕ → ℝ} (hpi_nn : ∀ s, 0 ≤ pi s)
    (hpi_one : ∑' s, pi s = 1) :
    (eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi).map
        (fun ω n ↦ ((ω n).1, (ω n).2.1)) =
      eiChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi := by
  have := isProbabilityMeasure_eiyInitMeasure hpi_nn hpi_one
  have := isMarkovKernel_eiyStepKernel hlam hmu halpha hnu hdt
  have := isMarkovKernel_eiDiscreteKernel hlam hmu halpha hnu hdt
  let proj : ℕ × ℕ × ℕ → ℕ × ℕ := fun s ↦ (s.1, s.2.1)
  have hproj : Measurable proj := measurable_of_countable _
  have hinit : (eiyInitMeasure pi).map proj = piMeasure pi := by
    rw [eiyInitMeasure, Measure.map_map hproj (measurable_of_countable _),
      show proj ∘ (fun s : ℕ × ℕ ↦ (s.1, s.2, 0)) = id by ext ⟨e, i⟩ <;> rfl, Measure.map_id]
  have hker : ∀ s : ℕ × ℕ × ℕ,
      (eiyStepKernel lam mu alpha nu dt s).map proj =
        eiDiscreteKernel lam mu alpha nu dt (proj s) := fun s ↦ by
    refine Measure.ext_of_singleton fun s' ↦ ?_
    rw [Measure.map_apply hproj (measurableSet_singleton s'), eiDiscreteKernel,
      eiKernel_apply_singleton hdt, eiyStepKernel_apply, eiyKernel_apply_of_nonneg _ _ _ _ hdt,
      Measure.sum_apply _ (hproj (measurableSet_singleton s'))]
    simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _
      (hproj (measurableSet_singleton s')), smul_eq_mul]
    rw [eiTransitionProb_def, ENNReal.ofReal_tsum_of_nonneg
      (fun y ↦ eiyTransitionProb_nonneg hlam hmu halpha hnu hdt _ _)
      (summable_eiyTransitionProb_isolated hlam hmu halpha hnu hdt (s.1, s.2.1) s')]
    let e : (ℕ × ℕ) × ℕ ≃ ℕ × ℕ × ℕ := Equiv.prodAssoc ℕ ℕ ℕ
    rw [← e.tsum_eq, tsum_prod', tsum_eq_single s']
    · refine tsum_congr fun y ↦ ?_; rw [Set.indicator_of_mem (by simp [e, proj])]; simp [e]
    · intro r hr
      exact tsum_eq_zero_iff.mpr fun y ↦ by
        rw [Set.indicator_of_notMem (by simp [e, proj, hr]), mul_zero]
  unfold eiyChainLaw eiChainLaw; rw [← hinit]
  exact Measure.markovChainLaw_map_comp _ _ _ hproj hker

end DiscreteSkeleton

/-! ### Section 2: Lemma 2 (`\label{lemme2}`) Parameters on General Countable and Finite Spaces -/

section Lemma2Parameters

variable {S O : Type*}

/-- Second-coordinate marginal $p_{(e,i),(\cdot,j)} = \sum_k p_{(e,i),(k,j)}$. -/
noncomputable def hmcmmSecondMarginal (p : (S × S) → (S × S) → ℝ) (e i j : S) : ℝ :=
  ∑' k : S, p (e, i) (k, j)

@[simp, grind =]
theorem hmcmmSecondMarginal_apply (p : (S × S) → (S × S) → ℝ) (e i j : S) :
    hmcmmSecondMarginal p e i j = ∑' k : S, p (e, i) (k, j) := by rfl

theorem hmcmmSecondMarginal_eq_sum [Fintype S] (p : (S × S) → (S × S) → ℝ) (e i j : S) :
    hmcmmSecondMarginal p e i j = ∑ k : S, p (e, i) (k, j) := tsum_fintype _

/-- Second-coordinate marginal joint transition-observation probability
$p_{(e,i),(\cdot,j,y)} = \sum_k p_{(e,i),(k,j,y)}$. -/
noncomputable def hmcmmJointSecondMarginal
    (pJoint : (S × S) → (S × S × O) → ℝ) (e i j : S) (y : O) : ℝ :=
  ∑' k : S, pJoint (e, i) (k, j, y)

@[simp, grind =]
theorem hmcmmJointSecondMarginal_apply
    (pJoint : (S × S) → (S × S × O) → ℝ) (e i j : S) (y : O) :
    hmcmmJointSecondMarginal pJoint e i j y = ∑' k : S, pJoint (e, i) (k, j, y) := by rfl

theorem hmcmmJointSecondMarginal_eq_sum [Fintype S]
    (pJoint : (S × S) → (S × S × O) → ℝ) (e i j : S) (y : O) :
    hmcmmJointSecondMarginal pJoint e i j y = ∑ k : S, pJoint (e, i) (k, j, y) := tsum_fintype _

/-- Transition kernel $Q$ of Lemma 2 item (1) for $X_n = (E_{n-1}, I_{n-1}, I_n)$. -/
noncomputable def hmcmmTransition [DecidableEq S] (p : (S × S) → (S × S) → ℝ)
    (x x' : S × S × S) : ℝ :=
  if x'.2.1 = x.2.2 then
    hmcmmSecondMarginal p x'.1 x'.2.1 x'.2.2 * p (x.1, x.2.1) (x'.1, x'.2.1) /
      hmcmmSecondMarginal p x.1 x.2.1 x.2.2
  else 0

theorem hmcmmTransition_def [DecidableEq S] (p : (S × S) → (S × S) → ℝ) (x x' : S × S × S) :
    hmcmmTransition p x x' =
      if x'.2.1 = x.2.2 then
        hmcmmSecondMarginal p x'.1 x'.2.1 x'.2.2 * p (x.1, x.2.1) (x'.1, x'.2.1) /
          hmcmmSecondMarginal p x.1 x.2.1 x.2.2
      else 0 := by rfl

@[simp, grind =]
theorem hmcmmTransition_apply [DecidableEq S] (p : (S × S) → (S × S) → ℝ) (e i j e' i' j' : S) :
    hmcmmTransition p (e, i, j) (e', i', j') =
      if i' = j then
        hmcmmSecondMarginal p e' i' j' * p (e, i) (e', i') / hmcmmSecondMarginal p e i j
      else 0 := by rfl

theorem hmcmmTransition_same [DecidableEq S] (p : (S × S) → (S × S) → ℝ) (e i j e' j' : S) :
    hmcmmTransition p (e, i, j) (e', j, j') =
      hmcmmSecondMarginal p e' j j' * p (e, i) (e', j) / hmcmmSecondMarginal p e i j := by
  simp [hmcmmTransition_apply]

theorem hmcmmTransition_of_ne [DecidableEq S] (p : (S × S) → (S × S) → ℝ)
    {x x' : S × S × S} (h : x'.2.1 ≠ x.2.2) : hmcmmTransition p x x' = 0 := by
  simp [hmcmmTransition_def, h]

/-- Emission probability kernel $\psi_x(y) = p_{(e,i),(\cdot,j,y)} / p_{(e,i),(\cdot,j)}$. -/
noncomputable def hmcmmEmission (p : (S × S) → (S × S) → ℝ)
    (pJoint : (S × S) → (S × S × O) → ℝ) (x : S × S × S) (y : O) : ℝ :=
  hmcmmJointSecondMarginal pJoint x.1 x.2.1 x.2.2 y / hmcmmSecondMarginal p x.1 x.2.1 x.2.2

@[simp, grind =]
theorem hmcmmEmission_apply (p : (S × S) → (S × S) → ℝ)
    (pJoint : (S × S) → (S × S × O) → ℝ) (e i j : S) (y : O) :
    hmcmmEmission p pJoint (e, i, j) y =
      hmcmmJointSecondMarginal pJoint e i j y / hmcmmSecondMarginal p e i j := by rfl

/-- Initial distribution $\rho_{(e,i,j)} = p_{(e,i),(\cdot,j)} \pi_{(e,i)}$ of Lemma 2 item (3). -/
noncomputable def hmcmmInit (p : (S × S) → (S × S) → ℝ) (pi : S × S → ℝ) (x : S × S × S) : ℝ :=
  hmcmmSecondMarginal p x.1 x.2.1 x.2.2 * pi (x.1, x.2.1)

@[simp, grind =]
theorem hmcmmInit_apply (p : (S × S) → (S × S) → ℝ) (pi : S × S → ℝ) (e i j : S) :
    hmcmmInit p pi (e, i, j) = hmcmmSecondMarginal p e i j * pi (e, i) := by rfl

theorem hmcmmSecondMarginal_nonneg (p : (S × S) → (S × S) → ℝ)
    (hp : ∀ s s', 0 ≤ p s s') (e i j : S) : 0 ≤ hmcmmSecondMarginal p e i j :=
  tsum_nonneg fun k ↦ hp (e, i) (k, j)

theorem hmcmmInit_nonneg (p : (S × S) → (S × S) → ℝ) (pi : S × S → ℝ)
    (hp : ∀ s s', 0 ≤ p s s') (hpi : ∀ s, 0 ≤ pi s) (x : S × S × S) : 0 ≤ hmcmmInit p pi x :=
  mul_nonneg (hmcmmSecondMarginal_nonneg p hp x.1 x.2.1 x.2.2) (hpi (x.1, x.2.1))

theorem hmcmmTransition_nonneg [DecidableEq S] (p : (S × S) → (S × S) → ℝ)
    (hp : ∀ s s', 0 ≤ p s s') (x x' : S × S × S) : 0 ≤ hmcmmTransition p x x' := by
  rw [hmcmmTransition_def]; split_ifs
  · exact div_nonneg (mul_nonneg (hmcmmSecondMarginal_nonneg p hp x'.1 x'.2.1 x'.2.2)
      (hp (x.1, x.2.1) (x'.1, x'.2.1))) (hmcmmSecondMarginal_nonneg p hp x.1 x.2.1 x.2.2)
  · exact le_rfl

theorem hmcmmEmission_nonneg (p : (S × S) → (S × S) → ℝ)
    (pJoint : (S × S) → (S × S × O) → ℝ) (hp : ∀ s s', 0 ≤ p s s')
    (hJoint : ∀ s w, 0 ≤ pJoint s w) (x : S × S × S) (y : O) : 0 ≤ hmcmmEmission p pJoint x y :=
  div_nonneg (tsum_nonneg fun k ↦ hJoint (x.1, x.2.1) (k, x.2.2, y))
    (hmcmmSecondMarginal_nonneg p hp x.1 x.2.1 x.2.2)

theorem tsum_init_step_eq_hmcmmInit (p : (S × S) → (S × S) → ℝ) (pi : S × S → ℝ) (e i j : S) :
    (∑' e' : S, pi (e, i) * p (e, i) (e', j)) = hmcmmInit p pi (e, i, j) := by
  rw [tsum_mul_left, mul_comm, hmcmmInit_apply, hmcmmSecondMarginal_apply]

theorem condProb_emission_eq_hmcmmEmission (p : (S × S) → (S × S) → ℝ)
    (pJoint : (S × S) → (S × S × O) → ℝ) (mu : S × S → ℝ) (e i j : S) (y : O)
    (hmu : mu (e, i) ≠ 0) :
    (∑' e' : S, mu (e, i) * pJoint (e, i) (e', j, y)) /
      (∑' e' : S, mu (e, i) * p (e, i) (e', j)) = hmcmmEmission p pJoint (e, i, j) y := by
  rw [tsum_mul_left, tsum_mul_left, mul_div_mul_left _ _ hmu]; rfl

theorem condProb_transition_eq_hmcmmTransition [DecidableEq S]
    (p : (S × S) → (S × S) → ℝ) (mu : S × S → ℝ) (e i j e' i' j' : S) (hmu : mu (e, i) ≠ 0) :
    (if i' = j then ∑' e'' : S, mu (e, i) * p (e, i) (e', i') * p (e', i') (e'', j') else 0) /
      (∑' k : S, mu (e, i) * p (e, i) (k, j)) = hmcmmTransition p (e, i, j) (e', i', j') := by
  split_ifs with h
  · subst h
    have hnum : (∑' e'' : S, mu (e, i) * p (e, i) (e', i') * p (e', i') (e'', j')) =
        mu (e, i) * (hmcmmSecondMarginal p e' i' j' * p (e, i) (e', i')) := by
      rw [tsum_mul_left, hmcmmSecondMarginal_apply]; ring
    rw [hnum, tsum_mul_left, mul_div_mul_left _ _ hmu, ← hmcmmSecondMarginal_apply,
      hmcmmTransition_same]
  · simp [h]

private theorem tsum_ofReal_hmcmmSecondMarginal {p : (S × S) → (S × S) → ℝ} {e i : S}
    (hp_nn : ∀ s', 0 ≤ p (e, i) s') (hp_sum : Summable (p (e, i))) :
    ∑' j : S, ENNReal.ofReal (hmcmmSecondMarginal p e i j) =
      ENNReal.ofReal (∑' s' : S × S, p (e, i) s') := by
  have hcol : ∀ j : S, Summable (fun k : S ↦ p (e, i) (k, j)) := fun j ↦
    hp_sum.comp_injective fun _ _ h ↦ by simp only [Prod.mk.injEq] at h; exact h.1
  simp_rw [show ∀ j : S, ENNReal.ofReal (hmcmmSecondMarginal p e i j) =
    ∑' k : S, ENNReal.ofReal (p (e, i) (k, j)) from
    fun j ↦ ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hp_nn (k, j)) (hcol j)]
  rw [tsum_comm, ← tsum_prod' (f := fun q : S × S ↦ ENNReal.ofReal (p (e, i) q)),
    ← ENNReal.ofReal_tsum_of_nonneg hp_nn hp_sum]

theorem summable_hmcmmSecondMarginal {p : (S × S) → (S × S) → ℝ} {e i : S}
    (hp_nn : ∀ s', 0 ≤ p (e, i) s') (hp_sum : Summable (p (e, i))) :
    Summable (fun j : S ↦ hmcmmSecondMarginal p e i j) := by
  have hnn : ∀ j : S, 0 ≤ hmcmmSecondMarginal p e i j := fun j ↦ tsum_nonneg fun k ↦ hp_nn (k, j)
  refine summable_of_sum_le (c := ∑' s' : S × S, p (e, i) s') hnn fun F ↦
    (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hp_nn)).mp ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn j, ← tsum_ofReal_hmcmmSecondMarginal hp_nn hp_sum]
  exact sum_le_tsum F

theorem tsum_hmcmmSecondMarginal {p : (S × S) → (S × S) → ℝ} {e i : S}
    (hp_nn : ∀ s', 0 ≤ p (e, i) s') (hp_sum : Summable (p (e, i))) :
    ∑' j : S, hmcmmSecondMarginal p e i j = ∑' s' : S × S, p (e, i) s' :=
  tsum_eq_of_ofReal (fun j ↦ tsum_nonneg fun k ↦ hp_nn (k, j)) (tsum_nonneg hp_nn)
    (tsum_ofReal_hmcmmSecondMarginal hp_nn hp_sum)

theorem tsum_hmcmmInit_eq_pi {p : (S × S) → (S × S) → ℝ} (pi : S × S → ℝ) (e i : S)
    (hp_nn : ∀ s', 0 ≤ p (e, i) s') (hp_one : ∑' s' : S × S, p (e, i) s' = 1) :
    ∑' j : S, hmcmmInit p pi (e, i, j) = pi (e, i) := by
  simp_rw [hmcmmInit_apply]
  rw [tsum_mul_right, tsum_hmcmmSecondMarginal hp_nn (summable_of_tsum_eq_one hp_one),
    hp_one, one_mul]

/-- Countable normalization of Lemma 2's initial distribution $\rho$ without `[Fintype S]`. -/
theorem tsum_hmcmmInit_eq_one {p : (S × S) → (S × S) → ℝ} {pi : S × S → ℝ}
    (hp_nn : ∀ s s', 0 ≤ p s s') (hpi_nn : ∀ s, 0 ≤ pi s)
    (hpi_one : ∑' s : S × S, pi s = 1) (hp_one : ∀ s : S × S, ∑' s' : S × S, p s s' = 1) :
    ∑' x : S × S × S, hmcmmInit p pi x = 1 := by
  let eqv : (S × S) × S ≃ S × S × S := Equiv.prodAssoc S S S
  rw [← eqv.tsum_eq]
  refine tsum_eq_of_ofReal (fun w ↦ hmcmmInit_nonneg p pi hp_nn hpi_nn (eqv w)) zero_le_one ?_
  rw [tsum_prod']
  simp_rw [show ∀ s : S × S,
      ∑' j : S, ENNReal.ofReal (hmcmmInit p pi (eqv (s, j))) = ENNReal.ofReal (pi s) from fun s ↦ by
    have hsumj : Summable (fun j : S ↦ hmcmmInit p pi (s.1, s.2, j)) := by
      simpa only [hmcmmInit_apply] using
        (summable_hmcmmSecondMarginal (hp_nn s) (summable_of_tsum_eq_one (hp_one s))).mul_right
          (pi s)
    simp only [eqv, Equiv.prodAssoc_apply]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hmcmmInit_nonneg p pi hp_nn hpi_nn _) hsumj,
      tsum_hmcmmInit_eq_pi pi s.1 s.2 (hp_nn s) (hp_one s)],
    ← ENNReal.ofReal_tsum_of_nonneg hpi_nn (summable_of_tsum_eq_one hpi_one), hpi_one]

/-- Countable row-stochasticity of Lemma 2's transition kernel $Q$ without `[Fintype S]`. -/
theorem tsum_hmcmmTransition_eq_one [DecidableEq S] {p : (S × S) → (S × S) → ℝ} (e i j : S)
    (hp_nn : ∀ s s', 0 ≤ p s s') (hmarg : hmcmmSecondMarginal p e i j ≠ 0)
    (hp_one : ∀ s : S × S, ∑' s' : S × S, p s s' = 1) :
    ∑' x' : S × S × S, hmcmmTransition p (e, i, j) x' = 1 := by
  have hmarg_pos : 0 < hmcmmSecondMarginal p e i j :=
    lt_of_le_of_ne (hmcmmSecondMarginal_nonneg p hp_nn e i j) hmarg.symm
  refine tsum_eq_of_ofReal (hmcmmTransition_nonneg p hp_nn (e, i, j)) zero_le_one ?_
  rw [tsum_prod']
  simp_rw [show ∀ e' : S,
      ∑' q : S × S, ENNReal.ofReal (hmcmmTransition p (e, i, j) (e', q)) =
        ENNReal.ofReal (p (e, i) (e', j) / hmcmmSecondMarginal p e i j) from fun e' ↦ by
    rw [tsum_prod', tsum_eq_single j]
    · simp_rw [hmcmmTransition_same]
      have hsum_j' : Summable (fun j' : S ↦
          hmcmmSecondMarginal p e' j j' * p (e, i) (e', j) / hmcmmSecondMarginal p e i j) :=
        ((summable_hmcmmSecondMarginal (hp_nn (e', j))
          (summable_of_tsum_eq_one (hp_one (e', j)))).mul_right _).div_const _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j' ↦ div_nonneg
        (mul_nonneg (hmcmmSecondMarginal_nonneg p hp_nn e' j j') (hp_nn (e, i) (e', j)))
        hmarg_pos.le) hsum_j', tsum_div_const, tsum_mul_right,
        tsum_hmcmmSecondMarginal (hp_nn (e', j)) (summable_of_tsum_eq_one (hp_one (e', j))),
        hp_one (e', j), one_mul]
    · intro i' hi'; exact tsum_eq_zero_iff.mpr fun j' ↦ by simp [hmcmmTransition_apply, hi']]
  have hcol : Summable (fun e' : S ↦ p (e, i) (e', j) / hmcmmSecondMarginal p e i j) :=
    ((summable_of_tsum_eq_one (hp_one (e, i))).comp_injective fun _ _ h ↦ by
      simp only [Prod.mk.injEq] at h; exact h.1).div_const _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun e' ↦ div_nonneg (hp_nn (e, i) (e', j)) hmarg_pos.le)
    hcol, tsum_div_const, ← hmcmmSecondMarginal_apply, div_self hmarg]

/-- Countable emission normalization of Lemma 2 item (2) without `[Fintype]`. -/
theorem tsum_hmcmmEmission_eq_one {p : (S × S) → (S × S) → ℝ}
    {pJoint : (S × S) → (S × S × O) → ℝ} (e i j : S)
    (hp_nn : ∀ s s', 0 ≤ p s s') (hJoint_nn : ∀ s w, 0 ≤ pJoint s w)
    (hp_col : Summable (fun k : S ↦ p (e, i) (k, j)))
    (hmarg : hmcmmSecondMarginal p e i j ≠ 0)
    (hJoint_sum : ∀ k : S, Summable (fun y : O ↦ pJoint (e, i) (k, j, y)))
    (hJoint : ∀ k : S, ∑' y : O, pJoint (e, i) (k, j, y) = p (e, i) (k, j)) :
    ∑' y : O, hmcmmEmission p pJoint (e, i, j) y = 1 := by
  have hmarg_pos : 0 < hmcmmSecondMarginal p e i j :=
    lt_of_le_of_ne (hmcmmSecondMarginal_nonneg p hp_nn e i j) hmarg.symm
  have hcol_y : ∀ y : O, Summable (fun k : S ↦ pJoint (e, i) (k, j, y)) := fun y ↦
    hp_col.of_nonneg_of_le (fun k ↦ hJoint_nn (e, i) (k, j, y)) fun k ↦ by
      rw [← hJoint k]; exact (hJoint_sum k).le_tsum y fun m _ ↦ hJoint_nn (e, i) (k, j, m)
  have htsum_num : ∑' y : O, hmcmmJointSecondMarginal pJoint e i j y =
      hmcmmSecondMarginal p e i j := by
    refine tsum_eq_of_ofReal (fun y ↦ tsum_nonneg fun k ↦ hJoint_nn _ _) hmarg_pos.le ?_
    simp_rw [show ∀ y : O, ENNReal.ofReal (hmcmmJointSecondMarginal pJoint e i j y) =
      ∑' k : S, ENNReal.ofReal (pJoint (e, i) (k, j, y)) from
      fun y ↦ ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hJoint_nn (e, i) (k, j, y)) (hcol_y y)]
    rw [tsum_comm]
    simp_rw [show ∀ k : S, ∑' y : O, ENNReal.ofReal (pJoint (e, i) (k, j, y)) =
      ENNReal.ofReal (p (e, i) (k, j)) from fun k ↦ by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ hJoint_nn (e, i) (k, j, y)) (hJoint_sum k),
          hJoint k],
      ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hp_nn (e, i) (k, j)) hp_col,
      hmcmmSecondMarginal_apply]
  simp_rw [hmcmmEmission_apply]; rw [tsum_div_const, htsum_num, div_self hmarg]

/-- Countable recovery of `p (e, i) (e', i')` from `hmcmmTransition` and `hmcmmInit`. -/
theorem tsum_hmcmmTransition_mul_hmcmmInit_recovery [DecidableEq S]
    {p : (S × S) → (S × S) → ℝ} (pi : S × S → ℝ) (e i e' i' : S)
    (hp_nn : ∀ s s', 0 ≤ p s s') (hpi : pi (e, i) ≠ 0) (hmarg : hmcmmSecondMarginal p e i i' ≠ 0)
    (hp_row : ∑' s' : S × S, p (e, i) s' = 1) (hp_next : ∑' s' : S × S, p (e', i') s' = 1) :
    (∑' j' : S, hmcmmTransition p (e, i, i') (e', i', j') * hmcmmInit p pi (e, i, i')) /
      (∑' j : S, hmcmmInit p pi (e, i, j)) = p (e, i) (e', i') := by
  rw [tsum_hmcmmInit_eq_pi pi e i (hp_nn (e, i)) hp_row]
  simp_rw [show ∀ j' : S,
      hmcmmTransition p (e, i, i') (e', i', j') * hmcmmInit p pi (e, i, i') =
        hmcmmSecondMarginal p e' i' j' * (p (e, i) (e', i') * pi (e, i)) from fun j' ↦ by
    rw [hmcmmTransition_same, hmcmmInit_apply, div_mul_eq_mul_div, mul_div_assoc,
      mul_div_cancel_left₀ _ hmarg]; ring]
  rw [tsum_mul_right, tsum_hmcmmSecondMarginal (hp_nn (e', i')) (summable_of_tsum_eq_one hp_next),
    hp_next, one_mul, mul_div_cancel_right₀ _ hpi]

/-! #### Finite-Space Specializations (`[Fintype S]`) -/

theorem sum_hmcmmSecondMarginal [Fintype S] (p : (S × S) → (S × S) → ℝ) (e i : S) :
    ∑ j : S, hmcmmSecondMarginal p e i j = ∑ s' : S × S, p (e, i) s' := by
  simp_rw [hmcmmSecondMarginal_eq_sum]; rw [Finset.sum_comm, ← Fintype.sum_prod_type']

theorem sum_hmcmmInit_eq_pi [Fintype S] (p : (S × S) → (S × S) → ℝ) (pi : S × S → ℝ)
    (e i : S) (hp : ∑ s' : S × S, p (e, i) s' = 1) :
    ∑ j : S, hmcmmInit p pi (e, i, j) = pi (e, i) := by
  simp_rw [hmcmmInit_apply, ← Finset.sum_mul, sum_hmcmmSecondMarginal, hp, one_mul]

theorem sum_hmcmmInit_eq_one [Fintype S] (p : (S × S) → (S × S) → ℝ) (pi : S × S → ℝ)
    (hpi : ∑ s : S × S, pi s = 1) (hp : ∀ s : S × S, ∑ s' : S × S, p s s' = 1) :
    ∑ x : S × S × S, hmcmmInit p pi x = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [show ∀ e : S, ∑ y : S × S, hmcmmInit p pi (e, y) = ∑ i : S, pi (e, i) from fun e ↦ by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ sum_hmcmmInit_eq_pi p pi e i (hp (e, i)),
    ← Fintype.sum_prod_type', hpi]

theorem sum_hmcmmTransition_eq_one [Fintype S] [DecidableEq S] (p : (S × S) → (S × S) → ℝ)
    (e i j : S) (hmarg : hmcmmSecondMarginal p e i j ≠ 0)
    (hp : ∀ s : S × S, ∑ s' : S × S, p s s' = 1) :
    ∑ x' : S × S × S, hmcmmTransition p (e, i, j) x' = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [show ∀ e' : S, ∑ y : S × S, hmcmmTransition p (e, i, j) (e', y) =
      p (e, i) (e', j) / hmcmmSecondMarginal p e i j from fun e' ↦ by
    rw [Fintype.sum_prod_type]; simp_rw [hmcmmTransition_apply]
    rw [Finset.sum_eq_single j]
    · simp_rw [ite_true, ← Finset.sum_div, ← Finset.sum_mul,
        sum_hmcmmSecondMarginal, hp (e', j), one_mul]
    · intro i' _ hi'; simp [hi']
    · intro hj; exact False.elim (hj (Finset.mem_univ j)),
    ← Finset.sum_div, ← hmcmmSecondMarginal_eq_sum, div_self hmarg]

theorem sum_hmcmmEmission_eq_one [Finite S] [Fintype O] (p : (S × S) → (S × S) → ℝ)
    (pJoint : (S × S) → (S × S × O) → ℝ) (e i j : S) (hmarg : hmcmmSecondMarginal p e i j ≠ 0)
    (hJoint : ∀ k : S, ∑ y : O, pJoint (e, i) (k, j, y) = p (e, i) (k, j)) :
    ∑ y : O, hmcmmEmission p pJoint (e, i, j) y = 1 := by
  cases nonempty_fintype S
  simp_rw [hmcmmEmission_apply, ← Finset.sum_div, hmcmmJointSecondMarginal_eq_sum]
  rw [Finset.sum_comm]; simp_rw [hJoint, ← hmcmmSecondMarginal_eq_sum, div_self hmarg]

theorem hmcmmTransition_mul_hmcmmInit_recovery [Fintype S] [DecidableEq S]
    (p : (S × S) → (S × S) → ℝ) (pi : S × S → ℝ) (e i e' i' : S)
    (hpi : pi (e, i) ≠ 0) (hmarg : hmcmmSecondMarginal p e i i' ≠ 0)
    (hp_row : ∑ s' : S × S, p (e, i) s' = 1) (hp_next : ∑ s' : S × S, p (e', i') s' = 1) :
    (∑ j' : S, hmcmmTransition p (e, i, i') (e', i', j') * hmcmmInit p pi (e, i, i')) /
      (∑ j : S, hmcmmInit p pi (e, i, j)) = p (e, i) (e', i') := by
  rw [sum_hmcmmInit_eq_pi p pi e i hp_row]
  simp_rw [show ∀ j' : S,
      hmcmmTransition p (e, i, i') (e', i', j') * hmcmmInit p pi (e, i, i') =
        hmcmmSecondMarginal p e' i' j' * (p (e, i) (e', i') * pi (e, i)) from fun j' ↦ by
    rw [hmcmmTransition_same, hmcmmInit_apply, div_mul_eq_mul_div, mul_div_assoc,
      mul_div_cancel_left₀ _ hmarg]; ring]
  rw [← Finset.sum_mul, sum_hmcmmSecondMarginal, hp_next, one_mul, mul_div_cancel_right₀ _ hpi]

end Lemma2Parameters

/-! ### Section 3: Lemma 2 Items (1)–(3) on the Genuine CTMC Skeleton -/

section Lemma2OnSkeleton

/-- One-step joint transition-observation probability $p_{\Delta t}((e,i,0), (e',i',y))$. -/
noncomputable def eiyOneStepJoint (lam mu alpha nu dt : ℝ) (s : ℕ × ℕ) (w : ℕ × ℕ × ℕ) : ℝ :=
  eiyTransitionProb lam mu alpha nu dt (s.1, s.2, 0) w

theorem tsum_eiyTransitionProb_isolated_eq_eiTransitionProb (lam mu alpha nu dt : ℝ)
    (s s' : ℕ × ℕ) :
    ∑' y : ℕ, eiyOneStepJoint lam mu alpha nu dt s (s'.1, s'.2, y) =
      eiTransitionProb lam mu alpha nu dt s s' :=
  (eiTransitionProb_def lam mu alpha nu dt s s').symm

/-- Lemma 2's 3D state projection $X_{n+1} = (E_n, I_n, I_{n+1})$ on `eiyChainLaw` paths. -/
def lemma2State (ω : ℕ → ℕ × ℕ × ℕ) (n : ℕ) : ℕ × ℕ × ℕ :=
  ((ω n).1, (ω n).2.1, (ω (n + 1)).2.1)

/-- Incremental observation $Y_{n+1} = Y_{(n\Delta t, (n+1)\Delta t]}$ on `eiyChainLaw` paths. -/
def lemma2Obs (ω : ℕ → ℕ × ℕ × ℕ) (n : ℕ) : ℕ := (ω (n + 1)).2.2

variable {lam mu alpha nu dt : ℝ}

/-- Lemma 2 item (3) on the genuine CTMC skeleton: $\mathbb{P}(X_1 = (e,i,j)) = \rho_{e,i,j}$. -/
theorem eiyChainLaw_lemma2State_zero (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha)
    (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) {pi : ℕ × ℕ → ℝ} (hpi_nn : ∀ s, 0 ≤ pi s)
    (hpi_one : ∑' s, pi s = 1) (e i j : ℕ) :
    (eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi).real
        {ω | lemma2State ω 0 = (e, i, j)} =
      hmcmmInit (eiTransitionProb lam mu alpha nu dt) pi (e, i, j) := by
  let P := eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi
  let Q := eiChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi
  have hmap_m : Measurable (fun (ω : ℕ → ℕ × ℕ × ℕ) (n : ℕ) ↦ ((ω n).1, (ω n).2.1)) :=
    measurable_pi_iff.mpr fun n ↦
      (measurable_of_countable (fun s : ℕ × ℕ × ℕ ↦ (s.1, s.2.1))).comp (measurable_pi_apply n)
  have hset_m : MeasurableSet ({η : ℕ → ℕ × ℕ | η 0 = (e, i) ∧ (η 1).2 = j}) := by
    have h1 : MeasurableSet ((fun η : ℕ → ℕ × ℕ ↦ η 0) ⁻¹' {(e, i)}) :=
      (measurable_pi_apply 0) (measurableSet_singleton (e, i))
    have h2 : MeasurableSet ((fun η : ℕ → ℕ × ℕ ↦ (η 1).2) ⁻¹' {j}) :=
      (measurable_snd.comp (measurable_pi_apply 1)) (measurableSet_singleton j)
    exact h1.inter h2
  have hproj_eq : P {ω | lemma2State ω 0 = (e, i, j)} = Q {η | η 0 = (e, i) ∧ (η 1).2 = j} := by
    rw [show Q = P.map (fun ω n ↦ ((ω n).1, (ω n).2.1)) from
        (eiyChainLaw_map_projEI hlam hmu halpha hnu hdt hpi_nn hpi_one).symm,
      Measure.map_apply hmap_m hset_m]
    congr 1; ext ω; simp [lemma2State, Prod.ext_iff, and_assoc]
  have hdisj : Pairwise (Function.onFun Disjoint fun e' : ℕ ↦
      {η : ℕ → ℕ × ℕ | η 0 = (e, i) ∧ η 1 = (e', j)}) := fun a b hab ↦
    Set.disjoint_left.mpr fun η ha hb ↦ hab (congrArg Prod.fst (ha.2.symm.trans hb.2))
  have hmeas : ∀ e' : ℕ, MeasurableSet {η : ℕ → ℕ × ℕ | η 0 = (e, i) ∧ η 1 = (e', j)} := fun _ ↦
    MeasurableSet.inter ((measurable_pi_apply 0) (measurableSet_singleton _))
      ((measurable_pi_apply 1) (measurableSet_singleton _))
  have heach : ∀ e' : ℕ, Q {η | η 0 = (e, i) ∧ η 1 = (e', j)} =
      ENNReal.ofReal (pi (e, i) * eiTransitionProb lam mu alpha nu dt (e, i) (e', j)) := fun e' ↦ by
    let w : Fin 2 → ℕ × ℕ := ![(e, i), (e', j)]
    have hpre : {η : ℕ → ℕ × ℕ | η 0 = (e, i) ∧ η 1 = (e', j)} =
        (fun η (k : Fin 2) ↦ η k.1) ⁻¹' {w} := by ext η; simp [funext_iff, Fin.forall_fin_two, w]
    rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton w)]
    have hpf := eiChainLaw_prefixLaw_singleton hlam hmu halpha hnu hdt pi 1 w
    rw [prefixLaw_def, blockLaw_def] at hpf; rw [hpf]; simp [w, ENNReal.ofReal_mul (hpi_nn (e, i))]
  rw [Measure.real, hproj_eq,
    show {η : ℕ → ℕ × ℕ | η 0 = (e, i) ∧ (η 1).2 = j} =
      ⋃ e' : ℕ, {η | η 0 = (e, i) ∧ η 1 = (e', j)} by ext η; simp [Prod.ext_iff],
    measure_iUnion hdisj hmeas]
  simp_rw [heach]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun e' ↦ mul_nonneg (hpi_nn (e, i))
      (eiTransitionProb_nonneg hlam hmu halpha hnu hdt _ _))
      (((summable_eiTransitionProb hlam hmu halpha hnu hdt (e, i)).comp_injective fun _ _ h ↦ by
        simp only [Prod.mk.injEq] at h; exact h.1).mul_left _),
    tsum_init_step_eq_hmcmmInit,
    ENNReal.toReal_ofReal (hmcmmInit_nonneg _ _ (eiTransitionProb_nonneg hlam hmu halpha hnu hdt)
      hpi_nn _)]

/-- Lemma 2 item (2) on the genuine CTMC skeleton. -/
theorem eiyChainLaw_lemma2State_obs_zero (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha)
    (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) {pi : ℕ × ℕ → ℝ} (hpi_nn : ∀ s, 0 ≤ pi s) (e i j y : ℕ) :
    (eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi).real
        {ω | lemma2State ω 0 = (e, i, j) ∧ lemma2Obs ω 0 = y} =
      pi (e, i) * hmcmmJointSecondMarginal (eiyOneStepJoint lam mu alpha nu dt) e i j y := by
  let P := eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi
  have heq_ae : P {ω | lemma2State ω 0 = (e, i, j) ∧ lemma2Obs ω 0 = y} =
      P {ω | ω 0 = (e, i, 0) ∧ (ω 1).2.1 = j ∧ (ω 1).2.2 = y} := by
    refine measure_congr ?_
    filter_upwards [eiyChainLaw_ae_y0_zero hlam hmu halpha hnu hdt pi] with ω h0
    simp only [lemma2State, lemma2Obs, Prod.ext_iff, h0, zero_add]; tauto
  have hdisj : Pairwise (Function.onFun Disjoint fun e' : ℕ ↦
      {ω : ℕ → ℕ × ℕ × ℕ | ω 0 = (e, i, 0) ∧ ω 1 = (e', j, y)}) := fun a b hab ↦
    Set.disjoint_left.mpr fun ω ha hb ↦ hab (congrArg Prod.fst (ha.2.symm.trans hb.2))
  have hmeas : ∀ e' : ℕ, MeasurableSet {ω : ℕ → ℕ × ℕ × ℕ | ω 0 = (e, i, 0) ∧ ω 1 = (e', j, y)} :=
    fun _ ↦ MeasurableSet.inter ((measurable_pi_apply 0) (measurableSet_singleton _))
      ((measurable_pi_apply 1) (measurableSet_singleton _))
  have heach : ∀ e' : ℕ, P {ω | ω 0 = (e, i, 0) ∧ ω 1 = (e', j, y)} =
      ENNReal.ofReal (pi (e, i) * eiyOneStepJoint lam mu alpha nu dt (e, i) (e', j, y)) := by
    intro e'
    let w : Fin 2 → ℕ × ℕ × ℕ := ![(e, i, 0), (e', j, y)]
    have hpre : {ω : ℕ → ℕ × ℕ × ℕ | ω 0 = (e, i, 0) ∧ ω 1 = (e', j, y)} =
        (fun ω (k : Fin 2) ↦ ω k.1) ⁻¹' {w} := by ext ω; simp [funext_iff, Fin.forall_fin_two, w]
    rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton w)]
    have hpf := eiyChainLaw_prefixLaw_singleton hlam hmu halpha hnu hdt pi 1 w
    rw [prefixLaw_def, blockLaw_def] at hpf
    rw [hpf]; simp [w, eiyOneStepJoint, ENNReal.ofReal_mul (hpi_nn (e, i))]
  have hnn : ∀ e' : ℕ, 0 ≤ pi (e, i) * eiyOneStepJoint lam mu alpha nu dt (e, i) (e', j, y) :=
    fun e' ↦ mul_nonneg (hpi_nn (e, i)) (eiyTransitionProb_nonneg hlam hmu halpha hnu hdt _ _)
  rw [Measure.real, heq_ae,
    show {ω : ℕ → ℕ × ℕ × ℕ | ω 0 = (e, i, 0) ∧ (ω 1).2.1 = j ∧ (ω 1).2.2 = y} =
      ⋃ e' : ℕ, {ω | ω 0 = (e, i, 0) ∧ ω 1 = (e', j, y)} by ext ω; simp [Prod.ext_iff],
    measure_iUnion hdisj hmeas]
  simp_rw [heach]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn
      (((summable_eiyTransitionProb hlam hmu halpha hnu hdt (e, i, 0)).comp_injective fun _ _ h ↦ by
        simp only [Prod.mk.injEq] at h; exact h.1).mul_left _),
    tsum_mul_left, ← hmcmmJointSecondMarginal_apply]
  exact ENNReal.toReal_ofReal (mul_nonneg (hpi_nn (e, i))
    (tsum_nonneg fun e' ↦ eiyTransitionProb_nonneg hlam hmu halpha hnu hdt _ _))

/-- Conditional emission identity of Lemma 2 item (2) on the genuine CTMC skeleton. -/
theorem eiyChainLaw_condEmission_eq_hmcmmEmission (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) {pi : ℕ × ℕ → ℝ} (hpi_nn : ∀ s, 0 ≤ pi s)
    (hpi_one : ∑' s, pi s = 1) (e i j y : ℕ) (hpi : pi (e, i) ≠ 0) :
    (eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi).real
        {ω | lemma2State ω 0 = (e, i, j) ∧ lemma2Obs ω 0 = y} /
      (eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi).real
        {ω | lemma2State ω 0 = (e, i, j)} =
      hmcmmEmission (eiTransitionProb lam mu alpha nu dt)
        (eiyOneStepJoint lam mu alpha nu dt) (e, i, j) y := by
  rw [eiyChainLaw_lemma2State_obs_zero hlam hmu halpha hnu hdt hpi_nn,
    eiyChainLaw_lemma2State_zero hlam hmu halpha hnu hdt hpi_nn hpi_one,
    hmcmmInit_apply, mul_comm (hmcmmSecondMarginal _ _ _ _),
    mul_div_mul_left _ _ hpi, hmcmmEmission_apply]

/-- Countable stochasticity of Lemma 2's $Q, \psi, \rho$ on the genuine CTMC skeleton. -/
theorem tsum_hmcmmTransition_skeleton_eq_one (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha)
    (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) (e i j : ℕ)
    (hmarg : hmcmmSecondMarginal (eiTransitionProb lam mu alpha nu dt) e i j ≠ 0) :
    ∑' x' : ℕ × ℕ × ℕ, hmcmmTransition (eiTransitionProb lam mu alpha nu dt) (e, i, j) x' = 1 :=
  tsum_hmcmmTransition_eq_one e i j (eiTransitionProb_nonneg hlam hmu halpha hnu hdt) hmarg
    (tsum_eiTransitionProb_eq_one hlam hmu halpha hnu hdt)

theorem tsum_hmcmmEmission_skeleton_eq_one (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha)
    (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) (e i j : ℕ)
    (hmarg : hmcmmSecondMarginal (eiTransitionProb lam mu alpha nu dt) e i j ≠ 0) :
    ∑' y : ℕ, hmcmmEmission (eiTransitionProb lam mu alpha nu dt)
      (eiyOneStepJoint lam mu alpha nu dt) (e, i, j) y = 1 :=
  tsum_hmcmmEmission_eq_one e i j (eiTransitionProb_nonneg hlam hmu halpha hnu hdt)
    (fun s w ↦ eiyTransitionProb_nonneg hlam hmu halpha hnu hdt (s.1, s.2, 0) w)
    ((summable_eiTransitionProb hlam hmu halpha hnu hdt (e, i)).comp_injective fun _ _ h ↦ by
      simp only [Prod.mk.injEq] at h; exact h.1) hmarg
    (fun k ↦ summable_eiyTransitionProb_isolated hlam hmu halpha hnu hdt (e, i) (k, j))
    (fun k ↦ tsum_eiyTransitionProb_isolated_eq_eiTransitionProb lam mu alpha nu dt (e, i) (k, j))

private def eiProj (ω : ℕ → ℕ × ℕ × ℕ) (n : ℕ) : ℕ × ℕ := ((ω n).1, (ω n).2.1)
private theorem measurable_eiProj : Measurable eiProj := measurable_pi_iff.mpr fun n ↦
  (measurable_of_countable (fun s : ℕ × ℕ × ℕ ↦ (s.1, s.2.1))).comp (measurable_pi_apply n)

private theorem markovChainLaw_iUnion_eval_succ {α : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] (ν : Measure α)
    (κ : Kernel α α) [IsMarkovKernel κ] {n : ℕ} (B : Set (ℕ → α))
    (hB : MeasurableSet[Filtration.piLE n] B) (hB_m : MeasurableSet B)
    (g : ℕ → α) (hg : Function.Injective g) (f : ℕ → ℝ) (hf_nn : ∀ e', 0 ≤ f e')
    (hf_sum : Summable f) (hker : ∀ ω ∈ B, ∀ e', κ (ω n) {g e'} = ENNReal.ofReal (f e')) :
    (markovChainLaw ν κ).real (⋃ e', B ∩ (fun ω ↦ ω (n + 1)) ⁻¹' {g e'}) =
      (markovChainLaw ν κ).real B * ∑' e', f e' := by
  let s : ℕ → Set (ℕ → α) := fun e' ↦ B ∩ (fun ω ↦ ω (n + 1)) ⁻¹' {g e'}
  have hs_d : Pairwise (Function.onFun Disjoint s) := fun _ _ h ↦
    Set.disjoint_left.mpr fun _ ha hb ↦ h (hg (ha.2.symm.trans hb.2))
  have hs_m : ∀ e', MeasurableSet (s e') := fun _ ↦
    hB_m.inter ((measurable_pi_apply (n + 1)) (measurableSet_singleton _))
  change (markovChainLaw ν κ).real (⋃ e', s e') = _; rw [Measure.real, measure_iUnion hs_d hs_m]
  simp_rw [fun e' ↦ show markovChainLaw ν κ (s e') = markovChainLaw ν κ B * ENNReal.ofReal (f e')
    from by rw [Measure.markovChainLaw_inter_preimage_eval_succ ν κ n hB
        (measurableSet_singleton _), setLIntegral_congr_fun hB_m fun ω hω ↦ hker ω hω e',
      setLIntegral_const, mul_comm]]
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hf_nn hf_sum, ENNReal.toReal_mul,
    ← Measure.real, ENNReal.toReal_ofReal (tsum_nonneg hf_nn)]

/-- **Lemma 2 items (1) and (3) for $X_n$ alone on finite horizons**: `lemma2State` under
`eiyChainLaw` follows the Markov chain law `(hmcmmInit, hmcmmTransition)` for all `T : ℕ`. -/
theorem eiyChainLaw_lemma2State_path_eq (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha)
    (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) {pi : ℕ × ℕ → ℝ} (hpi_nn : ∀ s, 0 ≤ pi s)
    (hpi_one : ∑' s, pi s = 1) {T : ℕ} (x : Fin (T + 1) → ℕ × ℕ × ℕ)
    (hmarg : ∀ t : Fin T,
      hmcmmSecondMarginal (eiTransitionProb lam mu alpha nu dt)
        (x t.castSucc).1 (x t.castSucc).2.1 (x t.castSucc).2.2 ≠ 0) :
    (eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi).real
        {ω | ∀ t : Fin (T + 1), lemma2State ω t.1 = x t} =
      hmcmmInit (eiTransitionProb lam mu alpha nu dt) pi (x 0) *
        ∏ k : Fin T,
          hmcmmTransition (eiTransitionProb lam mu alpha nu dt) (x k.castSucc) (x k.succ) := by
  let P := eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi
  let Q := eiChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi
  set p := eiTransitionProb lam mu alpha nu dt
  by_cases hchain : ∀ k : Fin T, (x k.succ).2.1 = (x k.castSucc).2.2
  · let w : ℕ → Fin (T + 2) → ℕ × ℕ := fun e' ↦
      Fin.snoc (fun t : Fin (T + 1) ↦ ((x t).1, (x t).2.1)) (e', (x (Fin.last T)).2.2)
    let cyl : ℕ → Set (ℕ → ℕ × ℕ) := fun e' ↦ (fun η (k : Fin (T + 2)) ↦ η k.1) ⁻¹' {w e'}
    have hcyl_m : ∀ e' : ℕ, MeasurableSet (cyl e') := fun _ ↦
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1) (measurableSet_singleton _)
    have hproj_eq : P {ω | ∀ t : Fin (T + 1), lemma2State ω t.1 = x t} = Q (⋃ e', cyl e') := by
      rw [show Q = P.map eiProj from
          (eiyChainLaw_map_projEI hlam hmu halpha hnu hdt hpi_nn hpi_one).symm,
        Measure.map_apply measurable_eiProj (MeasurableSet.iUnion hcyl_m)]
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion, cyl,
        Set.mem_singleton_iff, eiProj]
      constructor
      · intro h; refine ⟨(ω (T + 1)).1, funext <| Fin.lastCases ?_ fun t ↦ ?_⟩
        · have hl := h (Fin.last T); simp [lemma2State, w, Fin.snoc_last, ← hl]
        · simp [w, Fin.snoc_castSucc, ← h t, lemma2State]
      · rintro ⟨e', he'⟩ t
        have ht := congrFun he' t.castSucc; dsimp only [w] at ht; rw [Fin.snoc_castSucc] at ht
        refine Prod.ext (Prod.ext_iff.mp ht).1 (Prod.ext (Prod.ext_iff.mp ht).2
          (Fin.lastCases ?_ (fun k ↦ ?_) t))
        · simpa [w, Fin.snoc_last, lemma2State] using
            congrArg Prod.snd (congrFun he' (Fin.last (T + 1)))
        · have hk := congrArg Prod.snd (congrFun he' k.succ.castSucc); dsimp only [w] at hk
          rw [Fin.snoc_castSucc] at hk; dsimp only [lemma2State]; exact hk.trans (hchain k)
    let c : ℝ := pi ((x 0).1, (x 0).2.1) *
      ∏ k : Fin T, p ((x k.castSucc).1, (x k.castSucc).2.1) ((x k.succ).1, (x k.succ).2.1)
    have hc_nn : 0 ≤ c := mul_nonneg (hpi_nn _)
      (Finset.prod_nonneg fun k _ ↦ eiTransitionProb_nonneg hlam hmu halpha hnu hdt _ _)
    have heach (e' : ℕ) : Q (cyl e') = ENNReal.ofReal (c *
        p ((x (Fin.last T)).1, (x (Fin.last T)).2.1) (e', (x (Fin.last T)).2.2)) := by
      rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton (w e'))]
      have hpf := eiChainLaw_prefixLaw_singleton hlam hmu halpha hnu hdt pi (T + 1) (w e')
      rw [prefixLaw_def, blockLaw_def] at hpf
      rw [hpf, show w e' 0 = ((x 0).1, (x 0).2.1) by simp [w], Fin.prod_univ_castSucc]
      simp only [w, Fin.snoc_last, Fin.succ_last, Fin.snoc_castSucc, Fin.succ_castSucc]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ eiTransitionProb_nonneg hlam hmu halpha hnu
        hdt _ _), ← mul_assoc, ← ENNReal.ofReal_mul (hpi_nn _), ← ENNReal.ofReal_mul hc_nn]
    have hcyl_disj : Pairwise (Function.onFun Disjoint cyl) := fun _ _ hab ↦
      Set.disjoint_left.mpr fun _ ha hb ↦ hab <| by
        simpa [cyl, w, Fin.snoc_last] using congrArg Prod.fst
          ((congrFun ha (Fin.last (T + 1))).symm.trans (congrFun hb (Fin.last (T + 1))))
    rw [Measure.real, hproj_eq, measure_iUnion hcyl_disj hcyl_m]; simp_rw [heach]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun e' ↦ mul_nonneg hc_nn (eiTransitionProb_nonneg hlam
        hmu halpha hnu hdt _ _)) (((summable_eiTransitionProb hlam hmu halpha hnu hdt
        ((x (Fin.last T)).1, (x (Fin.last T)).2.1)).comp_injective fun _ _ h ↦ (Prod.mk.injEq ..
        |>.mp h).1).mul_left c), tsum_mul_left, ← hmcmmSecondMarginal_apply, ENNReal.toReal_ofReal
      (mul_nonneg hc_nn (hmcmmSecondMarginal_nonneg _ (eiTransitionProb_nonneg hlam hmu halpha hnu
        hdt) _ _ _))]
    let m : Fin (T + 1) → ℝ := fun t ↦ hmcmmSecondMarginal p (x t).1 (x t).2.1 (x t).2.2
    rw [hmcmmInit, show (∏ k : Fin T, hmcmmTransition p (x k.castSucc) (x k.succ)) = (∏ k : Fin T,
        p ((x k.castSucc).1, (x k.castSucc).2.1) ((x k.succ).1, (x k.succ).2.1)) *
        ∏ k : Fin T, m k.succ / m k.castSucc by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun k _ ↦ by
        rw [hmcmmTransition_def]; split_ifs with h; · dsimp [m]; ring
        · exact absurd (hchain k) h]; change c * m (Fin.last T) = _
    rw [← show m 0 * (∏ k : Fin T, m k.succ / m k.castSucc) = m (Fin.last T) by
      rw [Finset.prod_div_distrib, mul_div_assoc', ← Fin.prod_univ_succ m, Fin.prod_univ_castSucc m,
        mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hmarg k)]]; dsimp [c, m]; ring
  · push Not at hchain; obtain ⟨k₀, hk₀⟩ := hchain
    rw [show {ω : ℕ → ℕ × ℕ × ℕ | ∀ t : Fin (T + 1), lemma2State ω t.1 = x t} = ∅ by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro h
        exact hk₀ (by rw [← h k₀.castSucc, ← h k₀.succ]; rfl), measureReal_empty,
      Finset.prod_eq_zero (Finset.mem_univ k₀) (hmcmmTransition_of_ne p hk₀), mul_zero]

/-- One-step state marginal of `lemma2State` at arbitrary step `n : ℕ`. -/
theorem eiyChainLaw_lemma2State_at (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha)
    (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) {pi : ℕ × ℕ → ℝ} (hpi_nn : ∀ s, 0 ≤ pi s)
    (hpi_one : ∑' s, pi s = 1) (n e i j : ℕ) :
    (eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi).real
        {ω | lemma2State ω n = (e, i, j)} =
      (eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi).real
          {ω | (ω n).1 = e ∧ (ω n).2.1 = i} *
        hmcmmSecondMarginal (eiTransitionProb lam mu alpha nu dt) e i j := by
  have := isProbabilityMeasure_piMeasure hpi_nn hpi_one
  have := isMarkovKernel_eiDiscreteKernel hlam hmu halpha hnu hdt
  let P := eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi
  let Q := eiChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi
  let B' : Set (ℕ → ℕ × ℕ) := (fun η : ℕ → ℕ × ℕ ↦ η n) ⁻¹' {(e, i)}
  have hB' := Filtration.adapted_piLE (X := fun _ : ℕ ↦ ℕ × ℕ) n (measurableSet_singleton (e, i))
  have hB'_m : MeasurableSet B' := (measurable_pi_apply n) (measurableSet_singleton (e, i))
  have hPQ : Q = P.map eiProj :=
    (eiyChainLaw_map_projEI hlam hmu halpha hnu hdt hpi_nn hpi_one).symm
  rw [show P.real {ω | lemma2State ω n = (e, i, j)} = Q.real (⋃ e', B' ∩ (fun η ↦ η (n + 1)) ⁻¹'
      {(e', j)}) by
    rw [Measure.real, Measure.real, ← show B' ∩ ((Prod.snd ∘ fun η : ℕ → ℕ × ℕ ↦ η (n + 1)) ⁻¹'
        {j}) = ⋃ e', B' ∩ (fun η ↦ η (n + 1)) ⁻¹' {(e', j)} by ext η; simp [B', Prod.ext_iff],
      hPQ, Measure.map_apply measurable_eiProj (hB'_m.inter
        ((measurable_snd.comp (measurable_pi_apply _)) (measurableSet_singleton _)))]
    congr 2; ext ω; simp [B', lemma2State, eiProj, Prod.ext_iff, and_assoc]]
  rw [show P.real {ω | (ω n).1 = e ∧ (ω n).2.1 = i} = Q.real B' by
    rw [Measure.real, Measure.real, hPQ, Measure.map_apply measurable_eiProj hB'_m]
    congr 2; ext ω; simp [B', eiProj, Prod.ext_iff], hmcmmSecondMarginal_apply]
  exact markovChainLaw_iUnion_eval_succ (piMeasure pi) (eiDiscreteKernel lam mu alpha nu dt)
    B' hB' hB'_m (fun e' ↦ (e', j)) (fun _ _ h ↦ (Prod.mk.injEq .. |>.mp h).1) _
    (fun _ ↦ eiTransitionProb_nonneg hlam hmu halpha hnu hdt _ _) ((summable_eiTransitionProb hlam
      hmu halpha hnu hdt (e, i)).comp_injective fun _ _ h ↦ (Prod.mk.injEq .. |>.mp h).1)
    fun η hη _ ↦ by
      simp only [B', Set.mem_preimage, Set.mem_singleton_iff] at hη
      rw [eiDiscreteKernel, eiKernel_apply_singleton hdt, hη]

/-- **Lemma 2 item (2) at arbitrary step `n : ℕ`**:
$\mathbb{P}(Y_n = y \mid X_n = (e, i, j)) = \psi_{(e,i,j)}(y)$ for all $n$. -/
theorem eiyChainLaw_condEmission_at_eq_hmcmmEmission (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) {pi : ℕ × ℕ → ℝ} (hpi_nn : ∀ s, 0 ≤ pi s)
    (hpi_one : ∑' s, pi s = 1) (n e i j y : ℕ)
    (hpos : (eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi).real
      {ω | (ω n).1 = e ∧ (ω n).2.1 = i} ≠ 0) :
    (eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi).real
        {ω | lemma2State ω n = (e, i, j) ∧ lemma2Obs ω n = y} /
      (eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi).real
        {ω | lemma2State ω n = (e, i, j)} =
      hmcmmEmission (eiTransitionProb lam mu alpha nu dt)
        (eiyOneStepJoint lam mu alpha nu dt) (e, i, j) y := by
  have := isProbabilityMeasure_eiyInitMeasure hpi_nn hpi_one
  have := isMarkovKernel_eiyStepKernel hlam hmu halpha hnu hdt
  let f : ℕ × ℕ × ℕ → ℕ × ℕ := fun s ↦ (s.1, s.2.1)
  let B : Set (ℕ → ℕ × ℕ × ℕ) := f ∘ (fun ω : ℕ → ℕ × ℕ × ℕ ↦ ω n) ⁻¹' {(e, i)}
  have hB := ((measurable_of_countable f).comp (Filtration.adapted_piLE (X := fun _ : ℕ ↦ ℕ × ℕ × ℕ)
    n)) (measurableSet_singleton (e, i))
  have hB_m : MeasurableSet B := (Filtration.piLE (X := fun _ : ℕ ↦ ℕ × ℕ × ℕ)).le n _ hB
  have hobs := markovChainLaw_iUnion_eval_succ (eiyInitMeasure pi)
    (eiyStepKernel lam mu alpha nu dt)
    B hB hB_m (fun e' ↦ (e', j, y)) (fun _ _ h ↦ (Prod.mk.injEq .. |>.mp h).1)
    (fun e' ↦ eiyOneStepJoint lam mu alpha nu dt (e, i) (e', j, y))
    (fun _ ↦ eiyTransitionProb_nonneg hlam hmu halpha hnu hdt _ _) ((summable_eiyTransitionProb
      hlam hmu halpha hnu hdt (e, i, 0)).comp_injective fun _ _ h ↦ (Prod.mk.injEq .. |>.mp h).1)
    fun ω hω _ ↦ by
      simp only [B, f, Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
        Prod.mk.injEq] at hω; rw [eiyStepKernel_apply_singleton hdt, hω.1, hω.2]; rfl
  rw [show {ω : ℕ → ℕ × ℕ × ℕ | lemma2State ω n = (e, i, j) ∧ lemma2Obs ω n = y} =
      ⋃ e', B ∩ (fun ω ↦ ω (n + 1)) ⁻¹' {(e', j, y)} by
    ext ω; simp [B, f, lemma2State, lemma2Obs, Prod.ext_iff, and_assoc]]
  change (markovChainLaw _ _).real _ / _ = _
  rw [hobs, show B = {ω | (ω n).1 = e ∧ (ω n).2.1 = i} by ext ω; simp [B, f, Prod.ext_iff],
    show markovChainLaw (eiyInitMeasure pi) (eiyStepKernel lam mu alpha nu dt) =
      eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi from rfl,
    eiyChainLaw_lemma2State_at hlam hmu halpha hnu hdt hpi_nn hpi_one,
    hmcmmEmission_apply, hmcmmJointSecondMarginal_apply, mul_div_mul_left _ _ hpos]

end Lemma2OnSkeleton

/-! ### Section 4: Standard-Lean-Axioms Formal Refutation of Lemma 2's Headline HMM Claim -/

section Lemma2Refutation

/-- Under an HMM `(rho, Q, psi)`, the marginal joint probability of `(X_2, X_3, Y_2)`. -/
noncomputable def hmmX2X3Y2Prob (rho : (ℕ × ℕ × ℕ) → ℝ)
    (Q : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℝ) (psi : (ℕ × ℕ × ℕ) → ℕ → ℝ)
    (x₂ x₃ : ℕ × ℕ × ℕ) (y₂ : ℕ) : ℝ :=
  (∑' x₁ : ℕ × ℕ × ℕ, rho x₁ * Q x₁ x₂) * Q x₂ x₃ * psi x₂ y₂

variable {lam mu alpha nu dt : ℝ}

private theorem eiyChainLaw_x2_x3_y2_zero (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha)
    (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) {pi : ℕ × ℕ → ℝ} (hpi_nn : ∀ s, 0 ≤ pi s)
    (hpi_one : ∑' s, pi s = 1) :
    (eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi).real
        {ω | lemma2State ω 1 = (1, 0, 0) ∧ lemma2State ω 2 = (0, 0, 0) ∧ lemma2Obs ω 1 = 0} =
      0 := by
  let P := eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi
  let B : Set (ℕ → ℕ × ℕ × ℕ) := {ω | (ω 1).1 = 1 ∧ (ω 1).2.1 = 0}
  have hB_m : MeasurableSet B :=
    ((measurable_fst.comp (measurable_pi_apply 1)) (measurableSet_singleton 1)).inter
      ((measurable_fst.comp (measurable_snd.comp (measurable_pi_apply 1)))
        (measurableSet_singleton 0))
  have hB : MeasurableSet[Filtration.piLE 1] B := by
    rw [Filtration.piLE_eq_comap_prefix]
    exact ⟨{w : Fin 2 → ℕ × ℕ × ℕ | (w 1).1 = 1 ∧ (w 1).2.1 = 0},
      ((measurable_fst.comp (measurable_pi_apply 1)) (measurableSet_singleton 1)).inter
        ((measurable_fst.comp (measurable_snd.comp (measurable_pi_apply 1)))
          (measurableSet_singleton 0)), by ext ω; rfl⟩
  have hsub : {ω | lemma2State ω 1 = (1, 0, 0) ∧ lemma2State ω 2 = (0, 0, 0) ∧
      lemma2Obs ω 1 = 0} ⊆ B ∩ (fun ω ↦ ω 2) ⁻¹' {(0, 0, 0)} := by
    intro ω ⟨h1, h2, hy⟩; simp only [lemma2State, lemma2Obs, Prod.mk.injEq] at h1 h2 hy
    exact ⟨⟨h1.1, h1.2.1⟩, Prod.ext h2.1 (Prod.ext h2.2.1 hy)⟩
  have hzero : P (B ∩ (fun ω ↦ ω 2) ⁻¹' {(0, 0, 0)}) = 0 := by
    rw [eiyChainLaw_inter_preimage_eval_succ hlam hmu halpha hnu hdt hpi_nn hpi_one 1 hB
      (measurableSet_singleton _), setLIntegral_congr_fun hB_m fun ω hω ↦ by
        rw [eiyStepKernel_apply_singleton hdt, hω.1, hω.2,
          eiyTransitionProb_eq_zero_of_total_lt lam mu alpha nu dt (by simp [eiyTotal_apply]),
          ENNReal.ofReal_zero], lintegral_zero]
  rw [Measure.real, measure_mono_null hsub hzero, ENNReal.toReal_zero]

private theorem eiyChainLaw_cylinder4_pos (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha)
    (hnu : 0 ≤ nu) (hdt : 0 ≤ dt) {pi : ℕ × ℕ → ℝ} (hpi_nn : ∀ s, 0 ≤ pi s)
    (hpi_one : ∑' s, pi s = 1) (w : Fin 4 → ℕ × ℕ × ℕ) (hw0 : (w 0).2.2 = 0)
    (hpi0 : 0 < pi ((w 0).1, (w 0).2.1))
    (hstep : ∀ k : Fin 3,
      0 < eiyTransitionProb lam mu alpha nu dt
        ((w k.castSucc).1, (w k.castSucc).2.1, 0) (w k.succ)) :
    0 < (eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi).real
        {ω | ∀ k : Fin 4, ω k.1 = w k} := by
  have := isProbabilityMeasure_eiyChainLaw hlam hmu halpha hnu hdt hpi_nn hpi_one
  have hpos : 0 < pi ((w 0).1, (w 0).2.1) *
      ∏ k : Fin 3, eiyTransitionProb lam mu alpha nu dt
        ((w k.castSucc).1, (w k.castSucc).2.1, 0) (w k.succ) :=
    mul_pos hpi0 (Finset.prod_pos fun k _ ↦ hstep k)
  rw [Measure.real,
    show {ω : ℕ → ℕ × ℕ × ℕ | ∀ k : Fin 4, ω k.1 = w k} =
      (fun ω (k : Fin 4) ↦ ω k.1) ⁻¹' {w} by ext ω; simp [funext_iff],
    ← Measure.map_apply (by fun_prop) (measurableSet_singleton w)]
  have hpf := eiyChainLaw_prefixLaw_singleton hlam hmu halpha hnu hdt pi 3 w
  rw [prefixLaw_def, blockLaw_def] at hpf; rw [hpf]; simp only [hw0, ↓reduceIte]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ (hstep k).le), ← ENNReal.ofReal_mul hpi0.le,
    ENNReal.toReal_ofReal hpos.le]
  exact hpos

private theorem exists_pi_pos {pi : ℕ × ℕ → ℝ} (hpi_nn : ∀ s, 0 ≤ pi s)
    (hpi_one : ∑' s, pi s = 1) : ∃ s : ℕ × ℕ, 0 < pi s := by
  by_contra h; push Not at h
  have hz : ∀ s, pi s = 0 := fun s ↦ le_antisymm (h s) (hpi_nn s)
  simp [hz] at hpi_one

/-- **Formal Refutation of Lemma 2 (`\label{lemme2}`, `ei-arxiv-V2.tex` line 218) — Literal
Parameters**: For all $\lambda \ge 0, \mu, \alpha, \nu, \Delta t > 0$ and every initial
distribution $\pi$, Lemma 2's HMM $M = (Q, \psi, \rho)$ assigns strictly positive probability to
$(X_2 = (1,0,0), X_3 = (0,0,0), Y_2 = 0)$, whereas the true process assigns probability $0$. -/
theorem lemma2_not_hmm_literal (hlam : 0 ≤ lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hnu : 0 < nu) (hdt : 0 < dt) (pi : ℕ × ℕ → ℝ) (hpi_nn : ∀ s, 0 ≤ pi s)
    (hpi_one : ∑' s, pi s = 1) :
    (eiyChainLaw lam mu alpha nu dt hlam hmu.le halpha.le hnu.le hdt.le pi).real
        {ω | lemma2State ω 1 = (1, 0, 0) ∧ lemma2State ω 2 = (0, 0, 0) ∧ lemma2Obs ω 1 = 0} ≠
      hmmX2X3Y2Prob (hmcmmInit (eiTransitionProb lam mu alpha nu dt) pi)
        (hmcmmTransition (eiTransitionProb lam mu alpha nu dt))
        (hmcmmEmission (eiTransitionProb lam mu alpha nu dt)
          (eiyOneStepJoint lam mu alpha nu dt))
        (1, 0, 0) (0, 0, 0) 0 := by
  rw [eiyChainLaw_x2_x3_y2_zero hlam hmu.le halpha.le hnu.le hdt.le hpi_nn hpi_one]
  refine ne_of_lt ?_
  set p := eiTransitionProb lam mu alpha nu dt
  set pJ := eiyOneStepJoint lam mu alpha nu dt
  have hp_nn := eiTransitionProb_nonneg hlam hmu.le halpha.le hnu.le hdt.le
  have hp_one := tsum_eiTransitionProb_eq_one hlam hmu.le halpha.le hnu.le hdt.le
  have hcol : ∀ e i j, Summable (fun k : ℕ ↦ p (e, i) (k, j)) := fun e i j ↦
    (summable_eiTransitionProb hlam hmu.le halpha.le hnu.le hdt.le (e, i)).comp_injective
      fun _ _ h ↦ by simp only [Prod.mk.injEq] at h; exact h.1
  have hmarg100 : 0 < hmcmmSecondMarginal p 1 0 0 :=
    ((eiyTransitionProb_self_pos hlam hmu.le halpha.le hnu.le hdt.le (1, 0, 0)).trans_le
      (eiyTransitionProb_le_eiTransitionProb hlam hmu.le halpha.le hnu.le hdt.le (1, 0) (1, 0) 0)
      ).trans_le ((hcol 1 0 0).le_tsum 1 fun k _ ↦ hp_nn (1, 0) (k, 0))
  have hmarg000 : 0 < hmcmmSecondMarginal p 0 0 0 :=
    ((eiyTransitionProb_self_pos hlam hmu.le halpha.le hnu.le hdt.le (0, 0, 0)).trans_le
      (eiyTransitionProb_le_eiTransitionProb hlam hmu.le halpha.le hnu.le hdt.le (0, 0) (0, 0) 0)
      ).trans_le ((hcol 0 0 0).le_tsum 0 fun k _ ↦ hp_nn (0, 0) (k, 0))
  have hQ_pos : 0 < hmcmmTransition p (1, 0, 0) (0, 0, 0) := by
    rw [hmcmmTransition_same]
    exact div_pos (mul_pos hmarg000
      ((eiyTransitionProb_exposed_to_isolated_pos hlam hmu halpha hnu.le hdt).trans_le
        (eiyTransitionProb_le_eiTransitionProb hlam hmu.le halpha.le hnu.le hdt.le
          (1, 0) (0, 0) 1))) hmarg100
  have hpsi_pos : 0 < hmcmmEmission p pJ (1, 0, 0) 0 := by
    rw [hmcmmEmission_apply]
    have hns : Summable (fun k : ℕ ↦ pJ (1, 0) (k, 0, 0)) :=
      (summable_eiyTransitionProb hlam hmu.le halpha.le hnu.le hdt.le (1, 0, 0)).comp_injective
        fun _ _ h ↦ by simp only [Prod.mk.injEq] at h; exact h.1
    exact div_pos ((eiyTransitionProb_self_pos hlam hmu.le halpha.le hnu.le hdt.le (1, 0, 0)
      ).trans_le (hns.le_tsum 1 fun k _ ↦
        eiyTransitionProb_nonneg hlam hmu.le halpha.le hnu.le hdt.le (1, 0, 0) (k, 0, 0))) hmarg100
  obtain ⟨⟨e₀, i₀⟩, hpi₀⟩ := exists_pi_pos hpi_nn hpi_one
  have hp0_10 : 0 < p (e₀, i₀) (1, 0) :=
    eiTransitionProb_to_one_zero_pos hlam hmu halpha hnu hdt (e₀, i₀)
  have hmarg0 : 0 < hmcmmSecondMarginal p e₀ i₀ 0 :=
    hp0_10.trans_le ((hcol e₀ i₀ 0).le_tsum 1 fun k _ ↦ hp_nn (e₀, i₀) (k, 0))
  have hQ_le : ∀ x₁, hmcmmTransition p x₁ (1, 0, 0) ≤ 1 := fun x₁ ↦ by
    by_cases hm : hmcmmSecondMarginal p x₁.1 x₁.2.1 x₁.2.2 = 0
    · rw [hmcmmTransition_def]; split_ifs
      · rw [hm, div_zero]; exact zero_le_one
      · exact zero_le_one
    · have h1 := tsum_hmcmmTransition_eq_one x₁.1 x₁.2.1 x₁.2.2 hp_nn hm hp_one
      rw [← h1]; exact (summable_of_tsum_eq_one h1).le_tsum (1, 0, 0)
        fun x' _ ↦ hmcmmTransition_nonneg p hp_nn (x₁.1, x₁.2.1, x₁.2.2) x'
  have hsum_x1 : Summable (fun x₁ ↦ hmcmmInit p pi x₁ * hmcmmTransition p x₁ (1, 0, 0)) :=
    (summable_of_tsum_eq_one (tsum_hmcmmInit_eq_one hp_nn hpi_nn hpi_one hp_one)).of_nonneg_of_le
      (fun x₁ ↦ mul_nonneg (hmcmmInit_nonneg p pi hp_nn hpi_nn x₁)
        (hmcmmTransition_nonneg p hp_nn x₁ _))
      (fun x₁ ↦ mul_le_of_le_one_right (hmcmmInit_nonneg p pi hp_nn hpi_nn x₁) (hQ_le x₁))
  have hterm : 0 < hmcmmInit p pi (e₀, i₀, 0) * hmcmmTransition p (e₀, i₀, 0) (1, 0, 0) := by
    rw [hmcmmInit_apply, hmcmmTransition_same,
      show hmcmmSecondMarginal p e₀ i₀ 0 * pi (e₀, i₀) *
          (hmcmmSecondMarginal p 1 0 0 * p (e₀, i₀) (1, 0) / hmcmmSecondMarginal p e₀ i₀ 0) =
          pi (e₀, i₀) * p (e₀, i₀) (1, 0) * hmcmmSecondMarginal p 1 0 0 by
        field_simp [hmarg0.ne']]
    exact mul_pos (mul_pos hpi₀ hp0_10) hmarg100
  exact mul_pos (mul_pos (hterm.trans_le (hsum_x1.le_tsum (e₀, i₀, 0) fun x₁ _ ↦
    mul_nonneg (hmcmmInit_nonneg p pi hp_nn hpi_nn x₁) (hmcmmTransition_nonneg p hp_nn x₁ _)))
    hQ_pos) hpsi_pos

/-- **Formal Refutation of Lemma 2 (`\label{lemme2}`, `ei-arxiv-V2.tex` line 218) — Arbitrary
Emission Kernel Impossibility**: For all $\lambda \ge 0, \mu, \alpha, \nu, \Delta t > 0$ and every
initial distribution $\pi$, NO emission kernel $\psi'$ makes $Y_2$ conditionally independent of
$X_3$ given $X_2 = (E_1, I_1, I_2)$. -/
theorem lemma2_not_hmm_forall_emission (hlam : 0 ≤ lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hnu : 0 < nu) (hdt : 0 < dt) (pi : ℕ × ℕ → ℝ) (hpi_nn : ∀ s, 0 ≤ pi s)
    (hpi_one : ∑' s, pi s = 1) :
    ¬ ∃ psi' : (ℕ × ℕ × ℕ) → ℕ → ℝ, ∀ x₂ x₃ y₂,
      (eiyChainLaw lam mu alpha nu dt hlam hmu.le halpha.le hnu.le hdt.le pi).real
          {ω | lemma2State ω 1 = x₂ ∧ lemma2State ω 2 = x₃ ∧ lemma2Obs ω 1 = y₂} =
        (eiyChainLaw lam mu alpha nu dt hlam hmu.le halpha.le hnu.le hdt.le pi).real
          {ω | lemma2State ω 1 = x₂ ∧ lemma2State ω 2 = x₃} * psi' x₂ y₂ := by
  rintro ⟨psi', hpsi'⟩
  let P := eiyChainLaw lam mu alpha nu dt hlam hmu.le halpha.le hnu.le hdt.le pi
  have := isProbabilityMeasure_eiyChainLaw hlam hmu.le halpha.le hnu.le hdt.le hpi_nn hpi_one
  obtain ⟨⟨e₀, i₀⟩, hpi₀⟩ := exists_pi_pos hpi_nn hpi_one
  obtain ⟨y₁, hy₁⟩ := exists_eiyTransitionProb_to_one_zero_pos hlam hmu halpha hnu
    (2 * e₀ + i₀) e₀ i₀ le_rfl hdt
  let wA : Fin 4 → ℕ × ℕ × ℕ := ![(e₀, i₀, 0), (1, 0, y₁), (0, 0, 1), (0, 0, 0)]
  have hPA : 0 < P.real {ω | lemma2State ω 1 = (1, 0, 0) ∧ lemma2State ω 2 = (0, 0, 0)} :=
    (eiyChainLaw_cylinder4_pos hlam hmu.le halpha.le hnu.le hdt.le hpi_nn hpi_one wA rfl hpi₀
      fun k ↦ by
        fin_cases k
        · exact hy₁
        · exact eiyTransitionProb_exposed_to_isolated_pos hlam hmu halpha hnu.le hdt
        · exact eiyTransitionProb_self_pos hlam hmu.le halpha.le hnu.le hdt.le (0, 0, 0)
      ).trans_le <| measureReal_mono fun ω hω ↦ by
        have h1 : ω 1 = (1, 0, y₁) := hω 1; have h2 : ω 2 = (0, 0, 1) := hω 2
        have h3 : ω 3 = (0, 0, 0) := hω 3; simp [lemma2State, h1, h2, h3]
  have hpsi0 : psi' (1, 0, 0) 0 = 0 := by
    have hA := hpsi' (1, 0, 0) (0, 0, 0) 0
    rw [eiyChainLaw_x2_x3_y2_zero hlam hmu.le halpha.le hnu.le hdt.le hpi_nn hpi_one] at hA
    exact (mul_eq_zero.mp hA.symm).resolve_left hPA.ne'
  let wB : Fin 4 → ℕ × ℕ × ℕ := ![(e₀, i₀, 0), (1, 0, y₁), (1, 0, 0), (1, 0, 0)]
  have hPB : 0 < P.real
      {ω | lemma2State ω 1 = (1, 0, 0) ∧ lemma2State ω 2 = (1, 0, 0) ∧ lemma2Obs ω 1 = 0} :=
    (eiyChainLaw_cylinder4_pos hlam hmu.le halpha.le hnu.le hdt.le hpi_nn hpi_one wB rfl hpi₀
      fun k ↦ by
        fin_cases k
        · exact hy₁
        · exact eiyTransitionProb_self_pos hlam hmu.le halpha.le hnu.le hdt.le (1, 0, 0)
        · exact eiyTransitionProb_self_pos hlam hmu.le halpha.le hnu.le hdt.le (1, 0, 0)
      ).trans_le <| measureReal_mono fun ω hω ↦ by
        have h1 : ω 1 = (1, 0, y₁) := hω 1; have h2 : ω 2 = (1, 0, 0) := hω 2
        have h3 : ω 3 = (1, 0, 0) := hω 3; simp [lemma2State, lemma2Obs, h1, h2, h3]
  have hB := hpsi' (1, 0, 0) (1, 0, 0) 0; rw [hpsi0, mul_zero] at hB; linarith

/-- Non-vacuity witness for the Lemma 2 formal refutation on the paper's benchmark parameters
$(\lambda = 0.05, \mu = 0.2, \alpha = 0.1, \nu = 0.015, \Delta t = 1)$ and
$\pi = \delta_{(0,0)}$. -/
theorem lemma2_refutation_benchmark_nonvacuous :
    ∃ (lam mu alpha nu dt : ℝ) (hlam : 0 ≤ lam) (hmu : 0 < mu) (halpha : 0 < alpha)
      (hnu : 0 < nu) (hdt : 0 < dt) (pi : ℕ × ℕ → ℝ),
      (∀ s, 0 ≤ pi s) ∧ (∑' s, pi s = 1) ∧
      ¬ ∃ psi' : (ℕ × ℕ × ℕ) → ℕ → ℝ, ∀ x₂ x₃ y₂,
        (eiyChainLaw lam mu alpha nu dt hlam hmu.le halpha.le hnu.le hdt.le pi).real
            {ω | lemma2State ω 1 = x₂ ∧ lemma2State ω 2 = x₃ ∧ lemma2Obs ω 1 = y₂} =
          (eiyChainLaw lam mu alpha nu dt hlam hmu.le halpha.le hnu.le hdt.le pi).real
            {ω | lemma2State ω 1 = x₂ ∧ lemma2State ω 2 = x₃} * psi' x₂ y₂ := by
  let pi : ℕ × ℕ → ℝ := fun s ↦ if s = (0, 0) then 1 else 0
  have hpi_nn : ∀ s, 0 ≤ pi s := fun s ↦ by dsimp [pi]; split_ifs <;> norm_num
  have hpi_one : ∑' s, pi s = 1 := by
    rw [tsum_eq_single (0, 0)]; · simp [pi]
    · intro s hs; simp [pi, hs]
  exact ⟨1 / 20, 1 / 5, 1 / 10, 3 / 200, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, pi, hpi_nn, hpi_one, lemma2_not_hmm_forall_emission (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) pi hpi_nn hpi_one⟩

end Lemma2Refutation

/-! ### Section 5: Exact 4D HMM Repair with Hidden State $Z_n = (E_{n-1}, I_{n-1}, E_n, I_n)$ -/

section Exact4DHMM

variable {S O : Type*}

/-- Four-dimensional hidden state $Z_{n+1} = ((E_n, I_n), (E_{n+1}, I_{n+1}))$ on `eiyChainLaw`. -/
def hmm4DState (ω : ℕ → ℕ × ℕ × ℕ) (n : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (((ω n).1, (ω n).2.1), ((ω (n + 1)).1, (ω (n + 1)).2.1))

/-- Initial distribution $\rho^{\mathrm{4D}}_{(s, s')} = \pi_s p_{s, s'}$ of the 4D HMM. -/
def hmm4DInit (p : (S × S) → (S × S) → ℝ) (pi : S × S → ℝ) (z : (S × S) × (S × S)) : ℝ :=
  pi z.1 * p z.1 z.2

/-- Transition kernel $Q^{\mathrm{4D}}_{(s,s'), (u,u')} = \delta_{u = s'} p_{u, u'}$. -/
def hmm4DTransition [DecidableEq S] (p : (S × S) → (S × S) → ℝ)
    (z z' : (S × S) × (S × S)) : ℝ :=
  if z'.1 = z.2 then p z'.1 z'.2 else 0

/-- Emission kernel $\psi^{\mathrm{4D}}_{(s, s')}(y) = p_{s, (s'_1, s'_2, y)} / p_{s, s'}$. -/
noncomputable def hmm4DEmission (p : (S × S) → (S × S) → ℝ)
    (pJoint : (S × S) → (S × S × O) → ℝ) (z : (S × S) × (S × S)) (y : O) : ℝ :=
  pJoint z.1 (z.2.1, z.2.2, y) / p z.1 z.2

theorem tsum_hmm4DInit_eq_one {p : (S × S) → (S × S) → ℝ} {pi : S × S → ℝ}
    (hp_nn : ∀ s s', 0 ≤ p s s') (hpi_nn : ∀ s, 0 ≤ pi s)
    (hpi_one : ∑' s : S × S, pi s = 1) (hp_one : ∀ s : S × S, ∑' s' : S × S, p s s' = 1) :
    ∑' z : (S × S) × (S × S), hmm4DInit p pi z = 1 := by
  refine tsum_eq_of_ofReal (fun z ↦ mul_nonneg (hpi_nn z.1) (hp_nn z.1 z.2)) zero_le_one ?_
  rw [tsum_prod']
  simp_rw [hmm4DInit, show ∀ s : S × S,
      ∑' s' : S × S, ENNReal.ofReal (pi s * p s s') = ENNReal.ofReal (pi s) from fun s ↦ by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun s' ↦ mul_nonneg (hpi_nn s) (hp_nn s s'))
      ((summable_of_tsum_eq_one (hp_one s)).mul_left _), tsum_mul_left, hp_one s, mul_one]]
  rw [← ENNReal.ofReal_tsum_of_nonneg hpi_nn (summable_of_tsum_eq_one hpi_one), hpi_one]

theorem tsum_hmm4DTransition_eq_one [DecidableEq S] {p : (S × S) → (S × S) → ℝ}
    (hp_nn : ∀ s s', 0 ≤ p s s') (hp_one : ∀ s : S × S, ∑' s' : S × S, p s s' = 1)
    (z : (S × S) × (S × S)) :
    ∑' z' : (S × S) × (S × S), hmm4DTransition p z z' = 1 := by
  refine tsum_eq_of_ofReal
    (fun z' ↦ by unfold hmm4DTransition; split_ifs <;> [exact hp_nn _ _; exact le_rfl])
    zero_le_one ?_
  rw [tsum_prod', tsum_eq_single z.2]
  · simp only [hmm4DTransition, ↓reduceIte]
    rw [← ENNReal.ofReal_tsum_of_nonneg (hp_nn z.2) (summable_of_tsum_eq_one (hp_one z.2)),
      hp_one z.2]
  · intro u hu; exact tsum_eq_zero_iff.mpr fun v ↦ by simp [hmm4DTransition, hu]

theorem tsum_hmm4DEmission_eq_one {p : (S × S) → (S × S) → ℝ}
    {pJoint : (S × S) → (S × S × O) → ℝ} (z : (S × S) × (S × S))
    (hpz : p z.1 z.2 ≠ 0) (hJoint : ∑' y : O, pJoint z.1 (z.2.1, z.2.2, y) = p z.1 z.2) :
    ∑' y : O, hmm4DEmission p pJoint z y = 1 := by
  simp_rw [hmm4DEmission]; rw [tsum_div_const, hJoint, div_self hpz]

/-- **Exact 4D HMM Realization**: For every horizon $T \in \mathbb{N}$, hidden 4D trajectory $z$,
and observation sequence $y$, the true path probability of $(Z_{1:T+1}, Y_{1:T+1})$ under
`eiyChainLaw` coincides identically with the standard HMM complete-data likelihood of
`(hmm4DInit, hmm4DTransition, hmm4DEmission)`. -/
theorem eiyChainLaw_hmm4D_path_eq {lam mu alpha nu dt : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) (hdt : 0 ≤ dt)
    {pi : ℕ × ℕ → ℝ} (hpi_nn : ∀ s, 0 ≤ pi s) (hpi_one : ∑' s, pi s = 1)
    {T : ℕ} (z : Fin (T + 1) → (ℕ × ℕ) × (ℕ × ℕ)) (y : Fin (T + 1) → ℕ) :
    (eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi).real
        {ω | ∀ t : Fin (T + 1), hmm4DState ω t.1 = z t ∧ lemma2Obs ω t.1 = y t} =
      hmm4DInit (eiTransitionProb lam mu alpha nu dt) pi (z 0) *
        (∏ k : Fin T, hmm4DTransition (eiTransitionProb lam mu alpha nu dt)
          (z k.castSucc) (z k.succ)) *
        (∏ t : Fin (T + 1), hmm4DEmission (eiTransitionProb lam mu alpha nu dt)
          (eiyOneStepJoint lam mu alpha nu dt) (z t) (y t)) := by
  let P := eiyChainLaw lam mu alpha nu dt hlam hmu halpha hnu hdt pi
  let p := eiTransitionProb lam mu alpha nu dt
  let pJ := eiyOneStepJoint lam mu alpha nu dt
  have := isProbabilityMeasure_eiyChainLaw hlam hmu halpha hnu hdt hpi_nn hpi_one
  by_cases hchain : ∀ k : Fin T, (z k.succ).1 = (z k.castSucc).2
  · let w : Fin (T + 2) → ℕ × ℕ × ℕ :=
      Fin.cons ((z 0).1.1, (z 0).1.2, 0) (fun t : Fin (T + 1) ↦ ((z t).2.1, (z t).2.2, y t))
    have hmeas_eq : P {ω | ∀ t : Fin (T + 1), hmm4DState ω t.1 = z t ∧ lemma2Obs ω t.1 = y t} =
        P {ω | ∀ k : Fin (T + 2), ω k.1 = w k} := by
      refine measure_congr ?_
      filter_upwards [eiyChainLaw_ae_y0_zero hlam hmu halpha hnu hdt pi] with ω h0
      refine ⟨fun h k ↦ ?_, fun h t ↦ ?_⟩
      · refine Fin.cases ?_ (fun t ↦ ?_) k
        · have ht0 := (h 0).1; simp only [hmm4DState, Prod.ext_iff] at ht0
          exact Prod.ext ht0.1.1 (Prod.ext ht0.1.2 h0)
        · have htt := h t; simp only [hmm4DState, lemma2Obs, Prod.ext_iff] at htt
          exact Prod.ext htt.1.2.1 (Prod.ext htt.1.2.2 htt.2)
      · have hsucc : ω (t.1 + 1) = ((z t).2.1, (z t).2.2, y t) := by simpa [w] using h t.succ
        have hprev : ((ω t.1).1, (ω t.1).2.1) = (z t).1 := by
          refine Fin.cases ?_ (fun k ↦ ?_) t
          · have h0' : ω 0 = ((z 0).1.1, (z 0).1.2, 0) := by simpa [w] using h 0
            simp [h0']
          · have hk : ω (k.1 + 1) = ((z k.castSucc).2.1, (z k.castSucc).2.2, y k.castSucc) := by
              simpa [w] using h k.castSucc.succ
            rw [hchain k]; simp [hk]
        simp [hmm4DState, lemma2Obs, hprev, hsucc]
    have hstep_eq : ∀ t : Fin (T + 1),
        eiyTransitionProb lam mu alpha nu dt
          ((w t.castSucc).1, (w t.castSucc).2.1, 0) (w t.succ) =
          pJ (z t).1 ((z t).2.1, (z t).2.2, y t) := fun t ↦ by
      refine Fin.cases (by simp [w, pJ, eiyOneStepJoint]) (fun k ↦ ?_) t
      simp only [w, Fin.castSucc_succ, Fin.cons_succ, pJ, eiyOneStepJoint]; rw [hchain k]
    have hpJ_nn : ∀ t : Fin (T + 1), 0 ≤ pJ (z t).1 ((z t).2.1, (z t).2.2, y t) :=
      fun t ↦ eiyTransitionProb_nonneg hlam hmu halpha hnu hdt _ _
    have hreal : P.real {ω | ∀ k : Fin (T + 2), ω k.1 = w k} =
        pi (z 0).1 * ∏ t : Fin (T + 1), pJ (z t).1 ((z t).2.1, (z t).2.2, y t) := by
      rw [Measure.real,
        show {ω : ℕ → ℕ × ℕ × ℕ | ∀ k : Fin (T + 2), ω k.1 = w k} =
          (fun ω (k : Fin (T + 2)) ↦ ω k.1) ⁻¹' {w} by ext ω; simp [funext_iff],
        ← Measure.map_apply (by fun_prop) (measurableSet_singleton w)]
      have hpf := eiyChainLaw_prefixLaw_singleton hlam hmu halpha hnu hdt pi (T + 1) w
      rw [prefixLaw_def, blockLaw_def] at hpf
      rw [hpf]; simp only [show (w 0).2.2 = 0 from rfl, ↓reduceIte]
      simp_rw [hstep_eq]
      rw [show ((w 0).1, (w 0).2.1) = (z 0).1 from rfl,
        ← ENNReal.ofReal_prod_of_nonneg (fun t _ ↦ hpJ_nn t),
        ← ENNReal.ofReal_mul (hpi_nn (z 0).1),
        ENNReal.toReal_ofReal (mul_nonneg (hpi_nn (z 0).1) (Finset.prod_nonneg fun t _ ↦ hpJ_nn t))]
    rw [Measure.real, hmeas_eq, ← Measure.real, hreal]
    have htrans : ∏ k : Fin T, hmm4DTransition p (z k.castSucc) (z k.succ) =
        ∏ k : Fin T, p (z k.succ).1 (z k.succ).2 :=
      Finset.prod_congr rfl fun k _ ↦ by simp [hmm4DTransition, hchain k]
    change pi (z 0).1 * ∏ t : Fin (T + 1), pJ (z t).1 ((z t).2.1, (z t).2.2, y t) =
      hmm4DInit p pi (z 0) * (∏ k : Fin T, hmm4DTransition p (z k.castSucc) (z k.succ)) *
        (∏ t : Fin (T + 1), hmm4DEmission p pJ (z t) (y t))
    rw [htrans, hmm4DInit, mul_assoc, mul_assoc,
      ← mul_assoc (p (z 0).1 (z 0).2) (∏ k : Fin T, p (z k.succ).1 (z k.succ).2),
      ← Fin.prod_univ_succ (fun t : Fin (T + 1) ↦ p (z t).1 (z t).2), ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun t _ ↦ ?_
    by_cases hpz : p (z t).1 (z t).2 = 0
    · have hpJz : pJ (z t).1 ((z t).2.1, (z t).2.2, y t) = 0 :=
        le_antisymm ((eiyTransitionProb_le_eiTransitionProb hlam hmu halpha hnu hdt
          (z t).1 (z t).2 (y t)).trans hpz.le) (hpJ_nn t)
      simp [hmm4DEmission, hpz, hpJz]
    · simp only [hmm4DEmission, mul_div_cancel₀ _ hpz]
  · push Not at hchain; obtain ⟨k₀, hk₀⟩ := hchain
    have hemp : {ω : ℕ → ℕ × ℕ × ℕ |
        ∀ t : Fin (T + 1), hmm4DState ω t.1 = z t ∧ lemma2Obs ω t.1 = y t} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro h
      have hlink : (hmm4DState ω k₀.succ.1).1 = (hmm4DState ω k₀.castSucc.1).2 := rfl
      rw [(h k₀.castSucc).1, (h k₀.succ).1] at hlink; exact hk₀ hlink
    rw [hemp, measureReal_empty,
      Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hmm4DTransition, hk₀]), mul_zero, zero_mul]

end Exact4DHMM

end Papers.arxiv_2403_18875

end
