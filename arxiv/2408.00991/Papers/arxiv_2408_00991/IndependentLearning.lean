module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Learning
   with Linear Function Approximations in Mean-Field Control", arXiv:2408.00991,
   https://arxiv.org/abs/2408.00991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00991.IndependentLearningFinExplore
public import Papers.arxiv_2408_00991.IndependentLearningInf

import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.Kernel.Reachability
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Independent Learning for Finitely Many Players: Corollary 2.2 and Non-Vacuity Witnesses

Formalization of the online finite-population independent learning iterations
(`\label{finite_ind1}`, `\label{finite_ind2}`), Corollary 2.2, and concrete `N = 2, Fin 2`
witnesses (agent dependence of `P^i_x` and joint non-vacuity of Corollary 2.2 on the canonical
path law of `finStateActionFullKernel`) from Section 2.3 (`\label{ind_learn_fin}`) of Erhan
Bayraktar and Ali D. Kara, *Learning with Linear Function Approximations in Mean-Field Control*,
`arXiv:2408.00991` (JMLR 26 (2025), 1--38), publicly re-exporting all Section 2.2 and Section 2.3
modules.

## Main declarations

- **Online finite-population updates & Corollary 2.2
  (`\label{finite_ind1}`, `\label{finite_ind2}`)**:
  `finIndLearnThetaIter`, `finIndLearnQIter`, `finIndLearnThetaIter_visit_eq_sgdIter`,
  `finIndLearnQIter_visit_eq_sgdIter`, `finIndLearnQIter_eq_indLearnQIter_of_eq`,
  `corollary_sgd_fin`, `corollary_sgd_fin_posDef`, `corollary_sgd_fin_of_bottleneck`,
  `corollary_sgd_fin_posDef_of_bottleneck`.
- **Concrete `N = 2, Fin 2` witnesses**: `trainedMeasureFin_agent_dep_witness`,
  `witness_corollary_sgd_fin_fin_two`.
-/

public section

namespace Papers.arxiv_2408_00991

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology

section FinOnlineUpdatesAndCorollary22

/-- Online `N`-agent finite-population cost parameter iterate for agent `i`
(`\label{finite_ind1}`, TeX L951). -/
def finIndLearnThetaIter {Ω X U : Type*} {N d : ℕ} [NeZero N]
    (Φ : X → U → PMF X → Fin d → ℝ) (c : X → U → PMF X → ℝ)
    (α : ℕ → X → U → Ω → ℝ) (xVecProc : ℕ → Ω → Fin N → X)
    (uVecProc : ℕ → Ω → Fin N → U) (θ₀ : X → U → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (x : X) (u : U) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, _ => θ₀ x u
  | t + 1, ω =>
    let θ := finIndLearnThetaIter Φ c α xVecProc uVecProc θ₀ i x u t ω
    let μN := empiricalPMF (xVecProc t ω)
    let φ := WithLp.toLp 2 (Φ x u μN)
    θ + α t x u ω • ((c (xVecProc t ω i) (uVecProc t ω i) μN - ⟪φ, θ⟫_ℝ) • φ)

/-- Unfolding characterization of `finIndLearnThetaIter`. -/
theorem finIndLearnThetaIter_def {Ω X U : Type*} {N d : ℕ} [NeZero N]
    (Φ : X → U → PMF X → Fin d → ℝ) (c : X → U → PMF X → ℝ)
    (α : ℕ → X → U → Ω → ℝ) (xVecProc : ℕ → Ω → Fin N → X)
    (uVecProc : ℕ → Ω → Fin N → U) (θ₀ : X → U → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (x : X) (u : U) (t : ℕ) (ω : Ω) :
    finIndLearnThetaIter Φ c α xVecProc uVecProc θ₀ i x u t ω =
      match t with
      | 0 => θ₀ x u
      | m + 1 =>
        let θ := finIndLearnThetaIter Φ c α xVecProc uVecProc θ₀ i x u m ω
        let μN := empiricalPMF (xVecProc m ω)
        let φ := WithLp.toLp 2 (Φ x u μN)
        θ + α m x u ω • ((c (xVecProc m ω i) (uVecProc m ω i) μN - ⟪φ, θ⟫_ℝ) • φ) := by
  cases t <;> rfl

@[simp] lemma finIndLearnThetaIter_zero {Ω X U : Type*} {N d : ℕ} [NeZero N]
    (Φ : X → U → PMF X → Fin d → ℝ) (c : X → U → PMF X → ℝ)
    (α : ℕ → X → U → Ω → ℝ) (xVecProc : ℕ → Ω → Fin N → X)
    (uVecProc : ℕ → Ω → Fin N → U) (θ₀ : X → U → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (x : X) (u : U) (ω : Ω) :
    finIndLearnThetaIter Φ c α xVecProc uVecProc θ₀ i x u 0 ω = θ₀ x u := (rfl)

@[simp] lemma finIndLearnThetaIter_succ {Ω X U : Type*} {N d : ℕ} [NeZero N]
    (Φ : X → U → PMF X → Fin d → ℝ) (c : X → U → PMF X → ℝ)
    (α : ℕ → X → U → Ω → ℝ) (xVecProc : ℕ → Ω → Fin N → X)
    (uVecProc : ℕ → Ω → Fin N → U) (θ₀ : X → U → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (x : X) (u : U) (t : ℕ) (ω : Ω) :
    finIndLearnThetaIter Φ c α xVecProc uVecProc θ₀ i x u (t + 1) ω =
      let θ := finIndLearnThetaIter Φ c α xVecProc uVecProc θ₀ i x u t ω
      let μN := empiricalPMF (xVecProc t ω)
      let φ := WithLp.toLp 2 (Φ x u μN)
      θ + α t x u ω • ((c (xVecProc t ω i) (uVecProc t ω i) μN - ⟪φ, θ⟫_ℝ) • φ) := (rfl)

/-- Exact correspondence between `finIndLearnThetaIter` and `indLearnThetaIter` fed with
`μ_t = empiricalPMF (xVecProc t ω)`. -/
theorem finIndLearnThetaIter_eq_indLearnThetaIter {Ω X U : Type*} {N d : ℕ} [NeZero N]
    (Φ : X → U → PMF X → Fin d → ℝ) (c : X → U → PMF X → ℝ)
    (α : ℕ → X → U → Ω → ℝ) (xVecProc : ℕ → Ω → Fin N → X)
    (uVecProc : ℕ → Ω → Fin N → U) (θ₀ : X → U → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (x : X) (u : U) (t : ℕ) (ω : Ω) :
    finIndLearnThetaIter Φ c α xVecProc uVecProc θ₀ i x u t ω =
      indLearnThetaIter Φ c α (fun m ω' ↦ xVecProc m ω' i) (fun m ω' ↦ uVecProc m ω' i)
        (fun m ω' ↦ empiricalPMF (xVecProc m ω')) θ₀ x u t ω := by
  induction t with
  | zero => simp [finIndLearnThetaIter_zero, indLearnThetaIter_zero]
  | succ t ih => simp [finIndLearnThetaIter_succ, indLearnThetaIter_succ, ih]

/-- Visit-time subsampling identity for `finIndLearnThetaIter` (`\label{finite_ind1}`). -/
theorem finIndLearnThetaIter_visit_eq_sgdIter {Ω X U : Type*} {N d : ℕ} [NeZero N]
    (Φ : X → U → PMF X → Fin d → ℝ) (c : X → U → PMF X → ℝ)
    (α : ℕ → X → U → Ω → ℝ) (xVecProc : ℕ → Ω → Fin N → X)
    (uVecProc : ℕ → Ω → Fin N → U) (θ₀ : X → U → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (x : X) (u : U) (ω : Ω) {τ : ℕ → ℕ} (hτ : StrictMono τ)
    (hvisit : ∀ k, xVecProc (τ k) ω i = x ∧ uVecProc (τ k) ω i = u)
    (hzero : ∀ t, t ∉ Set.range τ → α t x u ω = 0) (k : ℕ) :
    finIndLearnThetaIter Φ c α xVecProc uVecProc θ₀ i x u (τ k) ω =
      sgdIter (fun μ ↦ WithLp.toLp 2 (Φ x u μ)) (c x u)
        (fun m ↦ (1 / 2 : ℝ) * α (τ m) x u ω)
        (fun m ω' ↦ empiricalPMF (xVecProc (τ m) ω')) (θ₀ x u) k ω := by
  rw [finIndLearnThetaIter_eq_indLearnThetaIter]
  exact indLearnThetaIter_visit_eq_sgdIter Φ c α _ _ _ θ₀ x u ω hτ hvisit hzero k

/-- Online `N`-agent finite-population transition-kernel parameter iterate for agent `i`
(`\label{finite_ind2}`, TeX L955). -/
def finIndLearnQIter {Ω X U : Type*} {N d : ℕ} [NeZero N]
    (Φ : X → U → PMF X → Fin d → ℝ) (α : ℕ → X → U → Ω → ℝ)
    (xVecProc : ℕ → Ω → Fin N → X) (Q₀ : X → U → X → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (x : X) (u : U) (j : X) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, _ => Q₀ x u j
  | t + 1, ω =>
    let q := finIndLearnQIter Φ α xVecProc Q₀ i x u j t ω
    let μN := empiricalPMF (xVecProc t ω)
    let φ := WithLp.toLp 2 (Φ x u μN)
    let ind := Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) (xVecProc (t + 1) ω i)
    q + α t x u ω • ((ind - ⟪φ, q⟫_ℝ) • φ)

/-- Unfolding characterization of `finIndLearnQIter`. -/
theorem finIndLearnQIter_def {Ω X U : Type*} {N d : ℕ} [NeZero N]
    (Φ : X → U → PMF X → Fin d → ℝ) (α : ℕ → X → U → Ω → ℝ)
    (xVecProc : ℕ → Ω → Fin N → X) (Q₀ : X → U → X → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (x : X) (u : U) (j : X) (t : ℕ) (ω : Ω) :
    finIndLearnQIter Φ α xVecProc Q₀ i x u j t ω =
      match t with
      | 0 => Q₀ x u j
      | m + 1 =>
        let q := finIndLearnQIter Φ α xVecProc Q₀ i x u j m ω
        let μN := empiricalPMF (xVecProc m ω)
        let φ := WithLp.toLp 2 (Φ x u μN)
        let ind := Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) (xVecProc (m + 1) ω i)
        q + α m x u ω • ((ind - ⟪φ, q⟫_ℝ) • φ) := by
  cases t <;> rfl

@[simp] lemma finIndLearnQIter_zero {Ω X U : Type*} {N d : ℕ} [NeZero N]
    (Φ : X → U → PMF X → Fin d → ℝ) (α : ℕ → X → U → Ω → ℝ)
    (xVecProc : ℕ → Ω → Fin N → X) (Q₀ : X → U → X → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (x : X) (u : U) (j : X) (ω : Ω) :
    finIndLearnQIter Φ α xVecProc Q₀ i x u j 0 ω = Q₀ x u j := (rfl)

@[simp] lemma finIndLearnQIter_succ {Ω X U : Type*} {N d : ℕ} [NeZero N]
    (Φ : X → U → PMF X → Fin d → ℝ) (α : ℕ → X → U → Ω → ℝ)
    (xVecProc : ℕ → Ω → Fin N → X) (Q₀ : X → U → X → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (x : X) (u : U) (j : X) (t : ℕ) (ω : Ω) :
    finIndLearnQIter Φ α xVecProc Q₀ i x u j (t + 1) ω =
      let q := finIndLearnQIter Φ α xVecProc Q₀ i x u j t ω
      let μN := empiricalPMF (xVecProc t ω)
      let φ := WithLp.toLp 2 (Φ x u μN)
      let ind := Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) (xVecProc (t + 1) ω i)
      q + α t x u ω • ((ind - ⟪φ, q⟫_ℝ) • φ) := (rfl)

/-- Exact correspondence between `finIndLearnQIter` and `indLearnQIter` fed with
`μ_t = empiricalPMF (xVecProc t ω)` and `xNext_t = xVecProc (t + 1) ω i`. -/
theorem finIndLearnQIter_eq_indLearnQIter {Ω X U : Type*} {N d : ℕ} [NeZero N]
    (Φ : X → U → PMF X → Fin d → ℝ) (α : ℕ → X → U → Ω → ℝ)
    (xVecProc : ℕ → Ω → Fin N → X) (Q₀ : X → U → X → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (x : X) (u : U) (j : X) (t : ℕ) (ω : Ω) :
    finIndLearnQIter Φ α xVecProc Q₀ i x u j t ω =
      indLearnQIter Φ α (fun m ω' ↦ xVecProc (m + 1) ω' i)
        (fun m ω' ↦ empiricalPMF (xVecProc m ω')) Q₀ x u j t ω := by
  induction t with
  | zero => simp [finIndLearnQIter_zero, indLearnQIter_zero]
  | succ t ih => simp [finIndLearnQIter_succ, indLearnQIter_succ, ih]

/-- Visit-time subsampling identity for `finIndLearnQIter` (`\label{finite_ind2}`). -/
theorem finIndLearnQIter_visit_eq_sgdIter {Ω X U : Type*} {N d : ℕ} [NeZero N]
    (Φ : X → U → PMF X → Fin d → ℝ) (α : ℕ → X → U → Ω → ℝ)
    (xVecProc : ℕ → Ω → Fin N → X) (Q₀ : X → U → X → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (x : X) (u : U) (j : X) (ω : Ω) {τ : ℕ → ℕ} (hτ : StrictMono τ)
    (hzero : ∀ t, t ∉ Set.range τ → α t x u ω = 0) (k : ℕ) :
    finIndLearnQIter Φ α xVecProc Q₀ i x u j (τ k) ω =
      sgdIter (fun p : PMF X × X ↦ WithLp.toLp 2 (Φ x u p.1))
        (fun p : PMF X × X ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) p.2)
        (fun m ↦ (1 / 2 : ℝ) * α (τ m) x u ω)
        (fun m ω' ↦ (empiricalPMF (xVecProc (τ m) ω'), xVecProc (τ m + 1) ω' i))
        (Q₀ x u j) k ω := by
  rw [finIndLearnQIter_eq_indLearnQIter]
  exact indLearnQIter_visit_eq_sgdIter Φ α _ _ Q₀ x u j ω hτ hzero k

/-- Pathwise congruence equating `finIndLearnQIter` (which reads `xVecProc (t + 1) ω i`) with
`indLearnQIter` driven by `xNextProc t ω` whenever `(xVecProc (m + 1) ω i) = xNextProc m ω`. -/
theorem finIndLearnQIter_eq_indLearnQIter_of_eq {Ω X U : Type*} {N d : ℕ} [NeZero N]
    (Φ : X → U → PMF X → Fin d → ℝ) (α : ℕ → X → U → Ω → ℝ)
    (xVecProc : ℕ → Ω → Fin N → X) (xNextProc : ℕ → Ω → X)
    (Q₀ : X → U → X → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (x : X) (u : U) (j : X) (ω : Ω)
    (hnext : ∀ m, xVecProc (m + 1) ω i = xNextProc m ω) (t : ℕ) :
    finIndLearnQIter Φ α xVecProc Q₀ i x u j t ω =
      indLearnQIter Φ α xNextProc (fun m ω' ↦ empiricalPMF (xVecProc m ω')) Q₀ x u j t ω := by
  induction t with
  | zero => simp [finIndLearnQIter_zero, indLearnQIter_zero]
  | succ t ih => simp [finIndLearnQIter_succ, indLearnQIter_succ, ih, hnext t]

private lemma measurableSet_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (B : Set α) : MeasurableSet B := by
  classical
  cases nonempty_fintype α
  have heq : B = ⋃ a ∈ Finset.univ.filter (· ∈ B), ({a} : Set α) := by ext a; simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun a _ ↦ measurableSet_singleton a

private lemma measurable_of_finite_dom {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun _ _ ↦ measurableSet_of_finite _

private lemma visitStepSize_nonneg {Ω Z : Type*} {Z_proc : ℕ → Ω → Z} {A : Set Z} {β : ℕ → ℝ}
    (hβ : ∀ k, 0 ≤ β k) (t : ℕ) (ω : Ω) :
    0 ≤ visitStepSize Z_proc A β t ω := by
  rw [visitStepSize_def]
  split_ifs
  · exact hβ _
  · exact le_rfl

private lemma visitStepSize_eq_zero_of_notMem {Ω Z : Type*} {Z_proc : ℕ → Ω → Z} {A : Set Z}
    {β : ℕ → ℝ} {t : ℕ} {ω : Ω} (ht : Z_proc t ω ∉ A) :
    visitStepSize Z_proc A β t ω = 0 := by
  classical
  rw [visitStepSize_def]
  split_ifs
  rfl

private lemma half_step_conds {β : ℕ → ℝ} (hβ_nn : ∀ k, 0 ≤ β k) (hβ_nsum : ¬ Summable β)
    (hβ_sq : Summable (fun k ↦ β k ^ 2)) (hβ_bv : Summable (fun k ↦ |β (k + 1) - β k|)) :
    let βH := fun k ↦ (1 / 2 : ℝ) * β k
    (∀ k, 0 ≤ βH k) ∧ ¬ Summable βH ∧ Summable (fun k ↦ βH k ^ 2) ∧
      Summable (fun k ↦ |βH (k + 1) - βH k|) := by
  refine ⟨fun k ↦ mul_nonneg (by norm_num) (hβ_nn k), fun h ↦ hβ_nsum ?_, ?_, ?_⟩
  · simpa only [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] using h.mul_left 2
  · simpa only [mul_pow] using hβ_sq.mul_left ((1 / 2 : ℝ) ^ 2)
  · simpa only [← mul_sub, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)] using
      hβ_bv.mul_left (1 / 2 : ℝ)

private lemma ae_fst_succ_eq_snd_snd_finFull {Ω X U : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype U] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace U] [MeasurableSingletonClass U] {N : ℕ} [NeZero N]
    {P_prob : Measure Ω} {μ₀ : Measure ((Fin N → X) × (Fin N → U) × (Fin N → X))}
    [IsProbabilityMeasure μ₀] (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U)
    {Z_proc : ℕ → Ω → (Fin N → X) × (Fin N → U) × (Fin N → X)}
    (hZ_meas : ∀ t, Measurable (Z_proc t))
    (hZ_law : HasLaw (fun ω t ↦ Z_proc t ω)
      (markovChainLaw μ₀ (finStateActionFullKernel N T γ)) P_prob) :
    ∀ᵐ ω ∂P_prob, ∀ t : ℕ, (Z_proc (t + 1) ω).1 = (Z_proc t ω).2.2 := by
  classical
  rw [ae_all_iff]
  intro t
  let κFull := finStateActionFullKernel N T γ
  let S : Set (((Fin N → X) × (Fin N → U) × (Fin N → X)) ×
      ((Fin N → X) × (Fin N → U) × (Fin N → X))) := {p | p.2.1 ≠ p.1.2.2}
  have hS : MeasurableSet S := measurableSet_of_finite S
  have hzero_comp : (((κFull ^ t : Kernel _ _) ∘ₘ μ₀) ⊗ₘ κFull) S = 0 := by
    rw [Measure.compProd_apply hS]
    have hfib : ∀ z₁, κFull z₁ (Prod.mk z₁ ⁻¹' S) = 0 := fun z₁ ↦ by
      rw [finStateActionFullKernel_apply,
        PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (measurableSet_of_finite _),
        PMF.toOuterMeasure_apply_fintype]
      simp only [Set.indicator_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun x' _ ↦ Finset.sum_eq_zero fun uVec _ ↦
        Finset.sum_eq_zero fun yVec _ ↦ ?_
      by_cases hx : x' = z₁.2.2
      · have hnot : (x', uVec, yVec) ∉ Prod.mk z₁ ⁻¹' S := fun hm ↦ hm hx
        simp [hnot]
      · by_cases hmem : (x', uVec, yVec) ∈ Prod.mk z₁ ⁻¹' S
        · simp [hmem, finFullOneStep_apply_of_ne N T γ hx]
        · simp [hmem]
    simp [hfib]
  have hp_law := HasLaw.pair_succ_markovChainLaw μ₀ κFull hZ_law t
  have hpair_meas : Measurable (fun ω ↦ (Z_proc t ω, Z_proc (t + 1) ω)) :=
    (hZ_meas t).prodMk (hZ_meas (t + 1))
  have hp0 : P_prob {ω | (Z_proc (t + 1) ω).1 ≠ (Z_proc t ω).2.2} = 0 := by
    have hpre : {ω | (Z_proc (t + 1) ω).1 ≠ (Z_proc t ω).2.2} =
        (fun ω ↦ (Z_proc t ω, Z_proc (t + 1) ω)) ⁻¹' S := rfl
    rw [hpre, ← Measure.map_apply hpair_meas hS, hp_law.map_eq, hzero_comp]
  exact ae_iff.mpr (by simpa only [ne_eq, not_not] using hp0)

private lemma ae_pos_visit_finFull {Ω X U : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype U] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace U] [MeasurableSingletonClass U] {N : ℕ} [NeZero N]
    {P_prob : Measure Ω} {μ₀ : Measure ((Fin N → X) × (Fin N → U) × (Fin N → X))}
    [IsProbabilityMeasure μ₀] (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U)
    {Z_proc : ℕ → Ω → (Fin N → X) × (Fin N → U) × (Fin N → X)}
    (hZ_meas : ∀ t, Measurable (Z_proc t))
    (hZ_law : HasLaw (fun ω t ↦ Z_proc t ω)
      (markovChainLaw μ₀ (finStateActionFullKernel N T γ)) P_prob)
    (i : Fin N) (x : X) (u : U)
    {L : ℕ} (hL : 0 < L) {δ_hit : ℝ} (hδ_hit : 0 < δ_hit)
    (hA_lb :
      let κFull := finStateActionFullKernel N T γ
      let A : Set ((Fin N → X) × (Fin N → U) × (Fin N → X)) := {z | z.1 i = x ∧ z.2.1 i = u}
      ∀ z, ENNReal.ofReal δ_hit ≤ ((κFull ^ L) z) A) (β : ℕ → ℝ) :
    let κFull := finStateActionFullKernel N T γ
    let A : Set ((Fin N → X) × (Fin N → U) × (Fin N → X)) := {z | z.1 i = x ∧ z.2.1 i = u}
    let α : ℕ → X → U → Ω → ℝ := fun t x' u' ω ↦
      visitStepSize Z_proc {z | z.1 i = x' ∧ z.2.1 i = u'} β t ω
    have hA : MeasurableSet A := measurableSet_of_finite A
    let μ₀_A := μ₀.restrict A + (returnKernel κFull hA) ∘ₘ (μ₀.restrict Aᶜ)
    let τ := visitTimeSet Z_proc A
    IsProbabilityMeasure μ₀_A ∧
      (∀ k, Measurable (fun ω ↦ Z_proc (τ k ω) ω)) ∧
      @HasLaw _ _ _ _ (fun ω k ↦ Z_proc (τ k ω) ω)
        (@markovChainLaw _ _ μ₀_A (returnKernel κFull hA)
          (isMarkovKernel_returnKernel_of_pow hA hL hδ_hit hA_lb)) P_prob ∧
      ∀ᵐ ω ∂P_prob,
        StrictMono (fun k ↦ τ k ω) ∧ (∀ k, Z_proc (τ k ω) ω ∈ A) ∧
        (∀ k, α (τ k ω) x u ω = β k) ∧
        (∀ t, t ∉ Set.range (fun k ↦ τ k ω) → α t x u ω = 0) ∧
        (∀ t, (Z_proc (t + 1) ω).1 = (Z_proc t ω).2.2) := by
  intro κFull A α hA μ₀_A τ
  obtain ⟨hprob_μ₀_A, hS_meas, hS_law, hae_visit⟩ :=
    returnKernel_hasLaw_subsampled hZ_meas hZ_law hA hL hδ_hit hA_lb
  have halign := ae_fst_succ_eq_snd_snd_finFull T γ hZ_meas hZ_law
  refine ⟨hprob_μ₀_A, hS_meas, hS_law, ?_⟩
  filter_upwards [hae_visit, halign] with ω ⟨hmono, hmem, hstep⟩ hnext
  obtain ⟨hv, hz⟩ := hstep β
  exact ⟨hmono, hmem, fun k ↦ by dsimp only [α, A]; exact hv k,
    fun t ht ↦ by dsimp only [α, A, τ] at ht ⊢; exact hz t ht, hnext⟩

/-- **Corollary 2.2 — Finite-Population Independent Learning Convergence**:
given a stationary `N`-agent exploration measure `πVec` (`0 < πVec.real {xVec | xVec i = x}`),
positive exploration weight `0 < (γ i x u).toReal` (`\label{pos_expo}`), a full coupled
`N`-agent exploration trajectory `Z_proc` with law
`markovChainLaw μ₀ (finStateActionFullKernel N T γ)` whose `(x^i, u^i) = (x, u)`-watched
return-time kernel `returnKernel` is uniformly geometrically ergodic, and visit-count
Robbins–Monro bounded-variation step sizes `α t x u = visitStepSize Z_proc A β t`, the online
finite-population iterations `finIndLearnThetaIter` (`\label{finite_ind1}`) and `finIndLearnQIter`
(`\label{finite_ind2}`) satisfy `α t x u = 0` off `A`, `∑_t α_t(x, u) = ∞`,
`∑_t α_t(x, u)^2 < ∞` a.s., and their `L^2(trainedMeasureFin mPMF πVec i x)` losses converge
almost surely as `t → ∞` to the global minima over `trainedMeasureFin mPMF πVec i x`. -/
theorem corollary_sgd_fin {Ω X U : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {mPMF : MeasurableSpace (PMF X)}
    [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {N d : ℕ} [NeZero N] {P_prob : Measure Ω}
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U)
    {πVec : Measure (Fin N → X)} [IsProbabilityMeasure πVec]
    (hπVec : (finAgentExploreKernel N T γ).Invariant πVec)
    {i : Fin N} {x : X} {u : U}
    (hx_pos : 0 < πVec.real {xVec | xVec i = x})
    (hγ_pos : 0 < (γ i x u).toReal)
    {Φ : X → U → PMF X → Fin d → ℝ} (hΦ_meas : Measurable (Φ x u))
    (hΦ_bdd : ∀ μ k, |Φ x u μ k| ≤ 1)
    {c : X → U → PMF X → ℝ} {M_c : ℝ} (hc_meas : Measurable (c x u))
    (hc_bdd : ∀ μ, |c x u μ| ≤ M_c)
    (hT_meas : ∀ j : X, Measurable (fun μ ↦ (T x u μ j).toReal))
    {μ₀ : Measure ((Fin N → X) × (Fin N → U) × (Fin N → X))} [IsProbabilityMeasure μ₀]
    {Z_proc : ℕ → Ω → (Fin N → X) × (Fin N → U) × (Fin N → X)}
    (hZ_meas : ∀ t, Measurable (Z_proc t))
    (hZ_law : HasLaw (fun ω t ↦ Z_proc t ω)
      (markovChainLaw μ₀ (finStateActionFullKernel N T γ)) P_prob)
    {L : ℕ} (hL : 0 < L) {δ_hit K_erg ρ : ℝ} (hδ_hit : 0 < δ_hit) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hA_lb :
      let κFull := finStateActionFullKernel N T γ
      let A : Set ((Fin N → X) × (Fin N → U) × (Fin N → X)) := {z | z.1 i = x ∧ z.2.1 i = u}
      ∀ z, ENNReal.ofReal δ_hit ≤ ((κFull ^ L) z) A)
    (herg :
      let κFull := finStateActionFullKernel N T γ
      let πFull := jointFinFullMeasure πVec T γ
      let A : Set ((Fin N → X) × (Fin N → U) × (Fin N → X)) := {z | z.1 i = x ∧ z.2.1 i = u}
      have hA : MeasurableSet A :=
        ((measurableSet_singleton x).preimage ((measurable_pi_apply i).comp measurable_fst)).inter
          ((measurableSet_singleton u).preimage
            ((measurable_pi_apply i).comp measurable_snd.fst))
      ∀ (k : ℕ) (z : (Fin N → X) × (Fin N → U) × (Fin N → X)),
        tvDist (((returnKernel κFull hA) ^ k) z) (condProbMeasure πFull A) ≤ K_erg * ρ ^ k)
    {β : ℕ → ℝ} (hβ_nn : ∀ k, 0 ≤ β k) (hβ_nsum : ¬ Summable β)
    (hβ_sq : Summable (fun k ↦ β k ^ 2)) (hβ_bv : Summable (fun k ↦ |β (k + 1) - β k|))
    (θ₀ : X → U → EuclideanSpace ℝ (Fin d))
    (Q₀ : X → U → X → EuclideanSpace ℝ (Fin d)) :
    let P_ix := trainedMeasureFin mPMF πVec i x
    let kFeat := fun μ : PMF X ↦ WithLp.toLp 2 (Φ x u μ)
    let A : Set ((Fin N → X) × (Fin N → U) × (Fin N → X)) := {z | z.1 i = x ∧ z.2.1 i = u}
    let α : ℕ → X → U → Ω → ℝ := fun t x' u' ω ↦
      visitStepSize Z_proc {z | z.1 i = x' ∧ z.2.1 i = u'} β t ω
    ∃ (θStar : Fin d → ℝ) (QStar : Fin d → X → ℝ),
      IsL2Minimizer P_ix (Φ x u) (c x u) θStar ∧
      (∀ j : X, IsL2Minimizer P_ix (Φ x u) (fun μ ↦ (T x u μ j).toReal) (fun r ↦ QStar r j)) ∧
      (∀ᵐ ω ∂P_prob,
        (∀ t, 0 ≤ α t x u ω) ∧ (∀ t, Z_proc t ω ∉ A → α t x u ω = 0) ∧
        ¬ Summable (fun t ↦ α t x u ω) ∧ Summable (fun t ↦ α t x u ω ^ 2) ∧
        Tendsto (fun t ↦ sgdPopLoss kFeat (c x u) P_ix
          (finIndLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').1)
            (fun m ω' ↦ (Z_proc m ω').2.1) θ₀ i x u t ω))
          atTop (𝓝 (sgdPopLoss kFeat (c x u) P_ix (WithLp.toLp 2 θStar)))) ∧
      (∀ j : X, ∀ᵐ ω ∂P_prob,
        Tendsto (fun t ↦ sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_ix
          (finIndLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').1) Q₀ i x u j t ω))
          atTop (𝓝 (sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_ix
            (WithLp.toLp 2 (fun r ↦ QStar r j))))) := by
  intro P_ix kFeat A α
  let κFull := finStateActionFullKernel N T γ
  let πFull := jointFinFullMeasure πVec T γ
  have hA : MeasurableSet A :=
    ((measurableSet_singleton x).preimage ((measurable_pi_apply i).comp measurable_fst)).inter
      ((measurableSet_singleton u).preimage ((measurable_pi_apply i).comp measurable_snd.fst))
  have hπFull_inv : κFull.Invariant πFull := invariant_finStateActionFullKernel hπVec
  have : IsProbabilityMeasure P_ix := isProbabilityMeasure_trainedMeasureFin hx_pos
  have : IsMarkovKernel (pmfTargetKernel (T x u)) := isMarkovKernel_pmfTargetKernel hT_meas
  obtain ⟨_, hπFullA_pos, hprob_cond, hcond_map⟩ :=
    jointFinFullMeasure_bayes_action_indep (mPMF := mPMF) hx_pos hγ_pos hT_meas
  have : IsMarkovKernel (returnKernel κFull hA) :=
    isMarkovKernel_returnKernel_of_pow hA hL hδ_hit hA_lb
  obtain ⟨_, hret_inv⟩ := invariant_returnKernel_of_pow hπFull_inv hA hπFullA_pos hL hδ_hit hA_lb
  let τ : ℕ → Ω → ℕ := visitTimeSet Z_proc A
  let S_proc := fun k ω ↦ Z_proc (τ k ω) ω
  obtain ⟨hprob_μ0A, hS_meas, hS_law, hae_visit⟩ :=
    ae_pos_visit_finFull T γ hZ_meas hZ_law i x u hL hδ_hit hA_lb β
  obtain ⟨hβH_nn, hβH_nsum, hβH_sq, hβH_bv⟩ := half_step_conds hβ_nn hβ_nsum hβ_sq hβ_bv
  let βH : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * β k
  let q : (Fin N → X) × (Fin N → U) × (Fin N → X) → PMF X × X :=
    fun z ↦ (empiricalPMF z.1, z.2.2 i)
  have hq_meas : Measurable q :=
    (measurable_of_finite_dom _).prodMk ((measurable_pi_apply i).comp measurable_snd.snd)
  let kJoint : ((Fin N → X) × (Fin N → U) × (Fin N → X)) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 (Φ x u (empiricalPMF z.1))
  have hkJoint_meas : Measurable kJoint :=
    (measurable_toLp_of_measurable hΦ_meas).comp ((measurable_of_finite_dom _).comp measurable_fst)
  have hkJoint_bdd : ∀ z, ‖kJoint z‖ ≤ Real.sqrt d :=
    fun z ↦ norm_toLp_le_sqrt_d hΦ_bdd (empiricalPMF z.1)
  have hcJoint_meas :
      Measurable (fun z : (Fin N → X) × (Fin N → U) × (Fin N → X) ↦ c x u (empiricalPMF z.1)) :=
    hc_meas.comp ((measurable_of_finite_dom _).comp measurable_fst)
  have hcost_eq : ∀ v : EuclideanSpace ℝ (Fin d),
      sgdPopLoss kJoint (fun z ↦ c x u (empiricalPMF z.1))
          (condProbMeasure (jointFinFullMeasure πVec T γ) {z | z.1 i = x ∧ z.2.1 i = u}) v =
        sgdPopLoss kFeat (c x u) P_ix v := fun v ↦ by
    calc sgdPopLoss kJoint (fun z ↦ c x u (empiricalPMF z.1))
            (condProbMeasure (jointFinFullMeasure πVec T γ) {z | z.1 i = x ∧ z.2.1 i = u}) v
        = sgdPopLoss (fun p : PMF X × X ↦ WithLp.toLp 2 (Φ x u p.1)) (fun p ↦ c x u p.1)
            (P_ix ⊗ₘ pmfTargetKernel (T x u)) v :=
          sgdPopLoss_map_eq hq_meas hcond_map
            ((measurable_toLp_of_measurable hΦ_meas).comp measurable_fst)
            (hc_meas.comp measurable_fst) v
      _ = sgdPopLoss kFeat (c x u) P_ix v :=
          sgdPopLoss_fst_compProd_pmfTargetKernel hΦ_meas hΦ_bdd hc_meas hc_bdd hT_meas v
  obtain ⟨vθ, hvθ_min, hvθ_conv, _⟩ :=
    prop_sgd_convergence hS_meas hS_law hρ0 hρ1 herg hkJoint_meas hcJoint_meas
      hkJoint_bdd (fun z ↦ hc_bdd (empiricalPMF z.1)) hβH_nn hβH_nsum hβH_sq hβH_bv (θ₀ x u)
  simp_rw [hcost_eq] at hvθ_min hvθ_conv
  have hθ_ae : ∀ᵐ ω ∂P_prob,
      (∀ t, 0 ≤ α t x u ω) ∧ (∀ t, Z_proc t ω ∉ A → α t x u ω = 0) ∧
      ¬ Summable (fun t ↦ α t x u ω) ∧ Summable (fun t ↦ α t x u ω ^ 2) ∧
      Tendsto (fun t ↦ sgdPopLoss kFeat (c x u) P_ix
        (finIndLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').1)
          (fun m ω' ↦ (Z_proc m ω').2.1) θ₀ i x u t ω))
        atTop (𝓝 (sgdPopLoss kFeat (c x u) P_ix vθ)) := by
    filter_upwards [hae_visit, hvθ_conv] with ω ⟨hτ_mono, hmemA, hstep_v, hstep_z, _⟩ hconv
    have hstep_v' : ∀ k,
        α (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} k ω) x u ω = β k := fun k ↦ by
      dsimp only [α]; exact hstep_v k
    have hstep_z' : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) → α t x u ω = 0 := fun t ht ↦ by
      dsimp only [α, A, τ] at ht ⊢; exact hstep_z t ht
    have hα_nsum : ¬ Summable (fun t ↦ α t x u ω) :=
      (summable_iff_summable_visit hτ_mono hstep_z').not.mpr (by
        simpa only [hstep_v'] using hβ_nsum)
    have hα_sq : Summable (fun t ↦ α t x u ω ^ 2) :=
      (summable_sq_iff_summable_visit_sq hτ_mono hstep_z').mpr (by
        simpa only [hstep_v'] using hβ_sq)
    let θSeq : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦
      finIndLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').1)
        (fun m ω' ↦ (Z_proc m ω').2.1) θ₀ i x u t ω
    have hconst : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) →
        sgdPopLoss kFeat (c x u) P_ix (θSeq (t + 1)) = sgdPopLoss kFeat (c x u) P_ix (θSeq t) :=
      fun t ht ↦ by
        have hθ_eq : θSeq (t + 1) = θSeq t := by
          dsimp only [θSeq]; simp [finIndLearnThetaIter_succ, hstep_z' t ht]
        rw [hθ_eq]
    have hvisit_eq : ∀ k, finIndLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').1)
          (fun m ω' ↦ (Z_proc m ω').2.1) θ₀ i x u
            (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} k ω) ω =
        sgdIter kJoint (fun z ↦ c x u (empiricalPMF z.1)) (fun k ↦ (1 / 2 : ℝ) * β k)
          (fun t ω ↦ Z_proc (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} t ω) ω)
          (θ₀ x u) k ω := fun k ↦ by
      rw [finIndLearnThetaIter_visit_eq_sgdIter Φ c α _ _ θ₀ i x u ω hτ_mono
        (fun m ↦ hmemA m) hstep_z' k]
      exact sgdIter_congr_at
        (k₁ := fun μ ↦ WithLp.toLp 2 (Φ x u μ)) (k₂ := kJoint)
        (h₁ := c x u) (h₂ := fun z ↦ c x u (empiricalPMF z.1))
        (α₁ := fun m ↦ (1 / 2 : ℝ) * α
          (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} m ω) x u ω)
        (α₂ := fun m ↦ (1 / 2 : ℝ) * β m)
        (X₁ := fun m ω' ↦ empiricalPMF
          (Z_proc (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} m ω) ω').1)
        (X₂ := fun t ω ↦ Z_proc (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} t ω) ω)
        (v₀ := θ₀ x u) (ω := ω) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun m ↦ congrArg ((1 / 2 : ℝ) * ·) (hstep_v' m)) k
    refine ⟨fun t ↦ visitStepSize_nonneg hβ_nn t ω,
      fun _ ht ↦ visitStepSize_eq_zero_of_notMem ht, hα_nsum, hα_sq,
      tendsto_of_visit_tendsto hτ_mono hconst ?_⟩
    simpa only [hvisit_eq] using hconv
  have hQ_res : ∀ j : X, ∃ qStar : EuclideanSpace ℝ (Fin d),
      IsL2Minimizer P_ix (Φ x u) (fun μ ↦ (T x u μ j).toReal) qStar.ofLp ∧
      ∀ᵐ ω ∂P_prob,
        Tendsto (fun t ↦ sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_ix
          (finIndLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').1) Q₀ i x u j t ω))
          atTop (𝓝 (sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_ix qStar)) := by
    intro j
    have hh_meas : Measurable (fun z : (Fin N → X) × (Fin N → U) × (Fin N → X) ↦
        Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) (z.2.2 i)) :=
      (measurable_const.indicator (measurableSet_singleton j)).comp
        ((measurable_pi_apply i).comp measurable_snd.snd)
    obtain ⟨qStar, hq_min, hq_conv, _⟩ :=
      prop_sgd_convergence hS_meas hS_law hρ0 hρ1 herg hkJoint_meas hh_meas hkJoint_bdd
        (fun z ↦ abs_indicator_singleton_one_le j (z.2.2 i))
        hβH_nn hβH_nsum hβH_sq hβH_bv (Q₀ x u j)
    let Vj : ℝ := ∫ μ, (T x u μ j).toReal * (1 - (T x u μ j).toReal) ∂P_ix
    have hj_eq : ∀ v : EuclideanSpace ℝ (Fin d),
        sgdPopLoss kJoint (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) (z.2.2 i))
            (condProbMeasure (jointFinFullMeasure πVec T γ) {z | z.1 i = x ∧ z.2.1 i = u}) v =
          sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_ix v + Vj := fun v ↦ by
      calc sgdPopLoss kJoint (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) (z.2.2 i))
              (condProbMeasure (jointFinFullMeasure πVec T γ) {z | z.1 i = x ∧ z.2.1 i = u}) v
          = sgdPopLoss (fun p : PMF X × X ↦ WithLp.toLp 2 (Φ x u p.1))
              (fun p : PMF X × X ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) p.2)
              (P_ix ⊗ₘ pmfTargetKernel (T x u)) v :=
            sgdPopLoss_map_eq hq_meas hcond_map
              ((measurable_toLp_of_measurable hΦ_meas).comp measurable_fst)
              ((measurable_const.indicator (measurableSet_singleton j)).comp measurable_snd) v
        _ = sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_ix v + Vj :=
            sgdPopLoss_indicator_compProd_eq hΦ_meas hΦ_bdd hT_meas j v
    have hq_l2 : IsL2Minimizer P_ix (Φ x u) (fun μ ↦ (T x u μ j).toReal) qStar.ofLp := by
      refine (forall_sgdPopLoss_le_iff_isL2Minimizer P_ix (Φ x u) _ qStar).mp fun v ↦ ?_
      have hmin := hq_min v
      rw [hj_eq qStar, hj_eq v, add_le_add_iff_right] at hmin
      exact hmin
    refine ⟨qStar, hq_l2, ?_⟩
    filter_upwards [hae_visit, hq_conv] with ω ⟨hτ_mono, _, hstep_v, hstep_z, halign⟩ hconv
    have hstep_v' : ∀ k,
        α (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} k ω) x u ω = β k := fun k ↦ by
      dsimp only [α]; exact hstep_v k
    have hstep_z' : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) → α t x u ω = 0 := fun t ht ↦ by
      dsimp only [α, A, τ] at ht ⊢; exact hstep_z t ht
    let qSeq : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦
      finIndLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').1) Q₀ i x u j t ω
    have hconst : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) →
        sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_ix (qSeq (t + 1)) =
          sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_ix (qSeq t) := fun t ht ↦ by
      have hq_eq : qSeq (t + 1) = qSeq t := by
        dsimp only [qSeq]; simp [finIndLearnQIter_succ, hstep_z' t ht]
      rw [hq_eq]
    have hnext : ∀ m, (Z_proc (m + 1) ω).1 i = (Z_proc m ω).2.2 i :=
      fun m ↦ congrFun (halign m) i
    have hvisit_eq : ∀ k, finIndLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').1) Q₀ i x u j
          (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} k ω) ω =
        sgdIter kJoint (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) (z.2.2 i))
          (fun k ↦ (1 / 2 : ℝ) * β k)
          (fun t ω ↦ Z_proc (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} t ω) ω)
          (Q₀ x u j) k ω := fun k ↦ by
      rw [finIndLearnQIter_eq_indLearnQIter_of_eq Φ α _ (fun m ω' ↦ (Z_proc m ω').2.2 i)
        Q₀ i x u j ω hnext,
        indLearnQIter_visit_eq_sgdIter Φ α _ _ Q₀ x u j ω hτ_mono hstep_z' k]
      exact sgdIter_congr_at
        (k₁ := fun p : PMF X × X ↦ WithLp.toLp 2 (Φ x u p.1)) (k₂ := kJoint)
        (h₁ := fun p : PMF X × X ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) p.2)
        (h₂ := fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) (z.2.2 i))
        (α₁ := fun m ↦ (1 / 2 : ℝ) * α
          (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} m ω) x u ω)
        (α₂ := fun m ↦ (1 / 2 : ℝ) * β m)
        (X₁ := fun m ω' ↦ (empiricalPMF
          (Z_proc (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} m ω) ω').1,
          (Z_proc (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} m ω) ω').2.2 i))
        (X₂ := fun t ω ↦ Z_proc (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} t ω) ω)
        (v₀ := Q₀ x u j) (ω := ω) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun m ↦ congrArg ((1 / 2 : ℝ) * ·) (hstep_v' m)) k
    refine tendsto_of_visit_tendsto hτ_mono hconst ?_
    have hsub := hconv.sub (tendsto_const_nhds (x := Vj))
    have hfn : (fun k ↦ sgdPopLoss kJoint
          (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) (z.2.2 i))
          (condProbMeasure (jointFinFullMeasure πVec T γ) {z | z.1 i = x ∧ z.2.1 i = u})
          (finIndLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').1) Q₀ i x u j (τ k ω) ω) - Vj) =
        fun k ↦ sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_ix
          (finIndLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').1) Q₀ i x u j (τ k ω) ω) := by
      funext k; exact (eq_sub_of_add_eq (hj_eq _).symm).symm
    have hpt : sgdPopLoss kJoint
          (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) (z.2.2 i))
          (condProbMeasure (jointFinFullMeasure πVec T γ) {z | z.1 i = x ∧ z.2.1 i = u})
          qStar - Vj =
        sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_ix qStar :=
      (eq_sub_of_add_eq (hj_eq qStar).symm).symm
    simp_rw [← hvisit_eq] at hsub
    rwa [hfn, hpt] at hsub
  refine ⟨vθ.ofLp, fun r j ↦ (hQ_res j).choose.ofLp r,
    (forall_sgdPopLoss_le_iff_isL2Minimizer P_ix (Φ x u) (c x u) vθ).mp hvθ_min,
    fun j ↦ (hQ_res j).choose_spec.1,
    by simpa only [WithLp.toLp_ofLp] using hθ_ae,
    fun j ↦ by simpa only [WithLp.toLp_ofLp] using (hQ_res j).choose_spec.2⟩

/-- **Corollary 2.2 under positive-definite Gram matrix (`0 < minGramEigenvalue`)**: the
`L^2(trainedMeasureFin mPMF πVec i x)` minimizers `θStar` and `QStar` are unique, and the
online finite-population iterates `finIndLearnThetaIter` and `finIndLearnQIter` converge almost
surely as `t → ∞` (`θ_t(x, u) → θStar` and `Q^j_t(x, u) → Q^{*, j}(x, u)` a.s.). -/
theorem corollary_sgd_fin_posDef {Ω X U : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {mPMF : MeasurableSpace (PMF X)}
    [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {N d : ℕ} [NeZero N] (hd : 0 < d) {P_prob : Measure Ω}
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U)
    {πVec : Measure (Fin N → X)} [IsProbabilityMeasure πVec]
    (hπVec : (finAgentExploreKernel N T γ).Invariant πVec)
    {i : Fin N} {x : X} {u : U}
    (hx_pos : 0 < πVec.real {xVec | xVec i = x})
    (hγ_pos : 0 < (γ i x u).toReal)
    {Φ : X → U → PMF X → Fin d → ℝ} (hΦ_meas : Measurable (Φ x u))
    (hΦ_bdd : ∀ μ k, |Φ x u μ k| ≤ 1)
    (hlam : 0 < minGramEigenvalue (trainedMeasureFin mPMF πVec i x) hd (Φ x u))
    {c : X → U → PMF X → ℝ} {M_c : ℝ} (hc_meas : Measurable (c x u))
    (hc_bdd : ∀ μ, |c x u μ| ≤ M_c)
    (hT_meas : ∀ j : X, Measurable (fun μ ↦ (T x u μ j).toReal))
    {μ₀ : Measure ((Fin N → X) × (Fin N → U) × (Fin N → X))} [IsProbabilityMeasure μ₀]
    {Z_proc : ℕ → Ω → (Fin N → X) × (Fin N → U) × (Fin N → X)}
    (hZ_meas : ∀ t, Measurable (Z_proc t))
    (hZ_law : HasLaw (fun ω t ↦ Z_proc t ω)
      (markovChainLaw μ₀ (finStateActionFullKernel N T γ)) P_prob)
    {L : ℕ} (hL : 0 < L) {δ_hit K_erg ρ : ℝ} (hδ_hit : 0 < δ_hit) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hA_lb :
      let κFull := finStateActionFullKernel N T γ
      let A : Set ((Fin N → X) × (Fin N → U) × (Fin N → X)) := {z | z.1 i = x ∧ z.2.1 i = u}
      ∀ z, ENNReal.ofReal δ_hit ≤ ((κFull ^ L) z) A)
    (herg :
      let κFull := finStateActionFullKernel N T γ
      let πFull := jointFinFullMeasure πVec T γ
      let A : Set ((Fin N → X) × (Fin N → U) × (Fin N → X)) := {z | z.1 i = x ∧ z.2.1 i = u}
      have hA : MeasurableSet A :=
        ((measurableSet_singleton x).preimage ((measurable_pi_apply i).comp measurable_fst)).inter
          ((measurableSet_singleton u).preimage
            ((measurable_pi_apply i).comp measurable_snd.fst))
      ∀ (k : ℕ) (z : (Fin N → X) × (Fin N → U) × (Fin N → X)),
        tvDist (((returnKernel κFull hA) ^ k) z) (condProbMeasure πFull A) ≤ K_erg * ρ ^ k)
    {β : ℕ → ℝ} (hβ_nn : ∀ k, 0 ≤ β k) (hβ_nsum : ¬ Summable β)
    (hβ_sq : Summable (fun k ↦ β k ^ 2)) (hβ_bv : Summable (fun k ↦ |β (k + 1) - β k|))
    (θ₀ : X → U → EuclideanSpace ℝ (Fin d))
    (Q₀ : X → U → X → EuclideanSpace ℝ (Fin d)) :
    let P_ix := trainedMeasureFin mPMF πVec i x
    let A : Set ((Fin N → X) × (Fin N → U) × (Fin N → X)) := {z | z.1 i = x ∧ z.2.1 i = u}
    let α : ℕ → X → U → Ω → ℝ := fun t x' u' ω ↦
      visitStepSize Z_proc {z | z.1 i = x' ∧ z.2.1 i = u'} β t ω
    (∃! θStar : EuclideanSpace ℝ (Fin d),
      IsL2Minimizer P_ix (Φ x u) (c x u) θStar.ofLp ∧
        ∀ᵐ ω ∂P_prob,
          (∀ t, 0 ≤ α t x u ω) ∧ (∀ t, Z_proc t ω ∉ A → α t x u ω = 0) ∧
          ¬ Summable (fun t ↦ α t x u ω) ∧ Summable (fun t ↦ α t x u ω ^ 2) ∧
          Tendsto (fun t ↦ finIndLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').1)
            (fun m ω' ↦ (Z_proc m ω').2.1) θ₀ i x u t ω)
            atTop (𝓝 θStar)) ∧
    (∀ j : X, ∃! qStar : EuclideanSpace ℝ (Fin d),
      IsL2Minimizer P_ix (Φ x u) (fun μ ↦ (T x u μ j).toReal) qStar.ofLp ∧
        ∀ᵐ ω ∂P_prob,
          Tendsto (fun t ↦ finIndLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').1) Q₀ i x u j t ω)
            atTop (𝓝 qStar)) := by
  intro P_ix A α
  let κFull := finStateActionFullKernel N T γ
  let πFull := jointFinFullMeasure πVec T γ
  have hA : MeasurableSet A :=
    ((measurableSet_singleton x).preimage ((measurable_pi_apply i).comp measurable_fst)).inter
      ((measurableSet_singleton u).preimage ((measurable_pi_apply i).comp measurable_snd.fst))
  have hπFull_inv : κFull.Invariant πFull := invariant_finStateActionFullKernel hπVec
  have : IsProbabilityMeasure P_ix := isProbabilityMeasure_trainedMeasureFin hx_pos
  have : IsMarkovKernel (pmfTargetKernel (T x u)) := isMarkovKernel_pmfTargetKernel hT_meas
  obtain ⟨_, hπFullA_pos, hprob_cond, hcond_map⟩ :=
    jointFinFullMeasure_bayes_action_indep (mPMF := mPMF) hx_pos hγ_pos hT_meas
  have : IsMarkovKernel (returnKernel κFull hA) :=
    isMarkovKernel_returnKernel_of_pow hA hL hδ_hit hA_lb
  obtain ⟨_, hret_inv⟩ := invariant_returnKernel_of_pow hπFull_inv hA hπFullA_pos hL hδ_hit hA_lb
  let τ : ℕ → Ω → ℕ := visitTimeSet Z_proc A
  let S_proc := fun k ω ↦ Z_proc (τ k ω) ω
  obtain ⟨hprob_μ0A, hS_meas, hS_law, hae_visit⟩ :=
    ae_pos_visit_finFull T γ hZ_meas hZ_law i x u hL hδ_hit hA_lb β
  obtain ⟨hβH_nn, hβH_nsum, hβH_sq, hβH_bv⟩ := half_step_conds hβ_nn hβ_nsum hβ_sq hβ_bv
  let βH : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * β k
  let q : (Fin N → X) × (Fin N → U) × (Fin N → X) → PMF X × X :=
    fun z ↦ (empiricalPMF z.1, z.2.2 i)
  have hq_meas : Measurable q :=
    (measurable_of_finite_dom _).prodMk ((measurable_pi_apply i).comp measurable_snd.snd)
  let kJoint : ((Fin N → X) × (Fin N → U) × (Fin N → X)) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 (Φ x u (empiricalPMF z.1))
  have hkJoint_meas : Measurable kJoint :=
    (measurable_toLp_of_measurable hΦ_meas).comp ((measurable_of_finite_dom _).comp measurable_fst)
  have hkJoint_bdd : ∀ z, ‖kJoint z‖ ≤ Real.sqrt d :=
    fun z ↦ norm_toLp_le_sqrt_d hΦ_bdd (empiricalPMF z.1)
  have hcJoint_meas :
      Measurable (fun z : (Fin N → X) × (Fin N → U) × (Fin N → X) ↦ c x u (empiricalPMF z.1)) :=
    hc_meas.comp ((measurable_of_finite_dom _).comp measurable_fst)
  have hφ_int : ∀ r s : Fin d, Integrable (fun μ ↦ Φ x u μ r * Φ x u μ s) P_ix :=
    integrable_feature_mul hΦ_meas hΦ_bdd
  have hpd_joint : ∀ w : EuclideanSpace ℝ (Fin d),
      minGramEigenvalue P_ix hd (Φ x u) * ‖w‖ ^ 2 ≤
        ∫ z : (Fin N → X) × (Fin N → U) × (Fin N → X), ⟪kJoint z, w⟫_ℝ ^ 2
          ∂(condProbMeasure (jointFinFullMeasure πVec T γ) {z | z.1 i = x ∧ z.2.1 i = u}) :=
      fun w ↦ by
    have hsq_m : Measurable (fun p : PMF X × X ↦ ⟪WithLp.toLp 2 (Φ x u p.1), w⟫_ℝ ^ 2) :=
      (measurable_inner_const ((measurable_toLp_of_measurable hΦ_meas).comp measurable_fst)
        w).pow_const 2
    have hint_eq : (∫ z : (Fin N → X) × (Fin N → U) × (Fin N → X),
          ⟪kJoint z, w⟫_ℝ ^ 2
            ∂(condProbMeasure (jointFinFullMeasure πVec T γ) {z | z.1 i = x ∧ z.2.1 i = u})) =
        ∫ p : PMF X × X, ⟪WithLp.toLp 2 (Φ x u p.1), w⟫_ℝ ^ 2
          ∂(P_ix ⊗ₘ pmfTargetKernel (T x u)) := by
      rw [← hcond_map, integral_map hq_meas.aemeasurable hsq_m.aestronglyMeasurable]
    rw [hint_eq, integral_inner_sq_compProd_pmfTargetKernel (P_x := P_ix) hΦ_meas hΦ_bdd
      hT_meas w]
    exact minGramEigenvalue_mul_norm_sq_le_integral_inner hd hφ_int w
  have hcost_eq : ∀ v : EuclideanSpace ℝ (Fin d),
      sgdPopLoss kJoint (fun z ↦ c x u (empiricalPMF z.1))
          (condProbMeasure (jointFinFullMeasure πVec T γ) {z | z.1 i = x ∧ z.2.1 i = u}) v =
        sgdPopLoss (fun μ ↦ WithLp.toLp 2 (Φ x u μ)) (c x u) P_ix v := fun v ↦ by
    calc sgdPopLoss kJoint (fun z ↦ c x u (empiricalPMF z.1))
            (condProbMeasure (jointFinFullMeasure πVec T γ) {z | z.1 i = x ∧ z.2.1 i = u}) v
        = sgdPopLoss (fun p : PMF X × X ↦ WithLp.toLp 2 (Φ x u p.1)) (fun p ↦ c x u p.1)
            (P_ix ⊗ₘ pmfTargetKernel (T x u)) v :=
          sgdPopLoss_map_eq hq_meas hcond_map
            ((measurable_toLp_of_measurable hΦ_meas).comp measurable_fst)
            (hc_meas.comp measurable_fst) v
      _ = sgdPopLoss (fun μ ↦ WithLp.toLp 2 (Φ x u μ)) (c x u) P_ix v :=
          sgdPopLoss_fst_compProd_pmfTargetKernel hΦ_meas hΦ_bdd hc_meas hc_bdd hT_meas v
  refine ⟨?_, fun j ↦ ?_⟩
  · obtain ⟨θStar, ⟨hmin, hconv⟩, huniq⟩ :=
      prop_sgd_convergence_of_posDef hS_meas hS_law hρ0 hρ1 herg hkJoint_meas hcJoint_meas
        hkJoint_bdd (fun z ↦ hc_bdd (empiricalPMF z.1)) hlam hpd_joint hβH_nn hβH_nsum hβH_sq
        hβH_bv (θ₀ x u)
    simp_rw [hcost_eq] at hmin
    have hθ_visit : ∀ (ω : Ω)
        (hτ_mono : StrictMono (fun k ↦ visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} k ω))
        (hmemA : ∀ k, Z_proc (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} k ω) ω ∈ A)
        (hstep_v : ∀ k, α (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} k ω) x u ω = β k)
        (hstep_z : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) → α t x u ω = 0) (k : ℕ),
        finIndLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').1)
            (fun m ω' ↦ (Z_proc m ω').2.1) θ₀ i x u
              (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} k ω) ω =
          sgdIter kJoint (fun z ↦ c x u (empiricalPMF z.1)) (fun k ↦ (1 / 2 : ℝ) * β k)
            (fun t ω ↦ Z_proc (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} t ω) ω)
            (θ₀ x u) k ω := fun ω hτ_mono hmemA hstep_v hstep_z k ↦ by
      rw [finIndLearnThetaIter_visit_eq_sgdIter Φ c α _ _ θ₀ i x u ω hτ_mono
        (fun m ↦ hmemA m) hstep_z k]
      exact sgdIter_congr_at
        (k₁ := fun μ ↦ WithLp.toLp 2 (Φ x u μ)) (k₂ := kJoint)
        (h₁ := c x u) (h₂ := fun z ↦ c x u (empiricalPMF z.1))
        (α₁ := fun m ↦ (1 / 2 : ℝ) * α
          (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} m ω) x u ω)
        (α₂ := fun m ↦ (1 / 2 : ℝ) * β m)
        (X₁ := fun m ω' ↦ empiricalPMF
          (Z_proc (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} m ω) ω').1)
        (X₂ := fun t ω ↦ Z_proc (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} t ω) ω)
        (v₀ := θ₀ x u) (ω := ω) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun m ↦ congrArg ((1 / 2 : ℝ) * ·) (hstep_v m)) k
    have hθ_ae : ∀ᵐ ω ∂P_prob,
        (∀ t, 0 ≤ α t x u ω) ∧ (∀ t, Z_proc t ω ∉ A → α t x u ω = 0) ∧
        ¬ Summable (fun t ↦ α t x u ω) ∧ Summable (fun t ↦ α t x u ω ^ 2) ∧
        Tendsto (fun t ↦ finIndLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').1)
          (fun m ω' ↦ (Z_proc m ω').2.1) θ₀ i x u t ω)
          atTop (𝓝 θStar) := by
      filter_upwards [hae_visit, hconv] with ω ⟨hτ_mono, hmemA, hstep_v, hstep_z, _⟩ hω
      have hstep_v' : ∀ k,
          α (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} k ω) x u ω = β k := fun k ↦ by
        dsimp only [α]; exact hstep_v k
      have hstep_z' : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) → α t x u ω = 0 := fun t ht ↦ by
        dsimp only [α, A, τ] at ht ⊢; exact hstep_z t ht
      let θSeq : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦
        finIndLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').1)
          (fun m ω' ↦ (Z_proc m ω').2.1) θ₀ i x u t ω
      have hconst : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) → θSeq (t + 1) = θSeq t := fun t ht ↦ by
        dsimp only [θSeq]; simp [finIndLearnThetaIter_succ, hstep_z' t ht]
      refine ⟨fun t ↦ visitStepSize_nonneg hβ_nn t ω,
        fun _ ht ↦ visitStepSize_eq_zero_of_notMem ht,
        (summable_iff_summable_visit hτ_mono hstep_z').not.mpr
          (by simpa only [hstep_v'] using hβ_nsum),
        (summable_sq_iff_summable_visit_sq hτ_mono hstep_z').mpr
          (by simpa only [hstep_v'] using hβ_sq),
        tendsto_of_visit_tendsto hτ_mono hconst ?_⟩
      simpa only [hθ_visit ω hτ_mono hmemA hstep_v' hstep_z'] using hω
    refine ⟨θStar,
      ⟨(forall_sgdPopLoss_le_iff_isL2Minimizer P_ix (Φ x u) (c x u) θStar).mp hmin, hθ_ae⟩,
      fun θ' ⟨hθ'1, hθ'2⟩ ↦ huniq θ' ⟨fun v ↦ ?_, ?_⟩⟩
    · rw [hcost_eq, hcost_eq]
      exact (forall_sgdPopLoss_le_iff_isL2Minimizer P_ix (Φ x u) (c x u) θ').mpr hθ'1 v
    · filter_upwards [hae_visit, hθ'2] with ω ⟨hτ_mono, hmemA, hstep_v, hstep_z, _⟩ ⟨_, _, _, _, hω⟩
      have hstep_v' : ∀ k,
          α (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} k ω) x u ω = β k := fun k ↦ by
        dsimp only [α]; exact hstep_v k
      have hstep_z' : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) → α t x u ω = 0 := fun t ht ↦ by
        dsimp only [α, A, τ] at ht ⊢; exact hstep_z t ht
      simpa only [Function.comp_def, hθ_visit ω hτ_mono hmemA hstep_v' hstep_z'] using
        hω.comp hτ_mono.tendsto_atTop
  · have hh_meas : Measurable (fun z : (Fin N → X) × (Fin N → U) × (Fin N → X) ↦
        Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) (z.2.2 i)) :=
      (measurable_const.indicator (measurableSet_singleton j)).comp
        ((measurable_pi_apply i).comp measurable_snd.snd)
    obtain ⟨qStar, ⟨hmin, hconv⟩, huniq⟩ :=
      prop_sgd_convergence_of_posDef hS_meas hS_law hρ0 hρ1 herg hkJoint_meas hh_meas hkJoint_bdd
        (fun z ↦ abs_indicator_singleton_one_le j (z.2.2 i))
        hlam hpd_joint hβH_nn hβH_nsum hβH_sq hβH_bv (Q₀ x u j)
    let Vj : ℝ := ∫ μ, (T x u μ j).toReal * (1 - (T x u μ j).toReal) ∂P_ix
    have hj_eq : ∀ v : EuclideanSpace ℝ (Fin d),
        sgdPopLoss kJoint (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) (z.2.2 i))
            (condProbMeasure (jointFinFullMeasure πVec T γ) {z | z.1 i = x ∧ z.2.1 i = u}) v =
          sgdPopLoss (fun μ ↦ WithLp.toLp 2 (Φ x u μ))
            (fun μ ↦ (T x u μ j).toReal) P_ix v + Vj := fun v ↦ by
      calc sgdPopLoss kJoint (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) (z.2.2 i))
              (condProbMeasure (jointFinFullMeasure πVec T γ) {z | z.1 i = x ∧ z.2.1 i = u}) v
          = sgdPopLoss (fun p : PMF X × X ↦ WithLp.toLp 2 (Φ x u p.1))
              (fun p : PMF X × X ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) p.2)
              (P_ix ⊗ₘ pmfTargetKernel (T x u)) v :=
            sgdPopLoss_map_eq hq_meas hcond_map
              ((measurable_toLp_of_measurable hΦ_meas).comp measurable_fst)
              ((measurable_const.indicator (measurableSet_singleton j)).comp measurable_snd) v
        _ = sgdPopLoss (fun μ ↦ WithLp.toLp 2 (Φ x u μ))
              (fun μ ↦ (T x u μ j).toReal) P_ix v + Vj :=
            sgdPopLoss_indicator_compProd_eq hΦ_meas hΦ_bdd hT_meas j v
    have hiff : ∀ q : EuclideanSpace ℝ (Fin d),
        (∀ v : EuclideanSpace ℝ (Fin d),
          sgdPopLoss kJoint (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) (z.2.2 i))
              (condProbMeasure (jointFinFullMeasure πVec T γ) {z | z.1 i = x ∧ z.2.1 i = u}) q ≤
            sgdPopLoss kJoint (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) (z.2.2 i))
              (condProbMeasure (jointFinFullMeasure πVec T γ) {z | z.1 i = x ∧ z.2.1 i = u}) v) ↔
          IsL2Minimizer P_ix (Φ x u) (fun μ ↦ (T x u μ j).toReal) q.ofLp := fun q ↦ by
      refine Iff.trans ?_
        (forall_sgdPopLoss_le_iff_isL2Minimizer P_ix (Φ x u) (fun μ ↦ (T x u μ j).toReal) q)
      simp_rw [hj_eq, add_le_add_iff_right]
    have hQ_visit : ∀ (ω : Ω)
        (hτ_mono : StrictMono (fun k ↦ visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} k ω))
        (hstep_v : ∀ k, α (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} k ω) x u ω = β k)
        (hstep_z : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) → α t x u ω = 0)
        (halign : ∀ t, (Z_proc (t + 1) ω).1 = (Z_proc t ω).2.2) (k : ℕ),
        finIndLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').1) Q₀ i x u j
            (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} k ω) ω =
          sgdIter kJoint (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) (z.2.2 i))
            (fun k ↦ (1 / 2 : ℝ) * β k)
            (fun t ω ↦ Z_proc (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} t ω) ω)
            (Q₀ x u j) k ω :=
        fun ω hτ_mono hstep_v hstep_z halign k ↦ by
      have hnext : ∀ m, (Z_proc (m + 1) ω).1 i = (Z_proc m ω).2.2 i :=
        fun m ↦ congrFun (halign m) i
      rw [finIndLearnQIter_eq_indLearnQIter_of_eq Φ α _ (fun m ω' ↦ (Z_proc m ω').2.2 i)
        Q₀ i x u j ω hnext,
        indLearnQIter_visit_eq_sgdIter Φ α _ _ Q₀ x u j ω hτ_mono hstep_z k]
      exact sgdIter_congr_at
        (k₁ := fun p : PMF X × X ↦ WithLp.toLp 2 (Φ x u p.1)) (k₂ := kJoint)
        (h₁ := fun p : PMF X × X ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) p.2)
        (h₂ := fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) (z.2.2 i))
        (α₁ := fun m ↦ (1 / 2 : ℝ) * α
          (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} m ω) x u ω)
        (α₂ := fun m ↦ (1 / 2 : ℝ) * β m)
        (X₁ := fun m ω' ↦ (empiricalPMF
          (Z_proc (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} m ω) ω').1,
          (Z_proc (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} m ω) ω').2.2 i))
        (X₂ := fun t ω ↦ Z_proc (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} t ω) ω)
        (v₀ := Q₀ x u j) (ω := ω) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun m ↦ congrArg ((1 / 2 : ℝ) * ·) (hstep_v m)) k
    have hQ_ae : ∀ᵐ ω ∂P_prob,
        Tendsto (fun t ↦ finIndLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').1) Q₀ i x u j t ω)
          atTop (𝓝 qStar) := by
      filter_upwards [hae_visit, hconv] with ω ⟨hτ_mono, _, hstep_v, hstep_z, halign⟩ hω
      have hstep_v' : ∀ k,
          α (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} k ω) x u ω = β k := fun k ↦ by
        dsimp only [α]; exact hstep_v k
      have hstep_z' : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) → α t x u ω = 0 := fun t ht ↦ by
        dsimp only [α, A, τ] at ht ⊢; exact hstep_z t ht
      let qSeq : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦
        finIndLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').1) Q₀ i x u j t ω
      have hconst : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) → qSeq (t + 1) = qSeq t := fun t ht ↦ by
        dsimp only [qSeq]; simp [finIndLearnQIter_succ, hstep_z' t ht]
      refine tendsto_of_visit_tendsto hτ_mono hconst ?_
      simpa only [hQ_visit ω hτ_mono hstep_v' hstep_z' halign] using hω
    refine ⟨qStar, ⟨(hiff qStar).mp hmin, hQ_ae⟩, fun q' ⟨hq'1, hq'2⟩ ↦
      huniq q' ⟨(hiff q').mpr hq'1, ?_⟩⟩
    filter_upwards [hae_visit, hq'2] with ω ⟨hτ_mono, _, hstep_v, hstep_z, halign⟩ hω
    have hstep_v' : ∀ k,
        α (visitTimeSet Z_proc {z | z.1 i = x ∧ z.2.1 i = u} k ω) x u ω = β k := fun k ↦ by
      dsimp only [α]; exact hstep_v k
    have hstep_z' : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) → α t x u ω = 0 := fun t ht ↦ by
      dsimp only [α, A, τ] at ht ⊢; exact hstep_z t ht
    simpa only [Function.comp_def, hQ_visit ω hτ_mono hstep_v' hstep_z' halign] using
      hω.comp hτ_mono.tendsto_atTop

/-- **Corollary 2.2 under Assumption 2.3 (`\label{finite_erg}`, TeX L967) and `\label{pos_expo}`**:
derives positive visitation `0 < πVec.real {xVec | xVec i = x}` and uniform geometric ergodicity
of `returnKernel (finStateActionFullKernel N T γ)` directly from
`[Kernel.IsIrreducible Measure.count (finAgentExploreKernel N T γ)]`, empirical minorization
`ε ≤ (T a b μ x').toReal`, and `0 < (γ i x u).toReal`, concluding a.s. loss convergence of
`finIndLearnThetaIter` and `finIndLearnQIter` to the global `L^2(trainedMeasureFin mPMF πVec i x)`
minima. -/
theorem corollary_sgd_fin_of_bottleneck {Ω X U : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {mPMF : MeasurableSpace (PMF X)}
    [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {N d : ℕ} [NeZero N] {P_prob : Measure Ω}
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U)
    [Kernel.IsIrreducible Measure.count (finAgentExploreKernel N T γ)]
    {πVec : Measure (Fin N → X)} [IsProbabilityMeasure πVec]
    (hπVec : (finAgentExploreKernel N T γ).Invariant πVec)
    {i : Fin N} {x : X} {u : U} (x' : X) {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ (a : X) (b : U) (μ : PMF X), isEmpiricalPMF N μ → ε ≤ (T a b μ x').toReal)
    (hγ_pos : 0 < (γ i x u).toReal)
    {Φ : X → U → PMF X → Fin d → ℝ} (hΦ_meas : Measurable (Φ x u))
    (hΦ_bdd : ∀ μ k, |Φ x u μ k| ≤ 1)
    {c : X → U → PMF X → ℝ} {M_c : ℝ} (hc_meas : Measurable (c x u))
    (hc_bdd : ∀ μ, |c x u μ| ≤ M_c)
    (hT_meas : ∀ j : X, Measurable (fun μ ↦ (T x u μ j).toReal))
    {μ₀ : Measure ((Fin N → X) × (Fin N → U) × (Fin N → X))} [IsProbabilityMeasure μ₀]
    {Z_proc : ℕ → Ω → (Fin N → X) × (Fin N → U) × (Fin N → X)}
    (hZ_meas : ∀ t, Measurable (Z_proc t))
    (hZ_law : HasLaw (fun ω t ↦ Z_proc t ω)
      (markovChainLaw μ₀ (finStateActionFullKernel N T γ)) P_prob)
    {β : ℕ → ℝ} (hβ_nn : ∀ k, 0 ≤ β k) (hβ_nsum : ¬ Summable β)
    (hβ_sq : Summable (fun k ↦ β k ^ 2)) (hβ_bv : Summable (fun k ↦ |β (k + 1) - β k|))
    (θ₀ : X → U → EuclideanSpace ℝ (Fin d))
    (Q₀ : X → U → X → EuclideanSpace ℝ (Fin d)) :
    let P_ix := trainedMeasureFin mPMF πVec i x
    let kFeat := fun μ : PMF X ↦ WithLp.toLp 2 (Φ x u μ)
    let A : Set ((Fin N → X) × (Fin N → U) × (Fin N → X)) := {z | z.1 i = x ∧ z.2.1 i = u}
    let α : ℕ → X → U → Ω → ℝ := fun t x' u' ω ↦
      visitStepSize Z_proc {z | z.1 i = x' ∧ z.2.1 i = u'} β t ω
    ∃ (θStar : Fin d → ℝ) (QStar : Fin d → X → ℝ),
      IsL2Minimizer P_ix (Φ x u) (c x u) θStar ∧
      (∀ j : X, IsL2Minimizer P_ix (Φ x u) (fun μ ↦ (T x u μ j).toReal) (fun r ↦ QStar r j)) ∧
      (∀ᵐ ω ∂P_prob,
        (∀ t, 0 ≤ α t x u ω) ∧ (∀ t, Z_proc t ω ∉ A → α t x u ω = 0) ∧
        ¬ Summable (fun t ↦ α t x u ω) ∧ Summable (fun t ↦ α t x u ω ^ 2) ∧
        Tendsto (fun t ↦ sgdPopLoss kFeat (c x u) P_ix
          (finIndLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').1)
            (fun m ω' ↦ (Z_proc m ω').2.1) θ₀ i x u t ω))
          atTop (𝓝 (sgdPopLoss kFeat (c x u) P_ix (WithLp.toLp 2 θStar)))) ∧
      (∀ j : X, ∀ᵐ ω ∂P_prob,
        Tendsto (fun t ↦ sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_ix
          (finIndLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').1) Q₀ i x u j t ω))
          atTop (𝓝 (sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_ix
            (WithLp.toLp 2 (fun r ↦ QStar r j))))) := by
  have hx_pos : 0 < πVec.real {xVec | xVec i = x} := by
    have hsing := hπVec.apply_singleton_pos_of_isIrreducible (fun _ : Fin N ↦ x)
    have hle : πVec {fun _ : Fin N ↦ x} ≤ πVec {xVec | xVec i = x} :=
      measure_mono (Set.singleton_subset_iff.mpr rfl)
    rw [Measure.real]
    exact ENNReal.toReal_pos (lt_of_lt_of_le hsing hle).ne' (measure_ne_top πVec _)
  obtain ⟨L, δ_hit, K_erg, ρ, hL, hδ_hit, hρ0, hρ1, hA_lb, _, _, _, _, herg⟩ :=
    finStateActionFullReturnKernel_ergodic N T γ hπVec x' hε hlb hγ_pos
  exact corollary_sgd_fin T γ hπVec hx_pos hγ_pos hΦ_meas hΦ_bdd hc_meas hc_bdd hT_meas
    hZ_meas hZ_law hL hδ_hit hρ0 hρ1 hA_lb herg hβ_nn hβ_nsum hβ_sq hβ_bv θ₀ Q₀

/-- **Corollary 2.2 under Assumption 2.3 and positive-definite Gram matrix**: derives unique
global `L^2(trainedMeasureFin mPMF πVec i x)` minimizers and a.s. parameter convergence of
`finIndLearnThetaIter` and `finIndLearnQIter` directly from `[Kernel.IsIrreducible]`, TeX L967,
`\label{pos_expo}`, and `0 < minGramEigenvalue`. -/
theorem corollary_sgd_fin_posDef_of_bottleneck {Ω X U : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {mPMF : MeasurableSpace (PMF X)}
    [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {N d : ℕ} [NeZero N] (hd : 0 < d) {P_prob : Measure Ω}
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U)
    [Kernel.IsIrreducible Measure.count (finAgentExploreKernel N T γ)]
    {πVec : Measure (Fin N → X)} [IsProbabilityMeasure πVec]
    (hπVec : (finAgentExploreKernel N T γ).Invariant πVec)
    {i : Fin N} {x : X} {u : U} (x' : X) {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ (a : X) (b : U) (μ : PMF X), isEmpiricalPMF N μ → ε ≤ (T a b μ x').toReal)
    (hγ_pos : 0 < (γ i x u).toReal)
    {Φ : X → U → PMF X → Fin d → ℝ} (hΦ_meas : Measurable (Φ x u))
    (hΦ_bdd : ∀ μ k, |Φ x u μ k| ≤ 1)
    (hlam : 0 < minGramEigenvalue (trainedMeasureFin mPMF πVec i x) hd (Φ x u))
    {c : X → U → PMF X → ℝ} {M_c : ℝ} (hc_meas : Measurable (c x u))
    (hc_bdd : ∀ μ, |c x u μ| ≤ M_c)
    (hT_meas : ∀ j : X, Measurable (fun μ ↦ (T x u μ j).toReal))
    {μ₀ : Measure ((Fin N → X) × (Fin N → U) × (Fin N → X))} [IsProbabilityMeasure μ₀]
    {Z_proc : ℕ → Ω → (Fin N → X) × (Fin N → U) × (Fin N → X)}
    (hZ_meas : ∀ t, Measurable (Z_proc t))
    (hZ_law : HasLaw (fun ω t ↦ Z_proc t ω)
      (markovChainLaw μ₀ (finStateActionFullKernel N T γ)) P_prob)
    {β : ℕ → ℝ} (hβ_nn : ∀ k, 0 ≤ β k) (hβ_nsum : ¬ Summable β)
    (hβ_sq : Summable (fun k ↦ β k ^ 2)) (hβ_bv : Summable (fun k ↦ |β (k + 1) - β k|))
    (θ₀ : X → U → EuclideanSpace ℝ (Fin d))
    (Q₀ : X → U → X → EuclideanSpace ℝ (Fin d)) :
    let P_ix := trainedMeasureFin mPMF πVec i x
    let A : Set ((Fin N → X) × (Fin N → U) × (Fin N → X)) := {z | z.1 i = x ∧ z.2.1 i = u}
    let α : ℕ → X → U → Ω → ℝ := fun t x' u' ω ↦
      visitStepSize Z_proc {z | z.1 i = x' ∧ z.2.1 i = u'} β t ω
    (∃! θStar : EuclideanSpace ℝ (Fin d),
      IsL2Minimizer P_ix (Φ x u) (c x u) θStar.ofLp ∧
        ∀ᵐ ω ∂P_prob,
          (∀ t, 0 ≤ α t x u ω) ∧ (∀ t, Z_proc t ω ∉ A → α t x u ω = 0) ∧
          ¬ Summable (fun t ↦ α t x u ω) ∧ Summable (fun t ↦ α t x u ω ^ 2) ∧
          Tendsto (fun t ↦ finIndLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').1)
            (fun m ω' ↦ (Z_proc m ω').2.1) θ₀ i x u t ω)
            atTop (𝓝 θStar)) ∧
    (∀ j : X, ∃! qStar : EuclideanSpace ℝ (Fin d),
      IsL2Minimizer P_ix (Φ x u) (fun μ ↦ (T x u μ j).toReal) qStar.ofLp ∧
        ∀ᵐ ω ∂P_prob,
          Tendsto (fun t ↦ finIndLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').1) Q₀ i x u j t ω)
            atTop (𝓝 qStar)) := by
  have hx_pos : 0 < πVec.real {xVec | xVec i = x} := by
    have hsing := hπVec.apply_singleton_pos_of_isIrreducible (fun _ : Fin N ↦ x)
    have hle : πVec {fun _ : Fin N ↦ x} ≤ πVec {xVec | xVec i = x} :=
      measure_mono (Set.singleton_subset_iff.mpr rfl)
    rw [Measure.real]
    exact ENNReal.toReal_pos (lt_of_lt_of_le hsing hle).ne' (measure_ne_top πVec _)
  obtain ⟨L, δ_hit, K_erg, ρ, hL, hδ_hit, hρ0, hρ1, hA_lb, _, _, _, _, herg⟩ :=
    finStateActionFullReturnKernel_ergodic N T γ hπVec x' hε hlb hγ_pos
  exact corollary_sgd_fin_posDef hd T γ hπVec hx_pos hγ_pos hΦ_meas hΦ_bdd hlam hc_meas hc_bdd
    hT_meas hZ_meas hZ_law hL hδ_hit hρ0 hρ1 hA_lb herg hβ_nn hβ_nsum hβ_sq hβ_bv θ₀ Q₀

end FinOnlineUpdatesAndCorollary22

section FinTwoAgentWitnesses

@[instance_reducible]
private def pmfFin2MeasurableSpace : MeasurableSpace (PMF (Fin 2)) :=
  MeasurableSpace.comap (fun μ : PMF (Fin 2) ↦ fun j : Fin 2 ↦ (μ j).toReal) inferInstance

section LocalPMFFin2Witnesses

attribute [local instance] pmfFin2MeasurableSpace

private lemma measurable_pmfFin2_coord (j : Fin 2) :
    Measurable (fun μ : PMF (Fin 2) ↦ (μ j).toReal) :=
  @Measurable.comp (PMF (Fin 2)) (Fin 2 → ℝ) ℝ pmfFin2MeasurableSpace MeasurableSpace.pi
    Real.measurableSpace (fun f ↦ f j) (fun μ j ↦ (μ j).toReal) (measurable_pi_apply j)
    (@measurable_iff_comap_le _ _ pmfFin2MeasurableSpace _ _ |>.mpr le_rfl)

private lemma bernoulli_zero_eq (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (bernoulliPMF p 0).toReal = p :=
  toReal_bernoulliPMF_zero h0 h1

private lemma bernoulli_one_eq (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (bernoulliPMF p 1).toReal = 1 - p :=
  toReal_bernoulliPMF_one h0 h1

private def witnessFinT : Fin 2 → Fin 2 → PMF (Fin 2) → PMF (Fin 2) :=
  fun _ u _ ↦ bernoulliPMF (if u = 0 then 3 / 4 else 1 / 4)

private def witnessFinGamma : Fin 2 → Fin 2 → PMF (Fin 2) :=
  fun i _ ↦ if i = 0 then bernoulliPMF (4 / 5) else bernoulliPMF (1 / 5)

private def witnessFinStepPMF : PMF (Fin 2 → Fin 2) :=
  prodPMF (fun i : Fin 2 ↦ if i = 0 then bernoulliPMF (13 / 20) else bernoulliPMF (7 / 20))

private lemma finAgentExploreStep_witness_eq (xVec : Fin 2 → Fin 2) :
    finAgentExploreStep 2 witnessFinT witnessFinGamma xVec = witnessFinStepPMF := by
  ext yVec
  refine (ENNReal.toReal_eq_toReal_iff' ((finAgentExploreStep _ _ _ _).apply_ne_top _)
    (witnessFinStepPMF.apply_ne_top _)).mp ?_
  rw [toReal_finAgentExploreStep_apply, witnessFinStepPMF, toReal_prodPMF_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  have hg0 : ∀ x, witnessFinGamma 0 x = bernoulliPMF (4 / 5) := fun _ ↦ rfl
  have hg1 : ∀ x, witnessFinGamma 1 x = bernoulliPMF (1 / 5) := fun _ ↦ rfl
  have ht0 : ∀ x μ, witnessFinT x 0 μ = bernoulliPMF (3 / 4) := fun _ _ ↦ rfl
  have ht1 : ∀ x μ, witnessFinT x 1 μ = bernoulliPMF (1 / 4) := fun _ _ ↦ rfl
  generalize yVec i = yi
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨yi, rfl⟩ with rfl | rfl
  · change ((witnessFinGamma 0 (xVec 0) 0).toReal *
        (witnessFinT (xVec 0) 0 (empiricalPMF xVec) 0).toReal +
      (witnessFinGamma 0 (xVec 0) 1).toReal *
        (witnessFinT (xVec 0) 1 (empiricalPMF xVec) 0).toReal) =
      (bernoulliPMF (13 / 20) 0).toReal
    rw [hg0, ht0, ht1]
    repeat first
      | rw [bernoulli_zero_eq _ (by norm_num) (by norm_num)]
      | rw [bernoulli_one_eq _ (by norm_num) (by norm_num)]
    norm_num
  · change ((witnessFinGamma 0 (xVec 0) 0).toReal *
        (witnessFinT (xVec 0) 0 (empiricalPMF xVec) 1).toReal +
      (witnessFinGamma 0 (xVec 0) 1).toReal *
        (witnessFinT (xVec 0) 1 (empiricalPMF xVec) 1).toReal) =
      (bernoulliPMF (13 / 20) 1).toReal
    rw [hg0, ht0, ht1]
    repeat first
      | rw [bernoulli_zero_eq _ (by norm_num) (by norm_num)]
      | rw [bernoulli_one_eq _ (by norm_num) (by norm_num)]
    norm_num
  · change ((witnessFinGamma 1 (xVec 1) 0).toReal *
        (witnessFinT (xVec 1) 0 (empiricalPMF xVec) 0).toReal +
      (witnessFinGamma 1 (xVec 1) 1).toReal *
        (witnessFinT (xVec 1) 1 (empiricalPMF xVec) 0).toReal) =
      (bernoulliPMF (7 / 20) 0).toReal
    rw [hg1, ht0, ht1]
    repeat first
      | rw [bernoulli_zero_eq _ (by norm_num) (by norm_num)]
      | rw [bernoulli_one_eq _ (by norm_num) (by norm_num)]
    norm_num
  · change ((witnessFinGamma 1 (xVec 1) 0).toReal *
        (witnessFinT (xVec 1) 0 (empiricalPMF xVec) 1).toReal +
      (witnessFinGamma 1 (xVec 1) 1).toReal *
        (witnessFinT (xVec 1) 1 (empiricalPMF xVec) 1).toReal) =
      (bernoulliPMF (7 / 20) 1).toReal
    rw [hg1, ht0, ht1]
    repeat first
      | rw [bernoulli_zero_eq _ (by norm_num) (by norm_num)]
      | rw [bernoulli_one_eq _ (by norm_num) (by norm_num)]
    norm_num

private lemma invariant_witnessFinStepPMF :
    (finAgentExploreKernel 2 witnessFinT witnessFinGamma).Invariant
      witnessFinStepPMF.toMeasure := by
  rw [Kernel.Invariant]
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
  have hconst : ∀ xVec : Fin 2 → Fin 2,
      finAgentExploreKernel 2 witnessFinT witnessFinGamma xVec B =
        witnessFinStepPMF.toMeasure B := fun xVec ↦ by
    rw [finAgentExploreKernel_apply, finAgentExploreStep_witness_eq]
  simp_rw [hconst]
  rw [lintegral_const, measure_univ, mul_one]

private lemma witness_agent_dep_aux :
    let πVec := witnessFinStepPMF.toMeasure
    IsProbabilityMeasure πVec ∧
      (finAgentExploreKernel 2 witnessFinT witnessFinGamma).Invariant πVec ∧
      (∀ i x u, 0 < (witnessFinGamma i x u).toReal) ∧
      0 < πVec.real {xVec | xVec 0 = 0} ∧
      0 < πVec.real {xVec | xVec 1 = 0} ∧
      trainedMeasureFin pmfFin2MeasurableSpace πVec 0 0 ≠
        trainedMeasureFin pmfFin2MeasurableSpace πVec 1 0 := by
  intro πVec
  have hprob : IsProbabilityMeasure πVec := inferInstance
  have hγ_pos : ∀ i x u, 0 < (witnessFinGamma i x u).toReal := fun i x u ↦ by
    have hg0 : witnessFinGamma 0 x = bernoulliPMF (4 / 5) := rfl
    have hg1 : witnessFinGamma 1 x = bernoulliPMF (1 / 5) := rfl
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl
    · rw [hg0, bernoulli_zero_eq _ (by norm_num) (by norm_num)]; norm_num
    · rw [hg0, bernoulli_one_eq _ (by norm_num) (by norm_num)]; norm_num
    · rw [hg1, bernoulli_zero_eq _ (by norm_num) (by norm_num)]; norm_num
    · rw [hg1, bernoulli_one_eq _ (by norm_num) (by norm_num)]; norm_num
  have hπ0 : πVec.real {xVec | xVec 0 = 0} = 13 / 20 := by
    dsimp only [πVec, witnessFinStepPMF]
    rw [Measure.real, prodPMF_toMeasure_coord_eq]
    simp only [↓reduceIte]
    exact bernoulli_zero_eq _ (by norm_num) (by norm_num)
  have hπ1 : πVec.real {xVec | xVec 1 = 0} = 7 / 20 := by
    dsimp only [πVec, witnessFinStepPMF]
    rw [Measure.real, prodPMF_toMeasure_coord_eq]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    exact bernoulli_zero_eq _ (by norm_num) (by norm_num)
  refine ⟨hprob, invariant_witnessFinStepPMF, hγ_pos, by linarith, by linarith, fun heq ↦ ?_⟩
  let S₀ : Set (PMF (Fin 2)) := {μ | (μ 0).toReal = 1}
  have hS₀_meas : MeasurableSet S₀ :=
    (measurableSet_singleton (1 : ℝ)).preimage (measurable_pmfFin2_coord 0)
  have hemp_S₀ : ∀ xVec : Fin 2 → Fin 2, empiricalPMF xVec ∈ S₀ ↔ xVec = fun _ ↦ 0 := by
    intro xVec
    dsimp only [S₀]
    rw [Set.mem_ofPred_eq, toReal_empiricalPMF_apply, Finset.card_filter, Fin.sum_univ_two,
      funext_iff, Fin.forall_fin_two]
    rcases Fin.exists_fin_two.mp ⟨xVec 0, rfl⟩ with h0 | h0 <;>
      rcases Fin.exists_fin_two.mp ⟨xVec 1, rfl⟩ with h1 | h1 <;>
      simp [h0, h1]
  have hinter0 : ({xVec : Fin 2 → Fin 2 | empiricalPMF xVec ∈ S₀} ∩ {xVec | xVec 0 = 0}) =
      {fun _ ↦ 0} := by
    ext xVec
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hemp_S₀, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, congrFun h 0⟩⟩
  have hinter1 : ({xVec : Fin 2 → Fin 2 | empiricalPMF xVec ∈ S₀} ∩ {xVec | xVec 1 = 0}) =
      {fun _ ↦ 0} := by
    ext xVec
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hemp_S₀, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, congrFun h 1⟩⟩
  have h00 : πVec.real {fun _ : Fin 2 ↦ (0 : Fin 2)} = (13 / 20) * (7 / 20) := by
    dsimp only [πVec, witnessFinStepPMF]
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      toReal_prodPMF_apply, Fin.prod_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [bernoulli_zero_eq _ (by norm_num) (by norm_num),
      bernoulli_zero_eq _ (by norm_num) (by norm_num)]
  have hm0 := trainedMeasureFin_real_apply (πVec := πVec) (i := 0) (x := 0) hS₀_meas
  have hm1 := trainedMeasureFin_real_apply (πVec := πVec) (i := 1) (x := 0) hS₀_meas
  rw [hinter0, h00, hπ0] at hm0
  rw [hinter1, h00, hπ1, ← heq, hm0] at hm1
  norm_num at hm1

private lemma witness_corollary_sgd_fin_aux :
    let πVec := witnessFinStepPMF.toMeasure
    let Z_proc : ℕ → (ℕ → (Fin 2 → Fin 2) × (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) →
        (Fin 2 → Fin 2) × (Fin 2 → Fin 2) × (Fin 2 → Fin 2) := fun t ω ↦ ω t
    let P_prob := markovChainLaw (jointFinFullMeasure πVec witnessFinT witnessFinGamma)
      (finStateActionFullKernel 2 witnessFinT witnessFinGamma)
    let P_0 := trainedMeasureFin pmfFin2MeasurableSpace πVec 0 0
    let Φ : Fin 2 → Fin 2 → PMF (Fin 2) → Fin 2 → ℝ :=
      fun _ _ μ k ↦ if k = 0 then 1 else (μ 0).toReal
    let c : Fin 2 → Fin 2 → PMF (Fin 2) → ℝ := fun _ _ μ ↦ (1 / 2 : ℝ) * (μ 0).toReal
    let β : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let A : Set ((Fin 2 → Fin 2) × (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) :=
      {z | z.1 0 = 0 ∧ z.2.1 0 = 0}
    let α : ℕ → Fin 2 → Fin 2 →
        (ℕ → (Fin 2 → Fin 2) × (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) → ℝ :=
      fun t x' u' ω ↦ visitStepSize Z_proc {z | z.1 0 = x' ∧ z.2.1 0 = u'} β t ω
    IsProbabilityMeasure πVec ∧
      (finAgentExploreKernel 2 witnessFinT witnessFinGamma).Invariant πVec ∧
      0 < πVec.real {xVec | xVec 0 = 0} ∧
      0 < minGramEigenvalue P_0 (by decide : 0 < 2) (Φ 0 0) ∧
      (∃! θStar : EuclideanSpace ℝ (Fin 2),
        IsL2Minimizer P_0 (Φ 0 0) (c 0 0) θStar.ofLp ∧
          ∀ᵐ ω ∂P_prob,
            (∀ t, 0 ≤ α t 0 0 ω) ∧ (∀ t, Z_proc t ω ∉ A → α t 0 0 ω = 0) ∧
            ¬ Summable (fun t ↦ α t 0 0 ω) ∧ Summable (fun t ↦ α t 0 0 ω ^ 2) ∧
            Tendsto (fun t ↦ finIndLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').1)
              (fun m ω' ↦ (Z_proc m ω').2.1) (fun _ _ ↦ 0) 0 0 0 t ω)
              atTop (𝓝 θStar)) ∧
      (∀ j : Fin 2, ∃! qStar : EuclideanSpace ℝ (Fin 2),
        IsL2Minimizer P_0 (Φ 0 0) (fun μ ↦ (witnessFinT 0 0 μ j).toReal) qStar.ofLp ∧
          ∀ᵐ ω ∂P_prob,
            Tendsto (fun t ↦ finIndLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').1)
              (fun _ _ _ ↦ 0) 0 0 0 j t ω)
              atTop (𝓝 qStar)) := by
  intro πVec Z_proc P_prob P_0 Φ c β A α
  obtain ⟨hprob_π, hinv_π, hγ_pos, hπ0_pos, _, _⟩ := witness_agent_dep_aux
  have hπ0 : πVec.real {xVec | xVec 0 = 0} = 13 / 20 := by
    dsimp only [πVec, witnessFinStepPMF]
    rw [Measure.real, prodPMF_toMeasure_coord_eq]
    simp only [↓reduceIte]
    exact bernoulli_zero_eq _ (by norm_num) (by norm_num)
  have : IsProbabilityMeasure P_0 := isProbabilityMeasure_trainedMeasureFin hπ0_pos
  have hT_meas : ∀ j : Fin 2, Measurable (fun μ ↦ (witnessFinT 0 0 μ j).toReal) :=
    fun j ↦ by dsimp only [witnessFinT]; exact measurable_const
  have hΦ_meas : Measurable (Φ 0 0) :=
    measurable_pi_iff.mpr fun k ↦ by
      fin_cases k <;> simp [Φ, measurable_const, measurable_pmfFin2_coord 0]
  have hΦ_bdd : ∀ μ k, |Φ 0 0 μ k| ≤ 1 := fun μ k ↦ by
    fin_cases k
    · simp [Φ]
    · change |(μ 0).toReal| ≤ 1
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one 0)
  have hc_meas : Measurable (c 0 0) := measurable_const.mul (measurable_pmfFin2_coord 0)
  have hc_bdd : ∀ μ, |c 0 0 μ| ≤ 1 := fun μ ↦ by
    dsimp only [c]
    rw [abs_of_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)]
    have h1 : (μ 0).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one 0)
    linarith
  have hlam : 0 < minGramEigenvalue P_0 (by decide : 0 < 2) (Φ 0 0) := by
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 80) ?_
    refine le_minGramEigenvalue_of_forall (by decide : 0 < 2) fun v ↦ ?_
    rw [dotProduct_mulVec_gramMatrix (integrable_feature_mul hΦ_meas hΦ_bdd) v]
    have hm_sq : Measurable (fun μ ↦ (∑ k : Fin 2, Φ 0 0 μ k * v k) ^ 2) :=
      (Finset.measurable_sum _ fun k _ ↦
        ((measurable_pi_apply k).comp hΦ_meas).mul measurable_const).pow_const 2
    dsimp only [P_0]
    rw [integral_trainedMeasureFin hm_sq, hπ0, integral_fintype Integrable.of_finite]
    have hsing : ∀ xVec : Fin 2 → Fin 2,
        (πVec.restrict {y | y 0 = 0}).real {xVec} =
          if xVec 0 = 0 then (witnessFinStepPMF xVec).toReal else 0 := fun xVec ↦ by
      rw [Measure.real, Measure.restrict_apply (measurableSet_singleton xVec)]
      split_ifs with hx0
      · have hsub : ({xVec} : Set (Fin 2 → Fin 2)) ∩ {y | y 0 = 0} = {xVec} := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm ▸ hx0⟩⟩
        rw [hsub]
        exact congrArg ENNReal.toReal
          (witnessFinStepPMF.toMeasure_apply_singleton xVec (measurableSet_singleton xVec))
      · have hsub : ({xVec} : Set (Fin 2 → Fin 2)) ∩ {y | y 0 = 0} = ∅ := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨rfl, h⟩; exact hx0 h
        simp [hsub]
    simp_rw [hsing, smul_eq_mul]
    rw [← (piFinTwoEquiv fun _ ↦ Fin 2).symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two, piFinTwoEquiv_symm_apply]
    have hp00 : (witnessFinStepPMF (Fin.cons 0 (Fin.cons 0 finZeroElim))).toReal =
        (13 / 20) * (7 / 20) := by
      rw [witnessFinStepPMF, toReal_prodPMF_apply, Fin.prod_univ_two]
      simp only [Fin.isValue, ↓reduceIte, Fin.cons_zero, one_ne_zero, Fin.cons_one]
      rw [bernoulli_zero_eq _ (by norm_num) (by norm_num),
        bernoulli_zero_eq _ (by norm_num) (by norm_num)]
    have hp01 : (witnessFinStepPMF (Fin.cons 0 (Fin.cons 1 finZeroElim))).toReal =
        (13 / 20) * (13 / 20) := by
      rw [witnessFinStepPMF, toReal_prodPMF_apply, Fin.prod_univ_two]
      simp only [Fin.isValue, ↓reduceIte, Fin.cons_zero, one_ne_zero, Fin.cons_one]
      rw [bernoulli_zero_eq _ (by norm_num) (by norm_num),
        bernoulli_one_eq _ (by norm_num) (by norm_num)]
      norm_num
    have hemp00 : (empiricalPMF (Fin.cons (0 : Fin 2) (Fin.cons 0 finZeroElim)) 0).toReal = 1 := by
      rw [toReal_empiricalPMF_apply, Finset.card_filter, Fin.sum_univ_two]
      simp
    have hemp01 :
        (empiricalPMF (Fin.cons (0 : Fin 2) (Fin.cons 1 finZeroElim)) 0).toReal = 1 / 2 := by
      rw [toReal_empiricalPMF_apply, Finset.card_filter, Fin.sum_univ_two]
      simp
    simp only [Fin.cons_zero, ↓reduceIte, one_ne_zero, zero_mul, add_zero,
      hp00, hp01, Φ, Fin.isValue, one_mul, hemp00, hemp01]
    nlinarith [sq_nonneg (7 * v 0 + 5 * v 1), sq_nonneg (5 * v 0 + 3 * v 1),
      sq_nonneg (2 * v 0 + 2 * v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
  have hirr : Kernel.IsIrreducible Measure.count
      (finAgentExploreKernel 2 witnessFinT witnessFinGamma) := by
    refine Kernel.isIrreducible_count_iff_forall_reaches.mpr fun xVec yVec ↦ ?_
    refine Kernel.reaches_of_pos ?_
    rw [finAgentExploreKernel_apply_singleton, finAgentExploreStep_witness_eq,
      witnessFinStepPMF, prodPMF_apply, Fin.prod_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    have hp0 : 0 < bernoulliPMF (13 / 20 : ℝ) (yVec 0) := by
      rw [← ENNReal.ofReal_toReal ((bernoulliPMF _).apply_ne_top _), ENNReal.ofReal_pos]
      rcases Fin.exists_fin_two.mp ⟨yVec 0, rfl⟩ with h0 | h0 <;> rw [h0]
      · rw [bernoulli_zero_eq _ (by norm_num) (by norm_num)]; norm_num
      · rw [bernoulli_one_eq _ (by norm_num) (by norm_num)]; norm_num
    have hp1 : 0 < bernoulliPMF (7 / 20 : ℝ) (yVec 1) := by
      rw [← ENNReal.ofReal_toReal ((bernoulliPMF _).apply_ne_top _), ENNReal.ofReal_pos]
      rcases Fin.exists_fin_two.mp ⟨yVec 1, rfl⟩ with h1 | h1 <;> rw [h1]
      · rw [bernoulli_zero_eq _ (by norm_num) (by norm_num)]; norm_num
      · rw [bernoulli_one_eq _ (by norm_num) (by norm_num)]; norm_num
    exact ENNReal.mul_pos hp0.ne' hp1.ne'
  have hlb : ∀ (a b : Fin 2) (μ : PMF (Fin 2)), isEmpiricalPMF 2 μ →
      (1 / 4 : ℝ) ≤ (witnessFinT a b μ 0).toReal := fun _ b _ _ ↦ by
    dsimp only [witnessFinT]
    split_ifs
    · rw [bernoulli_zero_eq _ (by norm_num) (by norm_num)]; norm_num
    · rw [bernoulli_zero_eq _ (by norm_num) (by norm_num)]
  have hRM := isRobbinsMonroStepSize_one_div_succ
  have hβ_anti : Antitone β := by
    have heq : β = polyStepSize 1 1 1 := by ext k; simp [β, polyStepSize_apply]
    rw [heq]
    exact polyStepSize_antitone zero_le_one zero_lt_one zero_le_one
  have hβ_bv : Summable (fun k ↦ |β (k + 1) - β k|) :=
    summable_abs_sub_succ_of_antitone hRM.nonneg hβ_anti
  obtain ⟨hθ_res, hQ_res⟩ :=
    corollary_sgd_fin_posDef_of_bottleneck (by decide : 0 < 2) (P_prob := P_prob)
      witnessFinT witnessFinGamma hinv_π 0 (by norm_num) hlb (hγ_pos 0 0 0)
      hΦ_meas hΦ_bdd hlam hc_meas hc_bdd hT_meas
      (μ₀ := jointFinFullMeasure πVec witnessFinT witnessFinGamma)
      (fun k ↦ measurable_pi_apply k) HasLaw.id
      hRM.nonneg hRM.not_summable hRM.summable_sq hβ_bv (fun _ _ ↦ 0) (fun _ _ _ ↦ 0)
  exact ⟨hprob_π, hinv_π, hπ0_pos, hlam, hθ_res, hQ_res⟩

end LocalPMFFin2Witnesses

/-- Concrete `N = 2, X = Fin 2, U = Fin 2` witness demonstrating that the trained empirical
distribution `trainedMeasureFin mPMF πVec i x` genuinely depends on agent identity `i`
(`P^0_0 ≠ P^1_0`) when agents follow distinct positive exploration policies
(Section 2.3, TeX L985). -/
theorem trainedMeasureFin_agent_dep_witness :
    ∃ (mPMF : MeasurableSpace (PMF (Fin 2)))
      (T : Fin 2 → Fin 2 → PMF (Fin 2) → PMF (Fin 2))
      (γ : Fin 2 → Fin 2 → PMF (Fin 2))
      (πVec : Measure (Fin 2 → Fin 2)),
      IsProbabilityMeasure πVec ∧
      (finAgentExploreKernel 2 T γ).Invariant πVec ∧
      (∀ i x u, 0 < (γ i x u).toReal) ∧
      0 < πVec.real {xVec | xVec 0 = 0} ∧
      0 < πVec.real {xVec | xVec 1 = 0} ∧
      trainedMeasureFin mPMF πVec 0 0 ≠ trainedMeasureFin mPMF πVec 1 0 :=
  ⟨pmfFin2MeasurableSpace, witnessFinT, witnessFinGamma, witnessFinStepPMF.toMeasure,
    witness_agent_dep_aux⟩

/-- Concrete `N = 2, X = Fin 2, U = Fin 2, d = 2` joint non-vacuity witness for Corollary 2.2 on
the canonical path law of `finStateActionFullKernel`: exhibits a stationary `2`-agent exploration
measure `πVec`, strictly positive minimum Gram eigenvalue
`0 < minGramEigenvalue (trainedMeasureFin mPMF πVec 0 0)`, and unique global `L^2(P^0_0)` minimizers
to which the genuine online iterates `finIndLearnThetaIter` and `finIndLearnQIter` converge almost
surely. -/
theorem witness_corollary_sgd_fin_fin_two :
    ∃ (mPMF : MeasurableSpace (PMF (Fin 2)))
      (T : Fin 2 → Fin 2 → PMF (Fin 2) → PMF (Fin 2))
      (γ : Fin 2 → Fin 2 → PMF (Fin 2))
      (πVec : Measure (Fin 2 → Fin 2))
      (_ : IsProbabilityMeasure πVec)
      (Φ : Fin 2 → Fin 2 → PMF (Fin 2) → Fin 2 → ℝ)
      (c : Fin 2 → Fin 2 → PMF (Fin 2) → ℝ)
      (β : ℕ → ℝ),
      let _ := mPMF
      let Z_proc : ℕ → (ℕ → (Fin 2 → Fin 2) × (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) →
          (Fin 2 → Fin 2) × (Fin 2 → Fin 2) × (Fin 2 → Fin 2) := fun t ω ↦ ω t
      let P_prob := markovChainLaw (jointFinFullMeasure πVec T γ) (finStateActionFullKernel 2 T γ)
      let P_0 := trainedMeasureFin mPMF πVec 0 0
      let A : Set ((Fin 2 → Fin 2) × (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) :=
        {z | z.1 0 = 0 ∧ z.2.1 0 = 0}
      let α : ℕ → Fin 2 → Fin 2 →
          (ℕ → (Fin 2 → Fin 2) × (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) → ℝ :=
        fun t x' u' ω ↦ visitStepSize Z_proc {z | z.1 0 = x' ∧ z.2.1 0 = u'} β t ω
      (finAgentExploreKernel 2 T γ).Invariant πVec ∧
      0 < πVec.real {xVec | xVec 0 = 0} ∧
      0 < minGramEigenvalue P_0 (by decide : 0 < 2) (Φ 0 0) ∧
      (∃! θStar : EuclideanSpace ℝ (Fin 2),
        IsL2Minimizer P_0 (Φ 0 0) (c 0 0) θStar.ofLp ∧
          ∀ᵐ ω ∂P_prob,
            (∀ t, 0 ≤ α t 0 0 ω) ∧ (∀ t, Z_proc t ω ∉ A → α t 0 0 ω = 0) ∧
            ¬ Summable (fun t ↦ α t 0 0 ω) ∧ Summable (fun t ↦ α t 0 0 ω ^ 2) ∧
            Tendsto (fun t ↦ finIndLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').1)
              (fun m ω' ↦ (Z_proc m ω').2.1) (fun _ _ ↦ 0) 0 0 0 t ω)
              atTop (𝓝 θStar)) ∧
      (∀ j : Fin 2, ∃! qStar : EuclideanSpace ℝ (Fin 2),
        IsL2Minimizer P_0 (Φ 0 0) (fun μ ↦ (T 0 0 μ j).toReal) qStar.ofLp ∧
          ∀ᵐ ω ∂P_prob,
            Tendsto (fun t ↦ finIndLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').1)
              (fun _ _ _ ↦ 0) 0 0 0 j t ω)
              atTop (𝓝 qStar)) := by
  let _ : MeasurableSpace (PMF (Fin 2)) := pmfFin2MeasurableSpace
  obtain ⟨hprob_π, hinv_π, hπ0_pos, hlam, hθ_res, hQ_res⟩ := witness_corollary_sgd_fin_aux
  exact ⟨pmfFin2MeasurableSpace, witnessFinT, witnessFinGamma, witnessFinStepPMF.toMeasure,
    hprob_π, fun _ _ μ k ↦ if k = 0 then 1 else (μ 0).toReal,
    fun _ _ μ ↦ (1 / 2 : ℝ) * (μ 0).toReal, fun k ↦ 1 / ((k : ℝ) + 1),
    hinv_π, hπ0_pos, hlam, hθ_res, hQ_res⟩

end FinTwoAgentWitnesses

end

end Papers.arxiv_2408_00991

end
