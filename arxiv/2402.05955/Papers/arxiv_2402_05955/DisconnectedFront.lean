module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Anh Tuan, Nguyen Viet Dung, Tran Ngoc
   Thang, "A Hyper-Transformer model for Controllable Pareto Front Learning with Split
   Feasibility Constraints", arXiv:2402.05955 (v1), https://arxiv.org/abs/2402.05955. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Hypervolume
public import Papers.arxiv_2402_05955.Basic
public import Papers.arxiv_2402_05955.Benchmarks
public import Papers.arxiv_2402_05955.ControllableLearning
public import Papers.arxiv_2402_05955.HyperNetworks
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Disconnected Pareto Fronts, Evaluation Metrics, and Multi-Task Learning

Formalization of Sections 5.1–5.2 (`\label{Joint-PHN-VOP}`, Algorithm 2
`\label{alg:hypertrans2}`, Fig. `\ref{fig:w_join_input}`), Section 6.1 (evaluation metrics `MED`,
`HV`, `HVD`), and Appendix B.1 (Multi-Task Learning CPFL formulation) of Tran Anh Tuan, Nguyen
Viet Dung, and Tran Ngoc Thang, *"A Hyper-Transformer model for Controllable Pareto Front Learning
with Split Feasibility Constraints"* (`arXiv:2402.05955v1`), proved under standard Lean axioms.

## Main declarations

- **Section 5.1 (Joint-Input)**: `concatPrefBounds`, `JointHyperTrans`, `jointPrefMeasure`
  (`isProbabilityMeasure_jointPrefMeasure` and a.e. support lemmas), `IsJointLpFeasible`,
  `jointLpObjective`, `IsJointLpOptimal`, `isJointLpOptimal_of_ae_isMinOn`,
  `jointLp_weakPareto_of_ae_isMinOn`.
- **Section 5.2 (MoE & Algorithm 2)**: `moeEval`, `IsProbabilityGate`, `oneHotGate`,
  `moeEval_oneHotGate`, `softmaxGate`, `ExpertHyperTrans` (`.eval`, `.evalOneHot`, continuity and
  `ContDiff`), `IsExpertLpFeasible`, `expertLpObjective`, `IsExpertLpOptimal`,
  `isExpertLpOptimal_of_ae_isMinOn`, `expertLp_weakPareto_of_ae_isMinOn`, `alg2BranchEval`,
  `alg2Step`, `alg2InnerLoop`, `alg2OuterLoop`, and stationarity fixed-point theorems.
- **Section 6.1 (Metrics)**: `meanEuclidDist`, `hvMetric` (`hvMetric_eq_filter_le`,
  `hvMetric_eq_filter_stronglyDominates`), `hvdMetric` (`hvdMetric_nonneg_of_dominated`,
  `exists_hvdMetric_neg`).
- **Appendix B.1 (MTL CPFL)**: `mtlEmpLoss`, `IsMtlParetoOptimal`, `IsMtlCpflFeasible`,
  `mtlCpflObjective`, `IsMtlCpflOptimal`, `empiricalDatasetMeasure`, weak-Pareto lifting theorems.
- **Joint `ZDT3` witness**: `exists_disconnected_hyperTrans_joint_witness`.

## Source correspondence & notes

1. Line 651 writes `g : \mathcal{X} \to \mathbb{R}^n` and `\sum_i^n e_i(x) g(x)_i` for `k`
   experts; `moeEval` and `IsProbabilityGate` use `Fin k`. Lines 659 and 661 drop `h` in
   `_{\text{trans-expert}}`; `ExpertHyperTrans.evalOneHot` restores `h`.
2. Line 715 writes `m \prec \rho`; `hvMetric_eq_filter_le` and
   `hvMetric_eq_filter_stronglyDominates` show filtering to `y ≤ ref` or `∀ i, y i < ref i`
   preserves `hvMetric`.
3. Table 2 reports negative `HVD` (`-0.00472`, `-0.00466` on `ZDT3*`); `exists_hvdMetric_neg`
   shows negative `HVD` arises when `fHat` is not dominated by `fStar`.
-/

public section

namespace Papers.arxiv_2402_05955

open Filter Topology MeasureTheory

/-! ### 1. Section 5.1: Joint-Input Hyper-Transformer (`Joint-PHN-VOP`) -/

section JointInput

/-- Concatenate preference vector `r` and objective lower-bound vector `a` into a `(m + m)`-token
input vector (`cas-sc-template.tex:642-647`, Fig. `\ref{fig:w_join_input}`a). -/
def concatPrefBounds {m : ℕ} (r a : Fin m → ℝ) : Fin (m + m) → ℝ := Fin.append r a
/-- Function-level definitional equality for `concatPrefBounds`. -/
theorem concatPrefBounds_def {m : ℕ} :
    (concatPrefBounds : (Fin m → ℝ) → (Fin m → ℝ) → Fin (m + m) → ℝ) =
      fun r a ↦ Fin.append r a := by rfl
/-- Left-block evaluation formula `concatPrefBounds r a (Fin.castAdd m i) = r i`. -/
@[simp, grind =] theorem concatPrefBounds_apply_left {m : ℕ} (r a : Fin m → ℝ) (i : Fin m) :
    concatPrefBounds r a (Fin.castAdd m i) = r i := Fin.append_left r a i
/-- Right-block evaluation formula `concatPrefBounds r a (i.addNat m) = a i`. -/
@[simp, grind =] theorem concatPrefBounds_apply_right {m : ℕ} (r a : Fin m → ℝ) (i : Fin m) :
    concatPrefBounds r a (i.addNat m) = a i := by
  simp [concatPrefBounds, ← Fin.natAdd_eq_addNat]

private lemma concatPrefBounds_coord_eq {m : ℕ} (r a : Fin m → ℝ) (j : Fin (m + m)) :
    concatPrefBounds r a j =
      if h : j.val < m then r ⟨j.val, h⟩ else a ⟨j.val - m, by omega⟩ := by
  by_cases h : j.val < m
  · rw [show j = Fin.castAdd m ⟨j.val, h⟩ from by ext; rfl, concatPrefBounds_apply_left]; simp [h]
  · rw [show j = Fin.addNat ⟨j.val - m, by omega⟩ m from by ext; dsimp; omega,
      concatPrefBounds_apply_right]; simp

/-- Smoothness (`ContDiff ℝ ord`) of `concatPrefBounds` on `(Fin m → ℝ) × (Fin m → ℝ)`. -/
theorem contDiff_concatPrefBounds {m : ℕ} {ord : WithTop ℕ∞} :
    ContDiff ℝ ord (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ concatPrefBounds p.1 p.2) := by
  refine contDiff_pi.mpr fun j ↦ ?_
  rw [show (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ concatPrefBounds p.1 p.2 j) =
      fun p ↦ if h : j.val < m then p.1 ⟨j.val, h⟩ else p.2 ⟨j.val - m, by omega⟩ from
    funext fun p ↦ concatPrefBounds_coord_eq p.1 p.2 j]
  by_cases h : j.val < m <;> simp only [h, ↓reduceDIte]
  · exact (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) ⟨j.val, h⟩).comp contDiff_fst
  · exact (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) ⟨j.val - m, by omega⟩).comp contDiff_snd

/-- Continuity of `concatPrefBounds` on `(Fin m → ℝ) × (Fin m → ℝ)`. -/
theorem continuous_concatPrefBounds {m : ℕ} :
    Continuous (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ concatPrefBounds p.1 p.2) :=
  (contDiff_concatPrefBounds (ord := 0)).continuous

/-- Joint-Input Hyper-Transformer wrapping a `(m + m)`-token `HyperTransPipeline` taking
concatenated preference `r` and lower-bound vector `a` (Fig. `\ref{fig:w_join_input}`a). -/
@[ext] structure JointHyperTrans (m d e k l n : ℕ) where
  /-- Hyper-Trans backbone taking `m + m` tokens from `concatPrefBounds r.ofLp a`. -/
  pipeline : HyperTransPipeline (m + m) d e k l n

namespace JointHyperTrans
section Eval
variable {m d e k l n : ℕ}

/-- Evaluate a `JointHyperTrans` model on `(r, a)` with activation `act`. -/
noncomputable def eval (J : JointHyperTrans m d e k l n) (act : ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (a : Fin m → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (J.pipeline.eval act (concatPrefBounds r.ofLp a))
/-- Function-level definitional equality for `JointHyperTrans.eval`. -/
theorem eval_def (J : JointHyperTrans m d e k l n) (act : ℝ → ℝ) : J.eval act =
    fun r a ↦ WithLp.toLp 2 (J.pipeline.eval act (concatPrefBounds r.ofLp a)) := by rfl
/-- `ofLp` evaluation formula for `JointHyperTrans.eval`. -/
@[simp, grind =] theorem ofLp_eval (J : JointHyperTrans m d e k l n) (act : ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (a : Fin m → ℝ) :
    (J.eval act r a).ofLp = J.pipeline.eval act (concatPrefBounds r.ofLp a) := by rfl
/-- Coordinatewise evaluation formula for `JointHyperTrans.eval`. -/
theorem eval_apply (J : JointHyperTrans m d e k l n) (act : ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (a : Fin m → ℝ) (i : Fin n) :
    J.eval act r a i = J.pipeline.eval act (concatPrefBounds r.ofLp a) i := by rfl

/-- Joint continuity of `(r, a) ↦ J.eval act r a` whenever `act` is continuous. -/
theorem continuous_eval (J : JointHyperTrans m d e k l n) {act : ℝ → ℝ} (ha : Continuous act) :
    Continuous (fun p : EuclideanSpace ℝ (Fin m) × (Fin m → ℝ) ↦ J.eval act p.1 p.2) :=
  (PiLp.continuous_toLp 2 _).comp ((J.pipeline.continuous_eval ha).comp
    (continuous_concatPrefBounds.comp ((PiLp.continuous_ofLp 2 _).prodMap continuous_id)))

/-- Smoothness (`ContDiff ℝ ord`) of `(r, a) ↦ J.eval act r a` when `0 < m` and `act` is
`ContDiff ℝ ord`. -/
theorem contDiff_eval (J : JointHyperTrans m d e k l n) (hm : 0 < m) {act : ℝ → ℝ}
    {ord : WithTop ℕ∞} (ha : ContDiff ℝ ord act) :
    ContDiff ℝ ord (fun p : EuclideanSpace ℝ (Fin m) × (Fin m → ℝ) ↦ J.eval act p.1 p.2) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp
    ((J.pipeline.contDiff_eval ha (by omega : 0 < m + m)).comp (contDiff_concatPrefBounds.comp
      (((EuclideanSpace.equiv (Fin m) ℝ).contDiff).prodMap contDiff_id)))

/-- Smoothness (`ContDiff ℝ ord`, including `ord = ⊤`) of `JointHyperTrans.eval gelu` when
`0 < m`. -/
theorem contDiff_eval_gelu (J : JointHyperTrans m d e k l n) (hm : 0 < m) {ord : WithTop ℕ∞} :
    ContDiff ℝ ord (fun p : EuclideanSpace ℝ (Fin m) × (Fin m → ℝ) ↦ J.eval gelu p.1 p.2) :=
  J.contDiff_eval hm contDiff_gelu

end Eval
end JointHyperTrans

/-- Product sampling measure `Dir(α) × U(0, 1)^m` over `(r, a)` for `(\ref{Joint-PHN-VOP})`. -/
noncomputable def jointPrefMeasure {m : ℕ} (α : Fin m → ℝ) :
    Measure (EuclideanSpace ℝ (Fin m) × (Fin m → ℝ)) :=
  (TauCeti.Probability.dirichletMeasure α).prod
    (MeasureTheory.Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1)
/-- Definitional equality for `jointPrefMeasure`. -/
theorem jointPrefMeasure_def {m : ℕ} (α : Fin m → ℝ) :
    jointPrefMeasure α = (TauCeti.Probability.dirichletMeasure α).prod
      (MeasureTheory.Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1) := by rfl

/-- `jointPrefMeasure α` is a probability measure whenever `[NeZero m]` and `∀ i, 0 < α i`. -/
theorem isProbabilityMeasure_jointPrefMeasure {m : ℕ} [NeZero m] {α : Fin m → ℝ}
    (hα : ∀ i, 0 < α i) : IsProbabilityMeasure (jointPrefMeasure α) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure α) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hα
  rw [jointPrefMeasure_def]; infer_instance

/-- Almost surely under `jointPrefMeasure α`, `r = p.1` has positive entries summing to `1`. -/
theorem ae_pos_sum_dirichlet_jointPrefMeasure {m : ℕ} (α : Fin m → ℝ) :
    ∀ᵐ p ∂jointPrefMeasure α, (∀ i, 0 < p.1 i) ∧ ∑ i : Fin m, p.1 i = 1 := by
  rw [jointPrefMeasure_def]
  have hqmp := Measure.quasiMeasurePreserving_fst (μ := TauCeti.Probability.dirichletMeasure α)
    (ν := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1)
  exact (hqmp.ae (TauCeti.Probability.ae_pos_dirichletMeasure (a := α))).and
    (hqmp.ae (TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := α)))

/-- Almost surely under `jointPrefMeasure α`, every coordinate `p.2 i` lies in `Set.Ioc 0 1`. -/
theorem ae_mem_Ioc_uniform_jointPrefMeasure {m : ℕ} (α : Fin m → ℝ) :
    ∀ᵐ p ∂jointPrefMeasure α, ∀ i : Fin m, p.2 i ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [jointPrefMeasure_def]
  have hy : ∀ᵐ y ∂(Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1),
      ∀ i : Fin m, y i ∈ Set.Ioc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun i ↦ (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1) i).ae
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1))
  exact (Measure.quasiMeasurePreserving_snd (μ := TauCeti.Probability.dirichletMeasure α)
    (ν := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1)).ae hy

/-- Combined support characterization for `jointPrefMeasure α`. -/
theorem ae_mem_jointPrefMeasure {m : ℕ} (α : Fin m → ℝ) :
    ∀ᵐ p ∂jointPrefMeasure α, (∀ i, 0 < p.1 i) ∧ (∑ i : Fin m, p.1 i = 1) ∧
      (∀ i : Fin m, p.2 i ∈ Set.Ioc (0 : ℝ) 1) := by
  filter_upwards [ae_pos_sum_dirichlet_jointPrefMeasure α,
    ae_mem_Ioc_uniform_jointPrefMeasure α] with p ⟨hp, hs⟩ hu
  exact ⟨hp, hs, hu⟩

section JointProblem
variable {n m : ℕ}

/-- Almost-sure feasibility for `(\ref{Joint-PHN-VOP})` (`cas-sc-template.tex:644-645`). -/
def IsJointLpFeasible (α : Fin m → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (b : Fin m → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ᵐ p ∂jointPrefMeasure α, h p.1 p.2 ∈ X ∧ F (h p.1 p.2) ≤ b
/-- Definitional equality for `IsJointLpFeasible`. -/
theorem isJointLpFeasible_def (α : Fin m → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (b : Fin m → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) :
    IsJointLpFeasible α X F b h =
      (∀ᵐ p ∂jointPrefMeasure α, h p.1 p.2 ∈ X ∧ F (h p.1 p.2) ≤ b) := by rfl
/-- Logical characterization of `IsJointLpFeasible`. -/
@[simp, grind =] theorem isJointLpFeasible_iff {α : Fin m → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {b : Fin m → ℝ} {h : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)} :
    IsJointLpFeasible α X F b h ↔
      ∀ᵐ p ∂jointPrefMeasure α, h p.1 p.2 ∈ X ∧ F (h p.1 p.2) ≤ b := by rfl

/-- Pointwise feasibility on positive simplex weights and `(0, 1]^m` yields `IsJointLpFeasible`.
-/
theorem IsJointLpFeasible.of_pos_simplex_Ioc {α : Fin m → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {b : Fin m → ℝ} {h : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ r : EuclideanSpace ℝ (Fin m), (∀ i, 0 < r i) → ∑ i, r i = 1 →
      ∀ a : Fin m → ℝ, (∀ i, a i ∈ Set.Ioc (0 : ℝ) 1) → h r a ∈ X ∧ F (h r a) ≤ b) :
    IsJointLpFeasible α X F b h := by
  filter_upwards [ae_mem_jointPrefMeasure α] with p ⟨hrp, hrs, ha⟩
  exact hf p.1 hrp hrs p.2 ha

/-- Expected shifted Chebyshev objective of `(\ref{Joint-PHN-VOP})`
(`cas-sc-template.tex:643`). -/
noncomputable def jointLpObjective [NeZero m] (α : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ p, chebyshevShiftedObj p.1.ofLp p.2 F (h p.1 p.2) ∂jointPrefMeasure α
/-- Function-level definitional equality for `jointLpObjective`. -/
theorem jointLpObjective_def [NeZero m] (α : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) : jointLpObjective α F =
      fun h ↦ ∫ p, chebyshevShiftedObj p.1.ofLp p.2 F (h p.1 p.2) ∂jointPrefMeasure α := by rfl
/-- Pointwise evaluation formula for `jointLpObjective`. -/
@[simp, grind =] theorem jointLpObjective_apply [NeZero m] (α : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) :
    jointLpObjective α F h =
      ∫ p, chebyshevShiftedObj p.1.ofLp p.2 F (h p.1 p.2) ∂jointPrefMeasure α := by rfl

/-- Global optimality predicate for `(\ref{Joint-PHN-VOP})` over measurable policies `(r, a) ↦ h`.
-/
def IsJointLpOptimal [NeZero m] (α : Fin m → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (b : Fin m → ℝ)
    (hStar : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) : Prop :=
  Measurable (fun p : EuclideanSpace ℝ (Fin m) × (Fin m → ℝ) ↦ hStar p.1 p.2) ∧
    IsJointLpFeasible α X F b hStar ∧
    Integrable (fun p ↦ chebyshevShiftedObj p.1.ofLp p.2 F (hStar p.1 p.2))
      (jointPrefMeasure α) ∧
    ∀ h, Measurable (fun p : EuclideanSpace ℝ (Fin m) × (Fin m → ℝ) ↦ h p.1 p.2) →
      IsJointLpFeasible α X F b h →
      Integrable (fun p ↦ chebyshevShiftedObj p.1.ofLp p.2 F (h p.1 p.2))
        (jointPrefMeasure α) →
      jointLpObjective α F hStar ≤ jointLpObjective α F h
/-- Definitional equality for `IsJointLpOptimal`. -/
theorem isJointLpOptimal_def [NeZero m] (α : Fin m → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (b : Fin m → ℝ)
    (hStar : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) :
    IsJointLpOptimal α X F b hStar =
      (Measurable (fun p : EuclideanSpace ℝ (Fin m) × (Fin m → ℝ) ↦ hStar p.1 p.2) ∧
        IsJointLpFeasible α X F b hStar ∧
        Integrable (fun p ↦ chebyshevShiftedObj p.1.ofLp p.2 F (hStar p.1 p.2))
          (jointPrefMeasure α) ∧
        ∀ h, Measurable (fun p : EuclideanSpace ℝ (Fin m) × (Fin m → ℝ) ↦ h p.1 p.2) →
          IsJointLpFeasible α X F b h →
          Integrable (fun p ↦ chebyshevShiftedObj p.1.ofLp p.2 F (h p.1 p.2))
            (jointPrefMeasure α) →
          jointLpObjective α F hStar ≤ jointLpObjective α F h) := by rfl
/-- Logical characterization of `IsJointLpOptimal`. -/
@[simp, grind =] theorem isJointLpOptimal_iff [NeZero m] {α : Fin m → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {b : Fin m → ℝ} {hStar : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)} :
    IsJointLpOptimal α X F b hStar ↔
      Measurable (fun p : EuclideanSpace ℝ (Fin m) × (Fin m → ℝ) ↦ hStar p.1 p.2) ∧
        IsJointLpFeasible α X F b hStar ∧
        Integrable (fun p ↦ chebyshevShiftedObj p.1.ofLp p.2 F (hStar p.1 p.2))
          (jointPrefMeasure α) ∧
        ∀ h, Measurable (fun p : EuclideanSpace ℝ (Fin m) × (Fin m → ℝ) ↦ h p.1 p.2) →
          IsJointLpFeasible α X F b h →
          Integrable (fun p ↦ chebyshevShiftedObj p.1.ofLp p.2 F (h p.1 p.2))
            (jointPrefMeasure α) →
          jointLpObjective α F hStar ≤ jointLpObjective α F h := by rfl

/-- Lifting a.e. pointwise shifted-Chebyshev minimizers under `jointPrefMeasure α` to
`IsJointLpOptimal`. -/
theorem isJointLpOptimal_of_ae_isMinOn [NeZero m] {α : Fin m → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {b : Fin m → ℝ} {hStar : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hm : Measurable (fun p : EuclideanSpace ℝ (Fin m) × (Fin m → ℝ) ↦ hStar p.1 p.2))
    (hf : IsJointLpFeasible α X F b hStar)
    (hi : Integrable (fun p ↦ chebyshevShiftedObj p.1.ofLp p.2 F (hStar p.1 p.2))
      (jointPrefMeasure α))
    (hmin : ∀ᵐ p ∂jointPrefMeasure α,
      IsMinOn (chebyshevShiftedObj p.1.ofLp p.2 F) {x ∈ X | F x ≤ b} (hStar p.1 p.2)) :
    IsJointLpOptimal α X F b hStar := by
  refine ⟨hm, hf, hi, fun h _ hf_h hi_h ↦ ?_⟩
  rw [jointLpObjective_apply, jointLpObjective_apply]
  refine integral_mono_ae hi hi_h ?_
  filter_upwards [hmin, hf_h] with p hp_min hp_feas; exact hp_min hp_feas

/-- Almost-sure weak Pareto efficiency and Pareto-front recovery for a.e. shifted-Chebyshev
minimizers under `jointPrefMeasure α`. -/
theorem jointLp_weakPareto_of_ae_isMinOn [NeZero m] {α : Fin m → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {b : Fin m → ℝ} {hStar : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hf : IsJointLpFeasible α X F b hStar)
    (hmin : ∀ᵐ p ∂jointPrefMeasure α,
      IsMinOn (chebyshevShiftedObj p.1.ofLp p.2 F) {x ∈ X | F x ≤ b} (hStar p.1 p.2)) :
    ∀ᵐ p ∂jointPrefMeasure α, hStar p.1 p.2 ∈ Multiobjective.weakParetoSet X F ∧
      F (hStar p.1 p.2) ∈ Multiobjective.weakParetoFront X F := by
  filter_upwards [hf, hmin, ae_pos_sum_dirichlet_jointPrefMeasure α] with
    p ⟨hxX, hxb⟩ hp_min ⟨hrpos, _⟩
  have hw := isWeaklyEfficient_of_isMinOn_chebyshevShiftedObj_upper hxX hxb hrpos hp_min
  exact ⟨hw, Multiobjective.mem_weakParetoFront_iff.mpr
    ⟨hStar p.1 p.2, Multiobjective.mem_weakParetoSet_iff.mp hw, rfl⟩⟩

end JointProblem
end JointInput

/-! ### 2. Section 5.2: Mixture-of-Experts Hyper-Transformer and Algorithm 2 -/

section MixtureOfExperts

/-- Mixture-of-Experts weighted output `∑ i, experts i x j * gate x i`
(`cas-sc-template.tex:651-654`, correcting the index bound `n` to `k`). -/
def moeEval {U : Type*} {k u : ℕ} (experts : Fin k → U → Fin u → ℝ) (gate : U → Fin k → ℝ)
    (x : U) (j : Fin u) : ℝ := ∑ i : Fin k, experts i x j * gate x i
/-- Function-level definitional equality for `moeEval`. -/
theorem moeEval_def {U : Type*} {k u : ℕ} (experts : Fin k → U → Fin u → ℝ)
    (gate : U → Fin k → ℝ) :
    moeEval experts gate = fun x j ↦ ∑ i : Fin k, experts i x j * gate x i := by rfl
/-- Pointwise evaluation formula for `moeEval`. -/
@[simp, grind =] theorem moeEval_apply {U : Type*} {k u : ℕ} (experts : Fin k → U → Fin u → ℝ)
    (gate : U → Fin k → ℝ) (x : U) (j : Fin u) :
    moeEval experts gate x j = ∑ i : Fin k, experts i x j * gate x i := by rfl

/-- Continuity of `moeEval experts gate` when every expert and the gate are continuous. -/
theorem continuous_moeEval {U : Type*} [TopologicalSpace U] {k u : ℕ}
    {experts : Fin k → U → Fin u → ℝ} {gate : U → Fin k → ℝ}
    (he : ∀ i, Continuous (experts i)) (hg : Continuous gate) :
    Continuous (moeEval experts gate) := by
  rw [moeEval_def]
  exact continuous_pi fun j ↦ continuous_finsetSum Finset.univ fun i _ ↦
    ((continuous_apply j).comp (he i)).mul ((continuous_apply i).comp hg)

/-- Smoothness (`ContDiff ℝ ord`) of `moeEval experts gate`. -/
theorem contDiff_moeEval {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {k u : ℕ}
    {experts : Fin k → U → Fin u → ℝ} {gate : U → Fin k → ℝ} {ord : WithTop ℕ∞}
    (he : ∀ i, ContDiff ℝ ord (experts i)) (hg : ContDiff ℝ ord gate) :
    ContDiff ℝ ord (moeEval experts gate) := by
  rw [moeEval_def]
  exact contDiff_pi.mpr fun j ↦ ContDiff.sum fun i _ ↦
    ((contDiff_apply ℝ (fun _ : Fin u ↦ ℝ) j).comp (he i)).mul
      ((contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) i).comp hg)

/-- Probability-gate predicate: `gate x` has nonnegative coordinates summing to `1` for every
input `x` (`cas-sc-template.tex:651`). -/
def IsProbabilityGate {U : Type*} {k : ℕ} (gate : U → Fin k → ℝ) : Prop :=
  ∀ x, (∀ i, 0 ≤ gate x i) ∧ ∑ i : Fin k, gate x i = 1
/-- Definitional equality for `IsProbabilityGate`. -/
theorem isProbabilityGate_def {U : Type*} {k : ℕ} (gate : U → Fin k → ℝ) :
    IsProbabilityGate gate = (∀ x, (∀ i, 0 ≤ gate x i) ∧ ∑ i : Fin k, gate x i = 1) := by rfl
/-- Logical characterization of `IsProbabilityGate`. -/
@[simp, grind =] theorem isProbabilityGate_iff {U : Type*} {k : ℕ} {gate : U → Fin k → ℝ} :
    IsProbabilityGate gate ↔ ∀ x, (∀ i, 0 ≤ gate x i) ∧ ∑ i : Fin k, gate x i = 1 := by rfl
/-- Equivalence between `IsProbabilityGate` and `Finset.IsSimplexWeightOn` at every input `x`. -/
theorem isProbabilityGate_iff_isSimplexWeightOn {U : Type*} {k : ℕ} {gate : U → Fin k → ℝ} :
    IsProbabilityGate gate ↔ ∀ x, Finset.univ.IsSimplexWeightOn (gate x) := by
  simp only [isProbabilityGate_iff, Finset.isSimplexWeightOn_iff, Finset.mem_univ,
    forall_true_left]

/-- Fixed-ID one-hot gating vector `g(ID) = (0, ..., 1_{ID}, ..., 0)`
(`cas-sc-template.tex:663`). -/
def oneHotGate {k : ℕ} (id : Fin k) (i : Fin k) : ℝ := if i = id then 1 else 0
/-- Function-level definitional equality for `oneHotGate`. -/
theorem oneHotGate_def {k : ℕ} (id : Fin k) :
    oneHotGate id = fun i ↦ if i = id then 1 else 0 := by rfl
/-- Pointwise evaluation formula for `oneHotGate`. -/
@[simp, grind =] theorem oneHotGate_apply {k : ℕ} (id i : Fin k) :
    oneHotGate id i = if i = id then 1 else 0 := by rfl
/-- Diagonal evaluation `oneHotGate id id = 1`. -/
theorem oneHotGate_self {k : ℕ} (id : Fin k) : oneHotGate id id = 1 := by simp [oneHotGate_apply]
/-- Off-diagonal evaluation `oneHotGate id i = 0` when `i ≠ id`. -/
theorem oneHotGate_of_ne {k : ℕ} {id i : Fin k} (h : i ≠ id) : oneHotGate id i = 0 := by
  simp [oneHotGate_apply, h]
/-- Constant one-hot gating `fun _ ↦ oneHotGate id` is a probability gate. -/
theorem isProbabilityGate_oneHotGate {U : Type*} {k : ℕ} (id : Fin k) :
    IsProbabilityGate (fun _ : U ↦ oneHotGate id) :=
  isProbabilityGate_iff.mpr fun _ ↦
    ⟨fun i ↦ by by_cases h : i = id <;> simp [oneHotGate_apply, h], by simp [oneHotGate_apply]⟩
/-- Routing `moeEval` through `oneHotGate id` reduces exactly to the `id`-th expert. -/
@[simp] theorem moeEval_oneHotGate {U : Type*} {k u : ℕ} (experts : Fin k → U → Fin u → ℝ)
    (id : Fin k) (x : U) : moeEval experts (fun _ ↦ oneHotGate id) x = experts id x := by
  ext j; simp [moeEval_apply, oneHotGate_apply]

/-- Softmax MoE gate `x ↦ Finset.univ.softmax (logits x)` (`cas-sc-template.tex:655`). -/
noncomputable def softmaxGate {U : Type*} {k : ℕ} (logits : U → Fin k → ℝ) (x : U) : Fin k → ℝ :=
  Finset.univ.softmax (logits x)
/-- Function-level definitional equality for `softmaxGate`. -/
theorem softmaxGate_def {U : Type*} {k : ℕ} (logits : U → Fin k → ℝ) :
    softmaxGate logits = fun x ↦ Finset.univ.softmax (logits x) := by rfl
/-- Pointwise evaluation formula for `softmaxGate`. -/
@[simp, grind =] theorem softmaxGate_apply {U : Type*} {k : ℕ} (logits : U → Fin k → ℝ)
    (x : U) (i : Fin k) :
    softmaxGate logits x i = Finset.univ.softmax (logits x) i := by rfl

/-- Whenever `0 < k`, `softmaxGate logits` is a probability gate. -/
theorem isProbabilityGate_softmaxGate {U : Type*} {k : ℕ} (hk : 0 < k)
    (logits : U → Fin k → ℝ) : IsProbabilityGate (softmaxGate logits) := by
  rw [isProbabilityGate_iff_isSimplexWeightOn]
  exact fun x ↦ Finset.isSimplexWeightOn_softmax
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) (logits x)

/-- Smoothness (`ContDiff ℝ ord`) of `softmaxGate logits` when `logits` is `ContDiff ℝ ord`. -/
theorem contDiff_softmaxGate {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {k : ℕ}
    {logits : U → Fin k → ℝ} {ord : WithTop ℕ∞} (hl : ContDiff ℝ ord logits) :
    ContDiff ℝ ord (softmaxGate logits) := by
  rw [show softmaxGate logits = fun x ↦ softmaxConstraint (logits x) from
    by ext x i; simp [softmaxGate_apply, softmaxConstraint_apply]]
  exact contDiff_softmaxConstraint.comp hl

/-- Continuity of `softmaxGate logits` whenever `logits` is continuous. -/
theorem continuous_softmaxGate {U : Type*} [TopologicalSpace U] {k : ℕ}
    {logits : U → Fin k → ℝ} (hl : Continuous logits) : Continuous (softmaxGate logits) := by
  rw [show softmaxGate logits = fun x ↦ softmaxConstraint (logits x) from
    by ext x i; simp [softmaxGate_apply, softmaxConstraint_apply]]
  exact continuous_softmaxConstraint.comp hl

/-- Mixture-of-Experts Hyper-Transformer combining a shared `HyperTransPipeline m d e k l n`
backbone with `numExperts` expert feedforward networks `MLP_i : ℝ^n → ℝ^n`
(`cas-sc-template.tex:658-665`, Fig. `\ref{fig:w_join_input}`b). -/
@[ext] structure ExpertHyperTrans (m d e k l n numExperts : ℕ) where
  /-- Shared Hyper-Trans backbone `h_trans(r; φ)`. -/
  backbone : HyperTransPipeline m d e k l n
  /-- Family of `numExperts` expert MLP chains `MLP_i : ℝ^n → ℝ^n`. -/
  experts : Fin numExperts → NeuralNetwork.ANNChain n n

namespace ExpertHyperTrans
section Eval
variable {m d e k l n numExperts : ℕ}

/-- Evaluate an `ExpertHyperTrans` model under a general gate `gate`. -/
noncomputable def eval (E : ExpertHyperTrans m d e k l n numExperts) (act : ℝ → ℝ)
    (gate : EuclideanSpace ℝ (Fin m) → Fin numExperts → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2
    (moeEval (fun i x ↦ (E.experts i).realize act (E.backbone.eval act x.ofLp)) gate r)
/-- Function-level definitional equality for `ExpertHyperTrans.eval`. -/
theorem eval_def (E : ExpertHyperTrans m d e k l n numExperts) (act : ℝ → ℝ)
    (gate : EuclideanSpace ℝ (Fin m) → Fin numExperts → ℝ) :
    E.eval act gate = fun r ↦ WithLp.toLp 2 (moeEval
      (fun i x ↦ (E.experts i).realize act (E.backbone.eval act x.ofLp)) gate r) := by rfl
/-- `ofLp` evaluation formula for `ExpertHyperTrans.eval`. -/
@[simp, grind =] theorem ofLp_eval (E : ExpertHyperTrans m d e k l n numExperts) (act : ℝ → ℝ)
    (gate : EuclideanSpace ℝ (Fin m) → Fin numExperts → ℝ) (r : EuclideanSpace ℝ (Fin m)) :
    (E.eval act gate r).ofLp = moeEval
      (fun i x ↦ (E.experts i).realize act (E.backbone.eval act x.ofLp)) gate r := by rfl
/-- Coordinatewise evaluation formula for `ExpertHyperTrans.eval`. -/
theorem eval_apply (E : ExpertHyperTrans m d e k l n numExperts) (act : ℝ → ℝ)
    (gate : EuclideanSpace ℝ (Fin m) → Fin numExperts → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (j : Fin n) : E.eval act gate r j = moeEval
      (fun i x ↦ (E.experts i).realize act (E.backbone.eval act x.ofLp)) gate r j := by rfl
/-- Fixed-ID one-hot evaluation `h_{trans-expert}(r, ID, φ)` (`cas-sc-template.tex:663`). -/
noncomputable def evalOneHot (E : ExpertHyperTrans m d e k l n numExperts) (act : ℝ → ℝ)
    (id : Fin numExperts) (r : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  E.eval act (fun _ ↦ oneHotGate id) r
/-- Function-level definitional equality for `ExpertHyperTrans.evalOneHot`. -/
theorem evalOneHot_def (E : ExpertHyperTrans m d e k l n numExperts) (act : ℝ → ℝ)
    (id : Fin numExperts) :
    E.evalOneHot act id = E.eval act (fun _ ↦ oneHotGate id) := by rfl
/-- Exact routing reduction of `ExpertHyperTrans.evalOneHot` to the `id`-th expert chain. -/
@[simp, grind =] theorem evalOneHot_eq_expert (E : ExpertHyperTrans m d e k l n numExperts)
    (act : ℝ → ℝ) (id : Fin numExperts) (r : EuclideanSpace ℝ (Fin m)) :
    E.evalOneHot act id r =
      WithLp.toLp 2 ((E.experts id).realize act (E.backbone.eval act r.ofLp)) := by
  rw [evalOneHot_def, eval_def]; simp only [moeEval_oneHotGate]

/-- Continuity of `E.eval act gate` for continuous `act` and `gate`. -/
theorem continuous_eval (E : ExpertHyperTrans m d e k l n numExperts) {act : ℝ → ℝ}
    (ha : Continuous act) {gate : EuclideanSpace ℝ (Fin m) → Fin numExperts → ℝ}
    (hg : Continuous gate) : Continuous (E.eval act gate) := by
  rw [eval_def]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_moeEval (fun i ↦
    ((E.experts i).continuous_realize ha).comp
      ((E.backbone.continuous_eval ha).comp (PiLp.continuous_ofLp 2 _))) hg)

/-- Continuity of `E.evalOneHot act id` for continuous `act`. -/
theorem continuous_evalOneHot (E : ExpertHyperTrans m d e k l n numExperts) {act : ℝ → ℝ}
    (ha : Continuous act) (id : Fin numExperts) : Continuous (E.evalOneHot act id) :=
  E.continuous_eval ha continuous_const

/-- Smoothness (`ContDiff ℝ ord`) of `E.eval act gate` when `0 < m` and `act`, `gate` are
`ContDiff ℝ ord`. -/
theorem contDiff_eval (E : ExpertHyperTrans m d e k l n numExperts) (hm : 0 < m) {act : ℝ → ℝ}
    {ord : WithTop ℕ∞} (ha : ContDiff ℝ ord act)
    {gate : EuclideanSpace ℝ (Fin m) → Fin numExperts → ℝ} (hg : ContDiff ℝ ord gate) :
    ContDiff ℝ ord (E.eval act gate) := by
  rw [eval_def]
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp (contDiff_moeEval (fun i ↦
    ((E.experts i).contDiff_realize ha).comp
      ((E.backbone.contDiff_eval ha hm).comp (EuclideanSpace.equiv (Fin m) ℝ).contDiff)) hg)

/-- Smoothness (`ContDiff ℝ ord`, including `ord = ⊤`) of `E.eval gelu gate` when `0 < m` and
`gate` is `ContDiff ℝ ord`. -/
theorem contDiff_eval_gelu (E : ExpertHyperTrans m d e k l n numExperts) (hm : 0 < m)
    {ord : WithTop ℕ∞} {gate : EuclideanSpace ℝ (Fin m) → Fin numExperts → ℝ}
    (hg : ContDiff ℝ ord gate) : ContDiff ℝ ord (E.eval gelu gate) :=
  E.contDiff_eval hm contDiff_gelu hg

/-- Smoothness (`ContDiff ℝ ord`) of `E.evalOneHot act id` when `0 < m` and `act` is
`ContDiff ℝ ord`. -/
theorem contDiff_evalOneHot (E : ExpertHyperTrans m d e k l n numExperts) (hm : 0 < m)
    {act : ℝ → ℝ} {ord : WithTop ℕ∞} (ha : ContDiff ℝ ord act) (id : Fin numExperts) :
    ContDiff ℝ ord (E.evalOneHot act id) :=
  E.contDiff_eval hm ha contDiff_const

/-- Smoothness (`ContDiff ℝ ord`, including `ord = ⊤`) of `E.evalOneHot gelu id` when
`0 < m`. -/
theorem contDiff_evalOneHot_gelu (E : ExpertHyperTrans m d e k l n numExperts) (hm : 0 < m)
    {ord : WithTop ℕ∞} (id : Fin numExperts) : ContDiff ℝ ord (E.evalOneHot gelu id) :=
  E.contDiff_evalOneHot hm contDiff_gelu id

end Eval
end ExpertHyperTrans

section ExpertProblem
variable {n m numExperts : ℕ}

/-- Almost-sure feasibility for `(\ref{Expert-PHN-VOP})` at expert index `id`
(`cas-sc-template.tex:660-661`). -/
def IsExpertLpFeasible (α : Fin m → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (b : Fin m → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → Fin numExperts → EuclideanSpace ℝ (Fin n))
    (id : Fin numExperts) : Prop :=
  ∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α, h r id ∈ X ∧ F (h r id) ≤ b
/-- Definitional equality for `IsExpertLpFeasible`. -/
theorem isExpertLpFeasible_def (α : Fin m → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (b : Fin m → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → Fin numExperts → EuclideanSpace ℝ (Fin n))
    (id : Fin numExperts) : IsExpertLpFeasible α X F b h id =
      (∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α, h r id ∈ X ∧ F (h r id) ≤ b) := by rfl
/-- Logical characterization of `IsExpertLpFeasible`. -/
@[simp, grind =] theorem isExpertLpFeasible_iff {α : Fin m → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {b : Fin m → ℝ} {h : EuclideanSpace ℝ (Fin m) → Fin numExperts → EuclideanSpace ℝ (Fin n)}
    {id : Fin numExperts} : IsExpertLpFeasible α X F b h id ↔
      ∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α, h r id ∈ X ∧ F (h r id) ≤ b := by rfl

/-- Pointwise feasibility over all positive simplex weights yields `IsExpertLpFeasible`. -/
theorem IsExpertLpFeasible.of_pos_simplex {α : Fin m → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {b : Fin m → ℝ} {h : EuclideanSpace ℝ (Fin m) → Fin numExperts → EuclideanSpace ℝ (Fin n)}
    {id : Fin numExperts} (hf : ∀ r : EuclideanSpace ℝ (Fin m), (∀ i, 0 < r i) → ∑ i, r i = 1 →
      h r id ∈ X ∧ F (h r id) ≤ b) : IsExpertLpFeasible α X F b h id :=
  isExpertLpFeasible_iff.mpr (isLpFeasible_iff.mp (IsLpFeasible.of_pos_simplex hf))

/-- Expected shifted Chebyshev objective of `(\ref{Expert-PHN-VOP})` at expert `id` with lower
bound `aList id` (`cas-sc-template.tex:659`). -/
noncomputable def expertLpObjective [NeZero m] (α : Fin m → ℝ)
    (aList : Fin numExperts → Fin m → ℝ) (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → Fin numExperts → EuclideanSpace ℝ (Fin n))
    (id : Fin numExperts) : ℝ :=
  ∫ r, chebyshevShiftedObj r.ofLp (aList id) F (h r id) ∂TauCeti.Probability.dirichletMeasure α
/-- Function-level definitional equality for `expertLpObjective`. -/
theorem expertLpObjective_def [NeZero m] (α : Fin m → ℝ) (aList : Fin numExperts → Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) : expertLpObjective α aList F = fun h id ↦
      ∫ r, chebyshevShiftedObj r.ofLp (aList id) F (h r id)
        ∂TauCeti.Probability.dirichletMeasure α := by rfl
/-- Pointwise evaluation formula for `expertLpObjective`. -/
@[simp, grind =] theorem expertLpObjective_apply [NeZero m] (α : Fin m → ℝ)
    (aList : Fin numExperts → Fin m → ℝ) (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → Fin numExperts → EuclideanSpace ℝ (Fin n))
    (id : Fin numExperts) : expertLpObjective α aList F h id =
      ∫ r, chebyshevShiftedObj r.ofLp (aList id) F (h r id)
        ∂TauCeti.Probability.dirichletMeasure α := by rfl

/-- Global optimality predicate for `(\ref{Expert-PHN-VOP})` at expert index `id`. -/
def IsExpertLpOptimal [NeZero m] (α : Fin m → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (aList : Fin numExperts → Fin m → ℝ)
    (b : Fin m → ℝ) (hStar : EuclideanSpace ℝ (Fin m) → Fin numExperts → EuclideanSpace ℝ (Fin n))
    (id : Fin numExperts) : Prop :=
  Measurable (fun r ↦ hStar r id) ∧ IsExpertLpFeasible α X F b hStar id ∧
    Integrable (fun r ↦ chebyshevShiftedObj r.ofLp (aList id) F (hStar r id))
      (TauCeti.Probability.dirichletMeasure α) ∧
    ∀ h, Measurable (fun r ↦ h r id) → IsExpertLpFeasible α X F b h id →
      Integrable (fun r ↦ chebyshevShiftedObj r.ofLp (aList id) F (h r id))
        (TauCeti.Probability.dirichletMeasure α) →
      expertLpObjective α aList F hStar id ≤ expertLpObjective α aList F h id
/-- Definitional equality for `IsExpertLpOptimal`. -/
theorem isExpertLpOptimal_def [NeZero m] (α : Fin m → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (aList : Fin numExperts → Fin m → ℝ)
    (b : Fin m → ℝ) (hStar : EuclideanSpace ℝ (Fin m) → Fin numExperts → EuclideanSpace ℝ (Fin n))
    (id : Fin numExperts) : IsExpertLpOptimal α X F aList b hStar id =
      (Measurable (fun r ↦ hStar r id) ∧ IsExpertLpFeasible α X F b hStar id ∧
        Integrable (fun r ↦ chebyshevShiftedObj r.ofLp (aList id) F (hStar r id))
          (TauCeti.Probability.dirichletMeasure α) ∧
        ∀ h, Measurable (fun r ↦ h r id) → IsExpertLpFeasible α X F b h id →
          Integrable (fun r ↦ chebyshevShiftedObj r.ofLp (aList id) F (h r id))
            (TauCeti.Probability.dirichletMeasure α) →
          expertLpObjective α aList F hStar id ≤ expertLpObjective α aList F h id) := by rfl
/-- Logical characterization of `IsExpertLpOptimal`. -/
@[simp, grind =] theorem isExpertLpOptimal_iff [NeZero m] {α : Fin m → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {aList : Fin numExperts → Fin m → ℝ} {b : Fin m → ℝ}
    {hStar : EuclideanSpace ℝ (Fin m) → Fin numExperts → EuclideanSpace ℝ (Fin n)}
    {id : Fin numExperts} : IsExpertLpOptimal α X F aList b hStar id ↔
      Measurable (fun r ↦ hStar r id) ∧ IsExpertLpFeasible α X F b hStar id ∧
        Integrable (fun r ↦ chebyshevShiftedObj r.ofLp (aList id) F (hStar r id))
          (TauCeti.Probability.dirichletMeasure α) ∧
        ∀ h, Measurable (fun r ↦ h r id) → IsExpertLpFeasible α X F b h id →
          Integrable (fun r ↦ chebyshevShiftedObj r.ofLp (aList id) F (h r id))
            (TauCeti.Probability.dirichletMeasure α) →
          expertLpObjective α aList F hStar id ≤ expertLpObjective α aList F h id := by rfl

/-- Lifting a.e. pointwise shifted-Chebyshev minimizers to `IsExpertLpOptimal` at `id`. -/
theorem isExpertLpOptimal_of_ae_isMinOn [NeZero m] {α : Fin m → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {aList : Fin numExperts → Fin m → ℝ} {b : Fin m → ℝ}
    {hStar : EuclideanSpace ℝ (Fin m) → Fin numExperts → EuclideanSpace ℝ (Fin n)}
    {id : Fin numExperts} (hm : Measurable (fun r ↦ hStar r id))
    (hf : IsExpertLpFeasible α X F b hStar id)
    (hi : Integrable (fun r ↦ chebyshevShiftedObj r.ofLp (aList id) F (hStar r id))
      (TauCeti.Probability.dirichletMeasure α))
    (hmin : ∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α,
      IsMinOn (chebyshevShiftedObj r.ofLp (aList id) F) {x ∈ X | F x ≤ b} (hStar r id)) :
    IsExpertLpOptimal α X F aList b hStar id := by
  refine ⟨hm, hf, hi, fun h _ hf_h hi_h ↦ ?_⟩
  rw [expertLpObjective_apply, expertLpObjective_apply]
  refine integral_mono_ae hi hi_h ?_
  filter_upwards [hmin, hf_h] with r hr_min hr_feas; exact hr_min hr_feas

/-- Almost-sure weak Pareto efficiency and Pareto-front recovery for `(\ref{Expert-PHN-VOP})`
at expert index `id`. -/
theorem expertLp_weakPareto_of_ae_isMinOn [NeZero m] {α : Fin m → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {aList : Fin numExperts → Fin m → ℝ} {b : Fin m → ℝ}
    {hStar : EuclideanSpace ℝ (Fin m) → Fin numExperts → EuclideanSpace ℝ (Fin n)}
    {id : Fin numExperts} (hf : IsExpertLpFeasible α X F b hStar id)
    (hmin : ∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α,
      IsMinOn (chebyshevShiftedObj r.ofLp (aList id) F) {x ∈ X | F x ≤ b} (hStar r id)) :
    ∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α, hStar r id ∈ Multiobjective.weakParetoSet X F ∧
      F (hStar r id) ∈ Multiobjective.weakParetoFront X F :=
  (thm4_4_remark_ae_smop_of_dirichlet
    (isLpFeasible_iff.mpr (isExpertLpFeasible_iff.mp hf)) hmin).1

end ExpertProblem

/-! #### Algorithm 2 -/

section Algorithm2

section Alg2Branch
variable {n m numExperts : ℕ} {Φ : Type*}
  (hJoint : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ) → Φ → EuclideanSpace ℝ (Fin n))
  (hExpert : EuclideanSpace ℝ (Fin m) → Fin numExperts → Φ → EuclideanSpace ℝ (Fin n))
  (aList : Fin numExperts → Fin m → ℝ)
include hJoint hExpert aList

/-- Branch selector of Algorithm 2 (`cas-sc-template.tex:677-683`): `hJoint r (aList id) φ`
when `useJoint = true` and `hExpert r id φ` when `useJoint = false`. -/
def alg2BranchEval (useJoint : Bool) (id : Fin numExperts) (r : EuclideanSpace ℝ (Fin m))
    (φ : Φ) : EuclideanSpace ℝ (Fin n) :=
  if useJoint then hJoint r (aList id) φ else hExpert r id φ
/-- Function-level definitional equality for `alg2BranchEval`. -/
theorem alg2BranchEval_def (useJoint : Bool) (id : Fin numExperts) :
    alg2BranchEval hJoint hExpert aList useJoint id =
      fun r φ ↦ if useJoint then hJoint r (aList id) φ else hExpert r id φ := by rfl
/-- Joint-input branch evaluation of `alg2BranchEval`. -/
@[simp, grind =] theorem alg2BranchEval_true (id : Fin numExperts)
    (r : EuclideanSpace ℝ (Fin m)) (φ : Φ) :
    alg2BranchEval hJoint hExpert aList true id r φ = hJoint r (aList id) φ := by rfl
/-- MoE branch evaluation of `alg2BranchEval`. -/
@[simp, grind =] theorem alg2BranchEval_false (id : Fin numExperts)
    (r : EuclideanSpace ℝ (Fin m)) (φ : Φ) :
    alg2BranchEval hJoint hExpert aList false id r φ = hExpert r id φ := by rfl

end Alg2Branch

section Alg2Body
variable {n m numExperts : ℕ} {Φ : Type*} [NeZero m] [NormedAddCommGroup Φ]
  [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
  (hJoint : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ) → Φ → EuclideanSpace ℝ (Fin n))
  (hExpert : EuclideanSpace ℝ (Fin m) → Fin numExperts → Φ → EuclideanSpace ℝ (Fin n))
  (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (aList : Fin numExperts → Fin m → ℝ)
include hJoint hExpert F aList

/-- Single gradient step of Algorithm 2 (`\label{alg:hypertrans2}`, `cas-sc-template.tex:685`):
`φ - ξ • ∇_φ S(F(x_r), r, a[ID])`. -/
noncomputable def alg2Step (useJoint : Bool) (ξ : ℝ) (id : Fin numExperts) (φ : Φ)
    (r : EuclideanSpace ℝ (Fin m)) : Φ :=
  φ - ξ • gradient (fun ψ ↦ chebyshevShiftedObj r.ofLp (aList id) F
    (alg2BranchEval hJoint hExpert aList useJoint id r ψ)) φ
/-- Function-level definitional equality for `alg2Step`. -/
theorem alg2Step_def (useJoint : Bool) (ξ : ℝ) (id : Fin numExperts) :
    alg2Step hJoint hExpert F aList useJoint ξ id = fun φ r ↦ φ - ξ • gradient (fun ψ ↦
      chebyshevShiftedObj r.ofLp (aList id) F
        (alg2BranchEval hJoint hExpert aList useJoint id r ψ)) φ := by rfl
/-- Pointwise evaluation formula for `alg2Step`. -/
@[simp, grind =] theorem alg2Step_apply (useJoint : Bool) (ξ : ℝ) (id : Fin numExperts)
    (φ : Φ) (r : EuclideanSpace ℝ (Fin m)) : alg2Step hJoint hExpert F aList useJoint ξ id φ r =
      φ - ξ • gradient (fun ψ ↦ chebyshevShiftedObj r.ofLp (aList id) F
        (alg2BranchEval hJoint hExpert aList useJoint id r ψ)) φ := by rfl

/-- Joint-input `alg2Step` reduces to `alg1Step` at `a := aList id`. -/
theorem alg2Step_true_eq_alg1Step (ξ : ℝ) (id : Fin numExperts) (φ : Φ)
    (r : EuclideanSpace ℝ (Fin m)) : alg2Step hJoint hExpert F aList true ξ id φ r =
      alg1Step (fun ψ s ↦ gradient (fun η ↦
        chebyshevShiftedObj s.ofLp (aList id) F (hJoint s (aList id) η)) ψ) ξ φ r := by
  rw [alg2Step_apply, alg1Step_apply]; rfl

/-- MoE `alg2Step` reduces to `alg1Step` at expert `id` and `a := aList id`. -/
theorem alg2Step_false_eq_alg1Step (ξ : ℝ) (id : Fin numExperts) (φ : Φ)
    (r : EuclideanSpace ℝ (Fin m)) : alg2Step hJoint hExpert F aList false ξ id φ r =
      alg1Step (fun ψ s ↦ gradient (fun η ↦
        chebyshevShiftedObj s.ofLp (aList id) F (hExpert s id η)) ψ) ξ φ r := by
  rw [alg2Step_apply, alg1Step_apply]; rfl

/-- Inner convergence loop of Algorithm 2 running `steps` iterations from time offset `t₀` for
expert index `id` (`cas-sc-template.tex:671-690`). -/
noncomputable def alg2InnerLoop (useJoint : Bool) (ξ : ℝ) (id : Fin numExperts)
    (rSeq : ℕ → EuclideanSpace ℝ (Fin m)) (t₀ : ℕ) : ℕ → Φ → Φ
  | 0, φ => φ
  | k + 1, φ => alg2Step hJoint hExpert F aList useJoint ξ id
      (alg2InnerLoop useJoint ξ id rSeq t₀ k φ) (rSeq (t₀ + k))
/-- Zero-step evaluation of `alg2InnerLoop`. -/
@[simp, grind =] theorem alg2InnerLoop_zero (useJoint : Bool) (ξ : ℝ) (id : Fin numExperts)
    (rSeq : ℕ → EuclideanSpace ℝ (Fin m)) (t₀ : ℕ) (φ : Φ) :
    alg2InnerLoop hJoint hExpert F aList useJoint ξ id rSeq t₀ 0 φ = φ := by rfl
/-- Successor-step evaluation of `alg2InnerLoop`. -/
@[simp, grind =] theorem alg2InnerLoop_succ (useJoint : Bool) (ξ : ℝ) (id : Fin numExperts)
    (rSeq : ℕ → EuclideanSpace ℝ (Fin m)) (t₀ k : ℕ) (φ : Φ) :
    alg2InnerLoop hJoint hExpert F aList useJoint ξ id rSeq t₀ (k + 1) φ =
      alg2Step hJoint hExpert F aList useJoint ξ id
        (alg2InnerLoop hJoint hExpert F aList useJoint ξ id rSeq t₀ k φ)
        (rSeq (t₀ + k)) := by rfl

/-- Outer loop of Algorithm 2 iterating `ID` across `idxs : List (Fin numExperts)` while
advancing global time step `t` (`cas-sc-template.tex:669-692`). -/
noncomputable def alg2OuterLoop (useJoint : Bool) (ξ : ℝ) (idxs : List (Fin numExperts))
    (steps : Fin numExperts → ℕ) (rSeq : ℕ → EuclideanSpace ℝ (Fin m)) (φ₀ : Φ) : Φ :=
  (idxs.foldl (fun (st : ℕ × Φ) id ↦ (st.1 + steps id,
    alg2InnerLoop hJoint hExpert F aList useJoint ξ id rSeq st.1 (steps id) st.2)) (0, φ₀)).2
/-- Definitional equality for `alg2OuterLoop`. -/
theorem alg2OuterLoop_def (useJoint : Bool) (ξ : ℝ) (idxs : List (Fin numExperts))
    (steps : Fin numExperts → ℕ) (rSeq : ℕ → EuclideanSpace ℝ (Fin m)) (φ₀ : Φ) :
    alg2OuterLoop hJoint hExpert F aList useJoint ξ idxs steps rSeq φ₀ =
      (idxs.foldl (fun (st : ℕ × Φ) id ↦ (st.1 + steps id,
        alg2InnerLoop hJoint hExpert F aList useJoint ξ id rSeq st.1 (steps id) st.2))
        (0, φ₀)).2 := by rfl
/-- Empty-index-list evaluation of `alg2OuterLoop`. -/
@[simp, grind =] theorem alg2OuterLoop_nil (useJoint : Bool) (ξ : ℝ)
    (steps : Fin numExperts → ℕ) (rSeq : ℕ → EuclideanSpace ℝ (Fin m)) (φ₀ : Φ) :
    alg2OuterLoop hJoint hExpert F aList useJoint ξ [] steps rSeq φ₀ = φ₀ := by rfl

end Alg2Body

section Alg2Stat
variable {n m numExperts : ℕ} {Φ : Type*} [NeZero m] [NormedAddCommGroup Φ]
  [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
  {hJoint : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ) → Φ → EuclideanSpace ℝ (Fin n)}
  {hExpert : EuclideanSpace ℝ (Fin m) → Fin numExperts → Φ → EuclideanSpace ℝ (Fin n)}
  {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {aList : Fin numExperts → Fin m → ℝ}

/-- Stationarity at `(id, r)` makes `φStar` a fixed point of `alg2Step`. -/
theorem alg2Step_eq_self_of_stationary {useJoint : Bool} {id : Fin numExperts}
    {r : EuclideanSpace ℝ (Fin m)} {φStar : Φ}
    (hstat : fderiv ℝ (fun ψ ↦ chebyshevShiftedObj r.ofLp (aList id) F
      (alg2BranchEval hJoint hExpert aList useJoint id r ψ)) φStar = 0) (ξ : ℝ) :
    alg2Step hJoint hExpert F aList useJoint ξ id φStar r = φStar := by
  have hg : gradient (fun ψ ↦ chebyshevShiftedObj r.ofLp (aList id) F
      (alg2BranchEval hJoint hExpert aList useJoint id r ψ)) φStar = 0 := by
    rw [gradient, map_eq_zero_iff _ (InnerProductSpace.toDual ℝ Φ).symm.injective, hstat]
  rw [alg2Step_apply, hg, smul_zero, sub_zero]

/-- If `φStar` is stationary along `rSeq (t₀ + j)` for all `j < k`, `alg2InnerLoop` fixes
`φStar`. -/
theorem alg2InnerLoop_eq_self_of_stationary {useJoint : Bool} {id : Fin numExperts}
    {rSeq : ℕ → EuclideanSpace ℝ (Fin m)} {t₀ k : ℕ} {φStar : Φ}
    (hstat : ∀ j < k, fderiv ℝ (fun ψ ↦ chebyshevShiftedObj (rSeq (t₀ + j)).ofLp (aList id) F
      (alg2BranchEval hJoint hExpert aList useJoint id (rSeq (t₀ + j)) ψ)) φStar = 0)
    (ξ : ℝ) : alg2InnerLoop hJoint hExpert F aList useJoint ξ id rSeq t₀ k φStar = φStar := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [alg2InnerLoop_succ, ih fun j hj ↦ hstat j (Nat.lt_succ_of_lt hj)]
    exact alg2Step_eq_self_of_stationary (hstat k (Nat.lt_succ_self k)) ξ

/-- If `φStar` is stationary at `(id, r)` for every `id ∈ idxs` and every `r`, `alg2OuterLoop`
fixes `φStar`. -/
theorem alg2OuterLoop_eq_self_of_stationary {useJoint : Bool} {idxs : List (Fin numExperts)}
    {φStar : Φ} (hstat : ∀ id ∈ idxs, ∀ r : EuclideanSpace ℝ (Fin m),
      fderiv ℝ (fun ψ ↦ chebyshevShiftedObj r.ofLp (aList id) F
        (alg2BranchEval hJoint hExpert aList useJoint id r ψ)) φStar = 0)
    (ξ : ℝ) (steps : Fin numExperts → ℕ) (rSeq : ℕ → EuclideanSpace ℝ (Fin m)) :
    alg2OuterLoop hJoint hExpert F aList useJoint ξ idxs steps rSeq φStar = φStar := by
  rw [alg2OuterLoop_def]
  have hfold : ∀ (l : List (Fin numExperts)) (t : ℕ), (∀ id ∈ l, ∀ r : EuclideanSpace ℝ (Fin m),
        fderiv ℝ (fun ψ ↦ chebyshevShiftedObj r.ofLp (aList id) F
          (alg2BranchEval hJoint hExpert aList useJoint id r ψ)) φStar = 0) →
      (l.foldl (fun (st : ℕ × Φ) id ↦ (st.1 + steps id,
        alg2InnerLoop hJoint hExpert F aList useJoint ξ id rSeq st.1 (steps id) st.2))
        (t, φStar)).2 = φStar := fun l ↦ by
    induction l with
    | nil => intro _ _; rfl
    | cons id rest ih =>
      intro t hl; rw [List.foldl_cons]; dsimp only
      rw [alg2InnerLoop_eq_self_of_stationary (useJoint := useJoint) (id := id) (rSeq := rSeq)
        (t₀ := t) (k := steps id) (fun j _ ↦ hl id List.mem_cons_self (rSeq (t + j))) ξ]
      exact ih (t + steps id) fun id' hid' r ↦ hl id' (List.mem_cons_of_mem id hid') r
  exact hfold idxs 0 hstat

end Alg2Stat
end Algorithm2
end MixtureOfExperts

/-! ### 3. Section 6.1: Evaluation Metrics (`MED`, `HV`, `HVD`) -/

section EvaluationMetrics

/-- Mean Euclidean Distance `MED(F*, F̂) = (∑ i, ‖F*_i - F̂_i‖₂) / K`
(`cas-sc-template.tex:708-711`). -/
noncomputable def meanEuclidDist {K m : ℕ}
    (fStar fHat : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ i : Fin K, ‖fStar i - fHat i‖) / K
/-- Function-level definitional equality for `meanEuclidDist`. -/
theorem meanEuclidDist_def {K m : ℕ} : (meanEuclidDist : (Fin K → EuclideanSpace ℝ (Fin m)) →
      (Fin K → EuclideanSpace ℝ (Fin m)) → ℝ) =
    fun fStar fHat ↦ (∑ i : Fin K, ‖fStar i - fHat i‖) / K := by rfl
/-- Evaluation formula for `meanEuclidDist`. -/
@[simp, grind =] theorem meanEuclidDist_apply {K m : ℕ}
    (fStar fHat : Fin K → EuclideanSpace ℝ (Fin m)) :
    meanEuclidDist fStar fHat = (∑ i : Fin K, ‖fStar i - fHat i‖) / K := by rfl
/-- Totalized empty-sample value `meanEuclidDist fStar fHat = 0` when `K = 0`. -/
theorem meanEuclidDist_zero_card {m : ℕ} (fStar fHat : Fin 0 → EuclideanSpace ℝ (Fin m)) :
    meanEuclidDist fStar fHat = 0 := by simp [meanEuclidDist_apply]
/-- Self-distance vanishes: `meanEuclidDist f f = 0`. -/
theorem meanEuclidDist_self {K m : ℕ} (f : Fin K → EuclideanSpace ℝ (Fin m)) :
    meanEuclidDist f f = 0 := by simp [meanEuclidDist_apply]
/-- Nonnegativity of `meanEuclidDist`. -/
theorem meanEuclidDist_nonneg {K m : ℕ} (fStar fHat : Fin K → EuclideanSpace ℝ (Fin m)) :
    0 ≤ meanEuclidDist fStar fHat :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg K)
/-- Symmetry of `meanEuclidDist`. -/
theorem meanEuclidDist_comm {K m : ℕ} (fStar fHat : Fin K → EuclideanSpace ℝ (Fin m)) :
    meanEuclidDist fStar fHat = meanEuclidDist fHat fStar := by
  simp only [meanEuclidDist_apply]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ norm_sub_rev (fStar i) (fHat i)
/-- Identity of indiscernibles for `meanEuclidDist` when `0 < K`. -/
theorem meanEuclidDist_eq_zero_iff {K m : ℕ} (hK : 0 < K)
    {fStar fHat : Fin K → EuclideanSpace ℝ (Fin m)} :
    meanEuclidDist fStar fHat = 0 ↔ fStar = fHat := by
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [meanEuclidDist_apply, div_eq_zero_iff, or_iff_left hKr.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, norm_eq_zero, sub_eq_zero, funext_iff]
/-- Triangle inequality for `meanEuclidDist`. -/
theorem meanEuclidDist_triangle {K m : ℕ} (f g h : Fin K → EuclideanSpace ℝ (Fin m)) :
    meanEuclidDist f h ≤ meanEuclidDist f g + meanEuclidDist g h := by
  simp only [meanEuclidDist_apply, ← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ norm_sub_le_norm_sub_add_norm_sub (f i) (g i) (h i))
    (Nat.cast_nonneg K)

/-- Hypervolume indicator `HV(M, ref) = Multiobjective.hypervolume M ref`
(`cas-sc-template.tex:713-716`). -/
noncomputable def hvMetric {m : ℕ} (M : Finset (Fin m → ℝ)) (ref : Fin m → ℝ) : ℝ :=
  Multiobjective.hypervolume M ref
/-- Function-level definitional equality for `hvMetric`. -/
theorem hvMetric_def {m : ℕ} :
    (hvMetric : Finset (Fin m → ℝ) → (Fin m → ℝ) → ℝ) = Multiobjective.hypervolume := by rfl
/-- Evaluation formula for `hvMetric`. -/
@[simp, grind =] theorem hvMetric_apply {m : ℕ} (M : Finset (Fin m → ℝ)) (ref : Fin m → ℝ) :
    hvMetric M ref = Multiobjective.hypervolume M ref := by rfl
/-- Exact Lebesgue-volume representation `volume.real (⋃ y ∈ M, Set.Icc y ref)`. -/
theorem hvMetric_eq_volume_real_iUnion {m : ℕ} (M : Finset (Fin m → ℝ)) (ref : Fin m → ℝ) :
    hvMetric M ref = MeasureTheory.volume.real (⋃ y ∈ M, Set.Icc y ref) := by
  rw [hvMetric_apply, Multiobjective.hypervolume_def, Multiobjective.dominatedRegion_def]

/-- Filtering `M` to `{y ∈ M | y ≤ ref}` leaves `hvMetric` unchanged, as boxes with `¬ (y ≤ ref)`
are empty. -/
theorem hvMetric_eq_filter_le {m : ℕ} (M : Finset (Fin m → ℝ)) (ref : Fin m → ℝ) :
    let := Classical.decPred (fun y : Fin m → ℝ ↦ y ≤ ref)
    hvMetric (M.filter fun y ↦ y ≤ ref) ref = hvMetric M ref := by
  intro d; rw [hvMetric_apply, hvMetric_apply, Multiobjective.hypervolume_def,
    Multiobjective.hypervolume_def]; congr 1
  refine Set.Subset.antisymm
    (Multiobjective.dominatedRegion_mono_subset (Finset.filter_subset _ _) ref) fun z hz ↦ ?_
  obtain ⟨y, hy, hyz, hzref⟩ := Multiobjective.mem_dominatedRegion_iff.mp hz
  exact Multiobjective.mem_dominatedRegion_iff.mpr
    ⟨y, Finset.mem_filter.mpr ⟨hy, hyz.trans hzref⟩, hyz, hzref⟩

/-- Filtering `M` to strictly dominated points `Multiobjective.StronglyDominates y ref`
(`∀ i, y i < ref i`) leaves `hvMetric` unchanged, reconciling `m ≺ ρ` vs `m ≤ ρ` in
`cas-sc-template.tex:715`. -/
theorem hvMetric_eq_filter_stronglyDominates {m : ℕ} (M : Finset (Fin m → ℝ)) (ref : Fin m → ℝ) :
    let := Classical.decPred (fun y : Fin m → ℝ ↦ Multiobjective.StronglyDominates y ref)
    hvMetric (M.filter fun y ↦ Multiobjective.StronglyDominates y ref) ref = hvMetric M ref := by
  classical
  let M' := M.filter fun y ↦ Multiobjective.StronglyDominates y ref
  refine le_antisymm (Multiobjective.hypervolume_mono_subset (Finset.filter_subset _ _) ref) ?_
  let E : Set (Fin m → ℝ) :=
    ⋃ y ∈ M.filter (fun y ↦ ¬ Multiobjective.StronglyDominates y ref), Set.Icc y ref
  have hsub : Multiobjective.dominatedRegion M ref ⊆ Multiobjective.dominatedRegion M' ref ∪ E :=
    fun z hz ↦ by
      obtain ⟨y, hy, hyz, hzref⟩ := Multiobjective.mem_dominatedRegion_iff.mp hz
      by_cases hdom : Multiobjective.StronglyDominates y ref
      · exact Or.inl (Multiobjective.mem_dominatedRegion_iff.mpr
          ⟨y, Finset.mem_filter.mpr ⟨hy, hdom⟩, hyz, hzref⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hdom⟩, hyz, hzref⟩)
  have hzero : ∀ y ∈ M.filter (fun y ↦ ¬ Multiobjective.StronglyDominates y ref),
      MeasureTheory.volume.real (Set.Icc y ref) = 0 := fun y hy ↦ by
    have hnot := (Finset.mem_filter.mp hy).2
    rw [Multiobjective.stronglyDominates_iff] at hnot; push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    rw [MeasureTheory.measureReal_def, Real.volume_Icc_pi, ENNReal.toReal_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hi₀), ENNReal.toReal_zero])
  have hunion_zero : MeasureTheory.volume.real E = 0 := le_antisymm
    ((MeasureTheory.measureReal_biUnion_finset_le _ _).trans_eq (Finset.sum_eq_zero hzero))
    MeasureTheory.measureReal_nonneg
  have hlt_top : MeasureTheory.volume (Multiobjective.dominatedRegion M' ref ∪ E) < ⊤ :=
    MeasureTheory.measure_union_lt_top (Multiobjective.volume_dominatedRegion_lt_top M' ref)
      ((MeasureTheory.measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun _ _ ↦ by
        rw [Real.volume_Icc_pi]; exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top))
  calc hvMetric M ref = MeasureTheory.volume.real (Multiobjective.dominatedRegion M ref) := rfl
    _ ≤ MeasureTheory.volume.real (Multiobjective.dominatedRegion M' ref ∪ E) :=
        MeasureTheory.measureReal_mono hsub hlt_top.ne
    _ ≤ MeasureTheory.volume.real (Multiobjective.dominatedRegion M' ref) +
        MeasureTheory.volume.real E := MeasureTheory.measureReal_union_le _ _
    _ = hvMetric M' ref := by rw [hunion_zero, add_zero]; rfl
/-- Nonnegativity of `hvMetric`. -/
theorem hvMetric_nonneg {m : ℕ} (M : Finset (Fin m → ℝ)) (ref : Fin m → ℝ) :
    0 ≤ hvMetric M ref := Multiobjective.hypervolume_nonneg M ref
/-- Empty-front hypervolume is `0`. -/
theorem hvMetric_empty {m : ℕ} (ref : Fin m → ℝ) :
    hvMetric (∅ : Finset (Fin m → ℝ)) ref = 0 := Multiobjective.hypervolume_empty ref
/-- Singleton hypervolume formula. -/
theorem hvMetric_singleton {m : ℕ} (y ref : Fin m → ℝ) :
    hvMetric ({y} : Finset (Fin m → ℝ)) ref = ∏ i, max 0 (ref i - y i) :=
  Multiobjective.hypervolume_singleton y ref
/-- Subset monotonicity of `hvMetric`. -/
theorem hvMetric_mono_subset {m : ℕ} {M₁ M₂ : Finset (Fin m → ℝ)} (h : M₁ ⊆ M₂)
    (ref : Fin m → ℝ) : hvMetric M₁ ref ≤ hvMetric M₂ ref :=
  Multiobjective.hypervolume_mono_subset h ref
/-- Reference-point monotonicity of `hvMetric`. -/
theorem hvMetric_mono_ref {m : ℕ} (M : Finset (Fin m → ℝ)) {ref₁ ref₂ : Fin m → ℝ}
    (h : ref₁ ≤ ref₂) : hvMetric M ref₁ ≤ hvMetric M ref₂ :=
  Multiobjective.hypervolume_mono_ref M h
/-- Strict positivity characterization of `hvMetric`. -/
theorem hvMetric_pos_iff {m : ℕ} {M : Finset (Fin m → ℝ)} {ref : Fin m → ℝ} :
    0 < hvMetric M ref ↔ ∃ y ∈ M, Multiobjective.StronglyDominates y ref :=
  Multiobjective.hypervolume_pos_iff

/-- Hypervolume Difference `HVD(F*, F̂) = HV(F*) - HV(F̂)` (`cas-sc-template.tex:718-721`). -/
noncomputable def hvdMetric {m : ℕ} (fStar fHat : Finset (Fin m → ℝ)) (ref : Fin m → ℝ) : ℝ :=
  hvMetric fStar ref - hvMetric fHat ref
/-- Function-level definitional equality for `hvdMetric`. -/
theorem hvdMetric_def {m : ℕ} :
    (hvdMetric : Finset (Fin m → ℝ) → Finset (Fin m → ℝ) → (Fin m → ℝ) → ℝ) =
      fun fStar fHat ref ↦ hvMetric fStar ref - hvMetric fHat ref := by rfl
/-- Evaluation formula for `hvdMetric`. -/
@[simp, grind =] theorem hvdMetric_apply {m : ℕ}
    (fStar fHat : Finset (Fin m → ℝ)) (ref : Fin m → ℝ) :
    hvdMetric fStar fHat ref = hvMetric fStar ref - hvMetric fHat ref := by rfl
/-- Self-difference vanishes: `hvdMetric M M ref = 0`. -/
theorem hvdMetric_self {m : ℕ} (M : Finset (Fin m → ℝ)) (ref : Fin m → ℝ) :
    hvdMetric M M ref = 0 := by simp [hvdMetric_apply]
/-- Additivity of `hvdMetric` under concatenation along `fMid`. -/
theorem hvdMetric_add {m : ℕ} (fStar fMid fHat : Finset (Fin m → ℝ)) (ref : Fin m → ℝ) :
    hvdMetric fStar fMid ref + hvdMetric fMid fHat ref = hvdMetric fStar fHat ref := by
  simp only [hvdMetric_apply]; ring
/-- Nonnegativity of `hvdMetric` whenever every learned point `y₁ ∈ fHat` is weakly dominated by
some reference Pareto point `y₂ ∈ fStar`. -/
theorem hvdMetric_nonneg_of_dominated {m : ℕ} {fStar fHat : Finset (Fin m → ℝ)}
    (hdom : ∀ y₁ ∈ fHat, ∃ y₂ ∈ fStar, y₂ ≤ y₁) (ref : Fin m → ℝ) :
    0 ≤ hvdMetric fStar fHat ref := by
  rw [hvdMetric_apply, sub_nonneg]
  exact Multiobjective.hypervolume_le_of_forall_exists_le hdom ref

/-- Negative `HVD` witness explaining Table 2 (`-0.00472`, `-0.00466`): when `fHat` is not
dominated by the finite reference sample `fStar` (even for mutually Pareto-incomparable fronts),
`hvdMetric fStar fHat ref` can be strictly negative. -/
theorem exists_hvdMetric_neg :
    ∃ (fStar fHat : Finset (Fin 2 → ℝ)) (ref : Fin 2 → ℝ),
      (∀ y₁ ∈ fStar, ∀ y₂ ∈ fHat, ¬ y₁ ≤ y₂ ∧ ¬ y₂ ≤ y₁) ∧ hvdMetric fStar fHat ref < 0 := by
  refine ⟨Multiobjective.hvSensitivityFrontA, Multiobjective.hvSensitivityFrontB,
    ![6 / 5, 6 / 5], fun y₁ hy₁ y₂ hy₂ ↦ ?_, by
      rw [hvdMetric_apply, hvMetric_apply, hvMetric_apply,
        Multiobjective.hypervolume_hvSensitivityFrontA_six_fifths,
        Multiobjective.hypervolume_hvSensitivityFrontB_six_fifths]; norm_num⟩
  rw [Multiobjective.mem_hvSensitivityFrontB_iff] at hy₂; subst hy₂
  rcases Multiobjective.mem_hvSensitivityFrontA_iff.mp hy₁ with rfl | rfl
  · exact ⟨fun h ↦ by have := h 1; norm_num at this, fun h ↦ by have := h 0; norm_num at this⟩
  · exact ⟨fun h ↦ by have := h 0; norm_num at this, fun h ↦ by have := h 1; norm_num at this⟩

end EvaluationMetrics

/-! ### 4. Appendix B.1: Multi-Task Learning (MTL) CPFL Formulation -/

section MultiTaskLearning

/-- Empirical multi-task loss vector `(1 / N) ∑_j L_i(y_j, g(x_j, θ))` over dataset
`data : Fin N → X × Y` (`cas-sc-template.tex:1131-1135`). -/
noncomputable def mtlEmpLoss {X Y Θ : Type*} {N m : ℕ} (loss : Y → Y → Fin m → ℝ)
    (g : X → Θ → Y) (data : Fin N → X × Y) (θ : Θ) (i : Fin m) : ℝ :=
  (∑ j : Fin N, loss (data j).2 (g (data j).1 θ) i) / N
/-- Function-level definitional equality for `mtlEmpLoss`. -/
theorem mtlEmpLoss_def {X Y Θ : Type*} {N m : ℕ} (loss : Y → Y → Fin m → ℝ)
    (g : X → Θ → Y) (data : Fin N → X × Y) : mtlEmpLoss loss g data =
      fun θ i ↦ (∑ j : Fin N, loss (data j).2 (g (data j).1 θ) i) / N := by rfl
/-- Coordinatewise evaluation formula for `mtlEmpLoss`. -/
@[simp, grind =] theorem mtlEmpLoss_apply {X Y Θ : Type*} {N m : ℕ} (loss : Y → Y → Fin m → ℝ)
    (g : X → Θ → Y) (data : Fin N → X × Y) (θ : Θ) (i : Fin m) :
    mtlEmpLoss loss g data θ i = (∑ j : Fin N, loss (data j).2 (g (data j).1 θ) i) / N := by rfl

/-- Pareto optimality for the empirical multi-task MOO problem `min_{θ ∈ Θ_adm} mtlEmpLoss`
(`cas-sc-template.tex:1133`). -/
def IsMtlParetoOptimal {X Y Θ : Type*} {N m : ℕ} (loss : Y → Y → Fin m → ℝ)
    (g : X → Θ → Y) (data : Fin N → X × Y) (Θ_adm : Set Θ) (θStar : Θ) : Prop :=
  θStar ∈ Multiobjective.paretoSet Θ_adm (mtlEmpLoss loss g data)
/-- Definitional equality for `IsMtlParetoOptimal`. -/
theorem isMtlParetoOptimal_def {X Y Θ : Type*} {N m : ℕ} (loss : Y → Y → Fin m → ℝ)
    (g : X → Θ → Y) (data : Fin N → X × Y) (Θ_adm : Set Θ) (θStar : Θ) :
    IsMtlParetoOptimal loss g data Θ_adm θStar =
      (θStar ∈ Multiobjective.paretoSet Θ_adm (mtlEmpLoss loss g data)) := by rfl
/-- Logical characterization of `IsMtlParetoOptimal`. -/
@[simp, grind =] theorem isMtlParetoOptimal_iff {X Y Θ : Type*} {N m : ℕ}
    {loss : Y → Y → Fin m → ℝ} {g : X → Θ → Y} {data : Fin N → X × Y}
    {Θ_adm : Set Θ} {θStar : Θ} : IsMtlParetoOptimal loss g data Θ_adm θStar ↔
      θStar ∈ Multiobjective.paretoSet Θ_adm (mtlEmpLoss loss g data) := by rfl

section MtlCpfl
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {p m : ℕ}

/-- Almost-sure feasibility for MTL CPFL under `Dir(α) × p_D` (`cas-sc-template.tex:1140-1143`).
-/
def IsMtlCpflFeasible (α : Fin m → ℝ) (pD : Measure (X × Y))
    (Θ_adm : Set (EuclideanSpace ℝ (Fin p))) (loss : Y → Y → Fin m → ℝ)
    (g : X → EuclideanSpace ℝ (Fin p) → Y) (b : Fin m → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ᵐ q ∂((TauCeti.Probability.dirichletMeasure α).prod pD),
    h q.1 ∈ Θ_adm ∧ loss q.2.2 (g q.2.1 (h q.1)) ≤ b
/-- Definitional equality for `IsMtlCpflFeasible`. -/
theorem isMtlCpflFeasible_def (α : Fin m → ℝ) (pD : Measure (X × Y))
    (Θ_adm : Set (EuclideanSpace ℝ (Fin p))) (loss : Y → Y → Fin m → ℝ)
    (g : X → EuclideanSpace ℝ (Fin p) → Y) (b : Fin m → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) :
    IsMtlCpflFeasible α pD Θ_adm loss g b h =
      (∀ᵐ q ∂((TauCeti.Probability.dirichletMeasure α).prod pD),
        h q.1 ∈ Θ_adm ∧ loss q.2.2 (g q.2.1 (h q.1)) ≤ b) := by rfl
/-- Logical characterization of `IsMtlCpflFeasible`. -/
@[simp, grind =] theorem isMtlCpflFeasible_iff {α : Fin m → ℝ} {pD : Measure (X × Y)}
    {Θ_adm : Set (EuclideanSpace ℝ (Fin p))} {loss : Y → Y → Fin m → ℝ}
    {g : X → EuclideanSpace ℝ (Fin p) → Y} {b : Fin m → ℝ}
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)} :
    IsMtlCpflFeasible α pD Θ_adm loss g b h ↔
      ∀ᵐ q ∂((TauCeti.Probability.dirichletMeasure α).prod pD),
        h q.1 ∈ Θ_adm ∧ loss q.2.2 (g q.2.1 (h q.1)) ≤ b := by rfl

/-- Expected shifted Chebyshev objective for MTL CPFL (`cas-sc-template.tex:1140`). -/
noncomputable def mtlCpflObjective [NeZero m] (α : Fin m → ℝ) (pD : Measure (X × Y))
    (a : Fin m → ℝ) (loss : Y → Y → Fin m → ℝ) (g : X → EuclideanSpace ℝ (Fin p) → Y)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∫ q, chebyshevShiftedObj q.1.ofLp a (fun θ ↦ loss q.2.2 (g q.2.1 θ)) (h q.1)
    ∂((TauCeti.Probability.dirichletMeasure α).prod pD)
/-- Function-level definitional equality for `mtlCpflObjective`. -/
theorem mtlCpflObjective_def [NeZero m] (α : Fin m → ℝ) (pD : Measure (X × Y))
    (a : Fin m → ℝ) (loss : Y → Y → Fin m → ℝ) (g : X → EuclideanSpace ℝ (Fin p) → Y) :
    mtlCpflObjective α pD a loss g = fun h ↦
      ∫ q, chebyshevShiftedObj q.1.ofLp a (fun θ ↦ loss q.2.2 (g q.2.1 θ)) (h q.1)
        ∂((TauCeti.Probability.dirichletMeasure α).prod pD) := by rfl
/-- Pointwise evaluation formula for `mtlCpflObjective`. -/
@[simp, grind =] theorem mtlCpflObjective_apply [NeZero m] (α : Fin m → ℝ) (pD : Measure (X × Y))
    (a : Fin m → ℝ) (loss : Y → Y → Fin m → ℝ) (g : X → EuclideanSpace ℝ (Fin p) → Y)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) :
    mtlCpflObjective α pD a loss g h =
      ∫ q, chebyshevShiftedObj q.1.ofLp a (fun θ ↦ loss q.2.2 (g q.2.1 θ)) (h q.1)
        ∂((TauCeti.Probability.dirichletMeasure α).prod pD) := by rfl

/-- Global optimality predicate for MTL CPFL (`cas-sc-template.tex:1140-1143`). -/
def IsMtlCpflOptimal [NeZero m] (α : Fin m → ℝ) (pD : Measure (X × Y))
    (Θ_adm : Set (EuclideanSpace ℝ (Fin p))) (loss : Y → Y → Fin m → ℝ)
    (g : X → EuclideanSpace ℝ (Fin p) → Y) (a b : Fin m → ℝ)
    (hStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) : Prop :=
  Measurable hStar ∧ IsMtlCpflFeasible α pD Θ_adm loss g b hStar ∧
    Integrable (fun q ↦ chebyshevShiftedObj q.1.ofLp a (fun θ ↦ loss q.2.2 (g q.2.1 θ))
      (hStar q.1)) ((TauCeti.Probability.dirichletMeasure α).prod pD) ∧
    ∀ h, Measurable h → IsMtlCpflFeasible α pD Θ_adm loss g b h →
      Integrable (fun q ↦ chebyshevShiftedObj q.1.ofLp a (fun θ ↦ loss q.2.2 (g q.2.1 θ))
        (h q.1)) ((TauCeti.Probability.dirichletMeasure α).prod pD) →
      mtlCpflObjective α pD a loss g hStar ≤ mtlCpflObjective α pD a loss g h
/-- Definitional equality for `IsMtlCpflOptimal`. -/
theorem isMtlCpflOptimal_def [NeZero m] (α : Fin m → ℝ) (pD : Measure (X × Y))
    (Θ_adm : Set (EuclideanSpace ℝ (Fin p))) (loss : Y → Y → Fin m → ℝ)
    (g : X → EuclideanSpace ℝ (Fin p) → Y) (a b : Fin m → ℝ)
    (hStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) :
    IsMtlCpflOptimal α pD Θ_adm loss g a b hStar =
      (Measurable hStar ∧ IsMtlCpflFeasible α pD Θ_adm loss g b hStar ∧
        Integrable (fun q ↦ chebyshevShiftedObj q.1.ofLp a (fun θ ↦ loss q.2.2 (g q.2.1 θ))
          (hStar q.1)) ((TauCeti.Probability.dirichletMeasure α).prod pD) ∧
        ∀ h, Measurable h → IsMtlCpflFeasible α pD Θ_adm loss g b h →
          Integrable (fun q ↦ chebyshevShiftedObj q.1.ofLp a (fun θ ↦ loss q.2.2 (g q.2.1 θ))
            (h q.1)) ((TauCeti.Probability.dirichletMeasure α).prod pD) →
          mtlCpflObjective α pD a loss g hStar ≤ mtlCpflObjective α pD a loss g h) := by rfl
/-- Logical characterization of `IsMtlCpflOptimal`. -/
@[simp, grind =] theorem isMtlCpflOptimal_iff [NeZero m] {α : Fin m → ℝ} {pD : Measure (X × Y)}
    {Θ_adm : Set (EuclideanSpace ℝ (Fin p))} {loss : Y → Y → Fin m → ℝ}
    {g : X → EuclideanSpace ℝ (Fin p) → Y} {a b : Fin m → ℝ}
    {hStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)} :
    IsMtlCpflOptimal α pD Θ_adm loss g a b hStar ↔
      Measurable hStar ∧ IsMtlCpflFeasible α pD Θ_adm loss g b hStar ∧
        Integrable (fun q ↦ chebyshevShiftedObj q.1.ofLp a (fun θ ↦ loss q.2.2 (g q.2.1 θ))
          (hStar q.1)) ((TauCeti.Probability.dirichletMeasure α).prod pD) ∧
        ∀ h, Measurable h → IsMtlCpflFeasible α pD Θ_adm loss g b h →
          Integrable (fun q ↦ chebyshevShiftedObj q.1.ofLp a (fun θ ↦ loss q.2.2 (g q.2.1 θ))
            (h q.1)) ((TauCeti.Probability.dirichletMeasure α).prod pD) →
          mtlCpflObjective α pD a loss g hStar ≤ mtlCpflObjective α pD a loss g h := by rfl

/-- Lifting a.e. pointwise Chebyshev minimizers under `Dir(α) × p_D` to `IsMtlCpflOptimal`. -/
theorem isMtlCpflOptimal_of_ae_isMinOn [NeZero m] {α : Fin m → ℝ} {pD : Measure (X × Y)}
    {Θ_adm : Set (EuclideanSpace ℝ (Fin p))} {loss : Y → Y → Fin m → ℝ}
    {g : X → EuclideanSpace ℝ (Fin p) → Y} {a b : Fin m → ℝ}
    {hStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)} (hm : Measurable hStar)
    (hf : IsMtlCpflFeasible α pD Θ_adm loss g b hStar)
    (hi : Integrable (fun q ↦ chebyshevShiftedObj q.1.ofLp a (fun θ ↦ loss q.2.2 (g q.2.1 θ))
      (hStar q.1)) ((TauCeti.Probability.dirichletMeasure α).prod pD))
    (hmin : ∀ᵐ q ∂((TauCeti.Probability.dirichletMeasure α).prod pD),
      IsMinOn (chebyshevShiftedObj q.1.ofLp a (fun θ ↦ loss q.2.2 (g q.2.1 θ)))
        {θ ∈ Θ_adm | loss q.2.2 (g q.2.1 θ) ≤ b} (hStar q.1)) :
    IsMtlCpflOptimal α pD Θ_adm loss g a b hStar := by
  refine ⟨hm, hf, hi, fun h _ hf_h hi_h ↦ ?_⟩
  rw [mtlCpflObjective_apply, mtlCpflObjective_apply]
  refine integral_mono_ae hi hi_h ?_
  filter_upwards [hmin, hf_h] with q hq_min hq_feas; exact hq_min hq_feas

/-- Almost-sure samplewise weak Pareto efficiency for MTL CPFL minimizers. -/
theorem mtlCpfl_weakPareto_of_ae_isMinOn [NeZero m] {α : Fin m → ℝ} {pD : Measure (X × Y)}
    {Θ_adm : Set (EuclideanSpace ℝ (Fin p))} {loss : Y → Y → Fin m → ℝ}
    {g : X → EuclideanSpace ℝ (Fin p) → Y} {a b : Fin m → ℝ}
    {hStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
    (hf : IsMtlCpflFeasible α pD Θ_adm loss g b hStar)
    (hmin : ∀ᵐ q ∂((TauCeti.Probability.dirichletMeasure α).prod pD),
      IsMinOn (chebyshevShiftedObj q.1.ofLp a (fun θ ↦ loss q.2.2 (g q.2.1 θ)))
        {θ ∈ Θ_adm | loss q.2.2 (g q.2.1 θ) ≤ b} (hStar q.1)) :
    ∀ᵐ q ∂((TauCeti.Probability.dirichletMeasure α).prod pD),
      hStar q.1 ∈ Multiobjective.weakParetoSet Θ_adm (fun θ ↦ loss q.2.2 (g q.2.1 θ)) := by
  have hpos : ∀ᵐ q ∂((TauCeti.Probability.dirichletMeasure α).prod pD), ∀ i, 0 < q.1 i :=
    (Measure.quasiMeasurePreserving_fst (μ := TauCeti.Probability.dirichletMeasure α)
      (ν := pD)).ae (TauCeti.Probability.ae_pos_dirichletMeasure (a := α))
  filter_upwards [hf, hmin, hpos] with q ⟨hθ, hloss⟩ hq_min hq_pos
  exact isWeaklyEfficient_of_isMinOn_chebyshevShiftedObj_upper hθ hloss hq_pos hq_min

end MtlCpfl

/-- Empirical uniform probability measure `(1 / N) ∑_{j=1}^N δ_{data j}` on a supervised
dataset `data : Fin N → D` (`cas-sc-template.tex:1131, 1140`). -/
noncomputable def empiricalDatasetMeasure {D : Type*} [MeasurableSpace D] (N : ℕ)
    (data : Fin N → D) : Measure D :=
  (ENNReal.ofReal ((N : ℝ)⁻¹)) • ∑ j : Fin N, Measure.dirac (data j)
/-- Definitional equality for `empiricalDatasetMeasure`. -/
theorem empiricalDatasetMeasure_def {D : Type*} [MeasurableSpace D] (N : ℕ) (data : Fin N → D) :
    empiricalDatasetMeasure N data =
      (ENNReal.ofReal ((N : ℝ)⁻¹)) • ∑ j : Fin N, Measure.dirac (data j) := by rfl
/-- When `N = 0`, `empiricalDatasetMeasure 0 data` is the zero measure. -/
@[simp] theorem empiricalDatasetMeasure_zero {D : Type*} [MeasurableSpace D] (data : Fin 0 → D) :
    empiricalDatasetMeasure 0 data = 0 := by simp [empiricalDatasetMeasure_def]

private lemma finset_sum_dirac_univ {D : Type*} [MeasurableSpace D] {N : ℕ}
    (data : Fin N → D) (s : Finset (Fin N)) :
    (∑ j ∈ s, Measure.dirac (data j)) Set.univ = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), ih]
    simp [hj, add_comm]

/-- Whenever `0 < N`, `empiricalDatasetMeasure N data` is a probability measure. -/
theorem isProbabilityMeasure_empiricalDatasetMeasure {D : Type*} [MeasurableSpace D]
    {N : ℕ} (hN : 0 < N) (data : Fin N → D) :
    IsProbabilityMeasure (empiricalDatasetMeasure N data) := by
  refine ⟨?_⟩; have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [empiricalDatasetMeasure_def, smul_apply, smul_eq_mul, finset_sum_dirac_univ]
  simp only [Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hNr.le), inv_mul_cancel₀ hNr.ne', ENNReal.ofReal_one]

private lemma integrable_finset_sum_dirac {D E : Type*} [MeasurableSpace D]
    [NormedAddCommGroup E] {N : ℕ} (data : Fin N → D) {φ : D → E}
    (hφ : StronglyMeasurable φ) (s : Finset (Fin N)) :
    Integrable φ (∑ j ∈ s, Measure.dirac (data j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero_measure
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]; exact (integrable_dirac' hφ eNorm_lt_top).add_measure ih

private lemma integral_finset_sum_dirac {D E : Type*} [MeasurableSpace D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {N : ℕ} (data : Fin N → D)
    {φ : D → E} (hφ : StronglyMeasurable φ) (s : Finset (Fin N)) :
    ∫ d, φ d ∂(∑ j ∈ s, Measure.dirac (data j)) = ∑ j ∈ s, φ (data j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, integral_add_measure
      (integrable_dirac' hφ eNorm_lt_top) (integrable_finset_sum_dirac data hφ s),
      integral_dirac' φ (data j) hφ, ih]

/-- Integrability of any strongly measurable function under `empiricalDatasetMeasure N data`. -/
theorem integrable_empiricalDatasetMeasure {D E : Type*} [MeasurableSpace D]
    [NormedAddCommGroup E] {N : ℕ} (data : Fin N → D) {φ : D → E}
    (hφ : StronglyMeasurable φ) : Integrable φ (empiricalDatasetMeasure N data) := by
  rw [empiricalDatasetMeasure_def]
  exact (integrable_finset_sum_dirac data hφ Finset.univ).smul_measure ENNReal.ofReal_lt_top.ne

/-- Exact reduction of expectation under `empiricalDatasetMeasure N data` to the empirical mean
`(∑ j, φ (data j)) / N`. -/
theorem integral_empiricalDatasetMeasure {D : Type*} [MeasurableSpace D] {N : ℕ}
    (data : Fin N → D) {φ : D → ℝ} (hφ : StronglyMeasurable φ) :
    ∫ d, φ d ∂empiricalDatasetMeasure N data = (∑ j : Fin N, φ (data j)) / N := by
  rw [empiricalDatasetMeasure_def, integral_smul_measure,
    integral_finset_sum_dirac data hφ Finset.univ, smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg N)), div_eq_inv_mul]

/-- Exact bridge between population expectation under `empiricalDatasetMeasure N data` and
`mtlEmpLoss`. -/
theorem integral_empiricalDatasetMeasure_mtlLoss {X Y Θ : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {N m : ℕ} (loss : Y → Y → Fin m → ℝ) (g : X → Θ → Y)
    (data : Fin N → X × Y) (θ : Θ) (i : Fin m)
    (hm : StronglyMeasurable (fun xy : X × Y ↦ loss xy.2 (g xy.1 θ) i)) :
    ∫ xy, loss xy.2 (g xy.1 θ) i ∂empiricalDatasetMeasure N data = mtlEmpLoss loss g data θ i :=
  integral_empiricalDatasetMeasure data hm

/-- Weak Pareto efficiency of empirical-loss Chebyshev minimizers (`mtlEmpLoss`) under
`dirichletMeasure α`. -/
theorem mtlEmpLoss_weakPareto_of_ae_isMinOn {X Y : Type*} {N p m : ℕ} [NeZero m]
    {α : Fin m → ℝ} {Θ_adm : Set (EuclideanSpace ℝ (Fin p))} {loss : Y → Y → Fin m → ℝ}
    {g : X → EuclideanSpace ℝ (Fin p) → Y} {data : Fin N → X × Y} {a b : Fin m → ℝ}
    {hStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
    (hf : ∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α,
      hStar r ∈ Θ_adm ∧ mtlEmpLoss loss g data (hStar r) ≤ b)
    (hmin : ∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α,
      IsMinOn (chebyshevShiftedObj r.ofLp a (mtlEmpLoss loss g data))
        {θ ∈ Θ_adm | mtlEmpLoss loss g data θ ≤ b} (hStar r)) :
    ∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α,
      hStar r ∈ Multiobjective.weakParetoSet Θ_adm (mtlEmpLoss loss g data) :=
  (thm4_4_remark_ae_smop_of_dirichlet (isLpFeasible_iff.mpr hf) hmin).1.mono fun _ hr ↦ hr.1

end MultiTaskLearning

/-! ### 5. Joint Section 5 & 6.1 Non-Vacuity Witness on Disconnected `ZDT3` -/

section DisconnectedWitness

private noncomputable def zdt3JointEmbedIn (i : Fin 4) : NeuralNetwork.AffineLayer 1 2 :=
  if i = 2 then ⟨![![4], ![0]], 0⟩ else ⟨0, 0⟩
private lemma zdt3JointEmbedIn_eval (r a : Fin 2 → ℝ) (i : Fin 4) :
    (zdt3JointEmbedIn i).eval (fun _ ↦ concatPrefBounds r a i) =
      if i = 2 then ![4 * a 0, 0] else 0 := by
  by_cases hi : i = 2
  · subst hi
    have hc : concatPrefBounds r a 2 = a 0 :=
      (congrArg (concatPrefBounds r a)
        (Fin.ext rfl : (2 : Fin 4) = Fin.natAdd 2 (0 : Fin 2))).trans
          (concatPrefBounds_apply_right r a 0)
    ext k; fin_cases k <;>
      simp [zdt3JointEmbedIn, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, hc]
  · ext k; simp [zdt3JointEmbedIn, hi, NeuralNetwork.AffineLayer.eval_apply]
private noncomputable def zdt3JointModel : JointHyperTrans 2 2 2 1 4 2 :=
  ⟨⟨zdt3JointEmbedIn, [], ⟨1, 0⟩⟩⟩
private noncomputable def zdt3ExpertTB : NeuralNetwork.TransformerBlock 2 2 1 4 :=
  ⟨fun _ _ _ ↦ 1, fun _ _ _ ↦ 1, fun _ _ _ ↦ 1, fun _ _ _ ↦ 1,
    ⟨⟨Matrix.of fun _ _ ↦ 1, 0⟩, ⟨Matrix.of fun _ _ ↦ 1, 0⟩⟩⟩
private noncomputable def zdt3ExpertBlock : HyperTransBlock 2 2 1 4 := ⟨zdt3ExpertTB⟩
private noncomputable def zdt3ExpertBackbone : HyperTransPipeline 2 2 2 1 4 2 :=
  ⟨fun _ ↦ ⟨Matrix.of fun _ _ ↦ 1, 0⟩, [zdt3ExpertBlock], ⟨Matrix.of fun _ _ ↦ 1, 0⟩⟩
private noncomputable def zdt3ExpertChains : Fin 2 → NeuralNetwork.ANNChain 2 2
  | 0 => .cons (⟨Matrix.of fun _ _ ↦ 1, 0⟩ : NeuralNetwork.AffineLayer 2 2)
      (.single ⟨0, ![0, 0]⟩)
  | 1 => .cons (⟨Matrix.of fun _ _ ↦ 1, 0⟩ : NeuralNetwork.AffineLayer 2 2)
      (.single ⟨0, ![1 / 4, 0]⟩)
private noncomputable def zdt3ExpertModel : ExpertHyperTrans 2 2 2 1 4 2 2 :=
  ⟨zdt3ExpertBackbone, zdt3ExpertChains⟩
private lemma zdt3JointModel_eval (act : ℝ → ℝ) (r : EuclideanSpace ℝ (Fin 2)) (a : Fin 2 → ℝ) :
    zdt3JointModel.eval act r a = WithLp.toLp 2 ![a 0, 0] := by
  ext j
  rw [JointHyperTrans.eval_apply, HyperTransPipeline.eval_apply,
    show HyperTransBlock.evalStack act zdt3JointModel.pipeline.blocks
      (zdt3JointModel.pipeline.embed (concatPrefBounds r.ofLp a)) =
      zdt3JointModel.pipeline.embed (concatPrefBounds r.ofLp a) from
      HyperTransBlock.evalStack_nil act _]
  have hpool0 : HyperTransPipeline.poolMean
      (zdt3JointModel.pipeline.embed (concatPrefBounds r.ofLp a)) 0 = a 0 := by
    rw [HyperTransPipeline.poolMean_apply, show (∑ i : Fin 4,
      zdt3JointModel.pipeline.embed (concatPrefBounds r.ofLp a) i 0) = 4 * a 0 from by
        simp only [HyperTransPipeline.embed_apply, zdt3JointModel]
        rw [Fin.sum_univ_four]; simp only [zdt3JointEmbedIn_eval]; norm_num]; ring
  have hpool1 : HyperTransPipeline.poolMean
      (zdt3JointModel.pipeline.embed (concatPrefBounds r.ofLp a)) 1 = 0 := by
    rw [HyperTransPipeline.poolMean_apply, show (∑ i : Fin 4,
      zdt3JointModel.pipeline.embed (concatPrefBounds r.ofLp a) i 1) = 0 from by
        simp only [HyperTransPipeline.embed_apply, zdt3JointModel]
        rw [Fin.sum_univ_four]; simp only [zdt3JointEmbedIn_eval]; norm_num, zero_div]
  rw [show zdt3JointModel.pipeline.outProj = ⟨1, 0⟩ from rfl,
    NeuralNetwork.AffineLayer.eval_apply, Matrix.one_mulVec]
  dsimp only; rw [Pi.zero_apply, add_zero]
  fin_cases j <;> [exact hpool0; exact hpool1]
private lemma zdt3ExpertModel_eval_zero (act : ℝ → ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    zdt3ExpertModel.evalOneHot act 0 r = 0 := by
  rw [ExpertHyperTrans.evalOneHot_eq_expert]; ext j
  fin_cases j <;> simp [zdt3ExpertModel, zdt3ExpertChains, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply]
private lemma zdt3ExpertModel_eval_one (act : ℝ → ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    zdt3ExpertModel.evalOneHot act 1 r =
      (1 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  rw [ExpertHyperTrans.evalOneHot_eq_expert]; ext j
  fin_cases j <;> simp [zdt3ExpertModel, zdt3ExpertChains, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply]

private lemma zdt3ExpertBackbone_nonconstant :
    zdt3ExpertBackbone.eval NeuralNetwork.relu ![0, 0] ≠
      zdt3ExpertBackbone.eval NeuralNetwork.relu ![1, 0] := by
  intro heq; have h0 := congr_fun heq 0
  have hstack : ∀ X : Fin 2 → Fin 2 → ℝ,
      HyperTransBlock.evalStack NeuralNetwork.relu zdt3ExpertBackbone.blocks X =
        zdt3ExpertTB.eval X := fun X ↦ by
    dsimp [zdt3ExpertBackbone, zdt3ExpertBlock]
    rw [HyperTransBlock.evalStack_cons, HyperTransBlock.evalStack_nil, HyperTransBlock.eval_relu]
  have hemb0 : zdt3ExpertBackbone.embed ![0, 0] = 0 := by
    ext i j; fin_cases i <;> simp [zdt3ExpertBackbone, Matrix.mulVec, dotProduct]
  have hz : zdt3ExpertBackbone.eval NeuralNetwork.relu ![0, 0] 0 = 0 := by
    rw [HyperTransPipeline.eval_apply, hstack, NeuralNetwork.TransformerBlock.eval_def,
      show zdt3ExpertTB.attnSublayer (zdt3ExpertBackbone.embed ![0, 0]) = 0 from by
        ext i s; simp [zdt3ExpertTB, Function.multiHeadAttention_apply,
          Function.selfAttention_apply, hemb0]]
    simp [zdt3ExpertBackbone, zdt3ExpertTB, Matrix.mulVec, dotProduct, NeuralNetwork.relu_zero]
  have hattn_ge : ∀ i s, zdt3ExpertBackbone.embed ![1, 0] i s ≤
      zdt3ExpertTB.attnSublayer (zdt3ExpertBackbone.embed ![1, 0]) i s := fun i s ↦ by
    rw [NeuralNetwork.TransformerBlock.attnSublayer_apply, le_add_iff_nonneg_right,
      Function.multiHeadAttention_apply]
    refine Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_
      (by simp [zdt3ExpertTB])
    rw [Function.selfAttention_apply]
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (Function.attentionWeight_nonneg _ _ _ _ _ _)
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg ?_ (by simp [zdt3ExpertTB]))
    fin_cases j <;> simp [zdt3ExpertBackbone, Matrix.mulVec, dotProduct]
  have hffn_nn : ∀ Y : Fin 2 → ℝ, ∀ s : Fin 2,
      0 ≤ zdt3ExpertTB.ffn.eval NeuralNetwork.relu Y s := fun Y s ↦ by
    simp [zdt3ExpertTB, Matrix.mulVec, dotProduct, NeuralNetwork.relu_nonneg]
  have hblk_nn : ∀ i s, 0 ≤ zdt3ExpertTB.eval (zdt3ExpertBackbone.embed ![1, 0]) i s :=
    fun i s ↦ by
      rw [NeuralNetwork.TransformerBlock.eval_apply]
      exact add_nonneg ((show 0 ≤ zdt3ExpertBackbone.embed ![1, 0] i s from by
        fin_cases i <;> simp [zdt3ExpertBackbone, Matrix.mulVec, dotProduct]).trans
        (hattn_ge i s)) (hffn_nn _ s)
  have hblk00 : 1 ≤ zdt3ExpertTB.eval (zdt3ExpertBackbone.embed ![1, 0]) 0 0 := by
    rw [NeuralNetwork.TransformerBlock.eval_apply]
    linarith [show zdt3ExpertBackbone.embed ![1, 0] 0 0 = 1 from by
      simp [zdt3ExpertBackbone, Matrix.mulVec, dotProduct], hattn_ge 0 0,
      hffn_nn (zdt3ExpertTB.attnSublayer (zdt3ExpertBackbone.embed ![1, 0]) 0) 0]
  have hpos : 0 < zdt3ExpertBackbone.eval NeuralNetwork.relu ![1, 0] 0 := by
    rw [HyperTransPipeline.eval_apply, hstack, show zdt3ExpertBackbone.outProj =
        ⟨Matrix.of fun _ _ ↦ 1, 0⟩ from rfl, NeuralNetwork.AffineLayer.eval_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, add_zero, one_mul,
      Fin.sum_univ_two, Fin.isValue, HyperTransPipeline.poolMean_apply, Nat.cast_ofNat]
    linarith [hblk00, hblk_nn 0 1, hblk_nn 1 0, hblk_nn 1 1]
  linarith [hz, hpos]

/-- **Joint Section 5 & Section 6.1 non-vacuity witness on disconnected `ZDT3`**:
exhibits a nontrivial `JointHyperTrans` (`(2 + 2)` inputs, `ContDiff ℝ ⊤`), a nontrivial
2-expert `ExpertHyperTrans` (`ContDiff ℝ ⊤`, nonconstant backbone, routed via `oneHotGate`),
the probability measure `jointPrefMeasure ![1, 1]`, matched outputs on two distinct disconnected
components of `Multiobjective.paretoFront (zdtBoxSet 2) zdt3Obj` separated by `{y | y 0 < 3 / 20}`
and `{y | 3 / 20 < y 0}`, zero `meanEuclidDist`, exact `hvMetric M ![1, 2] = 25 / 16`, and
`hvdMetric M M ![1, 2] = 0`. -/
theorem exists_disconnected_hyperTrans_joint_witness :
    let α : Fin 2 → ℝ := ![1, 1]
    let y0 : Fin 2 → ℝ := ![0, 1]
    let y1 : Fin 2 → ℝ := ![1 / 4, 1 / 4]
    let ref : Fin 2 → ℝ := ![1, 2]
    let U : Set (Fin 2 → ℝ) := {y | y 0 < 3 / 20}
    let V : Set (Fin 2 → ℝ) := {y | 3 / 20 < y 0}
    let M : Finset (Fin 2 → ℝ) := {y0, y1}
    IsProbabilityMeasure (jointPrefMeasure α) ∧
      ¬ IsConnected (Multiobjective.paretoFront (zdtBoxSet 2) zdt3Obj) ∧
      IsOpen U ∧ IsOpen V ∧
      Multiobjective.paretoFront (zdtBoxSet 2) zdt3Obj ⊆ U ∪ V ∧
      Disjoint U V ∧ y0 ∈ U ∧ y1 ∈ V ∧
      y0 ∈ Multiobjective.paretoFront (zdtBoxSet 2) zdt3Obj ∧
      y1 ∈ Multiobjective.paretoFront (zdtBoxSet 2) zdt3Obj ∧
      ∃ (J : JointHyperTrans 2 2 2 1 4 2) (E : ExpertHyperTrans 2 2 2 1 4 2 2),
        ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℝ) ↦ J.eval gelu p.1 p.2) ∧
        (E.backbone.blocks.length = 1 ∧
          E.backbone.eval NeuralNetwork.relu ![0, 0] ≠
            E.backbone.eval NeuralNetwork.relu ![1, 0]) ∧
        (∀ id, ContDiff ℝ ⊤ (E.evalOneHot gelu id)) ∧
        (∀ r : EuclideanSpace ℝ (Fin 2),
          J.eval gelu r y0 ≠ J.eval gelu r y1 ∧
          E.evalOneHot gelu 0 r = J.eval gelu r y0 ∧
          E.evalOneHot gelu 1 r = J.eval gelu r y1 ∧
          zdt3Obj (E.evalOneHot gelu 0 r) = y0 ∧
          zdt3Obj (E.evalOneHot gelu 1 r) = y1 ∧
          meanEuclidDist ![WithLp.toLp 2 y0, WithLp.toLp 2 y1]
            (fun id : Fin 2 ↦ WithLp.toLp 2 (zdt3Obj (E.evalOneHot gelu id r))) = 0) ∧
        hvMetric M ref = 25 / 16 ∧ 0 < hvMetric M ref ∧ hvdMetric M M ref = 0 := by
  intro α y0 y1 ref U V M
  obtain ⟨_, _, hy0, hy1, _, hgap⟩ := zdt3_paretoFront_disconnected_witness (n := 2) le_rfl
  have hz0 : zdt3Obj (0 : EuclideanSpace ℝ (Fin 2)) = y0 := by
    ext i; fin_cases i <;> simp [y0, zdt3Obj_apply]
  have hz1 : zdt3Obj ((1 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = y1 := by
    have hsq4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [zdt3Obj_apply, show coord ((1 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 =
        1 / 4 from by simp,
      show zdtG ((1 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 from by
        rw [zdtG_apply, Fin.sum_univ_two]; simp [PiLp.smul_apply], div_one, one_mul,
      show 10 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_div_two, hsq4]
    ext i; fin_cases i <;> norm_num [y1]
  have hsup : y0 ⊔ y1 = ![1 / 4, 1] := by ext i; fin_cases i <;> simp [y0, y1]; norm_num
  have hhv : hvMetric M ref = 25 / 16 := by
    classical
    rw [hvMetric_apply, show M = insert y0 ({y1} : Finset (Fin 2 → ℝ)) from by ext y; simp [M],
      Multiobjective.hypervolume_pair,
      Multiobjective.hypervolume_singleton_of_le (by intro i; fin_cases i <;> norm_num [y0, ref]),
      Multiobjective.hypervolume_singleton_of_le (by intro i; fin_cases i <;> norm_num [y1, ref]),
      Multiobjective.hypervolume_singleton_of_le
        (by rw [hsup]; intro i; fin_cases i <;> norm_num [ref]), hsup]
    simp only [Fin.prod_univ_two, y0, y1, ref, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨isProbabilityMeasure_jointPrefMeasure
      (Fin.forall_fin_two.mpr ⟨by norm_num [α], by norm_num [α]⟩),
    not_isConnected_paretoFront_zdt3 (n := 2) le_rfl,
    isOpen_lt (continuous_apply 0) continuous_const,
    isOpen_lt continuous_const (continuous_apply 0),
    fun y hy ↦ by
      rcases lt_trichotomy (y 0) (3 / 20) with h | h | h <;>
        [exact Or.inl h; exact absurd ⟨by linarith, by linarith⟩ (hgap y hy); exact Or.inr h],
    Set.disjoint_left.mpr fun y hU hV ↦ lt_asymm (show y 0 < 3 / 20 from hU)
      (show 3 / 20 < y 0 from hV),
    by change y0 0 < 3 / 20; norm_num [y0], by change 3 / 20 < y1 0; norm_num [y1], hy0, hy1,
    zdt3JointModel, zdt3ExpertModel, zdt3JointModel.contDiff_eval_gelu zero_lt_two,
    ⟨rfl, zdt3ExpertBackbone_nonconstant⟩,
    fun id ↦ zdt3ExpertModel.contDiff_evalOneHot_gelu zero_lt_two id, fun r ↦ ?_,
    hhv, by linarith [hhv], hvdMetric_self M ref⟩
  have hJ0 : zdt3JointModel.eval gelu r y0 = 0 := by
    rw [zdt3JointModel_eval]; ext i; fin_cases i <;> simp [y0]
  have hJ1 : zdt3JointModel.eval gelu r y1 =
      (1 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    rw [zdt3JointModel_eval]; ext i; fin_cases i <;> simp [y1]
  have hfz0 : zdt3Obj (zdt3ExpertModel.evalOneHot gelu 0 r) = y0 := by
    rw [zdt3ExpertModel_eval_zero, hz0]
  have hfz1 : zdt3Obj (zdt3ExpertModel.evalOneHot gelu 1 r) = y1 := by
    rw [zdt3ExpertModel_eval_one, hz1]
  have hmed : meanEuclidDist ![WithLp.toLp 2 y0, WithLp.toLp 2 y1]
      (fun id : Fin 2 ↦ WithLp.toLp 2 (zdt3Obj (zdt3ExpertModel.evalOneHot gelu id r))) = 0 := by
    rw [show (fun id : Fin 2 ↦ WithLp.toLp 2 (zdt3Obj (zdt3ExpertModel.evalOneHot gelu id r))) =
        ![WithLp.toLp 2 y0, WithLp.toLp 2 y1] from by
      funext id; fin_cases id <;> [exact congrArg (WithLp.toLp 2) hfz0;
        exact congrArg (WithLp.toLp 2) hfz1], meanEuclidDist_self]
  have hne : zdt3JointModel.eval gelu r y0 ≠ zdt3JointModel.eval gelu r y1 := fun h ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [hJ0, hJ1] at hc; norm_num at hc
  exact ⟨hne, by rw [zdt3ExpertModel_eval_zero, hJ0], by rw [zdt3ExpertModel_eval_one, hJ1],
    hfz0, hfz1, hmed⟩

end DisconnectedWitness

end Papers.arxiv_2402_05955
