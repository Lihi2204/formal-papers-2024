module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathima Zarin Faizal, Asuman Ozdaglar,
   Martin J. Wainwright, "Finite-Sample Guarantees for Learning Dynamics in Zero-Sum Polymatrix
   Games", arXiv:2407.20128, https://arxiv.org/abs/2407.20128. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20128.Defs
public import Papers.arxiv_2407_20128.MinimalInfoBounds
public import Papers.arxiv_2407_20128.MinimalInfoComplexity

import Papers.arxiv_2407_20128.FullInfo
import Papers.arxiv_2407_20128.MinimalInfoDrift
import Papers.arxiv_2407_20128.SpectralNorm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Tactic.Linarith

/-!
# Stochastic Trajectory Realization, Joint Non-Vacuity, and Minimal-Information Errata Witnesses

Formalizes four capstone components for the minimal-information analysis of Faizal, Ozdaglar, and
Wainwright (`arXiv:2407.20128v3`):

1. `exists_isAlgPartialProcess`: canonical Ionescu–Tulcea realization
   (`ProbabilityTheory.Kernel.traj` on `MeasureTheory.Filtration.piLE`) of `IsAlgPartialProcess`
   for any polymatrix game `R`, temperature `τ`, stepsizes `(α, β)` with `β (k + 1) ∈ [0, 1]`,
   and initial profile `(π₀, q₀)`.
2. `nonvacuity_thmMinInfoPoly_and_thmMinInfo`: joint non-vacuity witness on the dominant-action
   game `!![1, 1; -1, -1]` (where `nashGap R π₀ = 1 > ε = 1 / 2`, forcing `1 ≤ K`) realizing all
   four schedules of `thmMinInfoPoly_const`, `thmMinInfoPoly_invPoly`, `thmMinInfo_const`, and
   `thmMinInfo_invPoly` with explicit `π 0 = uniformProfile`, `q 0 = 0`, `α`, `β`, `k₀`, and
   `1 ≤ K` under standard Lean axioms.
3. `erratum_thmMinInfo_missing_T1_and_eta_to_one`: stochastic-process counterexamples to the
   omitted `max 0` guard (`3 * T₁ < ε`), omitted `(1 + k₀)^(1 - η)` offset (`η → 1⁻` on a game
   with `nashGap R π₀ = 1 > ε`), and omitted `T₁^(1 + ν)` factor in `\label{ThmMinInfoPoly}` and
   `\label{ThmMinInfo}`.
4. `erratum_lemUpperBound_e_factor`: strict `AlgPartial` stochastic-process counterexamples
   (`π 0 = uniformProfile`, `q 0 = 0`, `α (k + 1) = β (k + 1) / timescaleSep R r τ`) to the
   misplaced `e` factors in `\label{LemUpperBound_general}(b)` (lines 2976–2985, 3396),
   `\label{LemUpperBound}(b)` (line 1845), and `\label{LemUpperBoundFull}(b)` (line 2945).
-/

noncomputable section

open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2407_20128

public section

/-! ### 1. Ionescu–Tulcea Stochastic Trajectory Realization -/

section TrajectoryRealization

universe u v

private def partialStepPair {ι : Type u} {A : ι → Type v}
    [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (α β : ℕ → ℝ)
    (π₀ q₀ : ∀ i, A i → ℝ) :
    (k : ℕ) → (Π _ : Finset.Iic k, (∀ i, A i)) → ((∀ i, A i → ℝ) × (∀ i, A i → ℝ))
  | 0, _ => (π₀, q₀)
  | k + 1, z =>
    let prev := partialStepPair R τ α β π₀ q₀ k
      fun j ↦ z ⟨j.1, Finset.mem_Iic.2 (Nat.le_succ_of_le (Finset.mem_Iic.1 j.2))⟩
    let actk := z ⟨k + 1, Finset.mem_Iic.2 le_rfl⟩
    (algPartialStrategyStep τ (β (k + 1)) prev.1 prev.2,
      tdStep R (α (k + 1)) prev.1 prev.2 actk)

private lemma partialStepPair_isProbDist {ι : Type u} {A : ι → Type v}
    [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (α β : ℕ → ℝ)
    (hβ : ∀ k, β (k + 1) ∈ Set.Icc 0 1) (π₀ q₀ : ∀ i, A i → ℝ)
    (hπ₀ : ∀ i, IsProbDist (π₀ i)) (k : ℕ) (z : Π _ : Finset.Iic k, (∀ i, A i)) (i : ι) :
    IsProbDist ((partialStepPair R τ α β π₀ q₀ k z).1 i) := by
  induction k generalizing i with
  | zero => exact hπ₀ i
  | succ k ih =>
    exact isProbDist_algPartialStrategyStep (hβ k).1 (hβ k).2
      (fun j ↦ ih (fun m ↦
        z ⟨m.1, Finset.mem_Iic.2 (Nat.le_succ_of_le (Finset.mem_Iic.1 m.2))⟩) j) _ i

private lemma measurable_of_top_pi {ι : Type u} {A : ι → Type v}
    [Finite ι] [∀ i, Finite (A i)] [mAct : MeasurableSpace (∀ i, A i)] (hmAct : mAct = ⊤)
    (k : ℕ) {β' : Type (max u v)} [MeasurableSpace β']
    (f : (Π _ : Finset.Iic k, (∀ i, A i)) → β') : Measurable f := by
  have hX_sing (x : ∀ i, A i) : MeasurableSet ({x} : Set (∀ i, A i)) := by
    change mAct.MeasurableSet' {x}; rw [hmAct]; trivial
  have hIic_ms (z : Π _ : Finset.Iic k, (∀ i, A i)) :
      MeasurableSet ({z} : Set (Π _ : Finset.Iic k, (∀ i, A i))) := by
    rw [show ({z} : Set (Π _ : Finset.Iic k, (∀ i, A i))) = Set.pi Set.univ fun j ↦ {z j} by
      ext y; simp [funext_iff]]
    exact MeasurableSet.univ_pi fun j ↦ hX_sing (z j)
  intro s _
  have hfin : (f ⁻¹' s).Finite := Set.toFinite (f ⁻¹' s)
  have hEq : f ⁻¹' s =
      ⋃ z ∈ hfin.toFinset, ({z} : Set (Π _ : Finset.Iic k, (∀ i, A i))) := by
    ext z; simp
  rw [hEq]
  exact Finset.measurableSet_biUnion _ fun z _ ↦ hIic_ms z

private def partialActionKernel {ι : Type u} {A : ι → Type v}
    [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [mAct : MeasurableSpace (∀ i, A i)] (hmAct : mAct = ⊤)
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (α β : ℕ → ℝ)
    (π₀ q₀ : ∀ i, A i → ℝ) (k : ℕ) :
    Kernel (Π _ : Finset.Iic k, (∀ i, A i)) (∀ i, A i) where
  toFun z := Measure.sum fun x : (∀ i, A i) ↦
    ENNReal.ofReal (∏ i : ι, (partialStepPair R τ α β π₀ q₀ k z).1 i (x i)) • Measure.dirac x
  measurable' := measurable_of_top_pi hmAct k _

private lemma partialActionKernel_apply_singleton {ι : Type u} {A : ι → Type v}
    [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [mAct : MeasurableSpace (∀ i, A i)] (hmAct : mAct = ⊤)
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (α β : ℕ → ℝ)
    (π₀ q₀ : ∀ i, A i → ℝ) (k : ℕ) (z : Π _ : Finset.Iic k, (∀ i, A i)) (x : ∀ i, A i) :
    (partialActionKernel hmAct R τ α β π₀ q₀ k z) {x} =
      ENNReal.ofReal (∏ i : ι, (partialStepPair R τ α β π₀ q₀ k z).1 i (x i)) := by
  classical
  have hX_sing : MeasurableSet ({x} : Set (∀ i, A i)) := by
    change mAct.MeasurableSet' {x}; rw [hmAct]; trivial
  simp only [partialActionKernel, Kernel.coe_mk, Measure.sum_apply _ hX_sing,
    tsum_fintype, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hX_sing,
    Set.indicator_apply, Set.mem_singleton_iff]
  rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [hyx])
    (fun hx ↦ absurd (Finset.mem_univ x) hx)]
  simp

private lemma isMarkovKernel_partialActionKernel {ι : Type u} {A : ι → Type v}
    [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    [mAct : MeasurableSpace (∀ i, A i)] (hmAct : mAct = ⊤)
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (α β : ℕ → ℝ)
    (hβ : ∀ k, β (k + 1) ∈ Set.Icc 0 1) (π₀ q₀ : ∀ i, A i → ℝ)
    (hπ₀ : ∀ i, IsProbDist (π₀ i)) (k : ℕ) :
    IsMarkovKernel (partialActionKernel hmAct R τ α β π₀ q₀ k) := ⟨fun z ↦ ⟨by
  classical
  have hprob := partialStepPair_isProbDist R τ α β hβ π₀ q₀ hπ₀ k z
  have hsum_nn : ∀ x : (∀ i, A i),
      0 ≤ ∏ i : ι, (partialStepPair R τ α β π₀ q₀ k z).1 i (x i) :=
    fun x ↦ Finset.prod_nonneg fun i _ ↦ (hprob i).nonneg (x i)
  simp only [partialActionKernel, Kernel.coe_mk, Measure.sum_apply _ MeasurableSet.univ,
    tsum_fintype, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one,
    ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hsum_nn x)]
  have hprod_sum : (∑ x : (∀ i, A i), ∏ i : ι, (partialStepPair R τ α β π₀ q₀ k z).1 i (x i)) =
      ∏ i : ι, ∑ a : A i, (partialStepPair R τ α β π₀ q₀ k z).1 i a :=
    (Fintype.prod_sum fun i a ↦ (partialStepPair R τ α β π₀ q₀ k z).1 i a).symm
  rw [hprod_sum, Finset.prod_eq_one fun i _ ↦ (hprob i).sum_eq_one, ENNReal.ofReal_one]⟩⟩

private lemma exists_isAlgPartialProcess_of_kernel {ι : Type u} {A : ι → Type v}
    [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, DecidableEq (A i)] [mAct : MeasurableSpace (∀ i, A i)] (hmAct : mAct = ⊤)
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (α β : ℕ → ℝ)
    (hβ : ∀ k, β (k + 1) ∈ Set.Icc 0 1) (π₀ q₀ : ∀ i, A i → ℝ)
    (hπ₀ : ∀ i, IsProbDist (π₀ i))
    (κ : (k : ℕ) → Kernel (Π _ : Finset.Iic k, (∀ i, A i)) (∀ i, A i))
    [∀ k, IsMarkovKernel (κ k)]
    (hκ_eq : ∀ k z x, (κ k z) {x} =
      ENNReal.ofReal (∏ i : ι, (partialStepPair R τ α β π₀ q₀ k z).1 i (x i))) :
    ∃ (Ω : Type (max u v)) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (π q : ℕ → Ω → (∀ i, A i → ℝ)) (act : ℕ → Ω → (∀ i, A i)),
      IsAlgPartialProcess μ ℱ R τ α β π q act ∧
        (∀ ω, π 0 ω = π₀) ∧ (∀ ω, q 0 ω = q₀) ∧ Integrable (fun ω ↦ qLyap R (π 0 ω) (q 0 ω)) μ := by
  classical
  have hX_sing (x : ∀ i, A i) : MeasurableSet ({x} : Set (∀ i, A i)) := by
    change mAct.MeasurableSet' {x}; rw [hmAct]; trivial
  let x₀ : Π _ : Finset.Iic 0, (∀ i, A i) := fun _ i ↦ Classical.arbitrary (A i)
  let μ : Measure (Π _ : ℕ, (∀ i, A i)) := Kernel.traj (X := fun _ ↦ (∀ i, A i)) κ 0 x₀
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Π _ : ℕ, (∀ i, A i))) :=
    Filtration.piLE (X := fun _ : ℕ ↦ (∀ i, A i))
  let π : ℕ → (Π _ : ℕ, (∀ i, A i)) → (∀ i, A i → ℝ) :=
    fun k ω ↦ (partialStepPair R τ α β π₀ q₀ k (Preorder.frestrictLe k ω)).1
  let q : ℕ → (Π _ : ℕ, (∀ i, A i)) → (∀ i, A i → ℝ) :=
    fun k ω ↦ (partialStepPair R τ α β π₀ q₀ k (Preorder.frestrictLe k ω)).2
  let act : ℕ → (Π _ : ℕ, (∀ i, A i)) → (∀ i, A i) := fun k ω ↦ ω (k + 1)
  refine ⟨Π _ : ℕ, (∀ i, A i), inferInstance, μ, hμ_prob, ℱ, π, q, act,
    (isAlgPartialProcess_iff μ ℱ R τ α β π q act).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun _ ↦ rfl, fun _ ↦ rfl, (integrable_const (qLyap R π₀ q₀) :
      Integrable (fun ω ↦ qLyap R (π 0 ω) (q 0 ω)) μ)⟩
  · intro k
    have hsm : StronglyMeasurable fun z : (Π _ : Finset.Iic k, (∀ i, A i)) ↦
        (partialStepPair R τ α β π₀ q₀ k z).1 := (measurable_of_top_pi hmAct k _).stronglyMeasurable
    have hfm : Measurable[ℱ k] (Preorder.frestrictLe (π := fun _ : ℕ ↦ (∀ i, A i)) k) := by
      rw [Filtration.piLE_eq_comap_frestrictLe (X := fun _ : ℕ ↦ (∀ i, A i))]
      exact Measurable.of_comap_le le_rfl
    exact hsm.comp_measurable hfm
  · intro k
    have hsm : StronglyMeasurable fun z : (Π _ : Finset.Iic k, (∀ i, A i)) ↦
        (partialStepPair R τ α β π₀ q₀ k z).2 := (measurable_of_top_pi hmAct k _).stronglyMeasurable
    have hfm : Measurable[ℱ k] (Preorder.frestrictLe (π := fun _ : ℕ ↦ (∀ i, A i)) k) := by
      rw [Filtration.piLE_eq_comap_frestrictLe (X := fun _ : ℕ ↦ (∀ i, A i))]
      exact Measurable.of_comap_le le_rfl
    exact hsm.comp_measurable hfm
  · intro k x
    dsimp only [ℱ, act]
    rw [Filtration.piLE_eq_comap_frestrictLe (X := fun _ : ℕ ↦ (∀ i, A i))]
    refine ⟨{z : Π _ : Finset.Iic (k + 1), (∀ i, A i) |
      z ⟨k + 1, Finset.mem_Iic.2 le_rfl⟩ = x}, ?_, rfl⟩
    exact (measurable_of_top_pi hmAct (k + 1) (fun z : (Π _ : Finset.Iic (k + 1), (∀ i, A i)) ↦
      z ⟨k + 1, Finset.mem_Iic.2 le_rfl⟩)) (hX_sing x)
  · intro k ω i
    exact partialStepPair_isProbDist R τ α β hβ π₀ q₀ hπ₀ k (Preorder.frestrictLe k ω) i
  · intro k ω
    rfl
  · intro k ω
    rfl
  · intro k x
    let S : Set (Π _ : ℕ, (∀ i, A i)) := {ω | act k ω = x}
    have hS_ms : MeasurableSet S := by
      change MeasurableSet ((fun ω : Π _ : ℕ, (∀ i, A i) ↦ ω (k + 1)) ⁻¹' {x})
      exact measurable_pi_apply (X := fun _ : ℕ ↦ (∀ i, A i)) (k + 1) (hX_sing x)
    have hf_int : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) μ := by
      refine Integrable.of_bound
        ((measurable_const.indicator hS_ms).stronglyMeasurable.aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp [Set.indicator]; split_ifs <;> norm_num
    have hcond : (μ[S.indicator (fun _ ↦ (1 : ℝ)) | ℱ k]) =ᵐ[μ]
        fun ω ↦ ∫ y, S.indicator (fun _ ↦ (1 : ℝ)) y
          ∂Kernel.traj (X := fun _ : ℕ ↦ (∀ i, A i)) κ k
            (Preorder.frestrictLe (π := fun _ : ℕ ↦ (∀ i, A i)) k ω) :=
      Kernel.condExp_traj (X := fun _ : ℕ ↦ (∀ i, A i)) (E := ℝ) (κ := κ)
        (Nat.zero_le k) (x₀ := x₀) hf_int
    refine hcond.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    let z := Preorder.frestrictLe (π := fun _ : ℕ ↦ (∀ i, A i)) k ω
    let g : (∀ i, A i) → ℝ := Set.indicator {x} (fun _ ↦ (1 : ℝ))
    have hg_ms : Measurable g := measurable_const.indicator (hX_sing x)
    have hind_eq : S.indicator (fun _ ↦ (1 : ℝ)) = fun y ↦ g (y (k + 1)) := by
      ext y; by_cases hy : y (k + 1) = x <;> simp [S, g, act, hy]
    rw [hind_eq, ← MeasureTheory.integral_map
      (measurable_pi_apply (X := fun _ : ℕ ↦ (∀ i, A i)) (k + 1)).aemeasurable
      hg_ms.aestronglyMeasurable, ← Kernel.map_apply _ (measurable_pi_apply (k + 1)),
      Kernel.map_traj_succ_self (X := fun _ : ℕ ↦ (∀ i, A i)) (κ := κ)]
    dsimp only [g]
    rw [MeasureTheory.integral_indicator (hX_sing x), MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one]
    have hprob := partialStepPair_isProbDist R τ α β hβ π₀ q₀ hπ₀ k z
    have hprod_nn : 0 ≤ ∏ i : ι, (partialStepPair R τ α β π₀ q₀ k z).1 i (x i) :=
      Finset.prod_nonneg fun i _ ↦ (hprob i).nonneg (x i)
    rw [Measure.real_def, hκ_eq k z x, ENNReal.toReal_ofReal hprod_nn]

/-- Every valid zero-sum (or arbitrary finite) polymatrix game, stepsize schedule `(α, β)` with
`β (k + 1) ∈ [0, 1]`, and initial probability profile `(π₀, q₀)` admits a canonical probability
space `(Ω, mΩ, μ)`, natural filtration `ℱ`, and trajectory `(π, q, act)` satisfying
`IsAlgPartialProcess μ ℱ R τ α β π q act` with deterministic initialization `π 0 = π₀`,
`q 0 = q₀`. -/
theorem exists_isAlgPartialProcess {ι : Type u} {A : ι → Type v}
    [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (α β : ℕ → ℝ)
    (hβ : ∀ k, β (k + 1) ∈ Set.Icc 0 1) (π₀ q₀ : ∀ i, A i → ℝ)
    (hπ₀ : ∀ i, IsProbDist (π₀ i)) :
    ∃ (Ω : Type (max u v)) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (π q : ℕ → Ω → (∀ i, A i → ℝ)) (act : ℕ → Ω → (∀ i, A i)),
      IsAlgPartialProcess μ ℱ R τ α β π q act ∧
        (∀ ω, π 0 ω = π₀) ∧ (∀ ω, q 0 ω = q₀) ∧ Integrable (fun ω ↦ qLyap R (π 0 ω) (q 0 ω)) μ := by
  classical
  have hmk : ∀ k, IsMarkovKernel
      (partialActionKernel (mAct := ⊤) rfl R τ α β π₀ q₀ k) :=
    isMarkovKernel_partialActionKernel (mAct := ⊤) rfl R τ α β hβ π₀ q₀ hπ₀
  exact @exists_isAlgPartialProcess_of_kernel ι A _ _ _ _ ⊤ rfl R τ α β hβ π₀ q₀ hπ₀
    (partialActionKernel (mAct := ⊤) rfl R τ α β π₀ q₀) hmk
    (partialActionKernel_apply_singleton (mAct := ⊤) rfl R τ α β π₀ q₀)

end TrajectoryRealization

/-! ### 2. Shared Matching-Pennies Helpers -/

section MatchingPenniesHelpers

private lemma isZeroSum_mp :
    IsZeroSumPolymatrixGame (twoPlayerBlockMatrix (!![(1 : ℝ), -1; -1, 1])) :=
  isZeroSumPolymatrixGame_twoPlayerBlockMatrix _ fun a b ↦ by
    fin_cases a <;> fin_cases b <;> norm_num

private lemma l2_opNorm_mp_bar :
    ‖(!![(1 : ℝ), -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 2 := by
  let Rbar : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
  refine le_antisymm ?_ ?_
  · have hle := l2_opNorm_le_maxEntry (M := Rbar) zero_le_one fun a b ↦ by
      fin_cases a <;> fin_cases b <;> norm_num [Rbar]
    exact hle.trans_eq (by simp)
  · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have hv : ‖v‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [v]
    have hMv_sq : ‖WithLp.toLp 2 (Rbar *ᵥ v.ofLp)‖ ^ 2 = 8 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two, Matrix.row_apply, Fin.isValue]
      norm_num [Rbar, v]
    have hMv : ‖WithLp.toLp 2 (Rbar *ᵥ v.ofLp)‖ = 2 * Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hMv_sq, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hbd := Matrix.l2_opNorm_mulVec Rbar v
    change ‖WithLp.toLp 2 (Rbar *ᵥ v.ofLp)‖ ≤ ‖Rbar‖ * ‖v‖ at hbd
    rw [hMv, hv] at hbd
    exact le_of_mul_le_mul_right hbd (Real.sqrt_pos.mpr (by norm_num))

private lemma l2_opNorm_mp :
    ‖twoPlayerBlockMatrix (!![(1 : ℝ), -1; -1, 1])‖ = 2 := by
  rw [l2_opNorm_twoPlayerBlockMatrix, l2_opNorm_mp_bar]

private def a2 {i : Fin 2} (x : Fin 2) : TwoPlayerAction (Fin 2) (Fin 2) i :=
  match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => x

private lemma expectedPayoff_unif_mp :
    ∀ i a, expectedPayoff (twoPlayerBlockMatrix (!![(1 : ℝ), -1; -1, 1]))
      (uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2))) i a = 0 := by
  intro i a
  have hpi : ∀ j (b : TwoPlayerAction (Fin 2) (Fin 2) j),
      uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2)) j b = 1 / 2 := fun j b ↦ by
    rw [uniformProfile_apply]
    fin_cases j <;> change (Fintype.card (Fin 2) : ℝ)⁻¹ = 1 / 2 <;> norm_num
  fin_cases i
  · change expectedPayoff (twoPlayerBlockMatrix !![1, -1; -1, 1]) _ 0 a = 0
    simp_rw [expectedPayoff_apply, Fin.sum_univ_two, hpi]
    fin_cases a
    · change (∑ b : Fin 2, twoPlayerBlockMatrix !![1, -1; -1, 1] ⟨0, a2 0⟩ ⟨0, a2 b⟩ * (1 / 2)) +
          ∑ b : Fin 2, twoPlayerBlockMatrix !![1, -1; -1, 1] ⟨0, a2 0⟩ ⟨1, a2 b⟩ * (1 / 2) = 0
      simp only [Fin.sum_univ_two, twoPlayerBlockMatrix_zero_zero, twoPlayerBlockMatrix_zero_one]
      norm_num [a2]
    · change (∑ b : Fin 2, twoPlayerBlockMatrix !![1, -1; -1, 1] ⟨0, a2 1⟩ ⟨0, a2 b⟩ * (1 / 2)) +
          ∑ b : Fin 2, twoPlayerBlockMatrix !![1, -1; -1, 1] ⟨0, a2 1⟩ ⟨1, a2 b⟩ * (1 / 2) = 0
      simp only [Fin.sum_univ_two, twoPlayerBlockMatrix_zero_zero, twoPlayerBlockMatrix_zero_one]
      norm_num [a2]
  · change expectedPayoff (twoPlayerBlockMatrix !![1, -1; -1, 1]) _ 1 a = 0
    simp_rw [expectedPayoff_apply, Fin.sum_univ_two, hpi]
    fin_cases a
    · change (∑ b : Fin 2, twoPlayerBlockMatrix !![1, -1; -1, 1] ⟨1, a2 0⟩ ⟨0, a2 b⟩ * (1 / 2)) +
          ∑ b : Fin 2, twoPlayerBlockMatrix !![1, -1; -1, 1] ⟨1, a2 0⟩ ⟨1, a2 b⟩ * (1 / 2) = 0
      simp only [Fin.sum_univ_two, twoPlayerBlockMatrix_one_zero, twoPlayerBlockMatrix_one_one]
      norm_num [a2]
    · change (∑ b : Fin 2, twoPlayerBlockMatrix !![1, -1; -1, 1] ⟨1, a2 1⟩ ⟨0, a2 b⟩ * (1 / 2)) +
          ∑ b : Fin 2, twoPlayerBlockMatrix !![1, -1; -1, 1] ⟨1, a2 1⟩ ⟨1, a2 b⟩ * (1 / 2) = 0
      simp only [Fin.sum_univ_two, twoPlayerBlockMatrix_one_zero, twoPlayerBlockMatrix_one_one]
      norm_num [a2]

private lemma stratLyap_unif_mp {τ : ℝ} (hτ : 0 < τ) :
    stratLyap (twoPlayerBlockMatrix (!![(1 : ℝ), -1; -1, 1])) τ
      (uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2))) = 2 * τ * Real.log 2 := by
  rw [stratLyap_eq_sum_logSumExp _ hτ _, Fin.sum_univ_two]
  have h0 : Finset.univ.logSumExp (fun a : TwoPlayerAction (Fin 2) (Fin 2) 0 ↦
      τ⁻¹ * expectedPayoff (twoPlayerBlockMatrix !![1, -1; -1, 1])
        (uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2))) 0 a) = Real.log 2 := by
    rw [Finset.logSumExp_def]
    simp_rw [expectedPayoff_unif_mp, mul_zero, Real.exp_zero]
    change Real.log (∑ _ : Fin 2, (1 : ℝ)) = Real.log 2
    norm_num
  have h1 : Finset.univ.logSumExp (fun a : TwoPlayerAction (Fin 2) (Fin 2) 1 ↦
      τ⁻¹ * expectedPayoff (twoPlayerBlockMatrix !![1, -1; -1, 1])
        (uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2))) 1 a) = Real.log 2 := by
    rw [Finset.logSumExp_def]
    simp_rw [expectedPayoff_unif_mp, mul_zero, Real.exp_zero]
    change Real.log (∑ _ : Fin 2, (1 : ℝ)) = Real.log 2
    norm_num
  rw [h0, h1]; ring

private lemma log_one_sub_ge_neg_mul_local {ξ x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < 1) (hbd : ξ * x ≤ ξ - 1) :
    -(ξ * x) ≤ Real.log (1 - x) := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp
  · have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-(1 - t)⁻¹) t := fun t ht ↦ by
      have ht1 : 1 - t ≠ 0 := by linarith [ht.2, hx1]
      exact ((Real.hasDerivAt_log ht1).comp t
        ((hasDerivAt_const t 1).sub (hasDerivAt_id t))).congr_deriv (by ring)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ Real.log (1 - s))
      (fun t ↦ -(1 - t)⁻¹) hx_pos (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hdiff t (Set.Ioo_subset_Icc_self ht))
    rw [sub_zero, sub_zero, Real.log_one, sub_zero, eq_div_iff hx_pos.ne'] at hslope
    have hcx : (1 - x) ≤ (1 - c) := by linarith [hc.2]
    have hderiv_ge : -ξ ≤ -(1 - c)⁻¹ := by
      have hinv : (1 - c)⁻¹ ≤ (1 - x)⁻¹ := inv_anti₀ (by linarith [hx1]) hcx
      have hinv2 : (1 - x)⁻¹ ≤ ξ := by
        rw [inv_eq_one_div, div_le_iff₀ (by linarith [hx1])]; linarith
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hderiv_ge hx_pos.le]

private lemma isZeroSum_dom :
    IsZeroSumPolymatrixGame (twoPlayerBlockMatrix (!![(1 : ℝ), 1; -1, -1])) :=
  isZeroSumPolymatrixGame_twoPlayerBlockMatrix _ fun a b ↦ by
    fin_cases a <;> fin_cases b <;> norm_num

private lemma l2_opNorm_dom_bar :
    ‖(!![(1 : ℝ), 1; -1, -1] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 2 := by
  let Rbar : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, -1]
  refine le_antisymm ?_ ?_
  · have hle := l2_opNorm_le_maxEntry (M := Rbar) zero_le_one fun a b ↦ by
      fin_cases a <;> fin_cases b <;> norm_num [Rbar]
    exact hle.trans_eq (by simp)
  · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hv : ‖v‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [v]
    have hMv_sq : ‖WithLp.toLp 2 (Rbar *ᵥ v.ofLp)‖ ^ 2 = 8 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two, Matrix.row_apply, Fin.isValue]
      norm_num [Rbar, v]
    have hMv : ‖WithLp.toLp 2 (Rbar *ᵥ v.ofLp)‖ = 2 * Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hMv_sq, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hbd := Matrix.l2_opNorm_mulVec Rbar v
    change ‖WithLp.toLp 2 (Rbar *ᵥ v.ofLp)‖ ≤ ‖Rbar‖ * ‖v‖ at hbd
    rw [hMv, hv] at hbd
    exact le_of_mul_le_mul_right hbd (Real.sqrt_pos.mpr (by norm_num))

private lemma l2_opNorm_dom :
    ‖twoPlayerBlockMatrix (!![(1 : ℝ), 1; -1, -1])‖ = 2 := by
  rw [l2_opNorm_twoPlayerBlockMatrix, l2_opNorm_dom_bar]

private lemma expectedPayoff_unif_dom :
    let R := twoPlayerBlockMatrix (!![(1 : ℝ), 1; -1, -1])
    let π₀ := uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2))
    expectedPayoff R π₀ 0 (a2 0) = 1 ∧ expectedPayoff R π₀ 0 (a2 1) = -1 ∧
      expectedPayoff R π₀ 1 (a2 0) = 0 ∧ expectedPayoff R π₀ 1 (a2 1) = 0 := by
  intro R π₀
  have hpi : ∀ j (b : TwoPlayerAction (Fin 2) (Fin 2) j), π₀ j b = 1 / 2 := fun j b ↦ by
    dsimp [π₀]; rw [uniformProfile_apply]
    fin_cases j <;> change (Fintype.card (Fin 2) : ℝ)⁻¹ = 1 / 2 <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp_rw [expectedPayoff_apply, Fin.sum_univ_two, hpi] <;>
    (first
      | change (∑ b : Fin 2, R ⟨0, _⟩ ⟨0, a2 b⟩ * (1 / 2)) +
          ∑ b : Fin 2, R ⟨0, _⟩ ⟨1, a2 b⟩ * (1 / 2) = _
      | change (∑ b : Fin 2, R ⟨1, _⟩ ⟨0, a2 b⟩ * (1 / 2)) +
          ∑ b : Fin 2, R ⟨1, _⟩ ⟨1, a2 b⟩ * (1 / 2) = _) <;>
    simp only [R, Fin.sum_univ_two, twoPlayerBlockMatrix_zero_zero, twoPlayerBlockMatrix_zero_one,
      twoPlayerBlockMatrix_one_zero, twoPlayerBlockMatrix_one_one] <;>
    norm_num [a2]

private lemma nashGap_unif_dom :
    nashGap (twoPlayerBlockMatrix (!![(1 : ℝ), 1; -1, -1]))
      (uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2))) = 1 := by
  let R := twoPlayerBlockMatrix (!![(1 : ℝ), 1; -1, -1])
  let π₀ := uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2))
  obtain ⟨h00, h01, h10, h11⟩ := expectedPayoff_unif_dom
  have hpi : ∀ j (b : TwoPlayerAction (Fin 2) (Fin 2) j), π₀ j b = 1 / 2 := fun j b ↦ by
    dsimp [π₀]; rw [uniformProfile_apply]
    fin_cases j <;> change (Fintype.card (Fin 2) : ℝ)⁻¹ = 1 / 2 <;> norm_num
  have hterm0 : ∀ p : TwoPlayerAction (Fin 2) (Fin 2) 0 → ℝ,
      ∑ a, (p a - π₀ 0 a) * expectedPayoff R π₀ 0 a = p (a2 0) - p (a2 1) := fun p ↦ by
    change (∑ a : Fin 2, (p (a2 a) - π₀ 0 (a2 a)) * expectedPayoff R π₀ 0 (a2 a)) = _
    rw [Fin.sum_univ_two, hpi, hpi, h00, h01]; ring
  have hterm1 : ∀ p : TwoPlayerAction (Fin 2) (Fin 2) 1 → ℝ,
      ∑ a, (p a - π₀ 1 a) * expectedPayoff R π₀ 1 a = 0 := fun p ↦ by
    change (∑ a : Fin 2, (p (a2 a) - π₀ 1 (a2 a)) * expectedPayoff R π₀ 1 (a2 a)) = 0
    rw [Fin.sum_univ_two, h10, h11]; ring
  have hs0 : sSup ((fun p : TwoPlayerAction (Fin 2) (Fin 2) 0 → ℝ ↦
      ∑ a, (p a - π₀ 0 a) * expectedPayoff R π₀ 0 a) '' {p | IsProbDist p}) = 1 := by
    have hne10 : a2 (i := 0) 1 ≠ a2 0 := by decide
    refine IsGreatest.csSup_eq ⟨⟨fun a ↦ if a = a2 0 then 1 else 0, ?_, ?_⟩, ?_⟩
    · refine ⟨fun a ↦ ?_, ?_⟩
      · dsimp only; split_ifs <;> norm_num
      · change ∑ a : Fin 2, (if a2 (i := 0) a = a2 0 then (1 : ℝ) else 0) = 1
        rw [Fin.sum_univ_two]; simp [hne10]
    · dsimp only; rw [hterm0]; simp [hne10]
    · rintro _ ⟨p, hp, rfl⟩
      dsimp only; rw [hterm0]
      have hsum : p (a2 0) + p (a2 1) = 1 := by
        have h := hp.sum_eq_one
        change ∑ a : Fin 2, p (a2 a) = 1 at h
        rwa [Fin.sum_univ_two] at h
      linarith [hp.nonneg (a2 1)]
  have hs1 : sSup ((fun p : TwoPlayerAction (Fin 2) (Fin 2) 1 → ℝ ↦
      ∑ a, (p a - π₀ 1 a) * expectedPayoff R π₀ 1 a) '' {p | IsProbDist p}) = 0 := by
    refine IsGreatest.csSup_eq ⟨⟨π₀ 1, isProbDist_uniformProfile 1, hterm1 _⟩, ?_⟩
    rintro _ ⟨p, _, rfl⟩; dsimp only; rw [hterm1]
  rw [nashGap_def, Fin.sum_univ_two]
  change sSup ((fun p : TwoPlayerAction (Fin 2) (Fin 2) 0 → ℝ ↦
      ∑ a, (p a - π₀ 0 a) * expectedPayoff R π₀ 0 a) '' {p | IsProbDist p}) +
    sSup ((fun p : TwoPlayerAction (Fin 2) (Fin 2) 1 → ℝ ↦
      ∑ a, (p a - π₀ 1 a) * expectedPayoff R π₀ 1 a) '' {p | IsProbDist p}) = 1
  rw [hs0, hs1, add_zero]

private lemma l2_opNorm_sym12_bar :
    ‖(!![(1 : ℝ), -(1 / 2); -(1 / 2), 1] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 3 / 2 := by
  let Rbar : Matrix (Fin 2) (Fin 2) ℝ := !![1, -(1 / 2); -(1 / 2), 1]
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    change ‖WithLp.toLp 2 (Rbar *ᵥ x.ofLp)‖ ≤ (3 / 2 : ℝ) * ‖x‖
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)), mul_pow,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two, Matrix.row_apply, Fin.isValue,
      Rbar, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (x.ofLp 0 + x.ofLp 1)]
  · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have hv : ‖v‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [v]
    have hMv_sq : ‖WithLp.toLp 2 (Rbar *ᵥ v.ofLp)‖ ^ 2 = (3 / 2 : ℝ) ^ 2 * 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two, Matrix.row_apply, Fin.isValue]
      norm_num [Rbar, v]
    have hMv : ‖WithLp.toLp 2 (Rbar *ᵥ v.ofLp)‖ = (3 / 2 : ℝ) * Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hMv_sq, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hbd := Matrix.l2_opNorm_mulVec Rbar v
    change ‖WithLp.toLp 2 (Rbar *ᵥ v.ofLp)‖ ≤ ‖Rbar‖ * ‖v‖ at hbd
    rw [hMv, hv] at hbd
    exact le_of_mul_le_mul_right hbd (Real.sqrt_pos.mpr (by norm_num))

private lemma l2_opNorm_sym12 :
    ‖twoPlayerBlockMatrix (!![(1 : ℝ), -(1 / 2); -(1 / 2), 1])‖ = 3 / 2 := by
  rw [l2_opNorm_twoPlayerBlockMatrix, l2_opNorm_sym12_bar]

private lemma expectedPayoff_unif_sym12 :
    let R := twoPlayerBlockMatrix (!![(1 : ℝ), -(1 / 2); -(1 / 2), 1])
    let π₀ := uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2))
    (∀ a, expectedPayoff R π₀ 0 a = 1 / 4) ∧ (∀ b, expectedPayoff R π₀ 1 b = -(1 / 4)) := by
  intro R π₀
  have hpi : ∀ j (b : TwoPlayerAction (Fin 2) (Fin 2) j), π₀ j b = 1 / 2 := fun j b ↦ by
    dsimp [π₀]; rw [uniformProfile_apply]
    fin_cases j <;> change (Fintype.card (Fin 2) : ℝ)⁻¹ = 1 / 2 <;> norm_num
  constructor
  · intro a
    simp_rw [expectedPayoff_apply, Fin.sum_univ_two, hpi]
    fin_cases a
    · change (∑ b : Fin 2, R ⟨0, a2 0⟩ ⟨0, a2 b⟩ * (1 / 2)) +
          ∑ b : Fin 2, R ⟨0, a2 0⟩ ⟨1, a2 b⟩ * (1 / 2) = 1 / 4
      simp only [R, Fin.sum_univ_two, twoPlayerBlockMatrix_zero_zero, twoPlayerBlockMatrix_zero_one]
      norm_num [a2]
    · change (∑ b : Fin 2, R ⟨0, a2 1⟩ ⟨0, a2 b⟩ * (1 / 2)) +
          ∑ b : Fin 2, R ⟨0, a2 1⟩ ⟨1, a2 b⟩ * (1 / 2) = 1 / 4
      simp only [R, Fin.sum_univ_two, twoPlayerBlockMatrix_zero_zero, twoPlayerBlockMatrix_zero_one]
      norm_num [a2]
  · intro b
    simp_rw [expectedPayoff_apply, Fin.sum_univ_two, hpi]
    fin_cases b
    · change (∑ a : Fin 2, R ⟨1, a2 0⟩ ⟨0, a2 a⟩ * (1 / 2)) +
          ∑ a : Fin 2, R ⟨1, a2 0⟩ ⟨1, a2 a⟩ * (1 / 2) = -(1 / 4)
      simp only [R, Fin.sum_univ_two, twoPlayerBlockMatrix_one_zero, twoPlayerBlockMatrix_one_one]
      norm_num [a2]
    · change (∑ a : Fin 2, R ⟨1, a2 1⟩ ⟨0, a2 a⟩ * (1 / 2)) +
          ∑ a : Fin 2, R ⟨1, a2 1⟩ ⟨1, a2 a⟩ * (1 / 2) = -(1 / 4)
      simp only [R, Fin.sum_univ_two, twoPlayerBlockMatrix_one_zero, twoPlayerBlockMatrix_one_one]
      norm_num [a2]

private lemma stratLyap_unif_sym12 {τ : ℝ} (hτ : 0 < τ) :
    stratLyap (twoPlayerBlockMatrix (!![(1 : ℝ), -(1 / 2); -(1 / 2), 1])) τ
      (uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2))) = 2 * τ * Real.log 2 := by
  obtain ⟨h0, h1⟩ := expectedPayoff_unif_sym12
  rw [stratLyap_eq_sum_logSumExp _ hτ _, Fin.sum_univ_two]
  have hl0 : Finset.univ.logSumExp (fun a : TwoPlayerAction (Fin 2) (Fin 2) 0 ↦
      τ⁻¹ * expectedPayoff (twoPlayerBlockMatrix !![(1 : ℝ), -(1 / 2); -(1 / 2), 1])
        (uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2))) 0 a) =
      Real.log 2 + τ⁻¹ * (1 / 4) := by
    rw [Finset.logSumExp_def]
    simp_rw [h0]
    change Real.log (∑ _ : Fin 2, Real.exp (τ⁻¹ * (1 / 4))) = Real.log 2 + τ⁻¹ * (1 / 4)
    rw [Fin.sum_univ_two, ← two_mul, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hl1 : Finset.univ.logSumExp (fun a : TwoPlayerAction (Fin 2) (Fin 2) 1 ↦
      τ⁻¹ * expectedPayoff (twoPlayerBlockMatrix !![(1 : ℝ), -(1 / 2); -(1 / 2), 1])
        (uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2))) 1 a) =
      Real.log 2 + τ⁻¹ * (-(1 / 4)) := by
    rw [Finset.logSumExp_def]
    simp_rw [h1]
    change Real.log (∑ _ : Fin 2, Real.exp (τ⁻¹ * (-(1 / 4)))) = Real.log 2 + τ⁻¹ * (-(1 / 4))
    rw [Fin.sum_univ_two, ← two_mul, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  rw [hl0, hl1]; ring

end MatchingPenniesHelpers

/-! ### 3. Joint Hypothesis Non-Vacuity for `ThmMinInfoPoly` and `ThmMinInfo` -/

section NonVacuity

private lemma g1_poly_beta_mem {ε ν Amax N Rnorm T₁ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hν : 0 < ν) (hA2 : 2 ≤ Amax) (hN1 : 1 ≤ N) (hR1 : 1 ≤ Rnorm) (hT : 1 ≤ T₁) :
    g1Choice ν * ε ^ (8 + ν) / (Amax ^ 6 * N ^ 8 * Rnorm ^ 6 * T₁ ^ (1 + ν)) ∈ Set.Icc 0 1 := by
  have hg1_pos : 0 < g1Choice ν := g1Choice_pos hν
  have hr := rChoice_mem hν
  have hnum_le1 : g1Choice ν ≤ 1 := by
    rw [g1Choice_def, div_le_one (by
      have : (1 : ℝ) ≤ (3 : ℝ) ^ (1 + ν) := Real.one_le_rpow (by norm_num) (by linarith)
      nlinarith)]
    have h12 : (1 - 2 * rChoice ν) ^ 7 ≤ 1 := pow_le_one₀ (by linarith [hr.2]) (by linarith [hr.1])
    have hr2 : (rChoice ν) ^ 2 ≤ 1 := pow_le_one₀ hr.1.le (by linarith [hr.2])
    have h1r : (1 - rChoice ν) ^ 2 ≤ 1 := pow_le_one₀ (by linarith [hr.2]) (by linarith [hr.1])
    have hp1 : (1 - 2 * rChoice ν) ^ 7 * (rChoice ν) ^ 2 ≤ 1 :=
      (mul_le_mul h12 hr2 (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hp : (1 - 2 * rChoice ν) ^ 7 * (rChoice ν) ^ 2 * (1 - rChoice ν) ^ 2 ≤ 1 :=
      (mul_le_mul hp1 h1r (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (1 + ν) := Real.one_le_rpow (by norm_num) (by linarith)
    nlinarith
  have hε_le1 : ε ^ (8 + ν) ≤ 1 := Real.rpow_le_one hε0.le hε1.le (by linarith)
  have hden_ge1 : 1 ≤ Amax ^ 6 * N ^ 8 * Rnorm ^ 6 * T₁ ^ (1 + ν) := by
    have hA6 : (1 : ℝ) ≤ Amax ^ 6 := one_le_pow₀ (by linarith)
    have hN8 : (1 : ℝ) ≤ N ^ 8 := one_le_pow₀ hN1
    have hR6 : (1 : ℝ) ≤ Rnorm ^ 6 := one_le_pow₀ hR1
    have hT1 : (1 : ℝ) ≤ T₁ ^ (1 + ν) := Real.one_le_rpow hT (by linarith)
    exact mul_le_mul (mul_le_mul (mul_le_mul hA6 hN8 zero_le_one (by positivity))
      hR6 zero_le_one (by positivity)) hT1 zero_le_one (by positivity) |>.trans_eq' (by ring)
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  exact (mul_le_mul hnum_le1 hε_le1 (Real.rpow_nonneg hε0.le _) zero_le_one).trans
    (by simpa using hden_ge1)

/-- Joint non-vacuity witness for `thmMinInfoPoly_const`, `thmMinInfoPoly_invPoly`,
`thmMinInfo_const`, and `thmMinInfo_invPoly` on the dominant-action zero-sum game
`Rbar = !![1, 1; -1, -1]` (where `nashGap R π₀ = 1 > 1 / 2 = ε`, forcing `1 ≤ K`) at `ε = 1 / 2`,
`ν = 1`, `η = 1 / 2`, realized via `exists_isAlgPartialProcess` with explicit initialization
`π 0 = uniformProfile`, `q 0 = 0`, exact stepsize schedules `(α, β, k₀)`, and `1 ≤ K`. -/
theorem nonvacuity_thmMinInfoPoly_and_thmMinInfo :
    let Rbar : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, -1]
    let R := twoPlayerBlockMatrix Rbar
    let π₀ := uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2))
    let q₀ : ∀ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i → ℝ := fun _ _ ↦ 0
    let τ_poly : ℝ := gTauChoice 1 * (1 / 2) /
      ((Fintype.card (Fin 2) : ℝ) * Real.log (maxActions (TwoPlayerAction (Fin 2) (Fin 2))))
    let τ_2p : ℝ := twoPlayerGTau 1 * (1 / 2) /
      Real.log (max (Fintype.card (Fin 2)) (Fintype.card (Fin 2)))
    let T₁ := totLyap R τ_poly π₀ q₀
    let β₀_poly : ℝ := g1Choice 1 * (1 / 2 : ℝ) ^ (8 + (1 : ℝ)) /
      ((maxActions (TwoPlayerAction (Fin 2) (Fin 2)) : ℝ) ^ 6 * (Fintype.card (Fin 2) : ℝ) ^ 8 *
        ‖R‖ ^ 6 * (max 1 T₁) ^ (1 + (1 : ℝ)))
    let β₀_2p : ℝ := twoPlayerG1 1 * (1 / 2 : ℝ) ^ (8 + (1 : ℝ)) /
      ((max (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) : ℝ) ^ 7 * ‖Rbar‖ ^ 6 *
        (max 1 T₁) ^ (1 + (1 : ℝ)))
    IsZeroSumPolymatrixGame R ∧
      (∀ i, IsProbDist (π₀ i)) ∧
      nashGap R π₀ = 1 ∧
      (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
          (ℱ : Filtration ℕ mΩ) (α β : ℕ → ℝ)
          (π q : ℕ → Ω → (∀ i, TwoPlayerAction (Fin 2) (Fin 2) i → ℝ))
          (act : ℕ → Ω → (∀ i, TwoPlayerAction (Fin 2) (Fin 2) i)) (K : ℕ),
        IsAlgPartialProcess μ ℱ R τ_poly α β π q act ∧
          (∀ ω, π 0 ω = π₀) ∧ (∀ ω, q 0 ω = q₀) ∧
          (∀ k, β (k + 1) = β₀_poly) ∧
          (∀ k, α (k + 1) = β (k + 1) / (gAlphaBetaChoice 1 * τ_poly ^ 3 / ‖R‖ ^ 2)) ∧
          1 ≤ K ∧ ∫ ω, nashGap R (π K ω) ∂μ ≤ 1 / 2) ∧
      (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
          (ℱ : Filtration ℕ mΩ) (α β : ℕ → ℝ) (k₀ : ℕ)
          (π q : ℕ → Ω → (∀ i, TwoPlayerAction (Fin 2) (Fin 2) i → ℝ))
          (act : ℕ → Ω → (∀ i, TwoPlayerAction (Fin 2) (Fin 2) i)) (K : ℕ),
        IsAlgPartialProcess μ ℱ R τ_poly α β π q act ∧
          (∀ ω, π 0 ω = π₀) ∧ (∀ ω, q 0 ω = q₀) ∧
          (∀ k, β (k + 1) = β₀_poly / ((k + 1 + k₀ : ℝ) ^ (1 / 2 : ℝ))) ∧
          (2 * (1 / 2 : ℝ) / ((1 - 2 * rChoice 1) * β₀_poly)) ^ (1 / (1 - (1 / 2 : ℝ))) ≤
            (k₀ : ℝ) ∧
          (∀ k, α (k + 1) = β (k + 1) / (gAlphaBetaChoice 1 * τ_poly ^ 3 / ‖R‖ ^ 2)) ∧
          1 ≤ K ∧ ∫ ω, nashGap R (π K ω) ∂μ ≤ 1 / 2) ∧
      (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
          (ℱ : Filtration ℕ mΩ) (α β : ℕ → ℝ)
          (π q : ℕ → Ω → (∀ i, TwoPlayerAction (Fin 2) (Fin 2) i → ℝ))
          (act : ℕ → Ω → (∀ i, TwoPlayerAction (Fin 2) (Fin 2) i)) (K : ℕ),
        IsAlgPartialProcess μ ℱ R τ_2p α β π q act ∧
          (∀ ω, π 0 ω = π₀) ∧ (∀ ω, q 0 ω = q₀) ∧
          (∀ k, β (k + 1) = β₀_2p) ∧
          (∀ k, α (k + 1) = β (k + 1) / (gAlphaBetaChoice 1 * τ_2p ^ 3 / ‖Rbar‖ ^ 2)) ∧
          1 ≤ K ∧ ∫ ω, nashGap R (π K ω) ∂μ ≤ 1 / 2) ∧
      (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
          (ℱ : Filtration ℕ mΩ) (α β : ℕ → ℝ) (k₀ : ℕ)
          (π q : ℕ → Ω → (∀ i, TwoPlayerAction (Fin 2) (Fin 2) i → ℝ))
          (act : ℕ → Ω → (∀ i, TwoPlayerAction (Fin 2) (Fin 2) i)) (K : ℕ),
        IsAlgPartialProcess μ ℱ R τ_2p α β π q act ∧
          (∀ ω, π 0 ω = π₀) ∧ (∀ ω, q 0 ω = q₀) ∧
          (∀ k, β (k + 1) = β₀_2p / ((k + 1 + k₀ : ℝ) ^ (1 / 2 : ℝ))) ∧
          (2 * (1 / 2 : ℝ) / ((1 - 2 * rChoice 1) * β₀_2p)) ^ (1 / (1 - (1 / 2 : ℝ))) ≤
            (k₀ : ℝ) ∧
          (∀ k, α (k + 1) = β (k + 1) / (gAlphaBetaChoice 1 * τ_2p ^ 3 / ‖Rbar‖ ^ 2)) ∧
          1 ≤ K ∧ ∫ ω, nashGap R (π K ω) ∂μ ≤ 1 / 2) := by
  intro Rbar R π₀ q₀ τ_poly τ_2p T₁ β₀_poly β₀_2p
  have hR_zs : IsZeroSumPolymatrixGame R := isZeroSum_dom
  have hRbar : ∀ a b, |Rbar a b| ≤ 1 := fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [Rbar]
  have hRbar_norm : ‖Rbar‖ = 2 := l2_opNorm_dom_bar
  have hR_norm : ‖R‖ = 2 := l2_opNorm_dom
  have hAmax : 2 ≤ maxActions (TwoPlayerAction (Fin 2) (Fin 2)) := by
    rw [maxActions_twoPlayerAction, Fintype.card_fin]; norm_num
  have hε0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hε1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hεR : (1 / 2 : ℝ) ≤ 4 * ‖R‖ ^ 2 := by rw [hR_norm]; norm_num
  have hεRbar : (1 / 2 : ℝ) ≤ 4 * ‖Rbar‖ ^ 2 := by rw [hRbar_norm]; norm_num
  have hν : (0 : ℝ) < 1 := by norm_num
  have hη : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hτ_eq : τ_2p = τ_poly := by
    dsimp [τ_2p, τ_poly]; rw [twoPlayerGTau_def, maxActions_twoPlayerAction, Fintype.card_fin]
    push_cast; ring
  have hβ_poly_mem : β₀_poly ∈ Set.Icc (0 : ℝ) 1 := by
    refine g1_poly_beta_mem hε0 hε1 hν (by exact_mod_cast hAmax) ?_ ?_ (le_max_left 1 T₁)
    · rw [Fintype.card_fin]; norm_num
    · rw [hR_norm]; norm_num
  have hβ_2p_mem : β₀_2p ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 : β₀_2p ≤ β₀_poly := by
      dsimp only [β₀_2p, β₀_poly]
      rw [twoPlayerG1_def, maxActions_twoPlayerAction, hR_norm, hRbar_norm, Fintype.card_fin]
      push_cast; norm_num [max_self]
      have hg1_pos := g1Choice_pos hν
      have heq : g1Choice 1 / 256 * (1 / 512) / (8192 * max 1 T₁ ^ 2) =
          (1 / 2 : ℝ) * (g1Choice 1 * (1 / 512) / (1048576 * max 1 T₁ ^ 2)) := by ring
      rw [heq]
      exact mul_le_of_le_one_left (by positivity) (by norm_num)
    have h0 : 0 ≤ β₀_2p := by have := twoPlayerG1_pos hν; positivity
    exact ⟨h0, h1.trans hβ_poly_mem.2⟩
  let α_poly_const : ℝ := β₀_poly / (gAlphaBetaChoice 1 * τ_poly ^ 3 / ‖R‖ ^ 2)
  let α_2p_const : ℝ := β₀_2p / (gAlphaBetaChoice 1 * τ_2p ^ 3 / ‖Rbar‖ ^ 2)
  let k₀_poly : ℕ :=
    Nat.ceil ((2 * (1 / 2 : ℝ) / ((1 - 2 * rChoice 1) * β₀_poly)) ^ (1 / (1 - (1 / 2 : ℝ))))
  let k₀_2p : ℕ :=
    Nat.ceil ((2 * (1 / 2 : ℝ) / ((1 - 2 * rChoice 1) * β₀_2p)) ^ (1 / (1 - (1 / 2 : ℝ))))
  have hprob₀ : ∀ i, IsProbDist (π₀ i) := fun i ↦ isProbDist_uniformProfile i
  obtain ⟨Ω₁, mΩ₁, μ₁, hμ₁, ℱ₁, π₁, q₁, act₁, hproc₁, hinit₁, hqinit₁, hint₁⟩ :=
    exists_isAlgPartialProcess R τ_poly (fun _ ↦ α_poly_const) (fun _ ↦ β₀_poly)
      (fun _ ↦ hβ_poly_mem) π₀ q₀ hprob₀
  obtain ⟨Ω₂, mΩ₂, μ₂, hμ₂, ℱ₂, π₂, q₂, act₂, hproc₂, hinit₂, hqinit₂, hint₂⟩ :=
    exists_isAlgPartialProcess R τ_poly
      (fun m ↦ (β₀_poly / ((m + k₀_poly : ℝ) ^ (1 / 2 : ℝ))) /
        (gAlphaBetaChoice 1 * τ_poly ^ 3 / ‖R‖ ^ 2))
      (fun m ↦ β₀_poly / ((m + k₀_poly : ℝ) ^ (1 / 2 : ℝ)))
      (fun k ↦ by
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) + k₀_poly : ℝ) ^ (1 / 2 : ℝ) :=
          Real.one_le_rpow (by push_cast; linarith) (by norm_num)
        exact ⟨div_nonneg hβ_poly_mem.1 (by positivity),
          (div_le_self hβ_poly_mem.1 (by push_cast at hk1 ⊢; exact hk1)).trans hβ_poly_mem.2⟩)
      π₀ q₀ hprob₀
  obtain ⟨Ω₃, mΩ₃, μ₃, hμ₃, ℱ₃, π₃, q₃, act₃, hproc₃, hinit₃, hqinit₃, hint₃⟩ :=
    exists_isAlgPartialProcess R τ_2p (fun _ ↦ α_2p_const) (fun _ ↦ β₀_2p)
      (fun _ ↦ hβ_2p_mem) π₀ q₀ hprob₀
  obtain ⟨Ω₄, mΩ₄, μ₄, hμ₄, ℱ₄, π₄, q₄, act₄, hproc₄, hinit₄, hqinit₄, hint₄⟩ :=
    exists_isAlgPartialProcess R τ_2p
      (fun m ↦ (β₀_2p / ((m + k₀_2p : ℝ) ^ (1 / 2 : ℝ))) /
        (gAlphaBetaChoice 1 * τ_2p ^ 3 / ‖Rbar‖ ^ 2))
      (fun m ↦ β₀_2p / ((m + k₀_2p : ℝ) ^ (1 / 2 : ℝ)))
      (fun k ↦ by
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) + k₀_2p : ℝ) ^ (1 / 2 : ℝ) :=
          Real.one_le_rpow (by push_cast; linarith) (by norm_num)
        exact ⟨div_nonneg hβ_2p_mem.1 (by positivity),
          (div_le_self hβ_2p_mem.1 (by push_cast at hk1 ⊢; exact hk1)).trans hβ_2p_mem.2⟩)
      π₀ q₀ hprob₀
  have hT₁_eq₁ : ∫ ω, totLyap R τ_poly (π₁ 0 ω) (q₁ 0 ω) ∂μ₁ = T₁ := by
    simp_rw [hinit₁, hqinit₁, integral_const, probReal_univ, one_smul]; rfl
  have hT₁_eq₂ : ∫ ω, totLyap R τ_poly (π₂ 0 ω) (q₂ 0 ω) ∂μ₂ = T₁ := by
    simp_rw [hinit₂, hqinit₂, integral_const, probReal_univ, one_smul]; rfl
  have hT₁_eq₃ : ∫ ω, totLyap R τ_2p (π₃ 0 ω) (q₃ 0 ω) ∂μ₃ = T₁ := by
    simp_rw [hinit₃, hqinit₃, integral_const, probReal_univ, one_smul, hτ_eq]; rfl
  have hT₁_eq₄ : ∫ ω, totLyap R τ_2p (π₄ 0 ω) (q₄ 0 ω) ∂μ₄ = T₁ := by
    simp_rw [hinit₄, hqinit₄, integral_const, probReal_univ, one_smul, hτ_eq]; rfl
  obtain ⟨K₁, _, hNG₁⟩ := thmMinInfoPoly_const hR_zs (by rw [hR_norm]; norm_num) hAmax hε0 hε1
    hεR hν (fun ω i a ↦ by rw [hinit₁ ω]; exact inv_maxActions_le_uniformProfile i a) hint₁
    hproc₁ (fun _ ↦ by dsimp only [β₀_poly]; rw [hT₁_eq₁]) (fun _ ↦ rfl)
  obtain ⟨K₂, _, hNG₂⟩ := thmMinInfoPoly_invPoly hR_zs (by rw [hR_norm]; norm_num) hAmax hε0 hε1
    hεR hν hη (fun ω i a ↦ by rw [hinit₂ ω]; exact inv_maxActions_le_uniformProfile i a) hint₂
    hproc₂ (fun k ↦ by dsimp only [β₀_poly]; rw [hT₁_eq₂]; push_cast; rfl)
    (by rw [hT₁_eq₂]; exact Nat.le_ceil _) (fun k ↦ by push_cast; rfl)
  obtain ⟨K₃, _, hNG₃⟩ := thmMinInfo_const hRbar (by rw [Fintype.card_fin]; norm_num)
    (by rw [hRbar_norm]; norm_num) hε0 hε1 hεRbar hν hinit₃ hint₃ hproc₃
    (fun _ ↦ by dsimp only [β₀_2p]; rw [hT₁_eq₃]) (fun _ ↦ rfl)
  obtain ⟨K₄, _, hNG₄⟩ := thmMinInfo_invPoly hRbar (by rw [Fintype.card_fin]; norm_num)
    (by rw [hRbar_norm]; norm_num) hε0 hε1 hεRbar hν hη hinit₄ hint₄ hproc₄
    (fun k ↦ by dsimp only [β₀_2p]; rw [hT₁_eq₄]; push_cast; rfl)
    (by rw [hT₁_eq₄]; exact Nat.le_ceil _) (fun _ ↦ rfl)
  have hK_ge1 {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
      {π : ℕ → Ω → (∀ i, TwoPlayerAction (Fin 2) (Fin 2) i → ℝ)} {K : ℕ}
      (hinit : ∀ ω, π 0 ω = π₀) (hNG : ∫ ω, nashGap R (π K ω) ∂μ ≤ 1 / 2) : 1 ≤ K := by
    by_contra hlt
    have hK0 : K = 0 := by omega
    subst hK0
    have hconst : (fun ω ↦ nashGap R (π 0 ω)) = fun _ ↦ (1 : ℝ) :=
      funext fun ω ↦ by rw [hinit ω]; exact nashGap_unif_dom
    rw [hconst, integral_const, probReal_univ, one_smul] at hNG
    linarith
  exact ⟨hR_zs, hprob₀, nashGap_unif_dom,
    ⟨Ω₁, mΩ₁, μ₁, hμ₁, ℱ₁, _, _, π₁, q₁, act₁, K₁, hproc₁, hinit₁, hqinit₁,
      fun _ ↦ rfl, fun _ ↦ rfl, hK_ge1 hinit₁ hNG₁, hNG₁⟩,
    ⟨Ω₂, mΩ₂, μ₂, hμ₂, ℱ₂, _, _, k₀_poly, π₂, q₂, act₂, K₂, hproc₂, hinit₂, hqinit₂,
      fun k ↦ by push_cast; rfl, Nat.le_ceil _, fun _ ↦ rfl, hK_ge1 hinit₂ hNG₂, hNG₂⟩,
    ⟨Ω₃, mΩ₃, μ₃, hμ₃, ℱ₃, _, _, π₃, q₃, act₃, K₃, hproc₃, hinit₃, hqinit₃,
      fun _ ↦ rfl, fun _ ↦ rfl, hK_ge1 hinit₃ hNG₃, hNG₃⟩,
    ⟨Ω₄, mΩ₄, μ₄, hμ₄, ℱ₄, _, _, k₀_2p, π₄, q₄, act₄, K₄, hproc₄, hinit₄, hqinit₄,
      fun k ↦ by push_cast; rfl, Nat.le_ceil _, fun _ ↦ rfl, hK_ge1 hinit₄ hNG₄, hNG₄⟩⟩

end NonVacuity

/-! ### 4. Item 10 Errata Witness: `ThmMinInfoPoly` and `ThmMinInfo` Discrepancies -/

section Item10Erratum

/-- Stochastic-process counterexamples to `\label{ThmMinInfoPoly}` (lines 1183–1202) and
`\label{ThmMinInfo}` (lines 3563–3583):
1. Under strict `AlgPartial` standing hypotheses (`π 0 = uniformProfile`, `q 0 = 0`,
   `τ = gTauChoice 1 * ε / (N * log Amax)`, `α = β / timescaleSep`) on Matching Pennies at
   `ε = 1 / 2`, `ν = 1`, we have `3 * T₁ < ε`, so the unguarded `Real.log (3 * T₁ / ε)` in parts
   `(a, b)` is strictly negative.
2. Under strict `AlgPartial` standing hypotheses (`π 0 = uniformProfile`, `q 0 = 0`) on
   `R_dom = twoPlayerBlockMatrix !![1, 1; -1, -1]` at `ε = 1 / 2`, `ν = 1`, we have
   `∫ nashGap R_dom (π 0) ∂μ = 1 > 1 / 2` (so `K = 0` fails), while for any `C > 0` there exists
   `η ∈ (0, 1)` such that the printed `((1 - η) * C)^(1 / (1 - η))` bound (omitting
   `(1 + k₀)^(1 - η)`) is `< 1`, refuting every `K : ℕ` below it.
3. Under general initial `q₁` (`PolymatrixArxiv.tex` line 1160) on `R_dom` (`nashGap R_dom π₀ = 1 >
   ε`, forcing `K(ε) ≥ 1`), omitting `T₁^(1 + ν)` in `β_paper` allows choosing `q₁ = fun _ _ ↦ M`
   so that `1 < α * (Amax * N / deltaConst)` and the TD contraction factor exceeds `1`. -/
theorem erratum_thmMinInfo_missing_T1_and_eta_to_one :
    let R_mp := twoPlayerBlockMatrix (!![(1 : ℝ), -1; -1, 1])
    let R_dom := twoPlayerBlockMatrix (!![(1 : ℝ), 1; -1, -1])
    let π₀ := uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2))
    let q₀ : ∀ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i → ℝ := fun _ _ ↦ 0
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (ℱ : Filtration ℕ mΩ) (α β : ℕ → ℝ)
        (π q : ℕ → Ω → (∀ i, TwoPlayerAction (Fin 2) (Fin 2) i → ℝ))
        (act : ℕ → Ω → (∀ i, TwoPlayerAction (Fin 2) (Fin 2) i)),
      let τ : ℝ := gTauChoice 1 * (1 / 2) /
        ((Fintype.card (Fin 2) : ℝ) * Real.log (maxActions (TwoPlayerAction (Fin 2) (Fin 2))))
      let T₁ : ℝ := ∫ ω, totLyap R_mp τ (π 0 ω) (q 0 ω) ∂μ
      IsAlgPartialProcess μ ℱ R_mp τ α β π q act ∧
        (∀ ω, π 0 ω = π₀) ∧ (∀ ω, q 0 ω = q₀) ∧
        (∀ k, α (k + 1) = β (k + 1) / (gAlphaBetaChoice 1 * τ ^ 3 / ‖R_mp‖ ^ 2)) ∧
        3 * T₁ < 1 / 2 ∧ Real.log (3 * T₁ / (1 / 2)) < 0) ∧
    (∀ {C : ℝ}, 0 < C →
      ∃ η ∈ Set.Ioo (0 : ℝ) 1,
        ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
          (ℱ : Filtration ℕ mΩ) (α β : ℕ → ℝ) (k₀ : ℕ)
          (π q : ℕ → Ω → (∀ i, TwoPlayerAction (Fin 2) (Fin 2) i → ℝ))
          (act : ℕ → Ω → (∀ i, TwoPlayerAction (Fin 2) (Fin 2) i)),
        let τ : ℝ := gTauChoice 1 * (1 / 2) /
          ((Fintype.card (Fin 2) : ℝ) * Real.log (maxActions (TwoPlayerAction (Fin 2) (Fin 2))))
        let T₁ : ℝ := ∫ ω, totLyap R_dom τ (π 0 ω) (q 0 ω) ∂μ
        let β₀ : ℝ := g1Choice 1 * (1 / 2 : ℝ) ^ (8 + (1 : ℝ)) /
          ((maxActions (TwoPlayerAction (Fin 2) (Fin 2)) : ℝ) ^ 6 *
            (Fintype.card (Fin 2) : ℝ) ^ 8 * ‖R_dom‖ ^ 6 * (max 1 T₁) ^ (1 + (1 : ℝ)))
        IsAlgPartialProcess μ ℱ R_dom τ α β π q act ∧
          (∀ ω, π 0 ω = π₀) ∧ (∀ ω, q 0 ω = q₀) ∧
          (∀ k, β (k + 1) = β₀ / ((k + 1 + k₀ : ℝ) ^ η)) ∧
          (2 * η / ((1 - 2 * rChoice 1) * β₀)) ^ (1 / (1 - η)) ≤ (k₀ : ℝ) ∧
          (∀ k, α (k + 1) = β (k + 1) / (gAlphaBetaChoice 1 * τ ^ 3 / ‖R_dom‖ ^ 2)) ∧
          ((1 - η) * C) ^ (1 / (1 - η)) < 1 ∧
          ∀ K : ℕ, (K : ℝ) ≤ ((1 - η) * C) ^ (1 / (1 - η)) →
            1 / 2 < ∫ ω, nashGap R_dom (π K ω) ∂μ) ∧
    (∀ {C ε ν : ℝ}, 0 < C → ε ∈ Set.Ioo (0 : ℝ) 1 → 0 < ν →
      let τ : ℝ := gTauChoice ν * ε / (2 * Real.log 2)
      let c_sep : ℝ := gAlphaBetaChoice ν * τ ^ 3 / ‖R_dom‖ ^ 2
      let β_paper : ℝ := C * ε ^ (8 + ν) / ((2 : ℝ) ^ 6 * (2 : ℝ) ^ 8 * ‖R_dom‖ ^ 6)
      let α : ℝ := β_paper / c_sep
      ε < nashGap R_dom π₀ ∧
        ∃ M : ℝ, 0 < M ∧
          let q₁ : ∀ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i → ℝ := fun _ _ ↦ M
          let T₁ : ℝ := totLyap R_dom τ π₀ q₁
          let deltaConst : ℝ := (ε / (3 * T₁)) ^ (1 + ν) / 2
          0 < T₁ ∧ 0 < deltaConst ∧ 1 < α * ((2 * 2 : ℝ) / deltaConst) ∧
            1 < 1 - α + α ^ 2 * ((2 * 2 : ℝ) / deltaConst)) := by
  intro R_mp R_dom π₀ q₀
  have hprob₀ : ∀ i, IsProbDist (π₀ i) := fun i ↦ isProbDist_uniformProfile i
  have hAmax_eq : maxActions (TwoPlayerAction (Fin 2) (Fin 2)) = 2 := by
    rw [maxActions_twoPlayerAction, Fintype.card_fin, max_self]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · let τ : ℝ := gTauChoice 1 * (1 / 2) /
      ((Fintype.card (Fin 2) : ℝ) * Real.log (maxActions (TwoPlayerAction (Fin 2) (Fin 2))))
    have hτ_pos : 0 < τ := by
      dsimp [τ]; rw [hAmax_eq, Fintype.card_fin]
      exact div_pos (mul_pos (gTauChoice_pos (by norm_num)) (by norm_num)) (by positivity)
    let T₁_val := totLyap R_mp τ π₀ q₀
    let β₀ : ℝ := g1Choice 1 * (1 / 2 : ℝ) ^ (8 + (1 : ℝ)) /
      ((maxActions (TwoPlayerAction (Fin 2) (Fin 2)) : ℝ) ^ 6 * (Fintype.card (Fin 2) : ℝ) ^ 8 *
        ‖R_mp‖ ^ 6 * (max 1 T₁_val) ^ (1 + (1 : ℝ)))
    have hβ₀_mem : β₀ ∈ Set.Icc (0 : ℝ) 1 :=
      g1_poly_beta_mem (by norm_num) (by norm_num) (by norm_num)
        (by rw [hAmax_eq]; norm_num) (by rw [Fintype.card_fin]; norm_num)
        (by rw [l2_opNorm_mp]; norm_num) (le_max_left 1 T₁_val)
    let α₀ : ℝ := β₀ / (gAlphaBetaChoice 1 * τ ^ 3 / ‖R_mp‖ ^ 2)
    obtain ⟨Ω, mΩ, μ, hμ, ℱ, π, q, act, hproc, hinit, hqinit, _⟩ :=
      exists_isAlgPartialProcess R_mp τ (fun _ ↦ α₀) (fun _ ↦ β₀) (fun _ ↦ hβ₀_mem) π₀ q₀ hprob₀
    have hT₁_eq : ∫ ω, totLyap R_mp τ (π 0 ω) (q 0 ω) ∂μ = T₁_val := by
      simp_rw [hinit, hqinit, integral_const, probReal_univ, one_smul]; rfl
    have hq0 : qLyap R_mp π₀ q₀ = 0 := by
      rw [qLyap_def, Fin.sum_univ_two]
      dsimp only [R_mp, π₀, q₀]
      simp_rw [expectedPayoff_unif_mp, sub_zero, zero_pow two_ne_zero, Finset.sum_const_zero,
        add_zero]
    have hT₁_lt : 3 * T₁_val < 1 / 2 := by
      have hr_pos : 0 < rChoice 1 := (rChoice_mem (by norm_num)).1
      have hgtau_lt : gTauChoice 1 < 1 / 3 := by
        rw [gTauChoice_def]; linarith
      have hV : stratLyap R_mp τ π₀ = gTauChoice 1 * (1 / 2) := by
        rw [stratLyap_unif_mp hτ_pos]
        dsimp only [τ]; rw [hAmax_eq, Fintype.card_fin]
        push_cast; field_simp [hlog2.ne']
      have hT1 : T₁_val = gTauChoice 1 * (1 / 2) := by
        dsimp only [T₁_val]; rw [totLyap_def, hV, hq0, add_zero]
      rw [hT1]; linarith
    have hT₁_pos : 0 < T₁_val := by
      have hV : stratLyap R_mp τ π₀ = 2 * τ * Real.log 2 := stratLyap_unif_mp hτ_pos
      dsimp only [T₁_val]; rw [totLyap_def, hV, hq0, add_zero]; positivity
    refine ⟨Ω, mΩ, μ, hμ, ℱ, fun _ ↦ α₀, fun _ ↦ β₀, π, q, act, hproc, hinit, hqinit,
      fun _ ↦ rfl, ?_, ?_⟩
    · rw [show ∫ ω, totLyap R_mp τ (π 0 ω) (q 0 ω) ∂μ = T₁_val from hT₁_eq]; exact hT₁_lt
    · rw [show ∫ ω, totLyap R_mp τ (π 0 ω) (q 0 ω) ∂μ = T₁_val from hT₁_eq]
      exact Real.log_neg (by positivity) (by linarith)
  · intro C hC
    set η : ℝ := max (1 / 2) (1 - 1 / (2 * C))
    have hη_mem : η ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
        max_lt (by norm_num) (sub_lt_self _ (by positivity))⟩
    have hbase_lt1 : (1 - η) * C < 1 := by
      have hle : 1 - η ≤ 1 / (2 * C) := by
        dsimp only [η]; linarith [le_max_right (1 / 2 : ℝ) (1 - 1 / (2 * C))]
      have h1 := mul_le_mul_of_nonneg_right hle hC.le
      have heq : (1 / (2 * C)) * C = 1 / 2 := by field_simp
      linarith
    have hpow_lt1 : ((1 - η) * C) ^ (1 / (1 - η)) < 1 :=
      Real.rpow_lt_one (mul_pos (sub_pos.mpr hη_mem.2) hC).le hbase_lt1
        (div_pos zero_lt_one (sub_pos.mpr hη_mem.2))
    let τ : ℝ := gTauChoice 1 * (1 / 2) /
      ((Fintype.card (Fin 2) : ℝ) * Real.log (maxActions (TwoPlayerAction (Fin 2) (Fin 2))))
    let T₁_val := totLyap R_dom τ π₀ q₀
    let β₀ : ℝ := g1Choice 1 * (1 / 2 : ℝ) ^ (8 + (1 : ℝ)) /
      ((maxActions (TwoPlayerAction (Fin 2) (Fin 2)) : ℝ) ^ 6 * (Fintype.card (Fin 2) : ℝ) ^ 8 *
        ‖R_dom‖ ^ 6 * (max 1 T₁_val) ^ (1 + (1 : ℝ)))
    have hβ₀_mem : β₀ ∈ Set.Icc (0 : ℝ) 1 :=
      g1_poly_beta_mem (by norm_num) (by norm_num) (by norm_num)
        (by rw [hAmax_eq]; norm_num) (by rw [Fintype.card_fin]; norm_num)
        (by rw [l2_opNorm_dom]; norm_num) (le_max_left 1 T₁_val)
    let k₀ : ℕ := Nat.ceil ((2 * η / ((1 - 2 * rChoice 1) * β₀)) ^ (1 / (1 - η)))
    let β_seq : ℕ → ℝ := fun m ↦ β₀ / ((m + k₀ : ℝ) ^ η)
    let α_seq : ℕ → ℝ := fun m ↦ β_seq m / (gAlphaBetaChoice 1 * τ ^ 3 / ‖R_dom‖ ^ 2)
    have hβ_mem : ∀ k, β_seq (k + 1) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) + k₀ : ℝ) ^ η :=
        Real.one_le_rpow (by push_cast; linarith) hη_mem.1.le
      exact ⟨div_nonneg hβ₀_mem.1 (by positivity),
        (div_le_self hβ₀_mem.1 (by simpa [β_seq] using hk1)).trans hβ₀_mem.2⟩
    obtain ⟨Ω, mΩ, μ, hμ, ℱ, π, q, act, hproc, hinit, hqinit, _⟩ :=
      exists_isAlgPartialProcess R_dom τ α_seq β_seq hβ_mem π₀ q₀ hprob₀
    have hT₁_eq : ∫ ω, totLyap R_dom τ (π 0 ω) (q 0 ω) ∂μ = T₁_val := by
      simp_rw [hinit, hqinit, integral_const, probReal_univ, one_smul]; rfl
    refine ⟨η, hη_mem, Ω, mΩ, μ, hμ, ℱ, α_seq, β_seq, k₀, π, q, act, ?_⟩
    dsimp only
    rw [hT₁_eq]
    refine ⟨hproc, hinit, hqinit, fun k ↦ by dsimp [β_seq]; push_cast; rfl,
      Nat.le_ceil _, fun _ ↦ rfl, hpow_lt1, fun K hK ↦ ?_⟩
    have hK0 : K = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      linarith
    subst hK0
    have hconst : (fun ω ↦ nashGap R_dom (π 0 ω)) = fun _ ↦ (1 : ℝ) :=
      funext fun ω ↦ by rw [hinit ω]; exact nashGap_unif_dom
    rw [hconst, integral_const, probReal_univ, one_smul]
    norm_num
  · intro C ε ν hC hε hν τ c_sep β_paper α
    have hε_pos : 0 < ε := hε.1
    have hτ_pos : 0 < τ := div_pos (mul_pos (gTauChoice_pos hν) hε_pos) (by positivity)
    have hR_norm : ‖R_dom‖ = 2 := l2_opNorm_dom
    have hc_sep_pos : 0 < c_sep := by
      dsimp only [c_sep]; rw [hR_norm]
      exact div_pos (mul_pos (gAlphaBetaChoice_pos hν) (pow_pos hτ_pos 3)) (by norm_num)
    have hα_pos : 0 < α := by
      simp only [α, β_paper, hR_norm]
      exact div_pos (div_pos (mul_pos hC (Real.rpow_pos_of_pos hε_pos _)) (by norm_num)) hc_sep_pos
    have hV_nn : 0 ≤ stratLyap R_dom τ π₀ := stratLyap_nonneg isZeroSum_dom hτ_pos.le hprob₀
    set M : ℝ := max 1 (Real.sqrt (ε / (96 * α) + 1))
    refine ⟨by rw [nashGap_unif_dom]; exact hε.2, M,
      lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro q₁ T₁ deltaConst
    obtain ⟨h00, h01, h10, h11⟩ := expectedPayoff_unif_dom
    have hq_val : qLyap R_dom π₀ q₁ = 4 * M ^ 2 + 2 := by
      rw [qLyap_def, Fin.sum_univ_two]
      have hs0 : ∑ a : TwoPlayerAction (Fin 2) (Fin 2) 0,
          (q₁ 0 a - expectedPayoff R_dom π₀ 0 a) ^ 2 = (M - 1) ^ 2 + (M - (-1)) ^ 2 := by
        change ∑ a : Fin 2, (q₁ 0 (a2 a) - expectedPayoff R_dom π₀ 0 (a2 a)) ^ 2 = _
        rw [Fin.sum_univ_two, h00, h01]
      have hs1 : ∑ a : TwoPlayerAction (Fin 2) (Fin 2) 1,
          (q₁ 1 a - expectedPayoff R_dom π₀ 1 a) ^ 2 = M ^ 2 + M ^ 2 := by
        change ∑ a : Fin 2, (q₁ 1 (a2 a) - expectedPayoff R_dom π₀ 1 (a2 a)) ^ 2 = _
        rw [Fin.sum_univ_two, h10, h11]; simp [q₁]
      rw [hs0, hs1]; ring
    have hT1_ge : 4 * M ^ 2 ≤ T₁ := by dsimp only [T₁]; rw [totLyap_def, hq_val]; linarith
    have hM_sq : ε / (96 * α) + 1 ≤ M ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (le_max_right (1 : ℝ) (Real.sqrt (ε / (96 * α) + 1))) 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hT1_gt : ε / (24 * α) < T₁ := by
      have h1 : ε / (24 * α) + 4 = 4 * (ε / (96 * α) + 1) := by ring
      linarith
    have hT1_ge4 : 4 ≤ T₁ := by have h1 : 1 ≤ M := le_max_left 1 _; nlinarith
    have h3T1 : 1 ≤ 3 * T₁ / ε := by rw [le_div_iff₀ hε_pos]; linarith [hε.2]
    have hrpow_ge : 3 * T₁ / ε ≤ (3 * T₁ / ε) ^ (1 + ν) := by
      conv_lhs => rw [← Real.rpow_one (3 * T₁ / ε)]
      exact Real.rpow_le_rpow_of_exponent_le h3T1 (by linarith)
    have hinv_delta : 2 * (3 * T₁ / ε) ≤ 1 / deltaConst := by
      rw [show 1 / deltaConst = 2 * (3 * T₁ / ε) ^ (1 + ν) by
        rw [show 1 / deltaConst = 2 * ((ε / (3 * T₁)) ^ (1 + ν))⁻¹ by dsimp [deltaConst]; ring,
          ← Real.inv_rpow (by positivity), inv_div]]
      linarith
    have hprod_gt : 1 < α * ((2 * 2 : ℝ) / deltaConst) := by
      have h1 : 1 < 24 * α * T₁ / ε := by
        rw [lt_div_iff₀ hε_pos]
        have := mul_lt_mul_of_pos_left hT1_gt (by positivity : 0 < 24 * α)
        have hsimp : 24 * α * (ε / (24 * α)) = ε := by field_simp
        linarith
      have h2 : 24 * α * T₁ / ε = α * (8 * (3 * T₁ / ε)) := by ring
      have h3 : α * (8 * (3 * T₁ / ε)) ≤ α * ((2 * 2 : ℝ) / deltaConst) := by
        rw [show (2 * 2 : ℝ) / deltaConst = 4 * (1 / deltaConst) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) hα_pos.le
      linarith
    have hcontr_gt : 1 < 1 - α + α ^ 2 * ((2 * 2 : ℝ) / deltaConst) := by
      have h0 : 0 < α * (α * ((2 * 2 : ℝ) / deltaConst) - 1) :=
        mul_pos hα_pos (sub_pos.mpr hprod_gt)
      linarith
    exact ⟨lt_trans (by positivity) hT1_gt,
      div_pos (Real.rpow_pos_of_pos (by positivity) _) (by norm_num), hprod_gt, hcontr_gt⟩

end Item10Erratum

/-! ### 5. Item 11 Errata Witness: Misplaced `e` Factors in `LemUpperBound*` -/

section Item11Erratum

/-- Strict `AlgPartial` stochastic-process counterexamples (`π 0 = uniformProfile`, `q 0 = 0`,
`α (k + 1) = β (k + 1) / timescaleSep R r τ` with `α k ∈ (0, 1)`) to the misplaced Euler's number
`e` in `\label{LemUpperBound_general}(b)` (lines 2976–2985, 3396), `\label{LemUpperBound}(b)`
(line 1845), and `\label{LemUpperBoundFull}(b)` (line 2945):
1. For `\label{LemUpperBound_general}(b)`, on `R_dom = twoPlayerBlockMatrix !![1, 1; -1, -1]` with
   `τ = 1`, `r = 1 / 4`, `β₀ = 1 / 100`, `η = 1 / 2`, `k₀ = 10000`, `ξ = 2`, `δ = 1 / 2`, `K = 3`,
   every printed hypothesis holds, yet for every `ω`, `q 1 ω 0 (a2 0) - q 1 ω 0 (a2 1) = 2 * α 1 >
   0` drives `π 2 ω 0 (a2 1) < 1 / 2 = δ`, so `¬ IsDeltaGood (1 / 2) 3 π`.
2. For `\label{LemUpperBound}(b)` and `\label{LemUpperBoundFull}(b)`, on
   `R_sym = twoPlayerBlockMatrix !![1, -(1 / 2); -(1 / 2), 1]` (`‖R_sym‖ = 3 / 2`) with `ε = 1 / 2`,
   `ν = 1 / 4`, `η = 1 / 2`, `π 0 = uniformProfile`, `q 0 = 0`, we have `ε ≤ 4 * ‖R_sym‖^2`,
   `T₁ = 79 / 240`, `3 * T₁ = 79 / 80 > 1 / 2 = ε`, and printed
   `δ_printed = (40 / 79)^(5 / 4) * e / 2 ∈ (1 / 2, 1)`, which satisfies the printed `K = 1`
   threshold and fails `IsDeltaGood δ_printed 1 π` at iteration `k = 0`. -/
theorem erratum_lemUpperBound_e_factor :
    let R_dom := twoPlayerBlockMatrix (!![(1 : ℝ), 1; -1, -1])
    let R_sym := twoPlayerBlockMatrix (!![(1 : ℝ), -(1 / 2); -(1 / 2), 1])
    let π₀ := uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2))
    let q₀ : ∀ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i → ℝ := fun _ _ ↦ 0
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (ℱ : Filtration ℕ mΩ) (π q : ℕ → Ω → (∀ i, TwoPlayerAction (Fin 2) (Fin 2) i → ℝ))
        (act : ℕ → Ω → (∀ i, TwoPlayerAction (Fin 2) (Fin 2) i)),
      let r : ℝ := 1 / 4
      let β₀ : ℝ := 1 / 100
      let η : ℝ := 1 / 2
      let k₀ : ℕ := 10000
      let ξ : ℝ := 2
      let δ : ℝ := 1 / 2
      let β : ℕ → ℝ := fun k ↦ β₀ / ((k + k₀ : ℝ) ^ η)
      let α : ℕ → ℝ := fun k ↦ β k / timescaleSep R_dom r 1
      IsAlgPartialProcess μ ℱ R_dom 1 α β π q act ∧
        (∀ ω, π 0 ω = π₀) ∧ (∀ ω, q 0 ω = q₀) ∧
        (∀ k, α (k + 1) ∈ Set.Ioo (0 : ℝ) 1) ∧
        δ ∈ Set.Ioo (0 : ℝ) 1 ∧ β₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ η ∈ Set.Ioo (0 : ℝ) 1 ∧
        (k₀ : ℝ) = (2 * η / β₀) ^ (1 / (1 - η)) ∧
        -(ξ * β 1) ≤ Real.log (1 - β 1) ∧
        ((3 + k₀ : ℝ) ^ (1 - η)) ≤ ((1 - η) / (ξ * β₀)) *
          Real.log (Real.exp 1 / ((maxActions (TwoPlayerAction (Fin 2) (Fin 2)) : ℝ) * δ)) +
            (1 + k₀ : ℝ) ^ (1 - η) ∧
        ¬ IsDeltaGood δ 3 π) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (ℱ : Filtration ℕ mΩ) (π q : ℕ → Ω → (∀ i, TwoPlayerAction (Fin 2) (Fin 2) i → ℝ))
        (act : ℕ → Ω → (∀ i, TwoPlayerAction (Fin 2) (Fin 2) i)),
      let ε : ℝ := 1 / 2
      let ν : ℝ := 1 / 4
      let η : ℝ := 1 / 2
      let r := rChoice ν
      let ξ := xiChoice ν
      let τ := tauChoice (Fintype.card (Fin 2)) (maxActions (TwoPlayerAction (Fin 2) (Fin 2))) r ε
      let T₁ : ℝ := ∫ ω, totLyap R_sym τ (π 0 ω) (q 0 ω) ∂μ
      let δ_printed : ℝ := (ε / (3 * T₁)) ^ (1 + ν) * Real.exp 1 /
        (maxActions (TwoPlayerAction (Fin 2) (Fin 2)) : ℝ)
      let β₀ := betaChoice R_sym (Fintype.card (Fin 2))
        (maxActions (TwoPlayerAction (Fin 2) (Fin 2))) ε r δ_printed
      let k₀ : ℕ := Nat.ceil ((2 * η / ((1 - 2 * r) * β₀)) ^ (1 / (1 - η)))
      let β : ℕ → ℝ := fun k ↦ β₀ / ((k + k₀ : ℝ) ^ η)
      let α : ℕ → ℝ := fun k ↦ β k / timescaleSep R_sym r τ
      IsAlgPartialProcess μ ℱ R_sym τ α β π q act ∧
        (∀ ω, π 0 ω = π₀) ∧ (∀ ω, q 0 ω = q₀) ∧
        (∀ k, α (k + 1) ∈ Set.Ioo (0 : ℝ) 1) ∧
        ε ≤ 4 * ‖R_sym‖ ^ 2 ∧
        T₁ = 79 / 240 ∧ ε < 3 * T₁ ∧ ξ ∈ Set.Ioo (1 : ℝ) (Real.sqrt (1 + ν)) ∧
        β₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ -(ξ * β 1) ≤ Real.log (1 - β 1) ∧
        δ_printed ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
        (1 : ℝ) ≤ (ξ / (1 - 2 * r) * ((1 - η) / β₀) * Real.log (3 * T₁ / ε) +
          (1 + k₀ : ℝ) ^ (1 - η)) ^ (1 / (1 - η)) - (k₀ : ℝ) ∧
        ¬ IsDeltaGood δ_printed 1 π) := by
  intro R_dom R_sym π₀ q₀
  have hAmax_eq : maxActions (TwoPlayerAction (Fin 2) (Fin 2)) = 2 := by
    rw [maxActions_twoPlayerAction, Fintype.card_fin, max_self]
  have hprob₀ : ∀ i, IsProbDist (π₀ i) := fun i ↦ isProbDist_uniformProfile i
  have hπ₀_half : ∀ i (a : TwoPlayerAction (Fin 2) (Fin 2) i), π₀ i a = 1 / 2 := fun i a ↦ by
    dsimp [π₀]; rw [uniformProfile_apply]
    fin_cases i <;> change (Fintype.card (Fin 2) : ℝ)⁻¹ = 1 / 2 <;> norm_num
  constructor
  · let r : ℝ := 1 / 4
    let β₀ : ℝ := 1 / 100
    let η : ℝ := 1 / 2
    let k₀ : ℕ := 10000
    let β_a : ℕ → ℝ := fun k ↦ β₀ / ((k + k₀ : ℝ) ^ η)
    let α_a : ℕ → ℝ := fun k ↦ β_a k / timescaleSep R_dom r 1
    have hts : timescaleSep R_dom r 1 = 3 / 256 := by
      rw [timescaleSep_def, l2_opNorm_dom]; dsimp [r]; norm_num
    have hβ_le : ∀ k, β_a (k + 1) ≤ 1 / 10000 := fun k ↦ by
      have hge : (100 : ℝ) ≤ ((k + 1 : ℕ) + 10000 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        calc (100 : ℝ) = Real.sqrt (100 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt ((k + 1 : ℕ) + 10000 : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
      dsimp only [β_a, β₀, η, k₀]
      rw [div_le_iff₀ (by positivity)]
      push_cast at hge ⊢; nlinarith
    have hβ_pos : ∀ k, 0 < β_a (k + 1) := fun k ↦ by dsimp [β_a, β₀]; positivity
    have hβ_a_mem : ∀ k, β_a (k + 1) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
      ⟨(hβ_pos k).le, (hβ_le k).trans (by norm_num)⟩
    have hα_mem : ∀ k, α_a (k + 1) ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
      dsimp only [α_a]; rw [hts]
      exact ⟨div_pos (hβ_pos k) (by norm_num), by linarith [hβ_le k]⟩
    obtain ⟨Ω, mΩ, μ, hμ, ℱ, π, q, act, hproc, hinit, hqinit, _⟩ :=
      exists_isAlgPartialProcess R_dom 1 α_a β_a hβ_a_mem π₀ q₀ hprob₀
    have hlog_ge : -(2 * β_a 1) ≤ Real.log (1 - β_a 1) :=
      log_one_sub_ge_neg_mul_local (hβ_pos 0).le (by linarith [hβ_le 0]) (by linarith [hβ_le 0])
    have hrhs_ge : ((3 + k₀ : ℝ) ^ (1 - η)) ≤
        ((1 - η) / (2 * β₀)) *
          Real.log (Real.exp 1 / ((maxActions (TwoPlayerAction (Fin 2) (Fin 2)) : ℝ) * (1 / 2))) +
            (1 + k₀ : ℝ) ^ (1 - η) := by
      rw [hAmax_eq]; dsimp only [η, β₀, k₀]; norm_num
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity),
        Real.sq_sqrt (by norm_num), add_sq, Real.sq_sqrt (by norm_num)]
      linarith [Real.sqrt_nonneg 10001]
    have hngood : ¬ IsDeltaGood (1 / 2 : ℝ) 3 π := by
      intro hgood
      have hne : (Set.univ : Set Ω).Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        have hm := hμ.measure_univ
        rw [h, measure_empty] at hm
        exact zero_ne_one hm
      obtain ⟨hω, -⟩ := hne
      have h2 := (isDeltaGood_iff (1 / 2) 3 π).mp hgood 2 (by norm_num) hω 0 (a2 1)
      have hp_upd := (isAlgPartialProcess_iff μ ℱ R_dom 1 α_a β_a π q act).mp hproc |>.2.2.2.2.1
      have hq_upd := (isAlgPartialProcess_iff μ ℱ R_dom 1 α_a β_a π q act).mp hproc |>.2.2.2.2.2.1
      have hπ1 : π 1 hω = π₀ := by
        funext i a
        rw [hp_upd 0 hω, algPartialStrategyStep_apply, hinit hω, hqinit hω, hπ₀_half i a]
        have hbr0 : regBestResp 1 (q₀ i) a = 1 / 2 := by
          rw [regBestResp_apply]
          simp only [q₀, mul_zero, Real.exp_zero]
          fin_cases i <;>
            (change (1 : ℝ) / (∑ _ : Fin 2, (1 : ℝ)) = 1 / 2; norm_num)
        rw [hbr0]; ring
      have hpay0 : ∀ x : (∀ i, TwoPlayerAction (Fin 2) (Fin 2) i),
          R_dom ⟨0, a2 0⟩ ⟨1, x 1⟩ = 1 ∧ R_dom ⟨0, a2 1⟩ ⟨1, x 1⟩ = -1 := fun x ↦ by
        have h0 : R_dom ⟨0, a2 0⟩ ⟨1, x 1⟩ = (!![(1 : ℝ), 1; -1, -1]) 0 (x 1) :=
          twoPlayerBlockMatrix_zero_one _ _ _
        have h1 : R_dom ⟨0, a2 1⟩ ⟨1, x 1⟩ = (!![(1 : ℝ), 1; -1, -1]) 1 (x 1) :=
          twoPlayerBlockMatrix_zero_one _ _ _
        rw [h0, h1]
        have : ∀ y : Fin 2, (!![(1 : ℝ), 1; -1, -1]) 0 y = 1 ∧
            (!![(1 : ℝ), 1; -1, -1]) 1 y = -1 := fun y ↦ by fin_cases y <;> norm_num
        exact this (x 1)
      have hq_lt : q 1 hω 0 (a2 1) < q 1 hω 0 (a2 0) := by
        have hα1_pos : 0 < α_a 1 := (hα_mem 0).1
        have hsum_pay (a : TwoPlayerAction (Fin 2) (Fin 2) 0) :
            ∑ j : Fin 2, R_dom ⟨0, a⟩ ⟨j, act 0 hω j⟩ = R_dom ⟨0, a⟩ ⟨1, act 0 hω 1⟩ := by
          rw [Fin.sum_univ_two]
          have h00 : R_dom ⟨0, a⟩ ⟨0, act 0 hω 0⟩ = 0 := twoPlayerBlockMatrix_zero_zero _ _ _
          rw [h00, zero_add]
        have hq0_eq : q 1 hω 0 (a2 0) =
            if a2 0 = act 0 hω 0 then 2 * α_a 1 else 0 := by
          rw [hq_upd 0 hω, tdStep_apply, hinit hω, hqinit hω, zero_add, hπ₀_half]
          simp only [q₀, zero_add, sub_zero, hsum_pay, (hpay0 (act 0 hω)).1]
          split_ifs <;> ring
        have hq1_eq : q 1 hω 0 (a2 1) =
            if a2 1 = act 0 hω 0 then -(2 * α_a 1) else 0 := by
          rw [hq_upd 0 hω, tdStep_apply, hinit hω, hqinit hω, zero_add, hπ₀_half]
          simp only [q₀, zero_add, sub_zero, hsum_pay, (hpay0 (act 0 hω)).2]
          split_ifs <;> ring
        rw [hq0_eq, hq1_eq]
        have hact0 : act 0 hω 0 = a2 0 ∨ act 0 hω 0 = a2 1 := by
          generalize act 0 hω 0 = x; fin_cases x
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hne01 : a2 (i := 0) 0 ≠ a2 1 := by decide
        rcases hact0 with h0 | h1
        · rw [h0]; simp [hne01.symm]; linarith
        · rw [h1]; simp [hne01]; linarith
      have hbr_lt : regBestResp 1 (q 1 hω 0) (a2 1) < 1 / 2 := by
        rw [regBestResp_apply]
        have hsum : ∑ x : TwoPlayerAction (Fin 2) (Fin 2) 0, Real.exp (1⁻¹ * q 1 hω 0 x) =
            Real.exp (q 1 hω 0 (a2 0)) + Real.exp (q 1 hω 0 (a2 1)) := by
          change ∑ x : Fin 2, Real.exp (1⁻¹ * q 1 hω 0 (a2 x)) = _
          rw [Fin.sum_univ_two]; simp [a2]
        rw [hsum, inv_one, one_mul, div_lt_iff₀ (by positivity)]
        have hexp_lt : Real.exp (q 1 hω 0 (a2 1)) < Real.exp (q 1 hω 0 (a2 0)) :=
          Real.exp_lt_exp.mpr hq_lt
        linarith
      have hπ2_lt : π 2 hω 0 (a2 1) < 1 / 2 := by
        rw [hp_upd 1 hω, algPartialStrategyStep_apply, hπ1, hπ₀_half]
        have hβ2_pos : 0 < β_a 2 := hβ_pos 1
        nlinarith [mul_neg_of_pos_of_neg hβ2_pos (sub_neg.mpr hbr_lt)]
      linarith
    refine ⟨Ω, mΩ, μ, hμ, ℱ, π, q, act, hproc, hinit, hqinit, hα_mem,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_,
      hlog_ge, hrhs_ge, hngood⟩
    norm_num [k₀, η, β₀]
  · let ε : ℝ := 1 / 2
    let ν : ℝ := 1 / 4
    let η : ℝ := 1 / 2
    let r : ℝ := rChoice ν
    let ξ : ℝ := xiChoice ν
    let τ : ℝ := tauChoice (Fintype.card (Fin 2)) (maxActions (TwoPlayerAction (Fin 2) (Fin 2))) r ε
    have hr_val : r = 1 / 40 := by dsimp only [r, ν]; rw [rChoice_def]; norm_num
    have hξ_val : ξ = 17 / 16 := by dsimp only [ξ, ν]; rw [xiChoice_def]; norm_num
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hτ_val : τ = 19 / (480 * Real.log 2) := by
      dsimp [τ, ε]; rw [tauChoice_def, hr_val, hAmax_eq, Fintype.card_fin]
      push_cast; field_simp [hlog2.ne']; ring
    have hτ_pos : 0 < τ := by rw [hτ_val]; positivity
    have hV_val : stratLyap R_sym τ π₀ = 19 / 240 := by
      rw [stratLyap_unif_sym12 hτ_pos, hτ_val]; field_simp [hlog2.ne']; norm_num
    have hQ_val : qLyap R_sym π₀ q₀ = 1 / 4 := by
      obtain ⟨h0, h1⟩ := expectedPayoff_unif_sym12
      rw [qLyap_def, Fin.sum_univ_two]
      have hs0 : ∑ a : TwoPlayerAction (Fin 2) (Fin 2) 0,
          (q₀ 0 a - expectedPayoff R_sym π₀ 0 a) ^ 2 = 1 / 8 := by
        change ∑ a : Fin 2, (q₀ 0 (a2 a) - expectedPayoff R_sym π₀ 0 (a2 a)) ^ 2 = 1 / 8
        rw [Fin.sum_univ_two, h0, h0]; norm_num [q₀]
      have hs1 : ∑ a : TwoPlayerAction (Fin 2) (Fin 2) 1,
          (q₀ 1 a - expectedPayoff R_sym π₀ 1 a) ^ 2 = 1 / 8 := by
        change ∑ a : Fin 2, (q₀ 1 (a2 a) - expectedPayoff R_sym π₀ 1 (a2 a)) ^ 2 = 1 / 8
        rw [Fin.sum_univ_two, h1, h1]; norm_num [q₀]
      rw [hs0, hs1]; norm_num
    let T₁_const : ℝ := totLyap R_sym τ π₀ q₀
    have hT₁_val : T₁_const = 79 / 240 := by
      dsimp only [T₁_const]; rw [totLyap_def, hV_val, hQ_val]; norm_num
    let δ_printed : ℝ := (ε / (3 * T₁_const)) ^ (1 + ν) * Real.exp 1 /
      (maxActions (TwoPlayerAction (Fin 2) (Fin 2)) : ℝ)
    have hδ_pow4 : δ_printed ^ 4 = ((40 / 79 : ℝ) ^ 5 * (Real.exp 1) ^ 4) / 16 := by
      dsimp only [δ_printed, ε, ν]; rw [hT₁_val, hAmax_eq]
      have hpow : ((1 / 2 : ℝ) / (3 * (79 / 240))) ^ (1 + (1 / 4 : ℝ)) =
          (40 / 79 : ℝ) ^ (5 / 4 : ℝ) := by norm_num
      rw [hpow, div_pow, mul_pow, ← Real.rpow_natCast ((40 / 79 : ℝ) ^ (5 / 4 : ℝ)) 4,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hδ_mem : δ_printed ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
      have hδ_nn : 0 ≤ δ_printed := by dsimp only [δ_printed]; rw [hT₁_val]; positivity
      have he_lo : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he_hi : Real.exp 1 < 3 := Real.exp_one_lt_three
      have he4_lo : (53 : ℝ) < (Real.exp 1) ^ 4 := by
        have h2 : (27 / 10 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
        nlinarith
      have he4_hi : (Real.exp 1) ^ 4 < 81 := by
        have h2 : (Real.exp 1) ^ 2 < (3 : ℝ) ^ 2 := by nlinarith [Real.exp_pos 1]
        nlinarith
      have h4_lo : (1 / 2 : ℝ) ^ 4 < δ_printed ^ 4 := by rw [hδ_pow4]; nlinarith
      have h4_hi : δ_printed ^ 4 < (1 : ℝ) ^ 4 := by rw [hδ_pow4]; nlinarith
      constructor
      · by_contra hle; push Not at hle
        exact not_lt.mpr (pow_le_pow_left₀ hδ_nn hle 4) h4_lo
      · by_contra hge; push Not at hge
        exact not_lt.mpr (pow_le_pow_left₀ zero_le_one hge 4) h4_hi
    let β₀ : ℝ := betaChoice R_sym (Fintype.card (Fin 2))
      (maxActions (TwoPlayerAction (Fin 2) (Fin 2))) ε r δ_printed
    let k₀ : ℕ := Nat.ceil ((2 * η / ((1 - 2 * r) * β₀)) ^ (1 / (1 - η)))
    let β_b : ℕ → ℝ := fun k ↦ β₀ / ((k + k₀ : ℝ) ^ η)
    let α_b : ℕ → ℝ := fun k ↦ β_b k / timescaleSep R_sym r τ
    have hβ₀_pos : 0 < β₀ := by
      dsimp [β₀]
      exact betaChoice_pos R_sym (by rw [l2_opNorm_sym12]; norm_num) (by rw [hAmax_eq])
        ⟨by rw [hr_val]; norm_num, by rw [hr_val]; norm_num⟩ (by norm_num) (by linarith [hδ_mem.1])
    have hts_pos : 0 < timescaleSep R_sym r τ := by
      rw [timescaleSep_def, hr_val, l2_opNorm_sym12]; positivity
    have hts_le : timescaleSep R_sym r τ ≤ 1 / 100 := by
      have hτ_le : τ ≤ 1 / 8 := by
        dsimp [τ, ε]; exact (tauChoice_le_quarter_eps (by rw [hAmax_eq])
          ⟨by rw [hr_val]; norm_num, by rw [hr_val]; norm_num⟩ (by norm_num)).trans (by norm_num)
      rw [timescaleSep_def, hr_val, l2_opNorm_sym12]
      have hτ3 : τ ^ 3 ≤ 1 := pow_le_one₀ hτ_pos.le (hτ_le.trans (by norm_num))
      have hdiv : (1 / 40 : ℝ) * (1 - 1 / 40) * τ ^ 3 / (4 * (3 / 2) ^ 2) ≤
          (1 / 40 : ℝ) * (1 - 1 / 40) * 1 / (4 * (3 / 2) ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτ3 (by norm_num)) (by norm_num)
      linarith
    have hβ₀_div_ts_lt : β₀ / timescaleSep R_sym r τ < 1 := by
      rw [show β₀ = (1 - 2 * r) * (timescaleSep R_sym r τ) ^ 2 * δ_printed * ε /
          (15 * (maxActions (TwoPlayerAction (Fin 2) (Fin 2)) : ℝ) ^ 2 *
            (Fintype.card (Fin 2) : ℝ) ^ 2 * ‖R_sym‖ ^ 2) by simp [β₀, betaChoice_def, τ]]
      rw [show (1 - 2 * r) * (timescaleSep R_sym r τ) ^ 2 * δ_printed * ε /
          (15 * (maxActions (TwoPlayerAction (Fin 2) (Fin 2)) : ℝ) ^ 2 *
            (Fintype.card (Fin 2) : ℝ) ^ 2 * ‖R_sym‖ ^ 2) / timescaleSep R_sym r τ =
          (1 - 2 * r) * timescaleSep R_sym r τ * δ_printed * ε /
            (15 * (maxActions (TwoPlayerAction (Fin 2) (Fin 2)) : ℝ) ^ 2 *
              (Fintype.card (Fin 2) : ℝ) ^ 2 * ‖R_sym‖ ^ 2) by
        field_simp [hts_pos.ne']]
      rw [hAmax_eq, Fintype.card_fin, l2_opNorm_sym12, hr_val]
      dsimp only [ε]
      have hnum : (1 - 2 * (1 / 40 : ℝ)) * timescaleSep R_sym (1 / 40) τ * δ_printed * (1 / 2) ≤
          1 := by
        have hcd : timescaleSep R_sym (1 / 40) τ * δ_printed ≤ 1 := by
          have := mul_le_mul (hr_val ▸ hts_le) hδ_mem.2.le (by linarith [hδ_mem.1]) (by norm_num)
          linarith
        nlinarith [mul_nonneg (hr_val ▸ hts_pos.le) (by linarith [hδ_mem.1] : 0 ≤ δ_printed)]
      push_cast; linarith
    have hβ₀_lt_1_20 : β₀ < 1 / 20 := by
      have := mul_lt_mul_of_pos_right hβ₀_div_ts_lt hts_pos
      rw [div_mul_cancel₀ _ hts_pos.ne', one_mul] at this
      linarith
    have hβ₀_lt_half : β₀ < 1 / 2 := by linarith
    have hβ_b_mem : ∀ k, β_b (k + 1) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) + k₀ : ℝ) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by push_cast; linarith) (by norm_num)
      dsimp [β_b, η]
      exact ⟨div_nonneg hβ₀_pos.le (by positivity),
        (div_le_self hβ₀_pos.le (by simpa using hk1)).trans (by linarith)⟩
    have hα_b_mem : ∀ k, α_b (k + 1) ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) + k₀ : ℝ) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by push_cast; linarith) (by norm_num)
      have hle : β_b (k + 1) ≤ β₀ := div_le_self hβ₀_pos.le (by simpa [β_b, η] using hk1)
      have hpos : 0 < β_b (k + 1) := by dsimp [β_b]; positivity
      exact ⟨div_pos hpos hts_pos, (div_le_div_of_nonneg_right hle hts_pos.le).trans_lt
        hβ₀_div_ts_lt⟩
    obtain ⟨Ω, mΩ, μ, hμ, ℱ, π, q, act, hproc, hinit, hqinit, _⟩ :=
      exists_isAlgPartialProcess R_sym τ α_b β_b hβ_b_mem π₀ q₀ hprob₀
    have hT₁_eq : ∫ ω, totLyap R_sym τ (π 0 ω) (q 0 ω) ∂μ = T₁_const := by
      simp_rw [hinit, hqinit, integral_const, probReal_univ, one_smul]; rfl
    have hβ1_pos : 0 < β_b 1 := by dsimp [β_b]; positivity
    have hβ1_le : β_b 1 ≤ β₀ := by
      have hk1 : (1 : ℝ) ≤ (1 + k₀ : ℝ) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ k₀ from Nat.cast_nonneg k₀]) (by norm_num)
      dsimp [β_b, η]; exact div_le_self hβ₀_pos.le (by simpa using hk1)
    have hlog_ge : -(ξ * β_b 1) ≤ Real.log (1 - β_b 1) := by
      have hbd : ξ * β_b 1 ≤ ξ - 1 := by rw [hξ_val]; linarith
      exact log_one_sub_ge_neg_mul_local hβ1_pos.le (by linarith) hbd
    have hK_ge1 : (1 : ℝ) ≤ (ξ / (1 - 2 * r) * ((1 - η) / β₀) * Real.log (3 * T₁_const / ε) +
        (1 + k₀ : ℝ) ^ (1 - η)) ^ (1 / (1 - η)) - (k₀ : ℝ) := by
      have hlog_pos : 0 < Real.log (3 * T₁_const / ε) := by
        rw [hT₁_val]; exact Real.log_pos (by norm_num)
      have h12r : 0 < 1 - 2 * r := by rw [hr_val]; norm_num
      have hterm : 0 ≤ ξ / (1 - 2 * r) * ((1 - η) / β₀) * Real.log (3 * T₁_const / ε) := by
        have hξ0 : 0 ≤ ξ := by rw [hξ_val]; norm_num
        positivity
      have hbase_le : (1 + k₀ : ℝ) ^ (1 - η) ≤
          ξ / (1 - 2 * r) * ((1 - η) / β₀) * Real.log (3 * T₁_const / ε) +
            (1 + k₀ : ℝ) ^ (1 - η) := le_add_of_nonneg_left hterm
      have hpow := Real.rpow_le_rpow (by positivity) hbase_le (by norm_num : (0 : ℝ) ≤ 1 / (1 - η))
      have h1k0 : (0 : ℝ) < 1 + k₀ := by positivity
      rw [← Real.rpow_mul h1k0.le, show (1 - η) * (1 / (1 - η)) = 1 by dsimp [η]; norm_num,
        Real.rpow_one] at hpow
      linarith
    have hngood : ¬ IsDeltaGood δ_printed 1 π := by
      intro hgood
      have hne : (Set.univ : Set Ω).Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        have hm := hμ.measure_univ
        rw [h, measure_empty] at hm
        exact zero_ne_one hm
      obtain ⟨hω, -⟩ := hne
      have h0 := (isDeltaGood_iff δ_printed 1 π).mp hgood 0 zero_lt_one hω 0 (a2 0)
      rw [hinit, hπ₀_half] at h0
      linarith [hδ_mem.1]
    refine ⟨Ω, mΩ, μ, hμ, ℱ, π, q, act, ?_⟩
    dsimp only
    rw [hT₁_eq]
    exact ⟨hproc, hinit, hqinit, hα_b_mem, by rw [l2_opNorm_sym12]; norm_num [ε],
      hT₁_val, by rw [hT₁_val]; norm_num [ε],
      (xiChoice_mem (by norm_num : (0 : ℝ) < 1 / 4)).1,
      ⟨hβ₀_pos, hβ₀_lt_half⟩, hlog_ge, hδ_mem, hK_ge1, hngood⟩

end Item11Erratum

end

end Papers.arxiv_2407_20128

end
