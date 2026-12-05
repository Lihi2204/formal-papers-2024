module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhil S Anand, Arash Bahari Kordabad, Mario
   Zanon, Sebastien Gros, "Optimality Conditions for Model Predictive Control: Rethinking
   Predictive Model Design", arXiv:2412.18268, https://arxiv.org/abs/2412.18268. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Papers.arxiv_2412_18268.ClassKComparison
public import Papers.arxiv_2412_18268.MDPBellman

/-!
# Necessary and Sufficient Optimality Conditions for Model-Based MDPs and Deterministic MPC

This module formalizes the main theorems of Section 2.2 (`\ref{sec:MPC}`) and Section 3.1
(`\ref{sec:theorem}`) of Anand, Kordabad, Zanon, and Gros (`arXiv:2412.18268`), proved under
standard Lean axioms:

1. **Theorem 1 (`\label{Th:necesary_condition}`)**: necessary and sufficient class-$\mathcal{K}$
   sandwich condition on the single-step model Bellman advantage with potential shaping
   `\Lambda(s, a)` (`\eqref{eq:necessary_condition}`–`\eqref{eq:ValueFunctionMatching}`) for
   action-minimizer matching and optimal policy equivalence.
2. **Corollary 2 (`\label{Th:sufficient_condition}`)**: constant-bias sufficient condition
   (`\eqref{eq:suficient_condition}`) and constant-potential specialization of Theorem 1,
   together with Bellman contraction uniqueness when `0 ≤ γ < 1`.
3. **Deterministic MPC Trajectory Optimization (`\eqref{eq:MPC0}`–`\eqref{eq:MPC:Qmodel}`)**:
   finite-horizon state rollouts via `Dynamics.stateRollout`, extended-real value and
   action-value functions `mpcValue` and `mpcQValue`, Bellman recursion (`\eqref{eq:MPCPolicy}`–
   `\eqref{eq:modified_bellman_MPC}`), and exact agreement with stationary deterministic Bellman
   solutions.
4. **Corollary 3 (`\label{eq:ConditionFull}`)**: necessary and sufficient single-step optimality
   condition (`\eqref{eq:ConditionFull}`) for deterministic predictive models `f(s, a)`.

## Main declarations

* `Papers.«arxiv-2412.18268».trueBellmanAdvantage` and
  `Papers.«arxiv-2412.18268».modelBellmanAdvantage`
* `Papers.«arxiv-2412.18268».theorem1_necessary_sufficient_condition` and
  `Papers.«arxiv-2412.18268».theorem1_policy_optimality`
* `Papers.«arxiv-2412.18268».corollary2_constant_potential_iff`,
  `Papers.«arxiv-2412.18268».corollary2_sufficient_condition`, and
  `Papers.«arxiv-2412.18268».eq_sub_const_of_expected_value_diff`
* `Papers.«arxiv-2412.18268».mpcRollout`, `Papers.«arxiv-2412.18268».mpcHorizonCost`,
  `Papers.«arxiv-2412.18268».IsMPCFeasible`, `Papers.«arxiv-2412.18268».mpcValue`,
  `Papers.«arxiv-2412.18268».mpcQValue`, `Papers.«arxiv-2412.18268».mpcValue_eq_iInf_mpcQValue`,
  and `Papers.«arxiv-2412.18268».detMPCBellmanSolution`
* `Papers.«arxiv-2412.18268».detStorageDiff`,
  `Papers.«arxiv-2412.18268».detModelBellmanAdvantage`, and
  `Papers.«arxiv-2412.18268».corollary3_deterministic_mpc`

## Source correspondence

* Section 3.1, Theorem 1 (`\label{Th:necesary_condition}`,
  `\eqref{eq:necessary_condition}`–`\eqref{eq:ValueFunctionMatching}`):
  `trueBellmanAdvantage`, `modelBellmanAdvantage`, `theorem1_necessary_sufficient_condition`,
  `theorem1_policy_optimality`.
* Section 3.1, Corollary 2 (`\label{Th:sufficient_condition}`, `\eqref{eq:suficient_condition}`):
  `corollary2_constant_potential_iff`, `corollary2_sufficient_condition`,
  `eq_sub_const_of_expected_value_diff`.
* Section 2.2 (`\eqref{eq:MPC0}`–`\eqref{eq:MPC:Qmodel}`) and Section 3.1, Corollary 3
  (`\label{eq:ConditionFull}`, `\eqref{eq:ConditionFull}`–`\eqref{eq:value_model_to_value_mdp}`):
  `mpcRollout`, `mpcHorizonCost`, `IsMPCFeasible`, `mpcValue`, `mpcQValue`,
  `mpcValue_eq_iInf_mpcQValue`, `detMPCBellmanSolution`, `detStorageDiff`,
  `detModelBellmanAdvantage`, `corollary3_deterministic_mpc`.

## Potential Storage Difference Note

* Consistent with `MDPBellman.lean`, `modelBellmanAdvantage` evaluates `storageDiff` using the
  predictive model kernel `ρHat` (`\mathbb{E}_{\hat{\rho}}`) rather than `\mathbb{E}_{\rho}`
  as written in `Eq. (41)` (`\eqref{eq:storage}`) of `arXiv:2412.18268`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PaperLib

namespace Papers.arxiv_2412_18268

/-! ## 1. Theorem 1: Necessary and Sufficient Condition for Model-Based MDPs -/

section Theorem1

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Single-step Bellman advantage expression `L(s, a) + γ * E_ρ[V(s') | s, a] - V(s)`. -/
noncomputable def trueBellmanAdvantage (ρ : ProbabilityTheory.Kernel (S × A) S)
    (L : S → A → ℝ) (γ : ℝ) (V : S → ℝ) (s : S) (a : A) : ℝ :=
  L s a + γ * ∫ s', V s' ∂(ρ (s, a)) - V s

theorem trueBellmanAdvantage_def (ρ : ProbabilityTheory.Kernel (S × A) S)
    (L : S → A → ℝ) (γ : ℝ) (V : S → ℝ) (s : S) (a : A) :
    trueBellmanAdvantage ρ L γ V s a = L s a + γ * ∫ s', V s' ∂(ρ (s, a)) - V s :=
  rfl

/-- Potential-shaped single-step model Bellman advantage expression
`L(s, a) + Λ(s, a) + γ * E_{ρHat}[V(s') | s, a] - V(s)`. -/
noncomputable def modelBellmanAdvantage (ρHat : ProbabilityTheory.Kernel (S × A) S)
    (L : S → A → ℝ) (γ : ℝ) (lam : S → ℝ) (V : S → ℝ) (s : S) (a : A) : ℝ :=
  L s a + storageDiff ρHat γ lam s a + γ * ∫ s', V s' ∂(ρHat (s, a)) - V s

theorem modelBellmanAdvantage_def (ρHat : ProbabilityTheory.Kernel (S × A) S)
    (L : S → A → ℝ) (γ : ℝ) (lam : S → ℝ) (V : S → ℝ) (s : S) (a : A) :
    modelBellmanAdvantage ρHat L γ lam V s a =
      L s a + storageDiff ρHat γ lam s a + γ * ∫ s', V s' ∂(ρHat (s, a)) - V s :=
  rfl

/-- Along a Bellman solution `sol`, `trueBellmanAdvantage` coincides with `advantage sol`. -/
@[simp, grind =]
theorem trueBellmanAdvantage_eq_advantage {ρ : ProbabilityTheory.Kernel (S × A) S}
    {L : S → A → ℝ} {γ : ℝ} (sol : BellmanSolution ρ L γ) (s : S) (a : A) :
    trueBellmanAdvantage ρ L γ sol.VStar s a = advantage sol s a := by
  rw [trueBellmanAdvantage_def, advantage_def, sol.bellman_Q s a]

/-- When `modifiedV solHat lam = V` and `lam` is integrable under `ρHat (s, a)`,
`modelBellmanAdvantage` equals `modifiedAdvantage solHat lam`. -/
theorem modelBellmanAdvantage_eq_modifiedAdvantage {ρHat : ProbabilityTheory.Kernel (S × A) S}
    {L : S → A → ℝ} {γ : ℝ} (solHat : BellmanSolution ρHat L γ) (lam : S → ℝ) (V : S → ℝ)
    (s : S) (a : A) (hlam : MeasureTheory.Integrable lam (ρHat (s, a)))
    (hV : ∀ s', modifiedV solHat lam s' = V s') :
    modelBellmanAdvantage ρHat L γ lam V s a = modifiedAdvantage solHat lam s a := by
  have hVfun : V = modifiedV solHat lam := funext fun s' ↦ (hV s').symm
  rw [modelBellmanAdvantage_def, modifiedAdvantage_def,
    modifiedQ_eq_modifiedBellman solHat lam s a hlam, hVfun]

/-- **Theorem 1 (`\label{Th:necesary_condition}`)**: on compact nonempty state and action spaces
with continuous advantage functions and integrable value-function difference under `ρHat`, the
existence of class-$\mathcal{K}$ functions `α, β` and a potential `lam` matching
`modifiedV solHat lam = sol.VStar` such that `modelBellmanAdvantage` is sandwiched between
`α ∘ trueBellmanAdvantage` and `β ∘ trueBellmanAdvantage` is necessary and sufficient for
`argMinSet (solHat.QStar s) = argMinSet (sol.QStar s)` at every state `s`. -/
theorem theorem1_necessary_sufficient_condition
    [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {ρ ρHat : ProbabilityTheory.Kernel (S × A) S} {L : S → A → ℝ} {γ : ℝ}
    (sol : BellmanSolution ρ L γ) (solHat : BellmanSolution ρHat L γ)
    (hA_cont : Continuous (fun p : S × A ↦ advantage sol p.1 p.2))
    (hAHat_cont : Continuous (fun p : S × A ↦ advantage solHat p.1 p.2))
    (hInt_diff : ∀ s a,
      MeasureTheory.Integrable (fun s' ↦ sol.VStar s' - solHat.VStar s') (ρHat (s, a))) :
    (∃ (α β : ℝ → ℝ) (lam : S → ℝ),
      ODE.IsClassK α ∧ ODE.IsClassK β ∧
      (∀ s, modifiedV solHat lam s = sol.VStar s) ∧
      (∀ s a, MeasureTheory.Integrable lam (ρHat (s, a))) ∧
      ∀ s a,
        α (trueBellmanAdvantage ρ L γ sol.VStar s a) ≤
          modelBellmanAdvantage ρHat L γ lam sol.VStar s a ∧
        modelBellmanAdvantage ρHat L γ lam sol.VStar s a ≤
          β (trueBellmanAdvantage ρ L γ sol.VStar s a)) ↔
    (∀ s, argMinSet (solHat.QStar s) = argMinSet (sol.QStar s)) := by
  have hcor := corollary1_advantage_sandwich hA_cont hAHat_cont
    (fun p ↦ advantage_nonneg sol p.1 p.2)
    (fun s ↦ ⟨sol.πStar s, advantage_apply_πStar_eq_zero sol s⟩)
    (fun p ↦ advantage_nonneg solHat p.1 p.2)
    (fun s ↦ ⟨solHat.πStar s, advantage_apply_πStar_eq_zero solHat s⟩)
  have hargMin : (∀ s, actionArgMinSet (fun a ↦ advantage solHat s a) =
      actionArgMinSet (fun a ↦ advantage sol s a)) ↔
      (∀ s, argMinSet (solHat.QStar s) = argMinSet (sol.QStar s)) := by
    refine forall_congr' fun s ↦ ?_
    change argMinSet (advantage solHat s) = argMinSet (advantage sol s) ↔
      argMinSet (solHat.QStar s) = argMinSet (sol.QStar s)
    rw [argMinSet_advantage_eq_argMinSet_QStar, argMinSet_advantage_eq_argMinSet_QStar]
  constructor
  · rintro ⟨α, β, lam, hα, hβ, hVeq, hIntLam, hsand⟩
    refine hargMin.mp (hcor.mp ⟨α, β, hα, hβ, fun s a ↦ ?_⟩)
    have h1 := hsand s a
    rw [trueBellmanAdvantage_eq_advantage,
      modelBellmanAdvantage_eq_modifiedAdvantage solHat lam sol.VStar s a (hIntLam s a) hVeq,
      modifiedAdvantage_eq_advantage] at h1
    exact h1
  · intro heq
    obtain ⟨α, β, hα, hβ, hsand⟩ := hcor.mpr (hargMin.mpr heq)
    let lam : S → ℝ := fun s ↦ sol.VStar s - solHat.VStar s
    have hVeq : ∀ s, modifiedV solHat lam s = sol.VStar s := by
      intro s
      rw [modifiedV_def]
      dsimp only [lam]
      ring
    refine ⟨α, β, lam, hα, hβ, hVeq, hInt_diff, fun s a ↦ ?_⟩
    rw [trueBellmanAdvantage_eq_advantage,
      modelBellmanAdvantage_eq_modifiedAdvantage solHat lam sol.VStar s a (hInt_diff s a) hVeq,
      modifiedAdvantage_eq_advantage]
    exact hsand s a

/-- Any model-based optimal policy `solHat.πStar` is globally optimal at every state for the true
MDP whenever the class-$\mathcal{K}$ lower-bound condition of Theorem 1 holds. -/
theorem theorem1_policy_optimality
    {ρ ρHat : ProbabilityTheory.Kernel (S × A) S} {L : S → A → ℝ} {γ : ℝ}
    (sol : BellmanSolution ρ L γ) (solHat : BellmanSolution ρHat L γ)
    {α : ℝ → ℝ} {lam : S → ℝ} (hα : ODE.IsClassK α)
    (hVeq : ∀ s, modifiedV solHat lam s = sol.VStar s)
    (hIntLam : ∀ s a, MeasureTheory.Integrable lam (ρHat (s, a)))
    (hlow : ∀ s a,
      α (trueBellmanAdvantage ρ L γ sol.VStar s a) ≤
        modelBellmanAdvantage ρHat L γ lam sol.VStar s a) (s : S) :
    solHat.πStar s ∈ argMinSet (sol.QStar s) := by
  have hsub := actionArgMinSet_subset_of_classK_le
    (AStar := fun p : S × A ↦ advantage sol p.1 p.2)
    (AHat := fun p : S × A ↦ advantage solHat p.1 p.2)
    hα (advantage_nonneg sol) (fun s' ↦ ⟨sol.πStar s', advantage_apply_πStar_eq_zero sol s'⟩)
    (advantage_nonneg solHat) (fun s' ↦ ⟨solHat.πStar s', advantage_apply_πStar_eq_zero solHat s'⟩)
    (fun s' a' ↦ by
      have h1 := hlow s' a'
      rw [trueBellmanAdvantage_eq_advantage,
        modelBellmanAdvantage_eq_modifiedAdvantage solHat lam sol.VStar s' a' (hIntLam s' a') hVeq,
        modifiedAdvantage_eq_advantage] at h1
      exact h1) s
  rw [← argMinSet_advantage_eq_argMinSet_QStar]
  exact hsub (by
    rw [mem_actionArgMinSet_iff_eq_zero (advantage_nonneg solHat s)
      ⟨solHat.πStar s, advantage_apply_πStar_eq_zero solHat s⟩]
    exact advantage_apply_πStar_eq_zero solHat s)

end Theorem1

/-! ## 2. Corollary 2: Constant-Bias Sufficient Condition -/

section Corollary2

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- When `α = id`, `β = id`, and `lam` is constant `c`, the two-sided sandwich condition of
Theorem 1 is equivalent to the constant expected-value identity
`γ * (E_ρ[V*] - E_{ρHat}[V*]) = (1 - γ) * c`. -/
theorem corollary2_constant_potential_iff
    {ρ ρHat : ProbabilityTheory.Kernel (S × A) S} [ProbabilityTheory.IsMarkovKernel ρHat]
    {L : S → A → ℝ} {γ c : ℝ}
    (sol : BellmanSolution ρ L γ) :
    (∀ s a,
      (id : ℝ → ℝ) (trueBellmanAdvantage ρ L γ sol.VStar s a) ≤
        modelBellmanAdvantage ρHat L γ (fun _ ↦ c) sol.VStar s a ∧
      modelBellmanAdvantage ρHat L γ (fun _ ↦ c) sol.VStar s a ≤
        (id : ℝ → ℝ) (trueBellmanAdvantage ρ L γ sol.VStar s a)) ↔
    (∀ s a,
      γ * ((∫ s', sol.VStar s' ∂(ρ (s, a))) - (∫ s', sol.VStar s' ∂(ρHat (s, a)))) =
        (1 - γ) * c) := by
  have hstorage : ∀ s a, storageDiff ρHat γ (fun _ ↦ c) s a = (1 - γ) * c := by
    intro s a
    rw [storageDiff_def, MeasureTheory.integral_const, probReal_univ, one_smul]
    ring
  refine forall₂_congr fun s a ↦ ?_
  rw [trueBellmanAdvantage_def, modelBellmanAdvantage_def, hstorage s a, mul_sub]
  dsimp only [id_eq]
  rw [← le_antisymm_iff]
  constructor <;> intro h <;> linarith

/-- **Corollary 2 (`\label{Th:sufficient_condition}`, `\eqref{eq:suficient_condition}`)**:
if the difference between the expected true optimal value under `ρ` and under `ρHat` is a state-
and action-independent constant `Δ`, and `solHat.VStar` differs from `sol.VStar` by a constant
`c`, then `solHat.QStar` differs from `sol.QStar` by the global constant `γ * (Δ + c)`, so the
action-minimizer sets coincide and `solHat.πStar` is optimal for the true MDP. -/
theorem corollary2_sufficient_condition
    {ρ ρHat : ProbabilityTheory.Kernel (S × A) S} [ProbabilityTheory.IsMarkovKernel ρHat]
    {L : S → A → ℝ} {γ Δ c : ℝ}
    (sol : BellmanSolution ρ L γ) (solHat : BellmanSolution ρHat L γ)
    (hDelta : ∀ s a,
      (∫ s', sol.VStar s' ∂(ρ (s, a))) - (∫ s', sol.VStar s' ∂(ρHat (s, a))) = Δ)
    (hVshift : ∀ s, solHat.VStar s + c = sol.VStar s) :
    (∀ s a, solHat.QStar s a = sol.QStar s a - γ * (Δ + c)) ∧
    (∀ s, argMinSet (solHat.QStar s) = argMinSet (sol.QStar s)) ∧
    (∀ s, solHat.πStar s ∈ argMinSet (sol.QStar s)) := by
  have hQ : ∀ s a, solHat.QStar s a = sol.QStar s a - γ * (Δ + c) := by
    intro s a
    have hVfun : solHat.VStar = fun s' ↦ sol.VStar s' - c :=
      funext fun s' ↦ eq_sub_of_add_eq (hVshift s')
    have hVstar_fun : sol.VStar = fun s' ↦ solHat.VStar s' + c :=
      funext fun s' ↦ (hVshift s').symm
    have hint_V : MeasureTheory.Integrable sol.VStar (ρHat (s, a)) := by
      rw [hVstar_fun]
      exact (solHat.integrable_V s a).add (MeasureTheory.integrable_const c)
    rw [solHat.bellman_Q s a, sol.bellman_Q s a, hVfun,
      MeasureTheory.integral_sub hint_V (MeasureTheory.integrable_const c),
      MeasureTheory.integral_const, probReal_univ, one_smul]
    have hd : ∫ s', sol.VStar s' ∂(ρHat (s, a)) = (∫ s', sol.VStar s' ∂(ρ (s, a))) - Δ := by
      linarith [hDelta s a]
    rw [hd]
    ring
  have hArgMin : ∀ s, argMinSet (solHat.QStar s) = argMinSet (sol.QStar s) := by
    intro s
    have hQs : solHat.QStar s = fun a ↦ sol.QStar s a + (-γ * (Δ + c)) := by
      ext a
      rw [hQ s a]
      ring
    rw [hQs, argMinSet_add_const]
  refine ⟨hQ, hArgMin, fun s ↦ ?_⟩
  rw [← hArgMin s]
  exact solHat.πStar_mem_argMinSet s

/-- When `0 ≤ γ < 1` and `sol.VStar`, `solHat.VStar` are bounded, the constant expected-value
bias condition `\eqref{eq:suficient_condition}` automatically implies the constant value shift
`solHat.VStar s + γ * Δ / (1 - γ) = sol.VStar s` by Bellman contraction uniqueness. -/
theorem eq_sub_const_of_expected_value_diff
    {ρ ρHat : ProbabilityTheory.Kernel (S × A) S}
    [ProbabilityTheory.IsMarkovKernel ρHat]
    {L : S → A → ℝ} {γ Δ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (sol : BellmanSolution ρ L γ) (solHat : BellmanSolution ρHat L γ)
    (hInt : ∀ s a, MeasureTheory.Integrable sol.VStar (ρHat (s, a)))
    (hbdd : ∃ B : ℝ, ∀ s, |sol.VStar s - solHat.VStar s - γ * Δ / (1 - γ)| ≤ B)
    (hDelta : ∀ s a,
      (∫ s', sol.VStar s' ∂(ρ (s, a))) - (∫ s', sol.VStar s' ∂(ρHat (s, a))) = Δ) :
    ∀ s, solHat.VStar s + γ * Δ / (1 - γ) = sol.VStar s := by
  let c : ℝ := γ * Δ / (1 - γ)
  let err : S → ℝ := fun s ↦ |sol.VStar s - solHat.VStar s - c|
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hc_eq : γ * c + γ * Δ = c := by
    dsimp only [c]
    field_simp [h1mγ.ne']
    ring
  by_cases hSne : IsEmpty S
  · intro s
    exact hSne.elim s
  · rw [not_isEmpty_iff] at hSne
    obtain ⟨B₀, hB₀⟩ := hbdd
    have hBddAbove : BddAbove (Set.range err) := ⟨B₀, by rintro _ ⟨s, rfl⟩; exact hB₀ s⟩
    let M : ℝ := sSup (Set.range err)
    have herr_le_M : ∀ s, err s ≤ M := fun s ↦ le_csSup hBddAbove ⟨s, rfl⟩
    have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (herr_le_M hSne.some)
    have hstep_bound : ∀ s, err s ≤ γ * M := by
      intro s
      have hUpper : sol.VStar s - solHat.VStar s - c ≤ γ * M := by
        let a := solHat.πStar s
        have hV_le : sol.VStar s ≤ sol.QStar s a := sol.VStar_le_QStar s a
        have hVHat_eq : solHat.VStar s = solHat.QStar s a := solHat.bellman_π s
        have hint12 : MeasureTheory.Integrable
            (fun s' ↦ sol.VStar s' - solHat.VStar s') (ρHat (s, a)) :=
          (hInt s a).sub (solHat.integrable_V s a)
        have hint_diff : ∫ s', (sol.VStar s' - solHat.VStar s' - c) ∂(ρHat (s, a)) ≤ M := by
          have hint1 : MeasureTheory.Integrable
              (fun s' ↦ sol.VStar s' - solHat.VStar s' - c) (ρHat (s, a)) :=
            hint12.sub (MeasureTheory.integrable_const c)
          have hle := MeasureTheory.integral_mono hint1 (MeasureTheory.integrable_const M)
            fun s' ↦ (le_abs_self _).trans (herr_le_M s')
          simpa only [MeasureTheory.integral_const, probReal_univ, one_smul] using hle
        have hint_expand : ∫ s', (sol.VStar s' - solHat.VStar s' - c) ∂(ρHat (s, a)) =
            (∫ s', sol.VStar s' ∂(ρHat (s, a))) - (∫ s', solHat.VStar s' ∂(ρHat (s, a))) - c := by
          rw [MeasureTheory.integral_sub hint12 (MeasureTheory.integrable_const c),
            MeasureTheory.integral_sub (hInt s a) (solHat.integrable_V s a),
            MeasureTheory.integral_const, probReal_univ, one_smul]
        have hQ_eq := sol.bellman_Q s a
        have hQHat_eq := solHat.bellman_Q s a
        have hd : ∫ s', sol.VStar s' ∂(ρHat (s, a)) = (∫ s', sol.VStar s' ∂(ρ (s, a))) - Δ := by
          linarith [hDelta s a]
        have hmul : γ * ((∫ s', sol.VStar s' ∂(ρ (s, a))) - Δ -
            (∫ s', solHat.VStar s' ∂(ρHat (s, a))) - c) ≤ γ * M := by
          rw [← hd, ← hint_expand]
          exact mul_le_mul_of_nonneg_left hint_diff hγ0
        have hring : γ * ((∫ s', sol.VStar s' ∂(ρ (s, a))) - Δ -
            (∫ s', solHat.VStar s' ∂(ρHat (s, a))) - c) =
            γ * (∫ s', sol.VStar s' ∂(ρ (s, a))) -
              γ * (∫ s', solHat.VStar s' ∂(ρHat (s, a))) - (γ * c + γ * Δ) := by
          ring
        linarith
      have hLower : -(γ * M) ≤ sol.VStar s - solHat.VStar s - c := by
        let a := sol.πStar s
        have hVHat_le : solHat.VStar s ≤ solHat.QStar s a := solHat.VStar_le_QStar s a
        have hV_eq : sol.VStar s = sol.QStar s a := sol.bellman_π s
        have hint12 : MeasureTheory.Integrable
            (fun s' ↦ solHat.VStar s' + c) (ρHat (s, a)) :=
          (solHat.integrable_V s a).add (MeasureTheory.integrable_const c)
        have hint_diff : ∫ s', (solHat.VStar s' + c - sol.VStar s') ∂(ρHat (s, a)) ≤ M := by
          have hint1 : MeasureTheory.Integrable
              (fun s' ↦ solHat.VStar s' + c - sol.VStar s') (ρHat (s, a)) :=
            hint12.sub (hInt s a)
          have hle := MeasureTheory.integral_mono hint1 (MeasureTheory.integrable_const M)
            fun s' ↦ by
              have habs : |solHat.VStar s' + c - sol.VStar s'| = err s' := by
                dsimp only [err]
                rw [← abs_neg]
                congr 1
                ring
              exact (le_abs_self _).trans (habs ▸ herr_le_M s')
          simpa only [MeasureTheory.integral_const, probReal_univ, one_smul] using hle
        have hint_expand : ∫ s', (solHat.VStar s' + c - sol.VStar s') ∂(ρHat (s, a)) =
            (∫ s', solHat.VStar s' ∂(ρHat (s, a))) + c -
              (∫ s', sol.VStar s' ∂(ρHat (s, a))) := by
          rw [MeasureTheory.integral_sub hint12 (hInt s a),
            MeasureTheory.integral_add (solHat.integrable_V s a) (MeasureTheory.integrable_const c),
            MeasureTheory.integral_const, probReal_univ, one_smul]
        have hQ_eq := sol.bellman_Q s a
        have hQHat_eq := solHat.bellman_Q s a
        have hd : ∫ s', sol.VStar s' ∂(ρHat (s, a)) = (∫ s', sol.VStar s' ∂(ρ (s, a))) - Δ := by
          linarith [hDelta s a]
        have hmul : γ * ((∫ s', solHat.VStar s' ∂(ρHat (s, a))) + c -
            ((∫ s', sol.VStar s' ∂(ρ (s, a))) - Δ)) ≤ γ * M := by
          rw [← hd, ← hint_expand]
          exact mul_le_mul_of_nonneg_left hint_diff hγ0
        have hring : γ * ((∫ s', solHat.VStar s' ∂(ρHat (s, a))) + c -
            ((∫ s', sol.VStar s' ∂(ρ (s, a))) - Δ)) =
            γ * (∫ s', solHat.VStar s' ∂(ρHat (s, a))) -
              γ * (∫ s', sol.VStar s' ∂(ρ (s, a))) + (γ * c + γ * Δ) := by
          ring
        linarith
      exact abs_le.mpr ⟨hLower, hUpper⟩
    have hM_le : M ≤ γ * M := csSup_le (Set.range_nonempty err) (by
      rintro _ ⟨s, rfl⟩
      exact hstep_bound s)
    have hM_zero : M = 0 := by nlinarith
    intro s
    have herr0 : err s = 0 := le_antisymm ((herr_le_M s).trans_eq hM_zero) (abs_nonneg _)
    have hsub0 : sol.VStar s - solHat.VStar s - c = 0 := abs_eq_zero.mp herr0
    dsimp only [c] at hsub0
    linarith

end Corollary2

/-! ## 3. Deterministic MPC and Corollary 3 -/

section DeterministicMPC

variable {S A : Type*}

/-- Deterministic state rollout `s_{k+1} = f(s_k, u_k)` starting from `s₀`, built on the canonical
`Dynamics.stateRollout` carrier. -/
def mpcRollout (f : S → A → S) (s₀ : S) (u : ℕ → A) : ℕ → S :=
  Dynamics.stateRollout (fun _ s a ↦ f s a) s₀ u

theorem mpcRollout_def (f : S → A → S) (s₀ : S) (u : ℕ → A) :
    mpcRollout f s₀ u = Dynamics.stateRollout (fun _ s a ↦ f s a) s₀ u :=
  rfl

@[simp, grind =]
theorem mpcRollout_zero (f : S → A → S) (s₀ : S) (u : ℕ → A) :
    mpcRollout f s₀ u 0 = s₀ :=
  Dynamics.stateRollout_zero _ s₀ u

@[simp, grind =]
theorem mpcRollout_succ (f : S → A → S) (s₀ : S) (u : ℕ → A) (k : ℕ) :
    mpcRollout f s₀ u (k + 1) = f (mpcRollout f s₀ u k) (u k) :=
  Dynamics.stateRollout_succ _ s₀ u k

/-- Shifting the horizon by one step in `mpcRollout`. -/
theorem mpcRollout_add_one (f : S → A → S) (s₀ : S) (u : ℕ → A) (k : ℕ) :
    mpcRollout f s₀ u (k + 1) = mpcRollout f (f s₀ (u 0)) (fun i ↦ u (i + 1)) k := by
  have h1 : k + 1 = 1 + k := Nat.add_comm k 1
  rw [h1, mpcRollout_def, Dynamics.stateRollout_add]
  simp only [Nat.add_comm 1, mpcRollout_def, Dynamics.stateRollout_succ,
    Dynamics.stateRollout_zero]

/-- Finite-horizon discounted MPC objective
`\gamma^N T(\hat{s}_N) + \sum_{i=0}^{N-1} \gamma^i L(\hat{s}_i, u_i)`. -/
def mpcHorizonCost (γ : ℝ) (L : S → A → ℝ) (T : S → ℝ) (f : S → A → S) (N : ℕ)
    (s₀ : S) (u : ℕ → A) : ℝ :=
  γ ^ N * T (mpcRollout f s₀ u N) +
    ∑ i ∈ Finset.range N, γ ^ i * L (mpcRollout f s₀ u i) (u i)

theorem mpcHorizonCost_def (γ : ℝ) (L : S → A → ℝ) (T : S → ℝ) (f : S → A → S) (N : ℕ)
    (s₀ : S) (u : ℕ → A) :
    mpcHorizonCost γ L T f N s₀ u =
      γ ^ N * T (mpcRollout f s₀ u N) +
        ∑ i ∈ Finset.range N, γ ^ i * L (mpcRollout f s₀ u i) (u i) :=
  rfl

@[simp, grind =]
theorem mpcHorizonCost_zero (γ : ℝ) (L : S → A → ℝ) (T : S → ℝ) (f : S → A → S)
    (s₀ : S) (u : ℕ → A) :
    mpcHorizonCost γ L T f 0 s₀ u = T s₀ := by
  simp [mpcHorizonCost]

/-- One-step Bellman decomposition of `mpcHorizonCost` at horizon `N + 1`. -/
theorem mpcHorizonCost_succ (γ : ℝ) (L : S → A → ℝ) (T : S → ℝ) (f : S → A → S) (N : ℕ)
    (s₀ : S) (u : ℕ → A) :
    mpcHorizonCost γ L T f (N + 1) s₀ u =
      L s₀ (u 0) + γ * mpcHorizonCost γ L T f N (f s₀ (u 0)) (fun i ↦ u (i + 1)) := by
  rw [mpcHorizonCost_def, mpcHorizonCost_def, Finset.sum_range_succ', mpcRollout_add_one]
  simp only [pow_zero, one_mul, mpcRollout_zero, mpcRollout_add_one, pow_succ', mul_assoc,
    ← Finset.mul_sum]
  ring

/-- Feasibility of a control sequence `u` for the horizon-`N` deterministic MPC problem with stage
constraints `h(s_i, u_i) ≤ 0` and terminal constraint `s_N ∈ termSet`. -/
def IsMPCFeasible (f : S → A → S) (h : S → A → ℝ) (termSet : Set S) (N : ℕ)
    (s₀ : S) (u : ℕ → A) : Prop :=
  (∀ i < N, h (mpcRollout f s₀ u i) (u i) ≤ 0) ∧ mpcRollout f s₀ u N ∈ termSet

theorem isMPCFeasible_def (f : S → A → S) (h : S → A → ℝ) (termSet : Set S) (N : ℕ)
    (s₀ : S) (u : ℕ → A) :
    IsMPCFeasible f h termSet N s₀ u ↔
      (∀ i < N, h (mpcRollout f s₀ u i) (u i) ≤ 0) ∧ mpcRollout f s₀ u N ∈ termSet :=
  Iff.rfl

/-- One-step decomposition of `IsMPCFeasible` at horizon `N + 1`. -/
theorem isMPCFeasible_succ_iff (f : S → A → S) (h : S → A → ℝ) (termSet : Set S) (N : ℕ)
    (s₀ : S) (u : ℕ → A) :
    IsMPCFeasible f h termSet (N + 1) s₀ u ↔
      h s₀ (u 0) ≤ 0 ∧ IsMPCFeasible f h termSet N (f s₀ (u 0)) (fun i ↦ u (i + 1)) := by
  rw [isMPCFeasible_def, isMPCFeasible_def, mpcRollout_add_one]
  constructor
  · rintro ⟨hh, hterm⟩
    refine ⟨by simpa using hh 0 (Nat.zero_lt_succ N), fun i hi ↦ ?_, hterm⟩
    have hi' := hh (i + 1) (Nat.succ_lt_succ hi)
    rwa [mpcRollout_add_one] at hi'
  · rintro ⟨hh0, hh, hterm⟩
    refine ⟨fun i hi ↦ ?_, hterm⟩
    cases i with
    | zero => simpa using hh0
    | succ j =>
      rw [mpcRollout_add_one]
      exact hh j (Nat.lt_of_succ_lt_succ hi)

/-- Extended-real optimal value function `V^{MPC}(s₀)` (`\eqref{eq:MPC0}`), taking value `⊤`
when the finite-horizon MPC problem is infeasible at `s₀`. -/
noncomputable def mpcValue (γ : ℝ) (L : S → A → ℝ) (T : S → ℝ) (f : S → A → S)
    (h : S → A → ℝ) (termSet : Set S) (N : ℕ) (s₀ : S) : EReal :=
  sInf ((fun u ↦ (mpcHorizonCost γ L T f N s₀ u : EReal)) ''
    {u | IsMPCFeasible f h termSet N s₀ u})

theorem mpcValue_def (γ : ℝ) (L : S → A → ℝ) (T : S → ℝ) (f : S → A → S)
    (h : S → A → ℝ) (termSet : Set S) (N : ℕ) (s₀ : S) :
    mpcValue γ L T f h termSet N s₀ =
      sInf ((fun u ↦ (mpcHorizonCost γ L T f N s₀ u : EReal)) ''
        {u | IsMPCFeasible f h termSet N s₀ u}) :=
  rfl

/-- Extended-real MPC action-value function `Q^{MPC}(s₀, a₀)` (`\eqref{eq:MPC:Qmodel}`) obtained
by fixing the initial action `u 0 = a₀`. -/
noncomputable def mpcQValue (γ : ℝ) (L : S → A → ℝ) (T : S → ℝ) (f : S → A → S)
    (h : S → A → ℝ) (termSet : Set S) (N : ℕ) (s₀ : S) (a₀ : A) : EReal :=
  sInf ((fun u ↦ (mpcHorizonCost γ L T f N s₀ u : EReal)) ''
    {u | IsMPCFeasible f h termSet N s₀ u ∧ u 0 = a₀})

theorem mpcQValue_def (γ : ℝ) (L : S → A → ℝ) (T : S → ℝ) (f : S → A → S)
    (h : S → A → ℝ) (termSet : Set S) (N : ℕ) (s₀ : S) (a₀ : A) :
    mpcQValue γ L T f h termSet N s₀ a₀ =
      sInf ((fun u ↦ (mpcHorizonCost γ L T f N s₀ u : EReal)) ''
        {u | IsMPCFeasible f h termSet N s₀ u ∧ u 0 = a₀}) :=
  rfl

/-- When the horizon-`N` MPC problem is infeasible at `s₀`, `mpcValue` equals `⊤`. -/
theorem mpcValue_eq_top_of_not_feasible {γ : ℝ} {L : S → A → ℝ} {T : S → ℝ} {f : S → A → S}
    {h : S → A → ℝ} {termSet : Set S} {N : ℕ} {s₀ : S}
    (hinfeas : ¬ ∃ u, IsMPCFeasible f h termSet N s₀ u) :
    mpcValue γ L T f h termSet N s₀ = ⊤ := by
  have hemp : {u | IsMPCFeasible f h termSet N s₀ u} = ∅ := by
    ext u
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun hu ↦ hinfeas ⟨u, hu⟩
  rw [mpcValue_def, hemp, Set.image_empty, sInf_empty]

/-- Fundamental Bellman identity `V^{MPC}(s₀) = inf_{a₀} Q^{MPC}(s₀, a₀)` (`Eq. (10)`). -/
theorem mpcValue_eq_iInf_mpcQValue (γ : ℝ) (L : S → A → ℝ) (T : S → ℝ) (f : S → A → S)
    (h : S → A → ℝ) (termSet : Set S) (N : ℕ) (s₀ : S) :
    mpcValue γ L T f h termSet N s₀ = ⨅ a₀ : A, mpcQValue γ L T f h termSet N s₀ a₀ := by
  rw [mpcValue_def]
  simp_rw [mpcQValue_def]
  rw [← sInf_iUnion]
  congr 1
  ext x
  simp only [mem_image, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u 0, u, ⟨hu, rfl⟩, rfl⟩
  · rintro ⟨_, u, ⟨hu, _⟩, rfl⟩
    exact ⟨u, hu, rfl⟩

/-- Any stationary greedy Bellman solution `(QHat, VHat, πHat)` for deterministic dynamics
`f : S → A → S` induces a `BellmanSolution` for `Kernel.deterministic f hf`. -/
noncomputable def detMPCBellmanSolution [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S]
    (f : S → A → S) (hf : Measurable (fun p : S × A ↦ f p.1 p.2))
    (L : S → A → ℝ) (γ : ℝ)
    (QHat : S → A → ℝ) (VHat : S → ℝ) (πHat : S → A)
    (hQ : ∀ s a, QHat s a = L s a + γ * VHat (f s a))
    (hV : ∀ s, IsGLB (Set.range (QHat s)) (VHat s))
    (hπ : ∀ s, VHat s = QHat s (πHat s)) :
    BellmanSolution
      (ProbabilityTheory.Kernel.deterministic (fun p : S × A ↦ f p.1 p.2) hf) L γ where
  QStar := QHat
  VStar := VHat
  πStar := πHat
  integrable_V _ _ := by
    rw [ProbabilityTheory.Kernel.deterministic_apply]
    exact integrable_dirac (by simp)
  bellman_Q s a := by
    rw [ProbabilityTheory.Kernel.integral_deterministic]
    exact hQ s a
  bellman_V := hV
  bellman_π := hπ

@[simp, grind =]
theorem detMPCBellmanSolution_QStar [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S]
    (f : S → A → S) (hf : Measurable (fun p : S × A ↦ f p.1 p.2))
    (L : S → A → ℝ) (γ : ℝ)
    (QHat : S → A → ℝ) (VHat : S → ℝ) (πHat : S → A)
    (hQ : ∀ s a, QHat s a = L s a + γ * VHat (f s a))
    (hV : ∀ s, IsGLB (Set.range (QHat s)) (VHat s))
    (hπ : ∀ s, VHat s = QHat s (πHat s)) :
    (detMPCBellmanSolution f hf L γ QHat VHat πHat hQ hV hπ).QStar = QHat :=
  rfl

@[simp, grind =]
theorem detMPCBellmanSolution_VStar [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S]
    (f : S → A → S) (hf : Measurable (fun p : S × A ↦ f p.1 p.2))
    (L : S → A → ℝ) (γ : ℝ)
    (QHat : S → A → ℝ) (VHat : S → ℝ) (πHat : S → A)
    (hQ : ∀ s a, QHat s a = L s a + γ * VHat (f s a))
    (hV : ∀ s, IsGLB (Set.range (QHat s)) (VHat s))
    (hπ : ∀ s, VHat s = QHat s (πHat s)) :
    (detMPCBellmanSolution f hf L γ QHat VHat πHat hQ hV hπ).VStar = VHat :=
  rfl

@[simp, grind =]
theorem detMPCBellmanSolution_πStar [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S]
    (f : S → A → S) (hf : Measurable (fun p : S × A ↦ f p.1 p.2))
    (L : S → A → ℝ) (γ : ℝ)
    (QHat : S → A → ℝ) (VHat : S → ℝ) (πHat : S → A)
    (hQ : ∀ s a, QHat s a = L s a + γ * VHat (f s a))
    (hV : ∀ s, IsGLB (Set.range (QHat s)) (VHat s))
    (hπ : ∀ s, VHat s = QHat s (πHat s)) :
    (detMPCBellmanSolution f hf L γ QHat VHat πHat hQ hV hπ).πStar = πHat :=
  rfl

private def greedyIter (f : S → A → S) (πHat : S → A) (x : S) : ℕ → S
  | 0 => x
  | k + 1 => f (greedyIter f πHat x k) (πHat (greedyIter f πHat x k))

private lemma greedyIter_add_one (f : S → A → S) (πHat : S → A) (x : S) (k : ℕ) :
    greedyIter f πHat x (k + 1) = greedyIter f πHat (f x (πHat x)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f (greedyIter f πHat x (k + 1)) (πHat (greedyIter f πHat x (k + 1))) =
      f (greedyIter f πHat (f x (πHat x)) k) (πHat (greedyIter f πHat (f x (πHat x)) k))
    rw [ih]

/-- On unconstrained deterministic MPC (`h = 0`, `termSet = univ`) with terminal cost `T = VHat`,
the finite-horizon MPC value function `mpcValue` equals `(VHat s : EReal)` for every horizon `N`. -/
theorem mpcValue_unconstrained_eq_coe (f : S → A → S) (L : S → A → ℝ) (γ : ℝ) (hγ : 0 ≤ γ)
    (QHat : S → A → ℝ) (VHat : S → ℝ) (πHat : S → A)
    (hQ : ∀ s a, QHat s a = L s a + γ * VHat (f s a))
    (hV : ∀ s, IsGLB (Set.range (QHat s)) (VHat s))
    (hπ : ∀ s, VHat s = QHat s (πHat s)) (N : ℕ) (s : S) :
    mpcValue γ L VHat f (fun _ _ ↦ 0) Set.univ N s = (VHat s : EReal) := by
  have hgreedy_rollout : ∀ (x : S) (k : ℕ),
      mpcRollout f x (fun j ↦ πHat (greedyIter f πHat x j)) k = greedyIter f πHat x k := by
    intro x k
    induction k with
    | zero => rfl
    | succ k ihk =>
      rw [mpcRollout_succ, ihk]
      rfl
  have hgreedy_cost : ∀ (k : ℕ) (x : S),
      mpcHorizonCost γ L VHat f k x (fun j ↦ πHat (greedyIter f πHat x j)) = VHat x := by
    intro k
    induction k with
    | zero =>
      intro x
      exact mpcHorizonCost_zero γ L VHat f x _
    | succ k ihk =>
      intro x
      rw [mpcHorizonCost_succ]
      have hshift : (fun i ↦ πHat (greedyIter f πHat x (i + 1))) =
          fun i ↦ πHat (greedyIter f πHat (f x (πHat x)) i) := by
        ext i
        rw [greedyIter_add_one]
      have hu0 : πHat (greedyIter f πHat x 0) = πHat x := rfl
      rw [hu0, hshift, ihk (f x (πHat x)), ← hQ x (πHat x), ← hπ x]
  induction N generalizing s with
  | zero =>
    rw [mpcValue_def]
    have hset : ((fun u ↦ (mpcHorizonCost γ L VHat f 0 s u : EReal)) ''
        {u | IsMPCFeasible f (fun _ _ ↦ 0) Set.univ 0 s u}) = {(VHat s : EReal)} := by
      ext x
      simp only [mem_image, mem_ofPred_eq, isMPCFeasible_def, mpcHorizonCost_zero,
        mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl
        exact ⟨fun _ ↦ πHat s, ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), trivial⟩, rfl⟩
    rw [hset, sInf_singleton]
  | succ N ih =>
    let uStar : ℕ → A := fun k ↦ πHat (greedyIter f πHat s k)
    have hAllFeas : ∀ u : ℕ → A, IsMPCFeasible f (fun _ _ ↦ 0) Set.univ (N + 1) s u :=
      fun _ ↦ ⟨fun _ _ ↦ le_rfl, trivial⟩
    have hLower : ∀ u : ℕ → A, VHat s ≤ mpcHorizonCost γ L VHat f (N + 1) s u := by
      intro u
      rw [mpcHorizonCost_succ]
      have hsub_mem : (mpcHorizonCost γ L VHat f N (f s (u 0)) (fun i ↦ u (i + 1)) : EReal) ∈
          ((fun v ↦ (mpcHorizonCost γ L VHat f N (f s (u 0)) v : EReal)) ''
            {v | IsMPCFeasible f (fun _ _ ↦ 0) Set.univ N (f s (u 0)) v}) :=
        ⟨fun i ↦ u (i + 1), ⟨fun _ _ ↦ le_rfl, trivial⟩, rfl⟩
      have hle_ereal : (VHat (f s (u 0)) : EReal) ≤
          (mpcHorizonCost γ L VHat f N (f s (u 0)) (fun i ↦ u (i + 1)) : EReal) := by
        rw [← ih (f s (u 0)), mpcValue_def]
        exact csInf_le (OrderBot.bddBelow _) hsub_mem
      have hle_real : VHat (f s (u 0)) ≤
          mpcHorizonCost γ L VHat f N (f s (u 0)) (fun i ↦ u (i + 1)) :=
        EReal.coe_le_coe_iff.mp hle_ereal
      have hV_le_Q : VHat s ≤ QHat s (u 0) := (hV s).1 ⟨u 0, rfl⟩
      rw [hQ s (u 0)] at hV_le_Q
      exact hV_le_Q.trans (add_le_add_right (mul_le_mul_of_nonneg_left hle_real hγ) _)
    rw [mpcValue_def]
    refine le_antisymm ?_ ?_
    · have hcost_uStar :
          (mpcHorizonCost γ L VHat f (N + 1) s uStar : EReal) = (VHat s : EReal) := by
        rw [hgreedy_cost (N + 1) s]
      rw [← hcost_uStar]
      exact csInf_le (OrderBot.bddBelow _) ⟨uStar, hAllFeas uStar, rfl⟩
    · refine le_csInf ⟨(VHat s : EReal), uStar, hAllFeas uStar, ?_⟩ ?_
      · dsimp only
        rw [hgreedy_cost (N + 1) s]
      · rintro _ ⟨u, _, rfl⟩
        exact EReal.coe_le_coe_iff.mpr (hLower u)

/-- Potential storage difference `lam(s) - γ * lam(f(s, a))` for a deterministic predictive
model `f : S → A → S` (`\eqref{eq:storage}`). -/
def detStorageDiff (f : S → A → S) (γ : ℝ) (lam : S → ℝ) (s : S) (a : A) : ℝ :=
  lam s - γ * lam (f s a)

theorem detStorageDiff_def (f : S → A → S) (γ : ℝ) (lam : S → ℝ) (s : S) (a : A) :
    detStorageDiff f γ lam s a = lam s - γ * lam (f s a) :=
  rfl

/-- Single-step deterministic MPC advantage expression
`L(s, a) + Λ(s, a) + γ * V(f(s, a)) - V(s)` (`\eqref{eq:ConditionFull}`). -/
def detModelBellmanAdvantage (f : S → A → S) (L : S → A → ℝ) (γ : ℝ) (lam : S → ℝ)
    (V : S → ℝ) (s : S) (a : A) : ℝ :=
  L s a + detStorageDiff f γ lam s a + γ * V (f s a) - V s

theorem detModelBellmanAdvantage_def (f : S → A → S) (L : S → A → ℝ) (γ : ℝ) (lam : S → ℝ)
    (V : S → ℝ) (s : S) (a : A) :
    detModelBellmanAdvantage f L γ lam V s a =
      L s a + detStorageDiff f γ lam s a + γ * V (f s a) - V s :=
  rfl

/-- For the Dirac kernel `Kernel.deterministic f hf`, `storageDiff` reduces to
`detStorageDiff`. -/
@[simp, grind =]
theorem storageDiff_deterministic [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S]
    (f : S → A → S) (hf : Measurable (fun p : S × A ↦ f p.1 p.2))
    (γ : ℝ) (lam : S → ℝ) (s : S) (a : A) :
    storageDiff (ProbabilityTheory.Kernel.deterministic (fun p : S × A ↦ f p.1 p.2) hf)
      γ lam s a = detStorageDiff f γ lam s a := by
  rw [storageDiff_def, detStorageDiff_def, ProbabilityTheory.Kernel.integral_deterministic]

/-- For the Dirac kernel `Kernel.deterministic f hf`, `modelBellmanAdvantage` reduces to
`detModelBellmanAdvantage` (`\eqref{eq:value_model_to_value_mdp}`). -/
@[simp, grind =]
theorem modelBellmanAdvantage_deterministic [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S]
    (f : S → A → S) (hf : Measurable (fun p : S × A ↦ f p.1 p.2))
    (L : S → A → ℝ) (γ : ℝ) (lam : S → ℝ) (V : S → ℝ) (s : S) (a : A) :
    modelBellmanAdvantage
      (ProbabilityTheory.Kernel.deterministic (fun p : S × A ↦ f p.1 p.2) hf)
      L γ lam V s a = detModelBellmanAdvantage f L γ lam V s a := by
  rw [modelBellmanAdvantage_def, detModelBellmanAdvantage_def,
    storageDiff_deterministic, ProbabilityTheory.Kernel.integral_deterministic]

/-- **Corollary 3 (`\label{eq:ConditionFull}`, `\eqref{eq:ConditionFull}`)**: necessary and
sufficient single-step optimality condition on a deterministic predictive model `f : S → A → S`
for the resulting deterministic MPC scheme with terminal cost `T = sol.VStar` to yield the
optimal policy of the true MDP. -/
theorem corollary3_deterministic_mpc
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {ρ : ProbabilityTheory.Kernel (S × A) S} {L : S → A → ℝ} {γ : ℝ}
    (sol : BellmanSolution ρ L γ)
    (f : S → A → S) (hf : Measurable (fun p : S × A ↦ f p.1 p.2))
    (solHat : BellmanSolution
      (ProbabilityTheory.Kernel.deterministic (fun p : S × A ↦ f p.1 p.2) hf) L γ)
    (hA_cont : Continuous (fun p : S × A ↦ advantage sol p.1 p.2))
    (hAHat_cont : Continuous (fun p : S × A ↦ advantage solHat p.1 p.2)) :
    (∃ (α β : ℝ → ℝ) (lam : S → ℝ),
      ODE.IsClassK α ∧ ODE.IsClassK β ∧
      (∀ s, modifiedV solHat lam s = sol.VStar s) ∧
      ∀ s a,
        α (trueBellmanAdvantage ρ L γ sol.VStar s a) ≤
          detModelBellmanAdvantage f L γ lam sol.VStar s a ∧
        detModelBellmanAdvantage f L γ lam sol.VStar s a ≤
          β (trueBellmanAdvantage ρ L γ sol.VStar s a)) ↔
    (∀ s, argMinSet (solHat.QStar s) = argMinSet (sol.QStar s)) := by
  let ρHat := ProbabilityTheory.Kernel.deterministic (fun p : S × A ↦ f p.1 p.2) hf
  have hInt : ∀ s a,
      MeasureTheory.Integrable (fun s' ↦ sol.VStar s' - solHat.VStar s') (ρHat (s, a)) := by
    intro s a
    change MeasureTheory.Integrable _
      (ProbabilityTheory.Kernel.deterministic (fun p : S × A ↦ f p.1 p.2) hf (s, a))
    rw [ProbabilityTheory.Kernel.deterministic_apply]
    exact integrable_dirac (by simp)
  have hthm := theorem1_necessary_sufficient_condition sol solHat hA_cont hAHat_cont hInt
  constructor
  · rintro ⟨α, β, lam, hα, hβ, hVeq, hsand⟩
    refine hthm.mp ⟨α, β, lam, hα, hβ, hVeq, ?_, ?_⟩
    · intro s a
      change MeasureTheory.Integrable lam
        (ProbabilityTheory.Kernel.deterministic (fun p : S × A ↦ f p.1 p.2) hf (s, a))
      rw [ProbabilityTheory.Kernel.deterministic_apply]
      exact integrable_dirac (by simp)
    · intro s a
      rw [modelBellmanAdvantage_deterministic]
      exact hsand s a
  · intro heq
    obtain ⟨α, β, lam, hα, hβ, hVeq, _, hsand⟩ := hthm.mpr heq
    refine ⟨α, β, lam, hα, hβ, hVeq, fun s a ↦ ?_⟩
    have h1 := hsand s a
    change α (trueBellmanAdvantage ρ L γ sol.VStar s a) ≤
        modelBellmanAdvantage
          (ProbabilityTheory.Kernel.deterministic (fun p : S × A ↦ f p.1 p.2) hf)
          L γ lam sol.VStar s a ∧
      modelBellmanAdvantage
          (ProbabilityTheory.Kernel.deterministic (fun p : S × A ↦ f p.1 p.2) hf)
          L γ lam sol.VStar s a ≤
        β (trueBellmanAdvantage ρ L γ sol.VStar s a) at h1
    rw [modelBellmanAdvantage_deterministic] at h1
    exact h1

end DeterministicMPC

end Papers.arxiv_2412_18268
