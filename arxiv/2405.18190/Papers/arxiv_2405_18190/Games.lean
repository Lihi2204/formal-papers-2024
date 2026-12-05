module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johann Bauer, Sheldon West, Eduardo Alonso,
   Mark Broom, "Mutation-Bias Learning in Games", arXiv:2405.18190 (v1),
   https://arxiv.org/abs/2405.18190. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ReplicatorMutator.GlobalStability
public import Papers.arxiv_2405_18190.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Game Witnesses, Nash Uniqueness, and Attracting Mutation Limits

This module formalizes the concrete benchmark games from Bauer, West, Alonso, and Broom,
*Mutation-Bias Learning in Games* (`arXiv:2405.18190v1`), together with the Remark witness
separating mutation equilibria from Nash equilibria and a concrete MBL-LC witness:

- **Prisoner's Dilemma (`app:exp_spec_PD`) and Remark (L524–527)**: `pdPayoff`, `pdPayoff_nonneg`,
  `isStrictMixedNashEquilibrium_pd`, `isMixedNashEquilibrium_pd_iff`,
  `not_isMixedNashEquilibrium_of_isRMDEquilibrium_pd`,
  `exists_isRMDEquilibrium_not_isMixedNashEquilibrium_pd`, and
  `exists_isRMDEquilibrium_not_isMixedNashEquilibrium`.
- **Asymmetric Matching Pennies (`app:exp_spec_MP`)**: `mpPayoff`, `mpShiftedPayoff`,
  `mpShiftedPayoff_nonneg`, `isTwoPlayerShiftedZeroSum_mpPayoff`,
  `isTwoPlayerShiftedZeroSum_mpShiftedPayoff`, `mpNash`, `ofStdSimplex_mpNash_mem_interior`,
  `isMixedNashEquilibrium_mpPayoff_iff`, `isAttractingMutationLimit_mpPayoff`, and
  `isAttractingMutationLimit_mpShiftedPayoff`.
- **Rock-Paper-Scissors RPS-3 (`app:exp_spec_RPS`)**: `rps3Payoff`, `rps3ShiftedPayoff`,
  `rps3ShiftedPayoff_nonneg`, `isTwoPlayerShiftedZeroSum_rps3Payoff`, `rps3Nash`,
  `ofStdSimplex_rps3Nash_mem_interior`, `isMixedNashEquilibrium_rps3Payoff_iff`,
  `isAttractingMutationLimit_rps3Payoff`, and `isAttractingMutationLimit_rps3ShiftedPayoff`.
- **Three-Player Matching Pennies 3MP (`app:exp_spec_3MP`, Table 1)**: `threeMPPayoff`,
  `not_zeroSum_threeMPPayoff`, and `isMixedNashEquilibrium_threeMPPayoff_iff`.
- **Concrete MBL-LC witness**: `boltzmannPolicy_zero_eq_uniform` and
  `boltzmannPolicy_mblLCQUpdate_mpShiftedPayoff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_18190

open GameTheory

/-! ### Helper sum decompositions for small finite games -/

section Helpers

private def fin2FunEquiv {α : Type*} : (Fin 2 → α) ≃ α × α where
  toFun a := (a 0, a 1)
  invFun t i := if i = 0 then t.1 else t.2
  left_inv a := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private def fin3FunEquiv {α : Type*} : (Fin 3 → α) ≃ α × α × α where
  toFun a := (a 0, a 1, a 2)
  invFun t i := if i = 0 then t.1 else if i = 1 then t.2.1 else t.2.2
  left_inv a := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma mixedPayoff_fin2_eq_sum {m : ℕ} (u : Fin 2 → (Fin 2 → Fin m) → ℝ) (i : Fin 2)
    (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin m)) :
    mixedPayoff u i σ =
      ∑ a₀ : Fin m, ∑ a₁ : Fin m,
        (σ 0).weights a₀ * (σ 1).weights a₁ * u i (fun k ↦ if k = 0 then a₀ else a₁) := by
  rw [mixedPayoff_apply, Fintype.sum_equiv fin2FunEquiv _
    (fun p : Fin m × Fin m ↦ ((σ 0).weights p.1 * (σ 1).weights p.2) * u i (fin2FunEquiv.symm p))
    fun a ↦ by rw [fin2FunEquiv.symm_apply_apply]; simp [fin2FunEquiv, Fin.prod_univ_two]]
  rw [Fintype.sum_prod_type]; rfl

private lemma mixedPayoff_fin2_update_zero {m : ℕ} (u : Fin 2 → (Fin 2 → Fin m) → ℝ)
    (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin m)) (b : Fin m) :
    mixedPayoff u 0 (Function.update σ 0 (.single b)) =
      ∑ a₁ : Fin m, (σ 1).weights a₁ * u 0 (fun k ↦ if k = 0 then b else a₁) := by
  rw [mixedPayoff_fin2_eq_sum, Finset.sum_eq_single b]
  · simp
  · intro a₀ _ hne; simp [hne.symm]
  · intro h; exact (h (Finset.mem_univ b)).elim

private lemma mixedPayoff_fin2_update_one {m : ℕ} (u : Fin 2 → (Fin 2 → Fin m) → ℝ)
    (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin m)) (b : Fin m) :
    mixedPayoff u 1 (Function.update σ 1 (.single b)) =
      ∑ a₀ : Fin m, (σ 0).weights a₀ * u 1 (fun k ↦ if k = 0 then a₀ else b) := by
  rw [mixedPayoff_fin2_eq_sum]
  refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro a₁ _ hne; simp [hne.symm]
  · intro h; exact (h (Finset.mem_univ b)).elim

private lemma mixedPayoff_fin3_eq_sum {m : ℕ} (u : Fin 3 → (Fin 3 → Fin m) → ℝ) (i : Fin 3)
    (σ : Fin 3 → Convexity.StdSimplex ℝ (Fin m)) :
    mixedPayoff u i σ =
      ∑ a₀ : Fin m, ∑ a₁ : Fin m, ∑ a₂ : Fin m,
        (σ 0).weights a₀ * (σ 1).weights a₁ * (σ 2).weights a₂ *
          u i (fun k ↦ if k = 0 then a₀ else if k = 1 then a₁ else a₂) := by
  rw [mixedPayoff_apply, Fintype.sum_equiv fin3FunEquiv _
    (fun p : Fin m × Fin m × Fin m ↦
      ((σ 0).weights p.1 * (σ 1).weights p.2.1 * (σ 2).weights p.2.2) *
        u i (fin3FunEquiv.symm p))
    fun a ↦ by rw [fin3FunEquiv.symm_apply_apply]; simp [fin3FunEquiv, Fin.prod_univ_three]]
  simp_rw [Fintype.sum_prod_type]; rfl

end Helpers

/-! ### 1. Prisoner's Dilemma (`app:exp_spec_PD`) and Remark (L524–527) witness -/

section PrisonersDilemma

/-- Two-player Prisoner's Dilemma payoff profile with payoff matrices
$R_1 = \begin{pmatrix} 1 & 5 \\ 0 & 3 \end{pmatrix}$ and
$R_2 = \begin{pmatrix} 1 & 0 \\ 5 & 3 \end{pmatrix}$. -/
def pdPayoff (i : Fin 2) (a : Fin 2 → Fin 2) : ℝ :=
  if i = 0 then
    if a 0 = 0 then (if a 1 = 0 then 1 else 5) else (if a 1 = 0 then 0 else 3)
  else
    if a 0 = 0 then (if a 1 = 0 then 1 else 0) else (if a 1 = 0 then 5 else 3)

/-- Player `0`'s payoff evaluation in `pdPayoff`. -/
@[simp, grind =]
theorem pdPayoff_zero (a : Fin 2 → Fin 2) :
    pdPayoff 0 a = if a 0 = 0 then (if a 1 = 0 then 1 else 5) else (if a 1 = 0 then 0 else 3) :=
  rfl

/-- Player `1`'s payoff evaluation in `pdPayoff`. -/
@[simp, grind =]
theorem pdPayoff_one (a : Fin 2 → Fin 2) :
    pdPayoff 1 a = if a 0 = 0 then (if a 1 = 0 then 1 else 0) else (if a 1 = 0 then 5 else 3) :=
  rfl

/-- All payoffs in `pdPayoff` are nonnegative. -/
theorem pdPayoff_nonneg : ∀ i a, 0 ≤ pdPayoff i a := by
  intro i a
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, pdPayoff_zero, pdPayoff_one] <;>
    split_ifs <;> norm_num

private lemma mixedPayoff_pd_zero_single (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) (b : Fin 2) :
    mixedPayoff pdPayoff 0 (Function.update σ 0 (.single b)) =
      if b = 0 then (σ 1).weights 0 + 5 * (σ 1).weights 1 else 3 * (σ 1).weights 1 := by
  rw [mixedPayoff_fin2_update_zero, Fin.sum_univ_two]
  fin_cases b <;> simp [pdPayoff_zero] <;> ring

private lemma mixedPayoff_pd_one_single (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) (b : Fin 2) :
    mixedPayoff pdPayoff 1 (Function.update σ 1 (.single b)) =
      if b = 0 then (σ 0).weights 0 + 5 * (σ 0).weights 1 else 3 * (σ 0).weights 1 := by
  rw [mixedPayoff_fin2_update_one, Fin.sum_univ_two]
  fin_cases b <;> simp [pdPayoff_one] <;> ring

/-- Pure profile `(0, 0)` is a strict mixed Nash equilibrium of `pdPayoff`. -/
theorem isStrictMixedNashEquilibrium_pd :
    IsStrictMixedNashEquilibrium pdPayoff (fun _ ↦ Convexity.StdSimplex.single (0 : Fin 2)) := by
  intro i τ hτ
  have hlt : τ.weights 0 < 1 := by
    refine lt_of_le_of_ne (τ.weights_apply_le_one 0) fun heq ↦ hτ ?_
    have htot := τ.total_fin_two
    ext b; fin_cases b <;> simp [Convexity.StdSimplex.weights_single] <;> linarith
  fin_cases i
  · change mixedPayoff pdPayoff 0 (Function.update _ 0 τ) <
      mixedPayoff pdPayoff 0 (fun _ ↦ Convexity.StdSimplex.single (0 : Fin 2))
    rw [mixedPayoff_update_eq_sum, Fin.sum_univ_two, mixedPayoff_pd_zero_single,
      mixedPayoff_pd_zero_single, mixedPayoff_single]
    simpa [Convexity.StdSimplex.weights_single, pdPayoff_zero] using hlt
  · change mixedPayoff pdPayoff 1 (Function.update _ 1 τ) <
      mixedPayoff pdPayoff 1 (fun _ ↦ Convexity.StdSimplex.single (0 : Fin 2))
    rw [mixedPayoff_update_eq_sum, Fin.sum_univ_two, mixedPayoff_pd_one_single,
      mixedPayoff_pd_one_single, mixedPayoff_single]
    simpa [Convexity.StdSimplex.weights_single, pdPayoff_one] using hlt

/-- Pure profile `(0, 0)` is the unique mixed Nash equilibrium of `pdPayoff`. -/
theorem isMixedNashEquilibrium_pd_iff (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium pdPayoff σ ↔
      σ = fun _ ↦ Convexity.StdSimplex.single (0 : Fin 2) := by
  constructor
  · intro h
    have hp1_nn := (σ 0).weights_nonneg 1; have hp_tot := (σ 0).total_fin_two
    have hq1_nn := (σ 1).weights_nonneg 1; have hq_tot := (σ 1).total_fin_two
    have hp1_zero : (σ 0).weights 1 = 0 := by
      by_contra hne
      have hind := isMixedNashEquilibrium_iff_support.mp h 0 1 0
        (lt_of_le_of_ne hp1_nn (Ne.symm hne))
      rw [mixedPayoff_pd_zero_single, mixedPayoff_pd_zero_single] at hind
      simp only [one_ne_zero, ↓reduceIte] at hind; linarith
    have hq1_zero : (σ 1).weights 1 = 0 := by
      by_contra hne
      have hind := isMixedNashEquilibrium_iff_support.mp h 1 1 0
        (lt_of_le_of_ne hq1_nn (Ne.symm hne))
      rw [mixedPayoff_pd_one_single, mixedPayoff_pd_one_single] at hind
      simp only [one_ne_zero, ↓reduceIte] at hind; linarith
    ext i b; fin_cases i <;> fin_cases b <;> simp [Convexity.StdSimplex.weights_single] <;> linarith
  · rintro rfl; exact isStrictMixedNashEquilibrium_pd.isMixedNashEquilibrium

/-- Every RMD equilibrium of `pdPayoff` with strictly positive mutation rates `M i > 0` and
interior target `c ∈ JointSimplexInterior` is strictly interior and hence cannot coincide with
`ofStdSimplex σ` for any mixed Nash equilibrium `σ` of `pdPayoff`. -/
theorem not_isMixedNashEquilibrium_of_isRMDEquilibrium_pd {M : Fin 2 → ℝ} (hM : ∀ i, 0 < M i)
    {c x : Fin 2 → Fin 2 → ℝ} (hc : c ∈ JointSimplexInterior (fun _ : Fin 2 ↦ Fin 2))
    (hx : IsRMDEquilibrium M c (expectedPayoffFitness pdPayoff) x)
    (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) (hσ : IsMixedNashEquilibrium pdPayoff σ) :
    x ≠ ofStdSimplex σ := by
  have hpos : 0 < x 0 1 := JointSimplexInterior.pos (hx.mem_jointSimplexInterior hM hc) 0 1
  rw [isMixedNashEquilibrium_pd_iff] at hσ; subst hσ
  intro heq
  have h0 : x 0 1 = ofStdSimplex (fun _ : Fin 2 ↦ Convexity.StdSimplex.single (0 : Fin 2)) 0 1 :=
    congrFun (congrFun heq 0) 1
  simp only [ofStdSimplex_apply, Convexity.StdSimplex.weights_single,
    Finsupp.single_apply, Fin.zero_ne_one, ↓reduceIte] at h0
  linarith

/-- For any `M > 0` and interior target `c`, `pdPayoff` admits an RMD equilibrium `x` that is an
`M`-equilibrium but not a mixed Nash equilibrium. -/
theorem exists_isRMDEquilibrium_not_isMixedNashEquilibrium_pd {M : ℝ} (hM : 0 < M)
    {c : Fin 2 → Fin 2 → ℝ} (hc : c ∈ JointSimplexInterior (fun _ : Fin 2 ↦ Fin 2)) :
    ∃ x : Fin 2 → Fin 2 → ℝ,
      IsRMDEquilibrium (fun _ ↦ M) c (expectedPayoffFitness pdPayoff) x ∧
        IsEpsilonEquilibrium pdPayoff M x ∧
        ¬ ∃ σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2),
          IsMixedNashEquilibrium pdPayoff σ ∧ x = ofStdSimplex σ := by
  obtain ⟨x, hx⟩ := exists_isRMDEquilibrium_expectedPayoffFitness pdPayoff
    (JointSimplexInterior.mem_jointSimplex hc) (fun _ ↦ hM.le)
  refine ⟨x, hx, isEpsilonEquilibrium_of_isRMDEquilibrium hx (fun _ ↦ hM) hc (fun _ ↦ le_rfl), ?_⟩
  rintro ⟨σ, hσ, heq⟩
  exact not_isMixedNashEquilibrium_of_isRMDEquilibrium_pd (fun _ ↦ hM) hc hx σ hσ heq

/-- Concrete witness showing that `pdPayoff` admits an RMD equilibrium (`M = 1/2`) that is an
$\varepsilon$-equilibrium for $\varepsilon = M$ but is not a mixed Nash equilibrium. -/
theorem exists_isRMDEquilibrium_not_isMixedNashEquilibrium :
    ∃ (M : ℝ) (c x : Fin 2 → Fin 2 → ℝ),
      0 < M ∧ c ∈ JointSimplexInterior (fun _ : Fin 2 ↦ Fin 2) ∧
        IsRMDEquilibrium (fun _ ↦ M) c (expectedPayoffFitness pdPayoff) x ∧
        IsEpsilonEquilibrium pdPayoff M x ∧
        ¬ ∃ σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2),
          IsMixedNashEquilibrium pdPayoff σ ∧ x = ofStdSimplex σ := by
  obtain ⟨x, hx, heps, hnot⟩ := exists_isRMDEquilibrium_not_isMixedNashEquilibrium_pd
    (M := 1 / 2) (by norm_num) (uniformJointSimplex_mem_interior (fun _ : Fin 2 ↦ Fin 2))
  exact ⟨1 / 2, uniformJointSimplex _, x, by norm_num, uniformJointSimplex_mem_interior _,
    hx, heps, hnot⟩

end PrisonersDilemma

/-! ### 2. Asymmetric Matching Pennies (`app:exp_spec_MP`) -/

section MatchingPennies

/-- Asymmetric Matching Pennies payoff profile with payoff matrices
$R_1 = \begin{pmatrix} 1 & -23/10 \\ -4/10 & 1 \end{pmatrix}$ and
$R_2 = \begin{pmatrix} -23/10 & 1 \\ 1 & -4/10 \end{pmatrix}$. -/
noncomputable def mpPayoff (i : Fin 2) (a : Fin 2 → Fin 2) : ℝ :=
  if i = 0 then
    if a 0 = 0 then (if a 1 = 0 then 1 else -23 / 10) else (if a 1 = 0 then -4 / 10 else 1)
  else
    if a 0 = 0 then (if a 1 = 0 then -23 / 10 else 1) else (if a 1 = 0 then 1 else -4 / 10)

/-- Player `0`'s payoff evaluation in `mpPayoff`. -/
@[simp, grind =]
theorem mpPayoff_zero (a : Fin 2 → Fin 2) :
    mpPayoff 0 a =
      if a 0 = 0 then (if a 1 = 0 then 1 else -23 / 10) else (if a 1 = 0 then -4 / 10 else 1) :=
  rfl

/-- Player `1`'s payoff evaluation in `mpPayoff`. -/
@[simp, grind =]
theorem mpPayoff_one (a : Fin 2 → Fin 2) :
    mpPayoff 1 a =
      if a 0 = 0 then (if a 1 = 0 then -23 / 10 else 1) else (if a 1 = 0 then 1 else -4 / 10) :=
  rfl

/-- Nonnegative shifted version of `mpPayoff` obtained by adding `23 / 10` to every payoff. -/
noncomputable def mpShiftedPayoff (i : Fin 2) (a : Fin 2 → Fin 2) : ℝ :=
  mpPayoff i a + 23 / 10

/-- Definitional equality for `mpShiftedPayoff`. -/
theorem mpShiftedPayoff_def (i : Fin 2) (a : Fin 2 → Fin 2) :
    mpShiftedPayoff i a = mpPayoff i a + 23 / 10 :=
  rfl

/-- All payoffs in `mpShiftedPayoff` are nonnegative. -/
theorem mpShiftedPayoff_nonneg : ∀ i a, 0 ≤ mpShiftedPayoff i a := by
  intro i a
  fin_cases i <;> simp only [mpShiftedPayoff_def, Fin.zero_eta, Fin.mk_one, mpPayoff_zero,
    mpPayoff_one] <;> split_ifs <;> norm_num

/-- `mpPayoff` is a two-player shifted zero-sum game. -/
theorem isTwoPlayerShiftedZeroSum_mpPayoff : IsTwoPlayerShiftedZeroSum mpPayoff := by
  refine ⟨fun _ ↦ 0, fun a₀ ↦ if a₀ = 0 then -13 / 10 else 6 / 10, fun a ↦ ?_⟩
  simp only [mpPayoff_zero, mpPayoff_one]; split_ifs <;> norm_num

/-- `mpShiftedPayoff` is a two-player shifted zero-sum game. -/
theorem isTwoPlayerShiftedZeroSum_mpShiftedPayoff :
    IsTwoPlayerShiftedZeroSum mpShiftedPayoff := by
  refine ⟨fun _ ↦ 46 / 10, fun a₀ ↦ if a₀ = 0 then -13 / 10 else 6 / 10, fun a ↦ ?_⟩
  simp only [mpShiftedPayoff_def, mpPayoff_zero, mpPayoff_one]; split_ifs <;> norm_num

/-- Unique mixed Nash equilibrium `((14/47, 33/47), (33/47, 14/47))` of `mpPayoff`. -/
noncomputable def mpNash (i : Fin 2) : Convexity.StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun b : Fin 2 ↦
    if i = 0 then (if b = 0 then (14 / 47 : ℝ) else 33 / 47)
    else (if b = 0 then (33 / 47 : ℝ) else 14 / 47)
  nonneg b := by fin_cases i <;> fin_cases b <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.sum_univ_two]
    fin_cases i <;> norm_num

/-- Weight evaluation formula for `mpNash`. -/
@[simp]
theorem mpNash_weights (i b : Fin 2) :
    (mpNash i).weights b =
      if i = 0 then (if b = 0 then (14 / 47 : ℝ) else 33 / 47)
      else (if b = 0 then (33 / 47 : ℝ) else 14 / 47) :=
  rfl

/-- `ofStdSimplex mpNash` lies in the relative interior `JointSimplexInterior`. -/
theorem ofStdSimplex_mpNash_mem_interior :
    ofStdSimplex mpNash ∈ JointSimplexInterior (fun _ : Fin 2 ↦ Fin 2) :=
  ⟨ofStdSimplex_mem_jointSimplex mpNash, fun i h ↦ by fin_cases i <;> fin_cases h <;> simp⟩

private lemma mixedPayoff_mp_zero_single (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) (b : Fin 2) :
    mixedPayoff mpPayoff 0 (Function.update σ 0 (.single b)) =
      if b = 0 then (33 / 10 : ℝ) * (σ 1).weights 0 - 23 / 10
      else 1 - (7 / 5 : ℝ) * (σ 1).weights 0 := by
  rw [mixedPayoff_fin2_update_zero, Fin.sum_univ_two]
  have htot := (σ 1).total_fin_two
  fin_cases b <;> simp [mpPayoff_zero] <;> linarith

private lemma mixedPayoff_mp_one_single (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) (b : Fin 2) :
    mixedPayoff mpPayoff 1 (Function.update σ 1 (.single b)) =
      if b = 0 then 1 - (33 / 10 : ℝ) * (σ 0).weights 0
      else (7 / 5 : ℝ) * (σ 0).weights 0 - 4 / 10 := by
  rw [mixedPayoff_fin2_update_one, Fin.sum_univ_two]
  have htot := (σ 0).total_fin_two
  fin_cases b <;> simp [mpPayoff_one] <;> linarith

/-- `mpNash` is the unique mixed Nash equilibrium of `mpPayoff`. -/
theorem isMixedNashEquilibrium_mpPayoff_iff (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium mpPayoff σ ↔ σ = mpNash := by
  constructor
  · intro h
    have hp0 := (σ 0).weights_nonneg 0; have hp1 := (σ 0).weights_nonneg 1
    have hptot := (σ 0).total_fin_two; have hqtot := (σ 1).total_fin_two
    have hq_val : (σ 1).weights 0 = 33 / 47 := by
      rcases lt_trichotomy ((σ 1).weights 0) (33 / 47) with hlt | heq | hgt
      · have hp0_zero : (σ 0).weights 0 = 0 := by
          by_contra hne
          have h0 := isMixedNashEquilibrium_iff_support.mp h 0 0 1
            (lt_of_le_of_ne hp0 (Ne.symm hne))
          simp only [mixedPayoff_mp_zero_single, ↓reduceIte, one_ne_zero] at h0; linarith
        have h1 := isMixedNashEquilibrium_iff_support.mp h 1 1 0 (by linarith)
        simp only [mixedPayoff_mp_one_single, one_ne_zero, ↓reduceIte] at h1; linarith
      · exact heq
      · have hp1_zero : (σ 0).weights 1 = 0 := by
          by_contra hne
          have h0 := isMixedNashEquilibrium_iff_support.mp h 0 1 0
            (lt_of_le_of_ne hp1 (Ne.symm hne))
          simp only [mixedPayoff_mp_zero_single, one_ne_zero, ↓reduceIte] at h0; linarith
        have h1 := isMixedNashEquilibrium_iff_support.mp h 1 0 1 (by linarith)
        simp only [mixedPayoff_mp_one_single, ↓reduceIte, one_ne_zero] at h1; linarith
    have hp_val : (σ 0).weights 0 = 14 / 47 := by
      have h10 := isMixedNashEquilibrium_iff_support.mp h 1 0 1 (by linarith)
      have h11 := isMixedNashEquilibrium_iff_support.mp h 1 1 0 (by linarith)
      simp only [mixedPayoff_mp_one_single, ↓reduceIte, one_ne_zero] at h10 h11; linarith
    ext i b; fin_cases i <;> fin_cases b <;> simp <;> linarith
  · rintro rfl
    rw [isMixedNashEquilibrium_iff_support]; intro i a b _; fin_cases i
    · change mixedPayoff mpPayoff 0 (Function.update mpNash 0 (.single b)) ≤
        mixedPayoff mpPayoff 0 (Function.update mpNash 0 (.single a))
      rw [mixedPayoff_mp_zero_single, mixedPayoff_mp_zero_single, mpNash_weights]
      fin_cases a <;> fin_cases b <;> norm_num
    · change mixedPayoff mpPayoff 1 (Function.update mpNash 1 (.single b)) ≤
        mixedPayoff mpPayoff 1 (Function.update mpNash 1 (.single a))
      rw [mixedPayoff_mp_one_single, mixedPayoff_mp_one_single, mpNash_weights]
      fin_cases a <;> fin_cases b <;> norm_num

/-- `ofStdSimplex mpNash` is a globally attracting mutation limit of `mpPayoff`. -/
theorem isAttractingMutationLimit_mpPayoff :
    IsAttractingMutationLimit mpPayoff (ofStdSimplex mpNash) :=
  isAttractingMutationLimit_of_unique_interior_nash_twoPlayerShiftedZeroSum
    isTwoPlayerShiftedZeroSum_mpPayoff ofStdSimplex_mpNash_mem_interior
    fun τ hτ ↦ (isMixedNashEquilibrium_mpPayoff_iff τ).mp hτ

/-- `ofStdSimplex mpNash` is a globally attracting mutation limit of `mpShiftedPayoff`. -/
theorem isAttractingMutationLimit_mpShiftedPayoff :
    IsAttractingMutationLimit mpShiftedPayoff (ofStdSimplex mpNash) := by
  change IsAttractingMutationLimit (fun k a ↦ mpPayoff k a + 23 / 10) (ofStdSimplex mpNash)
  rw [isAttractingMutationLimit_add_const_iff]
  exact isAttractingMutationLimit_mpPayoff

end MatchingPennies

/-! ### 3. Rock-Paper-Scissors RPS-3 (`app:exp_spec_RPS`) -/

section RPS3

/-- Zero-sum three-action Rock-Paper-Scissors payoff profile (`RPS-3`):
$R_1 = \begin{pmatrix} 0 & -2 & 3 \\ 2 & 0 & -2 \\ -1 & 2 & 0 \end{pmatrix}$ and $R_2 = -R_1$. -/
def rps3Payoff (i : Fin 2) (a : Fin 2 → Fin 3) : ℝ :=
  let r1 :=
    if a 0 = 0 then (if a 1 = 0 then 0 else if a 1 = 1 then -2 else 3)
    else if a 0 = 1 then (if a 1 = 0 then 2 else if a 1 = 1 then 0 else -2)
    else (if a 1 = 0 then -1 else if a 1 = 1 then 2 else 0)
  if i = 0 then r1 else -r1

/-- Player `0`'s payoff evaluation in `rps3Payoff`. -/
@[simp, grind =]
theorem rps3Payoff_zero (a : Fin 2 → Fin 3) :
    rps3Payoff 0 a =
      if a 0 = 0 then (if a 1 = 0 then 0 else if a 1 = 1 then -2 else 3)
      else if a 0 = 1 then (if a 1 = 0 then 2 else if a 1 = 1 then 0 else -2)
      else (if a 1 = 0 then -1 else if a 1 = 1 then 2 else 0) :=
  rfl

/-- Player `1`'s payoff evaluation in `rps3Payoff`. -/
@[simp, grind =]
theorem rps3Payoff_one (a : Fin 2 → Fin 3) :
    rps3Payoff 1 a = -rps3Payoff 0 a :=
  rfl

/-- Nonnegative shifted version of `rps3Payoff` obtained by adding `3` to every payoff. -/
def rps3ShiftedPayoff (i : Fin 2) (a : Fin 2 → Fin 3) : ℝ :=
  rps3Payoff i a + 3

/-- Definitional equality for `rps3ShiftedPayoff`. -/
theorem rps3ShiftedPayoff_def (i : Fin 2) (a : Fin 2 → Fin 3) :
    rps3ShiftedPayoff i a = rps3Payoff i a + 3 :=
  rfl

/-- All payoffs in `rps3ShiftedPayoff` are nonnegative. -/
theorem rps3ShiftedPayoff_nonneg : ∀ i a, 0 ≤ rps3ShiftedPayoff i a := by
  intro i a
  fin_cases i <;> simp only [rps3ShiftedPayoff_def, Fin.zero_eta, Fin.mk_one, rps3Payoff_one,
    rps3Payoff_zero] <;> split_ifs <;> norm_num

/-- `rps3Payoff` is a two-player (literal) zero-sum and hence shifted zero-sum game. -/
theorem isTwoPlayerShiftedZeroSum_rps3Payoff : IsTwoPlayerShiftedZeroSum rps3Payoff :=
  isTwoPlayerShiftedZeroSum_of_add_eq_zero fun a ↦ by simp [rps3Payoff_one]

/-- Unique mixed Nash equilibrium `((2/7, 11/35, 2/5), (2/5, 11/35, 2/7))` of `rps3Payoff`. -/
noncomputable def rps3Nash (i : Fin 2) : Convexity.StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm fun b : Fin 3 ↦
    if i = 0 then (if b = 0 then (2 / 7 : ℝ) else if b = 1 then 11 / 35 else 2 / 5)
    else (if b = 0 then (2 / 5 : ℝ) else if b = 1 then 11 / 35 else 2 / 7)
  nonneg b := by fin_cases i <;> fin_cases b <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.sum_univ_three]
    fin_cases i <;> norm_num

/-- Weight evaluation formula for `rps3Nash`. -/
@[simp]
theorem rps3Nash_weights (i : Fin 2) (b : Fin 3) :
    (rps3Nash i).weights b =
      if i = 0 then (if b = 0 then (2 / 7 : ℝ) else if b = 1 then 11 / 35 else 2 / 5)
      else (if b = 0 then (2 / 5 : ℝ) else if b = 1 then 11 / 35 else 2 / 7) :=
  rfl

/-- `ofStdSimplex rps3Nash` lies in the relative interior `JointSimplexInterior`. -/
theorem ofStdSimplex_rps3Nash_mem_interior :
    ofStdSimplex rps3Nash ∈ JointSimplexInterior (fun _ : Fin 2 ↦ Fin 3) :=
  ⟨ofStdSimplex_mem_jointSimplex rps3Nash, fun i h ↦ by fin_cases i <;> fin_cases h <;> simp⟩

private lemma mixedPayoff_rps3_zero_single (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 3))
    (b : Fin 3) :
    mixedPayoff rps3Payoff 0 (Function.update σ 0 (.single b)) =
      if b = 0 then -2 * (σ 1).weights 1 + 3 * (σ 1).weights 2
      else if b = 1 then 2 * (σ 1).weights 0 - 2 * (σ 1).weights 2
      else -(σ 1).weights 0 + 2 * (σ 1).weights 1 := by
  rw [mixedPayoff_fin2_update_zero, Fin.sum_univ_three]
  fin_cases b <;> simp [rps3Payoff_zero] <;> ring

private lemma mixedPayoff_rps3_one_single (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 3))
    (b : Fin 3) :
    mixedPayoff rps3Payoff 1 (Function.update σ 1 (.single b)) =
      if b = 0 then -2 * (σ 0).weights 1 + (σ 0).weights 2
      else if b = 1 then 2 * (σ 0).weights 0 - 2 * (σ 0).weights 2
      else -3 * (σ 0).weights 0 + 2 * (σ 0).weights 1 := by
  rw [mixedPayoff_fin2_update_one, Fin.sum_univ_three]
  fin_cases b <;> simp [rps3Payoff_one, rps3Payoff_zero] <;> ring

/-- `rps3Nash` is the unique mixed Nash equilibrium of `rps3Payoff`. -/
theorem isMixedNashEquilibrium_rps3Payoff_iff (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 3)) :
    IsMixedNashEquilibrium rps3Payoff σ ↔ σ = rps3Nash := by
  constructor
  · intro h
    have hptot : (σ 0).weights 0 + (σ 0).weights 1 + (σ 0).weights 2 = 1 := by
      simpa only [Fin.sum_univ_three] using (σ 0).total_of_fintype
    have hqtot : (σ 1).weights 0 + (σ 1).weights 1 + (σ 1).weights 2 = 1 := by
      simpa only [Fin.sum_univ_three] using (σ 1).total_of_fintype
    have hzs : mixedPayoff rps3Payoff 0 σ + mixedPayoff rps3Payoff 1 σ = 0 := by
      simp only [mixedPayoff_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [← mul_add, rps3Payoff_one, add_neg_cancel, mul_zero]
    have hdev0 : mixedPayoff rps3Payoff 0 (Function.update σ 0 (rps3Nash 0)) = 8 / 35 := by
      rw [mixedPayoff_update_eq_sum, Fin.sum_univ_three, mixedPayoff_rps3_zero_single,
        mixedPayoff_rps3_zero_single, mixedPayoff_rps3_zero_single]
      simp only [rps3Nash_weights]; norm_num; linarith
    have hdev1 : mixedPayoff rps3Payoff 1 (Function.update σ 1 (rps3Nash 1)) = -8 / 35 := by
      rw [mixedPayoff_update_eq_sum, Fin.sum_univ_three, mixedPayoff_rps3_one_single,
        mixedPayoff_rps3_one_single, mixedPayoff_rps3_one_single]
      simp only [rps3Nash_weights]; norm_num; linarith
    have hm0_ge := hdev0 ▸ isMixedNashEquilibrium_iff.mp h 0 (rps3Nash 0)
    have hm1_ge := hdev1 ▸ isMixedNashEquilibrium_iff.mp h 1 (rps3Nash 1)
    have hm0_eq : mixedPayoff rps3Payoff 0 σ = 8 / 35 := by linarith
    have hm1_eq : mixedPayoff rps3Payoff 1 σ = -8 / 35 := by linarith
    have hu0 (b : Fin 3) := isMixedNashEquilibrium_iff_pure.mp h 0 b
    have hu1 (b : Fin 3) := isMixedNashEquilibrium_iff_pure.mp h 1 b
    have h00 := hu0 0; have h01 := hu0 1; have h02 := hu0 2
    have h10 := hu1 0; have h11 := hu1 1; have h12 := hu1 2
    simp only [mixedPayoff_rps3_zero_single, hm0_eq, Fin.isValue, ↓reduceIte, one_ne_zero,
      Fin.reduceEq] at h00 h01 h02
    simp only [mixedPayoff_rps3_one_single, hm1_eq, Fin.isValue, ↓reduceIte, one_ne_zero,
      Fin.reduceEq] at h10 h11 h12
    ext i b; fin_cases i <;> fin_cases b <;> simp <;> linarith
  · rintro rfl
    rw [isMixedNashEquilibrium_iff_support]; intro i a b _; fin_cases i
    · change mixedPayoff rps3Payoff 0 (Function.update rps3Nash 0 (.single b)) ≤
        mixedPayoff rps3Payoff 0 (Function.update rps3Nash 0 (.single a))
      rw [mixedPayoff_rps3_zero_single, mixedPayoff_rps3_zero_single]
      simp only [rps3Nash_weights]; fin_cases a <;> fin_cases b <;> norm_num
    · change mixedPayoff rps3Payoff 1 (Function.update rps3Nash 1 (.single b)) ≤
        mixedPayoff rps3Payoff 1 (Function.update rps3Nash 1 (.single a))
      rw [mixedPayoff_rps3_one_single, mixedPayoff_rps3_one_single]
      simp only [rps3Nash_weights]; fin_cases a <;> fin_cases b <;> norm_num

/-- `ofStdSimplex rps3Nash` is a globally attracting mutation limit of `rps3Payoff`. -/
theorem isAttractingMutationLimit_rps3Payoff :
    IsAttractingMutationLimit rps3Payoff (ofStdSimplex rps3Nash) :=
  isAttractingMutationLimit_of_unique_interior_nash_twoPlayerShiftedZeroSum
    isTwoPlayerShiftedZeroSum_rps3Payoff ofStdSimplex_rps3Nash_mem_interior
    fun τ hτ ↦ (isMixedNashEquilibrium_rps3Payoff_iff τ).mp hτ

/-- `ofStdSimplex rps3Nash` is a globally attracting mutation limit of `rps3ShiftedPayoff`. -/
theorem isAttractingMutationLimit_rps3ShiftedPayoff :
    IsAttractingMutationLimit rps3ShiftedPayoff (ofStdSimplex rps3Nash) := by
  change IsAttractingMutationLimit (fun k a ↦ rps3Payoff k a + 3) (ofStdSimplex rps3Nash)
  rw [isAttractingMutationLimit_add_const_iff]
  exact isAttractingMutationLimit_rps3Payoff

end RPS3

/-! ### 4. Three-Player Matching Pennies 3MP (`app:exp_spec_3MP`, Table 1) -/

section ThreePlayerMatchingPennies

/-- Jordan's three-player Matching Pennies payoff profile (`3MP`): player `0` matches player `1`,
player `1` matches player `2`, and player `2` mismatches player `0`. -/
def threeMPPayoff (i : Fin 3) (a : Fin 3 → Fin 2) : ℝ :=
  if i = 0 then (if a 0 = a 1 then 1 else -1)
  else if i = 1 then (if a 1 = a 2 then 1 else -1)
  else (if a 2 = a 0 then -1 else 1)

/-- Player `0`'s payoff evaluation in `threeMPPayoff`. -/
@[simp, grind =]
theorem threeMPPayoff_zero (a : Fin 3 → Fin 2) :
    threeMPPayoff 0 a = if a 0 = a 1 then 1 else -1 :=
  rfl

/-- Player `1`'s payoff evaluation in `threeMPPayoff`. -/
@[simp, grind =]
theorem threeMPPayoff_one (a : Fin 3 → Fin 2) :
    threeMPPayoff 1 a = if a 1 = a 2 then 1 else -1 :=
  rfl

/-- Player `2`'s payoff evaluation in `threeMPPayoff`. -/
@[simp, grind =]
theorem threeMPPayoff_two (a : Fin 3 → Fin 2) :
    threeMPPayoff 2 a = if a 2 = a 0 then -1 else 1 :=
  rfl

/-- `threeMPPayoff` is not a zero-sum game: the payoff sum at `(0, 0, 0)` equals `1`. -/
theorem not_zeroSum_threeMPPayoff : ∑ i : Fin 3, threeMPPayoff i (fun _ ↦ 0) ≠ 0 := by
  rw [Fin.sum_univ_three]
  simp only [threeMPPayoff_zero, threeMPPayoff_one, threeMPPayoff_two, ↓reduceIte]
  norm_num

private lemma mixedPayoff_threeMP_zero_single (σ : Fin 3 → Convexity.StdSimplex ℝ (Fin 2))
    (b : Fin 2) :
    mixedPayoff threeMPPayoff 0 (Function.update σ 0 (.single b)) =
      if b = 0 then 2 * (σ 1).weights 0 - 1 else 1 - 2 * (σ 1).weights 0 := by
  rw [mixedPayoff_fin3_eq_sum]
  have h1 : (σ 1).weights 1 = 1 - (σ 1).weights 0 := by linarith [(σ 1).total_fin_two]
  have h2 : (σ 2).weights 1 = 1 - (σ 2).weights 0 := by linarith [(σ 2).total_fin_two]
  simp only [Fin.sum_univ_two, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Convexity.StdSimplex.weights_single, Finsupp.single_apply, threeMPPayoff_zero]
  fin_cases b <;> simp [h1, h2] <;> ring

private lemma mixedPayoff_threeMP_one_single (σ : Fin 3 → Convexity.StdSimplex ℝ (Fin 2))
    (b : Fin 2) :
    mixedPayoff threeMPPayoff 1 (Function.update σ 1 (.single b)) =
      if b = 0 then 2 * (σ 2).weights 0 - 1 else 1 - 2 * (σ 2).weights 0 := by
  rw [mixedPayoff_fin3_eq_sum]
  have h0 : (σ 0).weights 1 = 1 - (σ 0).weights 0 := by linarith [(σ 0).total_fin_two]
  have h2 : (σ 2).weights 1 = 1 - (σ 2).weights 0 := by linarith [(σ 2).total_fin_two]
  simp only [Fin.sum_univ_two, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
    Convexity.StdSimplex.weights_single, Finsupp.single_apply, threeMPPayoff_one]
  fin_cases b <;> simp [h0, h2] <;> ring

private lemma mixedPayoff_threeMP_two_single (σ : Fin 3 → Convexity.StdSimplex ℝ (Fin 2))
    (b : Fin 2) :
    mixedPayoff threeMPPayoff 2 (Function.update σ 2 (.single b)) =
      if b = 0 then 1 - 2 * (σ 0).weights 0 else 2 * (σ 0).weights 0 - 1 := by
  rw [mixedPayoff_fin3_eq_sum]
  have h0 : (σ 0).weights 1 = 1 - (σ 0).weights 0 := by linarith [(σ 0).total_fin_two]
  have h1 : (σ 1).weights 1 = 1 - (σ 1).weights 0 := by linarith [(σ 1).total_fin_two]
  simp only [Fin.sum_univ_two, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
    Convexity.StdSimplex.weights_single, Finsupp.single_apply, threeMPPayoff_two]
  fin_cases b <;> simp [h0, h1] <;> ring

/-- The uniform barycenter profile is the unique mixed Nash equilibrium of `threeMPPayoff`. -/
theorem isMixedNashEquilibrium_threeMPPayoff_iff (σ : Fin 3 → Convexity.StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium threeMPPayoff σ ↔
      σ = fun _ ↦ Convexity.StdSimplex.barycenter := by
  have hbar (b : Fin 2) :
      (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (Fin 2)).weights b = 1 / 2 := by
    rw [Convexity.StdSimplex.weights_barycenter_apply]; norm_num
  constructor
  · intro h
    have hp0 := (σ 0).weights_nonneg 0; have hp1 := (σ 0).weights_nonneg 1
    have hptot := (σ 0).total_fin_two; have hqtot := (σ 1).total_fin_two
    have hr0 := (σ 2).weights_nonneg 0; have hr1 := (σ 2).weights_nonneg 1
    have hrtot := (σ 2).total_fin_two
    have hq_half : (σ 1).weights 0 = 1 / 2 := by
      rcases lt_trichotomy ((σ 1).weights 0) (1 / 2) with hlt | heq | hgt
      · have hp0_zero : (σ 0).weights 0 = 0 := by
          by_contra hne
          have h0 := isMixedNashEquilibrium_iff_support.mp h 0 0 1
            (lt_of_le_of_ne hp0 (Ne.symm hne))
          simp only [mixedPayoff_threeMP_zero_single, ↓reduceIte, one_ne_zero] at h0; linarith
        have hr1_zero : (σ 2).weights 1 = 0 := by
          by_contra hne
          have h2 := isMixedNashEquilibrium_iff_support.mp h 2 1 0
            (lt_of_le_of_ne hr1 (Ne.symm hne))
          simp only [mixedPayoff_threeMP_two_single, one_ne_zero, ↓reduceIte] at h2; linarith
        have h1 := isMixedNashEquilibrium_iff_support.mp h 1 1 0 (by linarith)
        simp only [mixedPayoff_threeMP_one_single, one_ne_zero, ↓reduceIte] at h1; linarith
      · exact heq
      · have hp1_zero : (σ 0).weights 1 = 0 := by
          by_contra hne
          have h0 := isMixedNashEquilibrium_iff_support.mp h 0 1 0
            (lt_of_le_of_ne hp1 (Ne.symm hne))
          simp only [mixedPayoff_threeMP_zero_single, one_ne_zero, ↓reduceIte] at h0; linarith
        have hr0_zero : (σ 2).weights 0 = 0 := by
          by_contra hne
          have h2 := isMixedNashEquilibrium_iff_support.mp h 2 0 1
            (lt_of_le_of_ne hr0 (Ne.symm hne))
          simp only [mixedPayoff_threeMP_two_single, ↓reduceIte, one_ne_zero] at h2; linarith
        have h1 := isMixedNashEquilibrium_iff_support.mp h 1 0 1 (by linarith)
        simp only [mixedPayoff_threeMP_one_single, ↓reduceIte, one_ne_zero] at h1; linarith
    have hr_half : (σ 2).weights 0 = 1 / 2 := by
      have h10 := isMixedNashEquilibrium_iff_support.mp h 1 0 1 (by linarith)
      have h11 := isMixedNashEquilibrium_iff_support.mp h 1 1 0 (by linarith)
      simp only [mixedPayoff_threeMP_one_single, ↓reduceIte, one_ne_zero] at h10 h11; linarith
    have hp_half : (σ 0).weights 0 = 1 / 2 := by
      have h20 := isMixedNashEquilibrium_iff_support.mp h 2 0 1 (by linarith)
      have h21 := isMixedNashEquilibrium_iff_support.mp h 2 1 0 (by linarith)
      simp only [mixedPayoff_threeMP_two_single, ↓reduceIte, one_ne_zero] at h20 h21; linarith
    ext i b; fin_cases i <;> fin_cases b <;> simp [hbar] <;> linarith
  · rintro rfl
    rw [isMixedNashEquilibrium_iff_support]; intro i a b _; fin_cases i
    · change mixedPayoff threeMPPayoff 0 (Function.update _ 0 (.single b)) ≤
        mixedPayoff threeMPPayoff 0 (Function.update _ 0 (.single a))
      rw [mixedPayoff_threeMP_zero_single, mixedPayoff_threeMP_zero_single, hbar]
      fin_cases a <;> fin_cases b <;> norm_num
    · change mixedPayoff threeMPPayoff 1 (Function.update _ 1 (.single b)) ≤
        mixedPayoff threeMPPayoff 1 (Function.update _ 1 (.single a))
      rw [mixedPayoff_threeMP_one_single, mixedPayoff_threeMP_one_single, hbar]
      fin_cases a <;> fin_cases b <;> norm_num
    · change mixedPayoff threeMPPayoff 2 (Function.update _ 2 (.single b)) ≤
        mixedPayoff threeMPPayoff 2 (Function.update _ 2 (.single a))
      rw [mixedPayoff_threeMP_two_single, mixedPayoff_threeMP_two_single, hbar]
      fin_cases a <;> fin_cases b <;> norm_num

end ThreePlayerMatchingPennies

/-! ### 5. Concrete non-degenerate witness for MBL-LC -/

section ConcreteAlgorithmWitnesses

/-- At `Q = 0`, `boltzmannPolicy` on `Fin 2 → Fin 2` equals the uniform policy `1 / 2`. -/
theorem boltzmannPolicy_zero_eq_uniform (τ : ℝ) (i h : Fin 2) :
    boltzmannPolicy τ (fun _ _ : Fin 2 ↦ (0 : ℝ)) i h = 1 / 2 := by
  simp only [boltzmannPolicy_apply, mul_zero, Real.exp_zero, Fin.sum_univ_two]
  norm_num

/-- Concrete specialization of `boltzmannPolicy_mblLCQUpdate_eq_modified_cross` on
`mpShiftedPayoff` at `Q = 0`, `c = uniformJointSimplex _`, `M = 1/10`, `θ = 1/10`, `β = 1/2`,
`τ = 1`, and realized action profile `(0, 0)`. -/
theorem boltzmannPolicy_mblLCQUpdate_mpShiftedPayoff (h : Fin 2) :
    let Δ := mblLCQDelta mpShiftedPayoff (fun _ ↦ 1 / 10)
      (uniformJointSimplex (fun _ : Fin 2 ↦ Fin 2)) (1 / 10) (1 / 2) 1 (fun _ _ ↦ 0) (fun _ ↦ 0) 0
    let rTilde := mblLCEffectivePayoff 1 (1 / 2) Δ
    (h = 0 →
      boltzmannPolicy 1
        (mblLCQUpdate mpShiftedPayoff (fun _ ↦ 1 / 10)
          (uniformJointSimplex (fun _ : Fin 2 ↦ Fin 2)) (1 / 10) (1 / 2) 1
          (fun _ _ ↦ 0) (fun _ ↦ 0)) 0 h = 1 / 2 + (1 - 1 / 2) * rTilde) ∧
    (h ≠ 0 →
      boltzmannPolicy 1
        (mblLCQUpdate mpShiftedPayoff (fun _ ↦ 1 / 10)
          (uniformJointSimplex (fun _ : Fin 2 ↦ Fin 2)) (1 / 10) (1 / 2) 1
          (fun _ _ ↦ 0) (fun _ ↦ 0)) 0 h = 1 / 2 - 1 / 2 * rTilde) := by
  have heq := boltzmannPolicy_mblLCQUpdate_eq_modified_cross mpShiftedPayoff (fun _ ↦ 1 / 10)
    (uniformJointSimplex (fun _ : Fin 2 ↦ Fin 2)) (1 / 10) (1 / 2) 1
    (fun _ _ ↦ 0) (fun _ ↦ 0) 0 h
  simpa only [boltzmannPolicy_zero_eq_uniform] using heq

end ConcreteAlgorithmWitnesses

end Papers.arxiv_2405_18190

end
