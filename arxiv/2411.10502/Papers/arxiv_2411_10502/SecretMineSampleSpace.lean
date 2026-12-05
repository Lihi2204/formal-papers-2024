module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, "Strategies in a misère
   two-player tree search game", arXiv:2411.10502, https://arxiv.org/abs/2411.10502. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10502.StrategyProfiles

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Grounding Misère Tree Search on the Secret-Poisoned-Vertex Sample Space

Formalizes the secret-poisoned-vertex ("secret mine") sample-space model from Section 1.1 of
Ben Andrews, *Strategies in a misère two-player tree search game* (`arXiv:2411.10502`), where a
single vertex `mine : Fin m` is drawn uniformly at random (`ProbabilityTheory.uniformPMF (Fin m)`)
before play begins, and proves by strong induction via `uniformOfFintype_expectation_split_vertex`
that averaging the exact conditional win probabilities over `ProbabilityTheory.uniformPMF (Fin m)`
recovers `twoPlayerStrategyWinProbFirst`, `strategyWinProbFirst`, and `strategyWinProbSecond`.

## Main declarations

- `twoPlayerWinProbGivenMine`, `expectation_twoPlayerWinProbGivenMine`: conditional first-player
  win probability given `mine` in two-player play and its expectation identity.
- `strategyWinProbFirstGivenMine`, `strategyWinProbSecondGivenMine`,
  `expectation_strategyWinProbFirstGivenMine`, `expectation_strategyWinProbSecondGivenMine`:
  conditional win probabilities given `mine` against a uniformly random opponent `R` and their
  expectation identities.

## Source correspondence

Formalizes the secret-poisoned-vertex probabilistic grounding in Section 1.1 of `arXiv:2411.10502`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_10502

open SimpleGraph
open scoped BigOperators ENNReal

private lemma uniformPMF_split_component_sum {k : ℕ} [NeZero k] (U : SimpleGraph (Fin k))
    (x : Fin k) (d : ℝ)
    (cont : ∀ (C : (U.induce ({x}ᶜ : Set (Fin k))).ConnectedComponent) [Fintype ↥C],
      Fin (Fintype.card ↥C) → ℝ) :
    (∑ mine : Fin k, (ProbabilityTheory.uniformPMF (Fin k) mine).toReal *
      (if hx : x = mine then d
       else
         let p := SimpleGraph.verticesEquivSigmaConnectedComponent
           (U.induce ({x}ᶜ : Set (Fin k))) ⟨mine, Ne.symm hx⟩
         let _ : Fintype ↥p.1 := Fintype.ofFinite _
         cont p.1 (Fintype.equivFin ↥p.1 p.2))) =
      (k : ℝ)⁻¹ * d +
        @Finset.sum (U.induce ({x}ᶜ : Set (Fin k))).ConnectedComponent ℝ _
          (@Finset.univ _ (Fintype.ofFinite _)) fun C ↦
            let _ : Fintype ↥C := Fintype.ofFinite _
            ((Fintype.card ↥C : ℝ) / (k : ℝ)) *
              ∑ z : Fin (Fintype.card ↥C),
                (ProbabilityTheory.uniformPMF (Fin (Fintype.card ↥C)) z).toReal * cont C z := by
  let instCC : Fintype (U.induce ({x}ᶜ : Set (Fin k))).ConnectedComponent := Fintype.ofFinite _
  let instSupp : ∀ C : (U.induce ({x}ᶜ : Set (Fin k))).ConnectedComponent, Fintype ↥C :=
    fun _ ↦ Fintype.ofFinite _
  let contSigma : (Σ C : (U.induce ({x}ᶜ : Set (Fin k))).ConnectedComponent, ↥C) → ℝ :=
    fun p ↦
      let _ : Fintype ↥p.1 := Fintype.ofFinite _
      cont p.1 (Fintype.equivFin ↥p.1 p.2)
  let step : Fin k → ℝ := fun z ↦
    if hx : x = z then d
    else contSigma (SimpleGraph.verticesEquivSigmaConnectedComponent
      (U.induce ({x}ᶜ : Set (Fin k))) ⟨z, Ne.symm hx⟩)
  change ∑ mine : Fin k, (ProbabilityTheory.uniformPMF (Fin k) mine).toReal * step mine = _
  rw [@uniformOfFintype_expectation_split_vertex (Fin k) _ _ U x step instCC instSupp]
  have hdiag : step x = d := by simp [step]
  rw [hdiag, Fintype.card_fin]
  congr 1
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  dsimp only
  congr 1
  have hstepC : ∀ y : ↥C, step y.1.1 = contSigma ⟨C, y⟩ := fun y ↦ by
    have hne : x ≠ y.1.1 := Ne.symm y.1.2
    simp only [step, hne, ↓reduceDIte]
    have hsub : (⟨y.1.1, Ne.symm hne⟩ : ↥({x}ᶜ : Set (Fin k))) = y.1 := Subtype.ext rfl
    rw [hsub]
    exact congrArg contSigma ((SimpleGraph.verticesEquivSigmaConnectedComponent
      (U.induce ({x}ᶜ : Set (Fin k)))).apply_symm_apply ⟨C, y⟩)
  simp_rw [hstepC]
  let e : ↥C ≃ Fin (Fintype.card ↥C) := @Fintype.equivFin ↥C (Fintype.ofFinite _)
  refine Fintype.sum_equiv e _ _ fun y ↦ ?_
  have hpmf : (ProbabilityTheory.uniformPMF ↥C y).toReal =
      (ProbabilityTheory.uniformPMF (Fin (Fintype.card ↥C)) (e y)).toReal := by
    rw [ProbabilityTheory.toReal_uniformPMF_apply, ProbabilityTheory.toReal_uniformPMF_apply,
      Fintype.card_fin]
  rw [hpmf]

/-- First-player winning probability in `MS(U)` conditioned on `mine` being the secret poisoned
vertex. -/
noncomputable def twoPlayerWinProbGivenMine (σ₁ σ₂ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) (mine : Fin m) : ℝ :=
  (Nat.strongRecOn (motive := fun n ↦
    ∀ (τ₁ τ₂ : TreeStrategy) [NeZero n] {W : SimpleGraph (Fin n)},
      W.IsTree → List GameStep → Fin n → ℝ)
    m fun k ih τ₁ τ₂ _ {W} hW hhist z ↦
      ∑ x : Fin k, (τ₁.move hW hhist x).toReal *
        (if hx : x = z then 0
        else
          let p := SimpleGraph.verticesEquivSigmaConnectedComponent
            (W.induce ({x}ᶜ : Set (Fin k))) ⟨z, Ne.symm hx⟩
          let _ : Fintype ↥p.1 := Fintype.ofFinite _
          1 - ih (Fintype.card ↥p.1)
            (by simpa using card_connectedComponent_induce_compl_lt x p.1)
            τ₂ τ₁ (isTree_componentFinGraph hW x p.1) (⟨k, W, x⟩ :: hhist)
            (Fintype.equivFin ↥p.1 p.2)))
    σ₁ σ₂ hU hist mine

private theorem twoPlayerWinProbGivenMine_eq (σ₁ σ₂ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) (mine : Fin m) :
    twoPlayerWinProbGivenMine σ₁ σ₂ hU hist mine =
      ∑ x : Fin m, (σ₁.move hU hist x).toReal *
        (if hx : x = mine then 0
        else
          let p := SimpleGraph.verticesEquivSigmaConnectedComponent
            (U.induce ({x}ᶜ : Set (Fin m))) ⟨mine, Ne.symm hx⟩
          let _ : Fintype ↥p.1 := Fintype.ofFinite _
          1 - twoPlayerWinProbGivenMine σ₂ σ₁ (isTree_componentFinGraph hU x p.1)
            (⟨m, U, x⟩ :: hist) (Fintype.equivFin ↥p.1 p.2)) := by
  dsimp only [twoPlayerWinProbGivenMine, Nat.strongRecOn]
  rw [WellFounded.fix_eq]

/-- Averaging `twoPlayerWinProbGivenMine` over a uniformly random secret poisoned vertex recovers
`twoPlayerStrategyWinProbFirst`. -/
theorem expectation_twoPlayerWinProbGivenMine (σ₁ σ₂ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) :
    ∑ mine : Fin m, (ProbabilityTheory.uniformPMF (Fin m) mine).toReal *
      twoPlayerWinProbGivenMine σ₁ σ₂ hU hist mine =
      twoPlayerStrategyWinProbFirst σ₁ σ₂ hU hist := by
  suffices h : ∀ k : ℕ, ∀ [NeZero k] {W : SimpleGraph (Fin k)} (hW : W.IsTree)
      (τ₁ τ₂ : TreeStrategy) (hhist : List GameStep),
      ∑ mine : Fin k, (ProbabilityTheory.uniformPMF (Fin k) mine).toReal *
        twoPlayerWinProbGivenMine τ₁ τ₂ hW hhist mine =
        twoPlayerStrategyWinProbFirst τ₁ τ₂ hW hhist from h m hU σ₁ σ₂ hist
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro _ W hW τ₁ τ₂ hhist
    have hexp : ∑ mine : Fin k, (ProbabilityTheory.uniformPMF (Fin k) mine).toReal *
        twoPlayerWinProbGivenMine τ₁ τ₂ hW hhist mine =
      ∑ mine : Fin k, (ProbabilityTheory.uniformPMF (Fin k) mine).toReal *
        ∑ x : Fin k, (τ₁.move hW hhist x).toReal *
          (if hx : x = mine then 0
          else
            let p := SimpleGraph.verticesEquivSigmaConnectedComponent
              (W.induce ({x}ᶜ : Set (Fin k))) ⟨mine, Ne.symm hx⟩
            let _ : Fintype ↥p.1 := Fintype.ofFinite _
            1 - twoPlayerWinProbGivenMine τ₂ τ₁ (isTree_componentFinGraph hW x p.1)
              (⟨k, W, x⟩ :: hhist) (Fintype.equivFin ↥p.1 p.2)) :=
      Finset.sum_congr rfl fun mine _ ↦ by rw [twoPlayerWinProbGivenMine_eq]
    rw [hexp]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, twoPlayerStrategyWinProbFirst_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [mul_left_comm ((ProbabilityTheory.uniformPMF (Fin k) _).toReal)
      ((τ₁.move hW hhist x).toReal), ← Finset.mul_sum]
    congr 1
    rw [uniformPMF_split_component_sum W x 0 (fun C _ z ↦
      1 - twoPlayerWinProbGivenMine τ₂ τ₁ (isTree_componentFinGraph hW x C)
        (⟨k, W, x⟩ :: hhist) z), mul_zero, zero_add, finTreeBranchAvg_def]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    dsimp only
    congr 1
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, PMF.sum_toReal_eq_one]
    have hrec := @ih (Fintype.card ↥C)
      (by simpa using card_connectedComponent_induce_compl_lt x C)
      (instNeZeroCardSupp C) (componentFinGraph C) (isTree_componentFinGraph hW x C)
      τ₂ τ₁ (⟨k, W, x⟩ :: hhist)
    rw [hrec]

private noncomputable def strategyWinProbPairGivenMine (σ : TreeStrategy) (m : ℕ) :
    ∀ [NeZero m] {U : SimpleGraph (Fin m)}, U.IsTree → List GameStep → Fin m → ℝ × ℝ :=
  Nat.strongRecOn (motive := fun n ↦
    ∀ [NeZero n] {W : SimpleGraph (Fin n)}, W.IsTree → List GameStep → Fin n → ℝ × ℝ)
    m fun k ih _ {W} hW hhist z ↦
      (∑ x : Fin k, (σ.move hW hhist x).toReal *
        (if hx : x = z then 0
        else
          let p := SimpleGraph.verticesEquivSigmaConnectedComponent
            (W.induce ({x}ᶜ : Set (Fin k))) ⟨z, Ne.symm hx⟩
          let _ : Fintype ↥p.1 := Fintype.ofFinite _
          (ih (Fintype.card ↥p.1)
            (by simpa using card_connectedComponent_induce_compl_lt x p.1)
            (isTree_componentFinGraph hW x p.1) (⟨k, W, x⟩ :: hhist)
            (Fintype.equivFin ↥p.1 p.2)).2),
      (k : ℝ)⁻¹ * ∑ v : Fin k,
        (if hv : v = z then 1
        else
          let p := SimpleGraph.verticesEquivSigmaConnectedComponent
            (W.induce ({v}ᶜ : Set (Fin k))) ⟨z, Ne.symm hv⟩
          let _ : Fintype ↥p.1 := Fintype.ofFinite _
          (ih (Fintype.card ↥p.1)
            (by simpa using card_connectedComponent_induce_compl_lt v p.1)
            (isTree_componentFinGraph hW v p.1) (⟨k, W, v⟩ :: hhist)
            (Fintype.equivFin ↥p.1 p.2)).1))

/-- Win probability for `X` using `σ` moving first against `R`, conditioned on `mine` being the
secret poisoned vertex. -/
noncomputable def strategyWinProbFirstGivenMine (σ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) (mine : Fin m) : ℝ :=
  (strategyWinProbPairGivenMine σ m hU hist mine).1

/-- Win probability for `X` using `σ` moving second against `R`, conditioned on `mine` being the
secret poisoned vertex. -/
noncomputable def strategyWinProbSecondGivenMine (σ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) (mine : Fin m) : ℝ :=
  (strategyWinProbPairGivenMine σ m hU hist mine).2

private theorem strategyWinProbPairGivenMine_eq (σ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) (mine : Fin m) :
    strategyWinProbPairGivenMine σ m hU hist mine =
      (∑ x : Fin m, (σ.move hU hist x).toReal *
        (if hx : x = mine then 0
        else
          let p := SimpleGraph.verticesEquivSigmaConnectedComponent
            (U.induce ({x}ᶜ : Set (Fin m))) ⟨mine, Ne.symm hx⟩
          let _ : Fintype ↥p.1 := Fintype.ofFinite _
          strategyWinProbSecondGivenMine σ (isTree_componentFinGraph hU x p.1)
            (⟨m, U, x⟩ :: hist) (Fintype.equivFin ↥p.1 p.2)),
      (m : ℝ)⁻¹ * ∑ v : Fin m,
        (if hv : v = mine then 1
        else
          let p := SimpleGraph.verticesEquivSigmaConnectedComponent
            (U.induce ({v}ᶜ : Set (Fin m))) ⟨mine, Ne.symm hv⟩
          let _ : Fintype ↥p.1 := Fintype.ofFinite _
          strategyWinProbFirstGivenMine σ (isTree_componentFinGraph hU v p.1)
            (⟨m, U, v⟩ :: hist) (Fintype.equivFin ↥p.1 p.2))) := by
  dsimp only [strategyWinProbPairGivenMine, strategyWinProbFirstGivenMine,
    strategyWinProbSecondGivenMine, Nat.strongRecOn]
  rw [WellFounded.fix_eq]

private theorem expectation_strategyWinProbPairGivenMine_aux (σ : TreeStrategy) :
    ∀ k : ℕ, ∀ [NeZero k] {W : SimpleGraph (Fin k)} (hW : W.IsTree) (hhist : List GameStep),
      (∑ mine : Fin k, (ProbabilityTheory.uniformPMF (Fin k) mine).toReal *
        strategyWinProbFirstGivenMine σ hW hhist mine = strategyWinProbFirst σ hW hhist) ∧
      (∑ mine : Fin k, (ProbabilityTheory.uniformPMF (Fin k) mine).toReal *
        strategyWinProbSecondGivenMine σ hW hhist mine = strategyWinProbSecond σ hW hhist) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro _ W hW hhist
    refine ⟨?_, ?_⟩
    · have hexp : ∑ mine : Fin k, (ProbabilityTheory.uniformPMF (Fin k) mine).toReal *
          strategyWinProbFirstGivenMine σ hW hhist mine =
        ∑ mine : Fin k, (ProbabilityTheory.uniformPMF (Fin k) mine).toReal *
          ∑ x : Fin k, (σ.move hW hhist x).toReal *
            (if hx : x = mine then 0
            else
              let p := SimpleGraph.verticesEquivSigmaConnectedComponent
                (W.induce ({x}ᶜ : Set (Fin k))) ⟨mine, Ne.symm hx⟩
              let _ : Fintype ↥p.1 := Fintype.ofFinite _
              strategyWinProbSecondGivenMine σ (isTree_componentFinGraph hW x p.1)
                (⟨k, W, x⟩ :: hhist) (Fintype.equivFin ↥p.1 p.2)) :=
        Finset.sum_congr rfl fun mine _ ↦ by
          rw [strategyWinProbFirstGivenMine, strategyWinProbPairGivenMine_eq]
      rw [hexp]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, strategyWinProbFirst_eq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp_rw [mul_left_comm ((ProbabilityTheory.uniformPMF (Fin k) _).toReal)
        ((σ.move hW hhist x).toReal), ← Finset.mul_sum]
      congr 1
      rw [uniformPMF_split_component_sum W x 0 (fun C _ z ↦
        strategyWinProbSecondGivenMine σ (isTree_componentFinGraph hW x C)
          (⟨k, W, x⟩ :: hhist) z), mul_zero, zero_add, finTreeBranchAvg_def]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      dsimp only
      congr 1
      exact (@ih (Fintype.card ↥C)
        (by simpa using card_connectedComponent_induce_compl_lt x C)
        (instNeZeroCardSupp C) (componentFinGraph C) (isTree_componentFinGraph hW x C)
        (⟨k, W, x⟩ :: hhist)).2
    · have hexp : ∑ mine : Fin k, (ProbabilityTheory.uniformPMF (Fin k) mine).toReal *
          strategyWinProbSecondGivenMine σ hW hhist mine =
        ∑ mine : Fin k, (ProbabilityTheory.uniformPMF (Fin k) mine).toReal *
          ((k : ℝ)⁻¹ * ∑ v : Fin k,
            (if hv : v = mine then 1
            else
              let p := SimpleGraph.verticesEquivSigmaConnectedComponent
                (W.induce ({v}ᶜ : Set (Fin k))) ⟨mine, Ne.symm hv⟩
              let _ : Fintype ↥p.1 := Fintype.ofFinite _
              strategyWinProbFirstGivenMine σ (isTree_componentFinGraph hW v p.1)
                (⟨k, W, v⟩ :: hhist) (Fintype.equivFin ↥p.1 p.2))) :=
        Finset.sum_congr rfl fun mine _ ↦ by
          rw [strategyWinProbSecondGivenMine, strategyWinProbPairGivenMine_eq]
      rw [hexp]
      simp_rw [← mul_assoc, mul_comm ((ProbabilityTheory.uniformPMF (Fin k) _).toReal)
        ((k : ℝ)⁻¹), mul_assoc, ← Finset.mul_sum]
      rw [strategyWinProbSecond_eq]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [uniformPMF_split_component_sum W v 1 (fun C _ z ↦
        strategyWinProbFirstGivenMine σ (isTree_componentFinGraph hW v C)
          (⟨k, W, v⟩ :: hhist) z), mul_one, finTreeBranchAvg_def]
      congr 1
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      dsimp only
      congr 1
      exact (@ih (Fintype.card ↥C)
        (by simpa using card_connectedComponent_induce_compl_lt v C)
        (instNeZeroCardSupp C) (componentFinGraph C) (isTree_componentFinGraph hW v C)
        (⟨k, W, v⟩ :: hhist)).1

/-- Averaging `strategyWinProbFirstGivenMine` over `ProbabilityTheory.uniformPMF (Fin m)` recovers
`strategyWinProbFirst`. -/
theorem expectation_strategyWinProbFirstGivenMine (σ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) :
    ∑ mine : Fin m, (ProbabilityTheory.uniformPMF (Fin m) mine).toReal *
      strategyWinProbFirstGivenMine σ hU hist mine = strategyWinProbFirst σ hU hist :=
  (expectation_strategyWinProbPairGivenMine_aux σ m hU hist).1

/-- Averaging `strategyWinProbSecondGivenMine` over `ProbabilityTheory.uniformPMF (Fin m)` recovers
`strategyWinProbSecond`. -/
theorem expectation_strategyWinProbSecondGivenMine (σ : TreeStrategy) {m : ℕ} [NeZero m]
    {U : SimpleGraph (Fin m)} (hU : U.IsTree) (hist : List GameStep) :
    ∑ mine : Fin m, (ProbabilityTheory.uniformPMF (Fin m) mine).toReal *
      strategyWinProbSecondGivenMine σ hU hist mine = strategyWinProbSecond σ hU hist :=
  (expectation_strategyWinProbPairGivenMine_aux σ m hU hist).2

end Papers.arxiv_2411_10502
