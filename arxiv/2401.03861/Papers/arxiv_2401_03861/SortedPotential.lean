module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenjiro Takazawa, "Pure Nash Equilibria in
   Weighted Congestion Games with Complementarities and Beyond", arXiv:2401.03861 (v1),
   https://arxiv.org/abs/2401.03861. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03861.LocalExchange

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith

/-!
# Lexicographically Sorted Resource Potentials and Set-Functional Matroid Equilibrium

This module formalizes Definitions 3.8–3.9, strict lexicographic potential descent under
`aggLt`-improving single-element exchanges (`main.tex:999-1129`), and Theorem 2.4
(`\label{THMmonotone}`, `main.tex:550-553`) of Kenjiro Takazawa, *Pure Nash Equilibria in Weighted
Congestion Games with Complementarities and Beyond* (`arXiv:2401.03861v1`), under standard Lean
axioms:

- **Definitions 3.8–3.9 & Descent (`main.tex:999-1129`)**: `resourcePotential`,
  `resourcePotentialLe`, `resourcePotentialEquiv`, `resourcePotentialLt`, `sortedPotential`,
  `potentialLt`, `potentialLe`, and `potentialLt_update_of_aggLt_exchange`.
- **Theorem 2.4 (`\label{THMmonotone}`, `main.tex:550-553`)**:
  `SetFunctionalCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2401.03861v1`):

- `Definition 3.8` (`main.tex:999-1026`): `SetFunctionalComplementarityGame.resourcePotential`,
  `SetFunctionalComplementarityGame.resourcePotentialLe`,
  `SetFunctionalComplementarityGame.resourcePotentialEquiv`,
  `SetFunctionalComplementarityGame.resourcePotentialLt`.
- `Definition 3.9` (`main.tex:1029-1054`): `SetFunctionalComplementarityGame.sortedPotential`,
  `SetFunctionalComplementarityGame.potentialLt`, `SetFunctionalComplementarityGame.potentialLe`.
- `\eqref{EQ5}`–`\eqref{EQ7}` (`main.tex:1070-1129`):
  `SetFunctionalComplementarityGame.potentialLt_update_of_aggLt_exchange`.
- `\label{THMmonotone}` (`main.tex:550-553`):
  `SetFunctionalCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2401_03861

open scoped NNReal

private noncomputable def extendSdiffEquiv {E : Type*} {A B : Set E}
    (φ : ↑(A \ B) ≃ ↑(B \ A)) : A ≃ B := by
  classical
  refine
    { toFun := fun z ↦ if hz : (z : E) ∈ B then ⟨z.1, hz⟩
        else ⟨(φ ⟨z.1, ⟨z.2, hz⟩⟩).1, (φ ⟨z.1, ⟨z.2, hz⟩⟩).2.1⟩
      invFun := fun w ↦ if hw : (w : E) ∈ A then ⟨w.1, hw⟩
        else ⟨(φ.symm ⟨w.1, ⟨w.2, hw⟩⟩).1, (φ.symm ⟨w.1, ⟨w.2, hw⟩⟩).2.1⟩
      left_inv := fun z ↦ by
        by_cases hz : (z : E) ∈ B
        · simp [hz, z.2]
        · simp [hz, (φ ⟨z.1, ⟨z.2, hz⟩⟩).2.2]
      right_inv := fun w ↦ by
        by_cases hw : (w : E) ∈ A
        · simp [hw, w.2]
        · simp [hw, (φ.symm ⟨w.1, ⟨w.2, hw⟩⟩).2.2] }


/-! ### Resource Potentials, Sorted Potential, and Strict Descent -/

/-- Two-dimensional resource potential `φ_e(S) = (c_e(N_e(S)), n_e(S))`. -/
noncomputable def SetFunctionalComplementarityGame.resourcePotential {N E : Type*}
    (G : SetFunctionalComplementarityGame N E) (S : N → Set E) (e : E) : ℝ≥0 × ℕ :=
  (G.resourceCost e (GameTheory.playersUsing S e), GameTheory.congestionLoad S e)

/-- Definitional equality for `SetFunctionalComplementarityGame.resourcePotential`. -/
theorem SetFunctionalComplementarityGame.resourcePotential_def {N E : Type*}
    (G : SetFunctionalComplementarityGame N E) (S : N → Set E) (e : E) :
    G.resourcePotential S e =
      (G.resourceCost e (GameTheory.playersUsing S e), GameTheory.congestionLoad S e) := by rfl

@[simp, grind =]
theorem SetFunctionalComplementarityGame.resourcePotential_fst {N E : Type*}
    (G : SetFunctionalComplementarityGame N E) (S : N → Set E) (e : E) :
    (G.resourcePotential S e).1 = G.resourceCost e (GameTheory.playersUsing S e) := by rfl

@[simp, grind =]
theorem SetFunctionalComplementarityGame.resourcePotential_snd {N E : Type*}
    (G : SetFunctionalComplementarityGame N E) (S : N → Set E) (e : E) :
    (G.resourcePotential S e).2 = GameTheory.congestionLoad S e := by rfl

/-- Lexicographic preorder `≼_lex` on `ℝ≥0 × ℕ` ordered first by `aggLe G.agg` and then by `ℕ`. -/
def SetFunctionalComplementarityGame.resourcePotentialLe {N E : Type*}
    (G : SetFunctionalComplementarityGame N E) (p q : ℝ≥0 × ℕ) : Prop :=
  aggLt G.agg p.1 q.1 ∨ (aggEquiv G.agg p.1 q.1 ∧ p.2 ≤ q.2)

/-- Definitional equality for `SetFunctionalComplementarityGame.resourcePotentialLe`. -/
theorem SetFunctionalComplementarityGame.resourcePotentialLe_def {N E : Type*}
    (G : SetFunctionalComplementarityGame N E) (p q : ℝ≥0 × ℕ) :
    G.resourcePotentialLe p q =
      (aggLt G.agg p.1 q.1 ∨ (aggEquiv G.agg p.1 q.1 ∧ p.2 ≤ q.2)) := by rfl

@[simp, grind =]
theorem SetFunctionalComplementarityGame.resourcePotentialLe_iff {N E : Type*}
    {G : SetFunctionalComplementarityGame N E} {p q : ℝ≥0 × ℕ} :
    G.resourcePotentialLe p q ↔
      aggLt G.agg p.1 q.1 ∨ (aggEquiv G.agg p.1 q.1 ∧ p.2 ≤ q.2) := by rfl

/-- Indifference `∼_lex` on `ℝ≥0 × ℕ` induced by `resourcePotentialLe`. -/
def SetFunctionalComplementarityGame.resourcePotentialEquiv {N E : Type*}
    (G : SetFunctionalComplementarityGame N E) (p q : ℝ≥0 × ℕ) : Prop :=
  G.resourcePotentialLe p q ∧ G.resourcePotentialLe q p

/-- Definitional equality for `SetFunctionalComplementarityGame.resourcePotentialEquiv`. -/
theorem SetFunctionalComplementarityGame.resourcePotentialEquiv_def {N E : Type*}
    (G : SetFunctionalComplementarityGame N E) (p q : ℝ≥0 × ℕ) :
    G.resourcePotentialEquiv p q = (G.resourcePotentialLe p q ∧ G.resourcePotentialLe q p) := by
  rfl

@[simp, grind =]
theorem SetFunctionalComplementarityGame.resourcePotentialEquiv_iff {N E : Type*}
    {G : SetFunctionalComplementarityGame N E} {p q : ℝ≥0 × ℕ} :
    G.resourcePotentialEquiv p q ↔ G.resourcePotentialLe p q ∧ G.resourcePotentialLe q p := by rfl

/-- Strict order `≺_lex` on `ℝ≥0 × ℕ` induced by `resourcePotentialLe`. -/
def SetFunctionalComplementarityGame.resourcePotentialLt {N E : Type*}
    (G : SetFunctionalComplementarityGame N E) (p q : ℝ≥0 × ℕ) : Prop :=
  G.resourcePotentialLe p q ∧ ¬ G.resourcePotentialLe q p

/-- Definitional equality for `SetFunctionalComplementarityGame.resourcePotentialLt`. -/
theorem SetFunctionalComplementarityGame.resourcePotentialLt_def {N E : Type*}
    (G : SetFunctionalComplementarityGame N E) (p q : ℝ≥0 × ℕ) :
    G.resourcePotentialLt p q =
      (G.resourcePotentialLe p q ∧ ¬ G.resourcePotentialLe q p) := by rfl

@[simp, grind =]
theorem SetFunctionalComplementarityGame.resourcePotentialLt_iff {N E : Type*}
    {G : SetFunctionalComplementarityGame N E} {p q : ℝ≥0 × ℕ} :
    G.resourcePotentialLt p q ↔ G.resourcePotentialLe p q ∧ ¬ G.resourcePotentialLe q p := by rfl

/-- Reflexivity of `resourcePotentialLe`. -/
theorem SetFunctionalComplementarityGame.resourcePotentialLe_refl {N E : Type*}
    (G : SetFunctionalComplementarityGame N E) (p : ℝ≥0 × ℕ) : G.resourcePotentialLe p p :=
  Or.inr ⟨aggEquiv_refl G.agg p.1, le_rfl⟩

/-- Transitivity of `resourcePotentialLe`. -/
theorem SetFunctionalComplementarityGame.resourcePotentialLe_trans {N E : Type*}
    {G : SetFunctionalComplementarityGame N E} {p q r : ℝ≥0 × ℕ}
    (hpq : G.resourcePotentialLe p q) (hqr : G.resourcePotentialLe q r) :
    G.resourcePotentialLe p r := by
  rcases hpq with hlt₁ | ⟨heq₁, hle₁⟩ <;> rcases hqr with hlt₂ | ⟨heq₂, hle₂⟩
  · exact Or.inl (aggLt_trans hlt₁ hlt₂)
  · exact Or.inl (aggLt_of_aggLt_of_aggEquiv hlt₁ heq₂)
  · exact Or.inl (aggLt_of_aggEquiv_of_aggLt heq₁ hlt₂)
  · exact Or.inr ⟨aggEquiv_trans heq₁ heq₂, hle₁.trans hle₂⟩

/-- Totality of `resourcePotentialLe` under `IsWeaklyMonotone G.agg`. -/
theorem SetFunctionalComplementarityGame.resourcePotentialLe_total {N E : Type*}
    {G : SetFunctionalComplementarityGame N E} (hwm : IsWeaklyMonotone G.agg) (p q : ℝ≥0 × ℕ) :
    G.resourcePotentialLe p q ∨ G.resourcePotentialLe q p := by
  rw [resourcePotentialLe_iff, resourcePotentialLe_iff]
  by_cases hpq : aggLe G.agg p.1 q.1
  · by_cases hqp : aggLe G.agg q.1 p.1
    · exact (le_total p.2 q.2).imp
        (fun h ↦ Or.inr ⟨aggEquiv_iff.mpr ⟨hpq, hqp⟩, h⟩)
        fun h ↦ Or.inr ⟨aggEquiv_iff.mpr ⟨hqp, hpq⟩, h⟩
    · exact Or.inl (Or.inl (aggLt_iff.mpr ⟨hpq, hqp⟩))
  · exact Or.inr (Or.inl ((aggLt_iff_not_aggLe hwm).mpr hpq))

/-- Reflexivity of `resourcePotentialEquiv`. -/
theorem SetFunctionalComplementarityGame.resourcePotentialEquiv_refl {N E : Type*}
    (G : SetFunctionalComplementarityGame N E) (p : ℝ≥0 × ℕ) : G.resourcePotentialEquiv p p :=
  ⟨G.resourcePotentialLe_refl p, G.resourcePotentialLe_refl p⟩

/-- Symmetry of `resourcePotentialEquiv`. -/
theorem SetFunctionalComplementarityGame.resourcePotentialEquiv_symm {N E : Type*}
    {G : SetFunctionalComplementarityGame N E} {p q : ℝ≥0 × ℕ}
    (h : G.resourcePotentialEquiv p q) : G.resourcePotentialEquiv q p := ⟨h.2, h.1⟩

/-- Transitivity of `resourcePotentialEquiv`. -/
theorem SetFunctionalComplementarityGame.resourcePotentialEquiv_trans {N E : Type*}
    {G : SetFunctionalComplementarityGame N E} {p q r : ℝ≥0 × ℕ}
    (hpq : G.resourcePotentialEquiv p q) (hqr : G.resourcePotentialEquiv q r) :
    G.resourcePotentialEquiv p r :=
  ⟨G.resourcePotentialLe_trans hpq.1 hqr.1, G.resourcePotentialLe_trans hqr.2 hpq.2⟩

/-- Componentwise characterization of `resourcePotentialLt`. -/
theorem SetFunctionalComplementarityGame.resourcePotentialLt_iff_aggLt_or {N E : Type*}
    {G : SetFunctionalComplementarityGame N E} {p q : ℝ≥0 × ℕ} :
    G.resourcePotentialLt p q ↔
      aggLt G.agg p.1 q.1 ∨ (aggEquiv G.agg p.1 q.1 ∧ p.2 < q.2) := by
  rw [resourcePotentialLt_iff, resourcePotentialLe_iff, resourcePotentialLe_iff]
  constructor
  · rintro ⟨hlt | ⟨heq, hle⟩, hnot⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, lt_of_le_of_ne hle fun hEq ↦ hnot (Or.inr ⟨aggEquiv_symm heq, hEq.ge⟩)⟩
  · rintro (hlt | ⟨heq, hlt₂⟩)
    · exact ⟨Or.inl hlt, fun h ↦ h.elim (fun h' ↦ aggLt_irrefl G.agg p.1 (aggLt_trans hlt h'))
        fun h' ↦ (aggLt_iff.mp hlt).2 (aggEquiv_iff.mp h'.1).1⟩
    · exact ⟨Or.inr ⟨heq, hlt₂.le⟩, fun h ↦ h.elim
        (fun h' ↦ (aggLt_iff.mp h').2 (aggEquiv_iff.mp heq).1)
        fun h' ↦ not_le_of_gt hlt₂ h'.2⟩

/-- Irreflexivity of `resourcePotentialLt`. -/
theorem SetFunctionalComplementarityGame.resourcePotentialLt_irrefl {N E : Type*}
    (G : SetFunctionalComplementarityGame N E) (p : ℝ≥0 × ℕ) : ¬ G.resourcePotentialLt p p :=
  fun h ↦ h.2 h.1

/-- Transitivity of `resourcePotentialLt`. -/
theorem SetFunctionalComplementarityGame.resourcePotentialLt_trans {N E : Type*}
    {G : SetFunctionalComplementarityGame N E} {p q r : ℝ≥0 × ℕ}
    (hpq : G.resourcePotentialLt p q) (hqr : G.resourcePotentialLt q r) :
    G.resourcePotentialLt p r :=
  ⟨G.resourcePotentialLe_trans hpq.1 hqr.1,
    fun hrp ↦ hqr.2 (G.resourcePotentialLe_trans hrp hpq.1)⟩

/-- Under `IsWeaklyMonotone G.agg`, `resourcePotentialLt p q` iff `¬ resourcePotentialLe q p`. -/
theorem SetFunctionalComplementarityGame.resourcePotentialLt_iff_not_le {N E : Type*}
    {G : SetFunctionalComplementarityGame N E} (hwm : IsWeaklyMonotone G.agg) {p q : ℝ≥0 × ℕ} :
    G.resourcePotentialLt p q ↔ ¬ G.resourcePotentialLe q p :=
  ⟨fun h ↦ h.2, fun hnot ↦ ⟨(G.resourcePotentialLe_total hwm p q).resolve_right hnot, hnot⟩⟩

private noncomputable def sortedIndexList {N E : Type*} [Finite E]
    (G : SetFunctionalComplementarityGame N E) (S : N → Set E) : List (Fin (Nat.card E)) := by
  classical
  let e₀ : Fin (Nat.card E) ≃ E := (Finite.equivFinOfCardEq (rfl : Nat.card E = Nat.card E)).symm
  exact (List.finRange (Nat.card E)).insertionSort fun a b ↦
    G.resourcePotentialLe (G.resourcePotential S (e₀ b)) (G.resourcePotential S (e₀ a))

private lemma sortedIndexList_perm {N E : Type*} [Finite E]
    (G : SetFunctionalComplementarityGame N E) (S : N → Set E) :
    (sortedIndexList G S).Perm (List.finRange (Nat.card E)) := by
  classical exact List.perm_insertionSort _ _

private lemma sortedIndexList_length {N E : Type*} [Finite E]
    (G : SetFunctionalComplementarityGame N E) (S : N → Set E) :
    (sortedIndexList G S).length = Nat.card E :=
  (sortedIndexList_perm G S).length_eq.trans List.length_finRange

/-- Sorted potential sequence `Φ(S) : Fin (Nat.card E) → ℝ≥0 × ℕ` listing all resource potentials
`(φ_e(S))_{e ∈ E}` in nonincreasing `resourcePotentialLe` order. -/
noncomputable def SetFunctionalComplementarityGame.sortedPotential {N E : Type*} [Finite E]
    (G : SetFunctionalComplementarityGame N E) (S : N → Set E) (j : Fin (Nat.card E)) :
    ℝ≥0 × ℕ :=
  let e₀ : Fin (Nat.card E) ≃ E := (Finite.equivFinOfCardEq (rfl : Nat.card E = Nat.card E)).symm
  G.resourcePotential S
    (e₀ ((sortedIndexList G S)[j.1]'(j.2.trans_eq (sortedIndexList_length G S).symm)))

/-- `G.sortedPotential S` is a permutation of `(G.resourcePotential S e)_{e : E}`. -/
theorem SetFunctionalComplementarityGame.exists_equiv_sortedPotential {N E : Type*} [Finite E]
    (G : SetFunctionalComplementarityGame N E) (S : N → Set E) :
    ∃ σ : Fin (Nat.card E) ≃ E, ∀ j, G.sortedPotential S j = G.resourcePotential S (σ j) := by
  let e₀ : Fin (Nat.card E) ≃ E := (Finite.equivFinOfCardEq (rfl : Nat.card E = Nat.card E)).symm
  have hnodup : (sortedIndexList G S).Nodup :=
    (sortedIndexList_perm G S).nodup_iff.mpr (List.nodup_finRange _)
  let idx : Fin (Nat.card E) → Fin (Nat.card E) :=
    fun j ↦ (sortedIndexList G S)[j.1]'(j.2.trans_eq (sortedIndexList_length G S).symm)
  have hinj : Function.Injective idx := fun _ _ hEq ↦ Fin.ext (hnodup.getElem_inj_iff.mp hEq)
  let τ : Fin (Nat.card E) ≃ Fin (Nat.card E) :=
    Equiv.ofBijective idx ((Fintype.bijective_iff_injective_and_card idx).mpr ⟨hinj, rfl⟩)
  exact ⟨τ.trans e₀,
    fun j ↦ by simp [SetFunctionalComplementarityGame.sortedPotential, τ, idx, e₀]⟩

/-- Under `IsWeaklyMonotone G.agg`, `G.sortedPotential S` is antitone in `resourcePotentialLe`. -/
theorem SetFunctionalComplementarityGame.sortedPotential_antitone {N E : Type*} [Finite E]
    {G : SetFunctionalComplementarityGame N E} (hwm : IsWeaklyMonotone G.agg)
    (S : N → Set E) {j₁ j₂ : Fin (Nat.card E)} (hj : j₁ ≤ j₂) :
    G.resourcePotentialLe (G.sortedPotential S j₂) (G.sortedPotential S j₁) := by
  classical
  rcases eq_or_lt_of_le hj with rfl | hlt
  · exact G.resourcePotentialLe_refl _
  · let e₀ : Fin (Nat.card E) ≃ E :=
      (Finite.equivFinOfCardEq (rfl : Nat.card E = Nat.card E)).symm
    let r : Fin (Nat.card E) → Fin (Nat.card E) → Prop := fun a b ↦
      G.resourcePotentialLe (G.resourcePotential S (e₀ b)) (G.resourcePotential S (e₀ a))
    have _ : Std.Total r := ⟨fun a b ↦ G.resourcePotentialLe_total hwm _ _⟩
    have _ : IsTrans (Fin (Nat.card E)) r :=
      ⟨fun _ _ _ hab hbc ↦ G.resourcePotentialLe_trans hbc hab⟩
    have hpw : List.Pairwise r (sortedIndexList G S) := List.pairwise_insertionSort r _
    exact List.pairwise_iff_getElem.mp hpw j₁.1 j₂.1
      (j₁.2.trans_eq (sortedIndexList_length G S).symm)
      (j₂.2.trans_eq (sortedIndexList_length G S).symm) hlt

/-- Strict lexicographic order `Φ(S₁) ≺_lex Φ(S₂)` on sorted resource-potential sequences. -/
def SetFunctionalComplementarityGame.potentialLt {N E : Type*} [Finite E]
    (G : SetFunctionalComplementarityGame N E) (S₁ S₂ : N → Set E) : Prop :=
  ∃ k : Fin (Nat.card E),
    (∀ j : Fin (Nat.card E), j < k →
      G.resourcePotentialEquiv (G.sortedPotential S₁ j) (G.sortedPotential S₂ j)) ∧
    G.resourcePotentialLt (G.sortedPotential S₁ k) (G.sortedPotential S₂ k)

/-- Definitional equality for `SetFunctionalComplementarityGame.potentialLt`. -/
theorem SetFunctionalComplementarityGame.potentialLt_def {N E : Type*} [Finite E]
    (G : SetFunctionalComplementarityGame N E) (S₁ S₂ : N → Set E) :
    G.potentialLt S₁ S₂ = ∃ k : Fin (Nat.card E),
      (∀ j : Fin (Nat.card E), j < k →
        G.resourcePotentialEquiv (G.sortedPotential S₁ j) (G.sortedPotential S₂ j)) ∧
      G.resourcePotentialLt (G.sortedPotential S₁ k) (G.sortedPotential S₂ k) := by rfl

@[simp, grind =]
theorem SetFunctionalComplementarityGame.potentialLt_iff {N E : Type*} [Finite E]
    {G : SetFunctionalComplementarityGame N E} {S₁ S₂ : N → Set E} :
    G.potentialLt S₁ S₂ ↔ ∃ k : Fin (Nat.card E),
      (∀ j : Fin (Nat.card E), j < k →
        G.resourcePotentialEquiv (G.sortedPotential S₁ j) (G.sortedPotential S₂ j)) ∧
      G.resourcePotentialLt (G.sortedPotential S₁ k) (G.sortedPotential S₂ k) := by rfl

/-- Nonstrict lexicographic preorder `Φ(S₁) ≼_lex Φ(S₂)` on sorted potential vectors. -/
def SetFunctionalComplementarityGame.potentialLe {N E : Type*} [Finite E]
    (G : SetFunctionalComplementarityGame N E) (S₁ S₂ : N → Set E) : Prop :=
  G.potentialLt S₁ S₂ ∨
    ∀ j : Fin (Nat.card E),
      G.resourcePotentialEquiv (G.sortedPotential S₁ j) (G.sortedPotential S₂ j)

/-- Definitional equality for `SetFunctionalComplementarityGame.potentialLe`. -/
theorem SetFunctionalComplementarityGame.potentialLe_def {N E : Type*} [Finite E]
    (G : SetFunctionalComplementarityGame N E) (S₁ S₂ : N → Set E) :
    G.potentialLe S₁ S₂ = (G.potentialLt S₁ S₂ ∨ ∀ j : Fin (Nat.card E),
      G.resourcePotentialEquiv (G.sortedPotential S₁ j) (G.sortedPotential S₂ j)) := by rfl

@[simp, grind =]
theorem SetFunctionalComplementarityGame.potentialLe_iff {N E : Type*} [Finite E]
    {G : SetFunctionalComplementarityGame N E} {S₁ S₂ : N → Set E} :
    G.potentialLe S₁ S₂ ↔ G.potentialLt S₁ S₂ ∨ ∀ j : Fin (Nat.card E),
      G.resourcePotentialEquiv (G.sortedPotential S₁ j) (G.sortedPotential S₂ j) := by rfl

/-- Irreflexivity of `potentialLt`. -/
theorem SetFunctionalComplementarityGame.potentialLt_irrefl {N E : Type*} [Finite E]
    (G : SetFunctionalComplementarityGame N E) (S : N → Set E) : ¬ G.potentialLt S S := by
  rintro ⟨k, -, hlt⟩; exact G.resourcePotentialLt_irrefl _ hlt

/-- Transitivity of `potentialLt`. -/
theorem SetFunctionalComplementarityGame.potentialLt_trans {N E : Type*} [Finite E]
    {G : SetFunctionalComplementarityGame N E} {S₁ S₂ S₃ : N → Set E}
    (h₁₂ : G.potentialLt S₁ S₂) (h₂₃ : G.potentialLt S₂ S₃) : G.potentialLt S₁ S₃ := by
  obtain ⟨k₁, heq₁, hlt₁⟩ := h₁₂
  obtain ⟨k₂, heq₂, hlt₂⟩ := h₂₃
  rcases lt_trichotomy k₁ k₂ with hk | rfl | hk
  · refine ⟨k₁, fun j hj ↦ G.resourcePotentialEquiv_trans (heq₁ j hj) (heq₂ j (hj.trans hk)), ?_⟩
    exact ⟨G.resourcePotentialLe_trans hlt₁.1 (heq₂ k₁ hk).1,
      fun hle ↦ hlt₁.2 (G.resourcePotentialLe_trans (heq₂ k₁ hk).1 hle)⟩
  · exact ⟨k₁, fun j hj ↦ G.resourcePotentialEquiv_trans (heq₁ j hj) (heq₂ j hj),
      G.resourcePotentialLt_trans hlt₁ hlt₂⟩
  · refine ⟨k₂, fun j hj ↦ G.resourcePotentialEquiv_trans (heq₁ j (hj.trans hk)) (heq₂ j hj), ?_⟩
    exact ⟨G.resourcePotentialLe_trans (heq₁ k₂ hk).1 hlt₂.1,
      fun hle ↦ hlt₂.2 (G.resourcePotentialLe_trans hle (heq₁ k₂ hk).1)⟩

private lemma downward_closed_iff_lt_card {m : ℕ} {P : Fin m → Prop} [DecidablePred P]
    (hdown : ∀ ⦃i j : Fin m⦄, i ≤ j → P j → P i) (j : Fin m) :
    P j ↔ j.1 < (Finset.univ.filter P).card := by
  constructor
  · intro hPj
    have hle := Finset.card_le_card (s := Finset.Iic j) (t := Finset.univ.filter P) fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdown (Finset.mem_Iic.mp hi) hPj⟩
    rw [Fin.card_Iic] at hle; omega
  · intro hlt; by_contra hnot
    have hle := Finset.card_le_card (s := Finset.univ.filter P) (t := Finset.Iio j) fun i hi ↦
      Finset.mem_Iio.mpr (lt_of_not_ge fun hji ↦ hnot (hdown hji (Finset.mem_filter.mp hi).2))
    rw [Fin.card_Iio] at hle; omega

/-- Strict sorted-potential descent: exchanging `eStar ∈ S i` for `fStar ∉ S i` when
`c_{fStar}(N_{fStar}(S')) ≺_g c_{eStar}(N_{eStar}(S))` strictly decreases `G.potentialLt S' S`. -/
theorem SetFunctionalComplementarityGame.potentialLt_update_of_aggLt_exchange
    {N E : Type*} [Finite N] [Finite E] [DecidableEq N]
    (G : SetFunctionalComplementarityGame N E)
    (hwm : IsWeaklyMonotone G.agg)
    (hmono : ∀ e, IsMonotoneWrt G.agg (G.resourceCost e))
    {S : N → Set E} {i : N} {eStar fStar : E}
    (heStar : eStar ∈ S i) (hfStar : fStar ∉ S i)
    (hagg : aggLt G.agg
      (G.resourceCost fStar
        (GameTheory.playersUsing (Function.update S i (insert fStar (S i \ {eStar}))) fStar))
      (G.resourceCost eStar (GameTheory.playersUsing S eStar))) :
    G.potentialLt (Function.update S i (insert fStar (S i \ {eStar}))) S := by
  classical
  cases nonempty_fintype E
  let T : Set E := insert fStar (S i \ {eStar})
  let S' : N → Set E := Function.update S i T
  have hf_ne_e : fStar ≠ eStar := fun h ↦ hfStar (h ▸ heStar)
  let pStar : ℝ≥0 × ℕ := G.resourcePotential S eStar
  have heq5 : ∀ e : E, e ≠ eStar → e ≠ fStar →
      G.resourcePotential S' e = G.resourcePotential S e := fun e hee hef ↦ by
    have hpu := GameTheory.playersUsing_update_ne (S := S) (i := i) (B := T) (e := e)
      (by simp [T, hef, hee])
    rw [SetFunctionalComplementarityGame.resourcePotential_def,
      SetFunctionalComplementarityGame.resourcePotential_def,
      GameTheory.congestionLoad_def, GameTheory.congestionLoad_def, hpu]
  have heq6 : G.resourcePotentialLt (G.resourcePotential S' fStar) pStar :=
    G.resourcePotentialLt_iff_aggLt_or.mpr (Or.inl hagg)
  have heq7 : G.resourcePotentialLt (G.resourcePotential S' eStar) pStar := by
    have he_not_T : eStar ∉ T := by simp [T, hf_ne_e.symm]
    have hadd : GameTheory.congestionLoad S' eStar + 1 = GameTheory.congestionLoad S eStar :=
      GameTheory.congestionLoad_update_of_mem_of_notMem heStar he_not_T
    have hle1 : aggLe G.agg (G.resourcePotential S' eStar).1 pStar.1 := by
      rw [SetFunctionalComplementarityGame.resourcePotential_fst,
        GameTheory.playersUsing_update_of_notMem he_not_T]
      exact (hmono eStar).aggLe Set.sdiff_subset
    rw [G.resourcePotentialLt_iff_aggLt_or]
    by_cases hrev : aggLe G.agg pStar.1 (G.resourcePotential S' eStar).1
    · exact Or.inr ⟨aggEquiv_iff.mpr ⟨hle1, hrev⟩, by simp [pStar]; omega⟩
    · exact Or.inl (aggLt_iff.mpr ⟨hle1, hrev⟩)
  have hf_S_lt : G.resourcePotentialLt (G.resourcePotential S fStar) pStar := by
    have hadd : GameTheory.congestionLoad S' fStar = GameTheory.congestionLoad S fStar + 1 :=
      GameTheory.congestionLoad_update_of_notMem_of_mem hfStar (Set.mem_insert _ _)
    have hle1 : aggLe G.agg (G.resourcePotential S fStar).1 (G.resourcePotential S' fStar).1 := by
      rw [SetFunctionalComplementarityGame.resourcePotential_fst,
        SetFunctionalComplementarityGame.resourcePotential_fst,
        GameTheory.playersUsing_update_of_mem (Set.mem_insert _ _)]
      exact (hmono fStar).aggLe (Set.subset_insert _ _)
    refine G.resourcePotentialLt_trans (G.resourcePotentialLt_iff_aggLt_or.mpr ?_) heq6
    by_cases hrev : aggLe G.agg (G.resourcePotential S' fStar).1 (G.resourcePotential S fStar).1
    · exact Or.inr ⟨aggEquiv_iff.mpr ⟨hle1, hrev⟩, by simp; omega⟩
    · exact Or.inl (aggLt_iff.mpr ⟨hle1, hrev⟩)
  obtain ⟨σ₁, hσ₁⟩ := G.exists_equiv_sortedPotential S'
  obtain ⟨σ₂, hσ₂⟩ := G.exists_equiv_sortedPotential S
  let m : ℕ := Nat.card E
  let cntS' : (ℝ≥0 × ℕ) → ℕ := fun q ↦
    (Finset.univ.filter fun j : Fin m ↦ G.resourcePotentialLe q (G.sortedPotential S' j)).card
  let cntS : (ℝ≥0 × ℕ) → ℕ := fun q ↦
    (Finset.univ.filter fun j : Fin m ↦ G.resourcePotentialLe q (G.sortedPotential S j)).card
  have hcnt_S' : ∀ q, cntS' q =
      (Finset.univ.filter fun e : E ↦ G.resourcePotentialLe q (G.resourcePotential S' e)).card :=
    fun q ↦ Finset.card_bij (fun j _ ↦ σ₁ j)
      (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [hσ₁ j] using (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ hEq ↦ σ₁.injective hEq) fun e he ↦
      ⟨σ₁.symm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [hσ₁ (σ₁.symm e)] using (Finset.mem_filter.mp he).2⟩, σ₁.apply_symm_apply e⟩
  have hcnt_S : ∀ q, cntS q =
      (Finset.univ.filter fun e : E ↦ G.resourcePotentialLe q (G.resourcePotential S e)).card :=
    fun q ↦ Finset.card_bij (fun j _ ↦ σ₂ j)
      (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [hσ₂ j] using (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ hEq ↦ σ₂.injective hEq) fun e he ↦
      ⟨σ₂.symm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [hσ₂ (σ₂.symm e)] using (Finset.mem_filter.mp he).2⟩, σ₂.apply_symm_apply e⟩
  have hiff_S' : ∀ q (j : Fin m),
      G.resourcePotentialLe q (G.sortedPotential S' j) ↔ j.1 < cntS' q := fun q j ↦
    downward_closed_iff_lt_card (fun _ _ hij hle ↦
      G.resourcePotentialLe_trans hle (G.sortedPotential_antitone hwm S' hij)) j
  have hiff_S : ∀ q (j : Fin m),
      G.resourcePotentialLe q (G.sortedPotential S j) ↔ j.1 < cntS q := fun q j ↦
    downward_closed_iff_lt_card (fun _ _ hij hle ↦
      G.resourcePotentialLe_trans hle (G.sortedPotential_antitone hwm S hij)) j
  have hcnt_pStar : cntS pStar = cntS' pStar + 1 := by
    rw [hcnt_S pStar, hcnt_S' pStar]
    have hset :
        (Finset.univ.filter fun e : E ↦ G.resourcePotentialLe pStar (G.resourcePotential S e)) =
          insert eStar (Finset.univ.filter
            fun e : E ↦ G.resourcePotentialLe pStar (G.resourcePotential S' e)) := by
      ext e; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hee : e = eStar
      · subst hee; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ G.resourcePotentialLe_refl pStar⟩
      · by_cases hef : e = fStar
        · subst hef; exact ⟨fun h ↦ (hf_S_lt.2 h).elim,
            fun h ↦ h.elim (fun hEq ↦ (hee hEq).elim) fun h' ↦ (heq6.2 h').elim⟩
        · rw [heq5 e hee hef]; exact ⟨Or.inr, fun h ↦ h.elim (fun hEq ↦ (hee hEq).elim) id⟩
    have hnot_mem : eStar ∉ Finset.univ.filter
        (fun e : E ↦ G.resourcePotentialLe pStar (G.resourcePotential S' e)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact heq7.2
    rw [hset, Finset.card_insert_of_notMem hnot_mem]
  have hcnt_gt : ∀ q, G.resourcePotentialLt pStar q → cntS' q = cntS q := fun q hlt_q ↦ by
    rw [hcnt_S' q, hcnt_S q]; congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hee : e = eStar
    · subst hee
      exact ⟨fun h ↦ ((G.resourcePotentialLt_trans heq7 hlt_q).2 h).elim,
        fun h ↦ (hlt_q.2 h).elim⟩
    · by_cases hef : e = fStar
      · subst hef
        exact ⟨fun h ↦ ((G.resourcePotentialLt_trans heq6 hlt_q).2 h).elim,
          fun h ↦ ((G.resourcePotentialLt_trans hf_S_lt hlt_q).2 h).elim⟩
      · rw [heq5 e hee hef]
  have hk_lt : cntS' pStar < m := by
    have hle : cntS pStar ≤ m := by
      simpa [cntS, Fintype.card_fin] using Finset.card_le_univ
        (Finset.univ.filter fun j : Fin m ↦ G.resourcePotentialLe pStar (G.sortedPotential S j))
    omega
  let k : Fin m := ⟨cntS' pStar, hk_lt⟩
  refine ⟨k, fun j hjk ↦ ?_, ?_⟩
  · have hjk_val : j.1 < cntS' pStar := hjk
    have hp_S' : G.resourcePotentialLe pStar (G.sortedPotential S' j) :=
      (hiff_S' pStar j).mpr hjk_val
    have hp_S : G.resourcePotentialLe pStar (G.sortedPotential S j) :=
      (hiff_S pStar j).mpr (by omega)
    refine ⟨?_, ?_⟩
    · by_contra hnot1
      have hlt_vu := (G.resourcePotentialLt_iff_not_le hwm).mpr hnot1
      let q := G.sortedPotential S' j
      have hgt : G.resourcePotentialLt pStar q :=
        ⟨G.resourcePotentialLe_trans hp_S hlt_vu.1,
          fun hle ↦ hlt_vu.2 (G.resourcePotentialLe_trans hle hp_S)⟩
      exact hnot1 ((hiff_S q j).mpr
        (hcnt_gt q hgt ▸ (hiff_S' q j).mp (G.resourcePotentialLe_refl q)))
    · by_contra hnot2
      have hlt_uv := (G.resourcePotentialLt_iff_not_le hwm).mpr hnot2
      let q := G.sortedPotential S j
      have hgt : G.resourcePotentialLt pStar q :=
        ⟨G.resourcePotentialLe_trans hp_S' hlt_uv.1,
          fun hle ↦ hlt_uv.2 (G.resourcePotentialLe_trans hle hp_S')⟩
      exact hnot2 ((hiff_S' q j).mpr
        ((hcnt_gt q hgt).symm ▸ (hiff_S q j).mp (G.resourcePotentialLe_refl q)))
  · have hnot_S' : ¬ G.resourcePotentialLe pStar (G.sortedPotential S' k) := by
      rw [hiff_S' pStar k]; exact lt_irrefl _
    have hp_S : G.resourcePotentialLe pStar (G.sortedPotential S k) := by
      rw [hiff_S pStar k]; change cntS' pStar < cntS pStar; omega
    exact (G.resourcePotentialLt_iff_not_le hwm).mpr
      fun hle ↦ hnot_S' (G.resourcePotentialLe_trans hp_S hle)

/-! ### Set-Functional Matroid Congestion Equilibrium -/

/-- Every finite matroid congestion game with set-functional costs possesses a pure Nash
equilibrium. -/
theorem SetFunctionalCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily
    {N E : Type*} [Finite N] [Finite E] [DecidableEq N]
    (G : SetFunctionalCongestionGame N E)
    (hmat : GameTheory.IsMatroidStrategyFamily G.strategies) :
    ∃ S, G.IsPureNashEquilibrium S := by
  classical
  cases nonempty_fintype N; cases nonempty_fintype E
  let pairOf : (N → Set E) → E → ℝ≥0 ×ₗ ℕ := fun S e ↦
    toLex (G.resourceCost e (GameTheory.playersUsing S e), GameTheory.congestionLoad S e)
  let W : Finset (ℝ≥0 ×ₗ ℕ) :=
    (Finset.univ : Finset (E × Set N)).image fun p ↦ toLex (G.resourceCost p.1 p.2, p.2.ncard)
  have hmem_W : ∀ (S : N → Set E) (e : E), pairOf S e ∈ W := fun S e ↦
    Finset.mem_image.mpr ⟨(e, GameTheory.playersUsing S e), Finset.mem_univ _,
      by simp [pairOf, GameTheory.congestionLoad_def]⟩
  let rk : ℝ≥0 ×ₗ ℕ → ℕ := fun q ↦ (W.filter (· < q)).card
  have hrk_lt : ∀ {q₁ q₂ : ℝ≥0 ×ₗ ℕ}, q₁ ∈ W → q₁ < q₂ → 3 ^ rk q₁ + 3 ^ rk q₁ < 3 ^ rk q₂ := by
    intro q₁ q₂ hq₁ hlt
    have hssub : W.filter (· < q₁) ⊂ W.filter (· < q₂) := by
      rw [Finset.ssubset_iff_of_subset fun z hz ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans hlt⟩]
      exact ⟨q₁, Finset.mem_filter.mpr ⟨hq₁, hlt⟩, by simp⟩
    have hpow : 3 ^ (rk q₁ + 1) ≤ 3 ^ rk q₂ :=
      Nat.pow_le_pow_right (by decide) (Finset.card_lt_card hssub)
    have hpos : 0 < 3 ^ rk q₁ := Nat.pos_of_ne_zero (by positivity)
    rw [show 3 ^ (rk q₁ + 1) = 3 * 3 ^ rk q₁ by ring] at hpow
    omega
  let Ψ : (N → Set E) → ℕ := fun S ↦ ∑ e : E, 3 ^ rk (pairOf S e)
  let Ω : Finset (N → Set E) := (Set.toFinite (Set.pi Set.univ G.strategies)).toFinset
  obtain ⟨S, hS_mem, hS_min⟩ := Ω.exists_min_image Ψ
    ⟨fun i ↦ (G.strategies_nonempty i).some,
      (Set.Finite.mem_toFinset _).mpr fun i _ ↦ (G.strategies_nonempty i).some_mem⟩
  have hfeas : ∀ i, S i ∈ G.strategies i :=
    fun i ↦ (Set.Finite.mem_toFinset _).mp hS_mem i (Set.mem_univ i)
  refine ⟨S, ?_⟩
  by_contra hnot
  rw [SetFunctionalCongestionGame.isPureNashEquilibrium_iff] at hnot
  push Not at hnot
  obtain ⟨i, B, hB, hlt_cost⟩ := hnot hfeas
  obtain ⟨M, hM⟩ := GameTheory.isMatroidStrategyFamily_iff.mp hmat
  have hSi_base : (M i).IsBase (S i) := by have h := hfeas i; rwa [hM i] at h
  have hB_base : (M i).IsBase B := by rwa [hM i] at hB
  obtain ⟨φ, hφ⟩ := hSi_base.exists_exchange_equiv hB_base (Set.toFinite _)
  have hex_x : ∃ x : ↑(S i \ B),
      G.resourceCost (φ x : E) (GameTheory.playersUsing (Function.update S i B) (φ x : E)) <
        G.resourceCost (x : E) (GameTheory.playersUsing S (x : E)) := by
    by_contra! hle_all
    let ψ : ↑(S i) ≃ ↑B := extendSdiffEquiv φ
    have hpw : ∀ z : ↑(S i),
        (G.resourceCost (z : E) (GameTheory.playersUsing S (z : E)) : ℝ) ≤
          (G.resourceCost (ψ z : E)
            (GameTheory.playersUsing (Function.update S i B) (ψ z : E)) : ℝ) := by
      intro z; dsimp [ψ, extendSdiffEquiv]; split_ifs with hzB
      · rw [GameTheory.playersUsing_update_ne ⟨fun _ ↦ z.2, fun _ ↦ hzB⟩]
      · exact NNReal.coe_le_coe.mpr (hle_all ⟨z.1, ⟨z.2, hzB⟩⟩)
    have hsum_le : G.cost i S ≤ G.cost i (Function.update S i B) := by
      rw [SetFunctionalCongestionGame.cost_def, SetFunctionalCongestionGame.cost_def,
        Function.update_self, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite (S i)),
        finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite B),
        ← Finset.sum_coe_sort (Set.toFinite (S i)).toFinset,
        ← Finset.sum_coe_sort (Set.toFinite B).toFinset]
      let eSi : ↑(S i) ≃ (Set.toFinite (S i)).toFinset :=
        ⟨fun x ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mpr x.2⟩,
          fun y ↦ ⟨y.1, (Set.Finite.mem_toFinset _).mp y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      let eB : ↑B ≃ (Set.toFinite B).toFinset :=
        ⟨fun x ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mpr x.2⟩,
          fun y ↦ ⟨y.1, (Set.Finite.mem_toFinset _).mp y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Equiv.sum_comp eSi, ← Equiv.sum_comp (ψ.trans eB)]
      exact Finset.sum_le_sum fun z _ ↦ hpw z
    exact not_le_of_gt hlt_cost hsum_le
  obtain ⟨x, hx_lt⟩ := hex_x
  let eStar : E := x.1
  let fStar : E := (φ x).1
  let T : Set E := insert fStar (S i \ {eStar})
  let S' : N → Set E := Function.update S i T
  have hT_strat : T ∈ G.strategies i := by rw [hM i]; exact hφ x
  have hS'_mem : S' ∈ Ω := (Set.Finite.mem_toFinset _).mpr fun j _ ↦ by
    by_cases hji : j = i; · subst hji; simpa [S'] using hT_strat
    · simpa [S', hji] using hfeas j
  have hf_ne_e : fStar ≠ eStar := fun h ↦
    (φ x).2.2 (by dsimp [fStar, eStar] at h; rw [h]; exact x.2.1)
  have hpair_f : pairOf S' fStar < pairOf S eStar := by
    refine Prod.Lex.toLex_lt_toLex.mpr (Or.inl ?_)
    rwa [GameTheory.playersUsing_update_of_mem (Set.mem_insert _ _),
      ← GameTheory.playersUsing_update_of_mem (φ x).2.1]
  have hpair_e : pairOf S' eStar < pairOf S eStar := by
    have he_not_T : eStar ∉ T := by simp [T, hf_ne_e.symm]
    have hle1 : G.resourceCost eStar (GameTheory.playersUsing S' eStar) ≤
        G.resourceCost eStar (GameTheory.playersUsing S eStar) := by
      rw [GameTheory.playersUsing_update_of_notMem he_not_T]
      exact G.resourceCost_mono eStar Set.sdiff_subset
    have hadd : GameTheory.congestionLoad S' eStar + 1 = GameTheory.congestionLoad S eStar :=
      GameTheory.congestionLoad_update_of_mem_of_notMem x.2.1 he_not_T
    rcases lt_or_eq_of_le hle1 with hlt1 | heq1
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt1)
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨heq1, by omega⟩)
  have hΨ_lt : Ψ S' < Ψ S := by
    let rest : Finset E := (Finset.univ.erase eStar).erase fStar
    have hsplit : ∀ P : N → Set E, Ψ P = 3 ^ rk (pairOf P fStar) + 3 ^ rk (pairOf P eStar) +
        ∑ e ∈ rest, 3 ^ rk (pairOf P e) := fun P ↦ by
      dsimp [Ψ, rest]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ eStar),
        ← Finset.add_sum_erase (Finset.univ.erase eStar) _
          (Finset.mem_erase.mpr ⟨hf_ne_e, Finset.mem_univ _⟩)]
      ring
    have hrest_eq : (∑ e ∈ rest, 3 ^ rk (pairOf S' e)) = ∑ e ∈ rest, 3 ^ rk (pairOf S e) :=
      Finset.sum_congr rfl fun e he ↦ by
        have hef : e ≠ fStar := (Finset.mem_erase.mp he).1
        have hee : e ≠ eStar := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
        have hpu : GameTheory.playersUsing S' e = GameTheory.playersUsing S e :=
          GameTheory.playersUsing_update_ne (by simp [T, hef, hee])
        simp [pairOf, GameTheory.congestionLoad_def, hpu]
    rw [hsplit S', hsplit S, hrest_eq]
    rcases le_total (rk (pairOf S' fStar)) (rk (pairOf S' eStar)) with hle | hle
    · have h1 := Nat.pow_le_pow_right (n := 3) (by decide) hle
      have h2 := hrk_lt (hmem_W S' eStar) hpair_e
      exact Nat.add_lt_add_right
        ((Nat.add_le_add_right h1 _).trans_lt (h2.trans_le (Nat.le_add_left _ _))) _
    · have h1 := Nat.pow_le_pow_right (n := 3) (by decide) hle
      have h2 := hrk_lt (hmem_W S' fStar) hpair_f
      exact Nat.add_lt_add_right
        ((Nat.add_le_add_left h1 _).trans_lt (h2.trans_le (Nat.le_add_left _ _))) _
  exact not_lt_of_ge (hS_min S' hS'_mem) hΨ_lt

end Papers.arxiv_2401_03861
