module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Durvasula, Tim Roughgarden, "Robust
   Restaking Networks", arXiv:2407.21785, https://arxiv.org/abs/2407.21785. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21785.Defs

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith

/-!
# Local Security Definitions for Robust Restaking Networks

This module defines the local security primitives from Sections 5–7 of Naveen Durvasula and
Tim Roughgarden, *Robust Restaking Networks* (`arXiv:2407.21785`).

## Main definitions

- `RestakingGraph.exclusiveValidators`: exclusive validator set `Γ(C)`.
- `RestakingGraph.localShockSet`: local shock set `𝔻_ψ(C, G)`.
- `RestakingGraph.IsLocalVariant`, `RestakingGraph.IsLocalSecurityCondition`.
- `RestakingGraph.IsStableAttack`, `RestakingGraph.IsStableCascade`.
- `RestakingGraph.localWorstCaseLoss`, `RestakingGraph.literalLocalWorstCaseLoss`,
  `RestakingGraph.stableLocalWorstCaseLoss`, `RestakingGraph.literalStableLocalWorstCaseLoss`.
- `RestakingGraph.IsCAttackHeader`, `RestakingGraph.IsLiteralAttackHeader`,
  `RestakingGraph.IsCAttackHeaderSlack`.
- `RestakingGraph.effectiveAlpha`, `RestakingGraph.SatisfiesLocalEigenLayer`.
-/

public section

namespace Papers.arxiv_2407_21785

namespace RestakingGraph

universe u v

section LocalDefinitions

variable {ιS : Type u} {ιV : Type v} [DecidableEq ιS] [DecidableEq ιV]

/-- Exclusive validators `Γ(C) = {v ∈ V | N_G({v}) ⊆ C}` securing only services in `C`
(`main.tex:788`). -/
def exclusiveValidators (G : RestakingGraph ιS ιV) (C : Finset ιS) : Finset ιV :=
  G.validators.filter fun v ↦ G.validatorNeighbors {v} ⊆ C

/-- Membership characterization for `exclusiveValidators`. -/
theorem mem_exclusiveValidators (G : RestakingGraph ιS ιV) (C : Finset ιS) {v : ιV} :
    v ∈ G.exclusiveValidators C ↔ v ∈ G.validators ∧ G.validatorNeighbors {v} ⊆ C := by
  simp [exclusiveValidators]

/-- Exclusive validators form a subset of `G.validators`. -/
theorem exclusiveValidators_subset_validators (G : RestakingGraph ιS ιV) (C : Finset ιS) :
    G.exclusiveValidators C ⊆ G.validators :=
  Finset.filter_subset _ _

/-- Every validator is exclusive to the full service set `S` (`Γ(S) = V`, `main.tex:379`). -/
theorem exclusiveValidators_services (G : RestakingGraph ιS ιV) :
    G.exclusiveValidators G.services = G.validators := by
  ext v
  simp only [mem_exclusiveValidators, and_iff_left_iff_imp]
  intro _
  exact G.validatorNeighbors_subset_services {v}

/-- `exclusiveValidators` is monotone in the service coalition `C`. -/
theorem exclusiveValidators_mono (G : RestakingGraph ιS ιV) {C₁ C₂ : Finset ιS} (h : C₁ ⊆ C₂) :
    G.exclusiveValidators C₁ ⊆ G.exclusiveValidators C₂ := by
  intro v hv
  rw [mem_exclusiveValidators] at hv ⊢
  exact ⟨hv.1, hv.2.trans h⟩

/-- Set `𝔻_ψ(C, G)` of shocks destroying at most a `ψ`-fraction of `Γ(C)`'s stake
(`main.tex:796`). -/
noncomputable def localShockSet (G : RestakingGraph ιS ιV) (C : Finset ιS) (ψ : ℝ) :
    Finset (Finset ιV) :=
  G.validators.powerset.filter fun D ↦
    G.stake (D ∩ G.exclusiveValidators C) / G.stake (G.exclusiveValidators C) ≤ ψ

/-- Membership characterization for `localShockSet`. -/
theorem mem_localShockSet (G : RestakingGraph ιS ιV) (C : Finset ιS) (ψ : ℝ) {D : Finset ιV} :
    D ∈ G.localShockSet C ψ ↔
      D ⊆ G.validators ∧
        G.stake (D ∩ G.exclusiveValidators C) / G.stake (G.exclusiveValidators C) ≤ ψ := by
  simp [localShockSet]

/-- The empty shock belongs to `localShockSet G C ψ` whenever `0 ≤ ψ`. -/
theorem empty_mem_localShockSet (G : RestakingGraph ιS ιV) (C : Finset ιS) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    ∅ ∈ G.localShockSet C ψ := by
  rw [mem_localShockSet]
  exact ⟨Finset.empty_subset _, by simpa using hψ⟩

/-- For `C = S`, `localShockSet G G.services ψ` coincides with `shockSet G ψ`. -/
theorem localShockSet_services (G : RestakingGraph ιS ιV) (ψ : ℝ) :
    G.localShockSet G.services ψ = G.shockSet ψ := by
  ext D
  simp only [mem_localShockSet, mem_shockSet, exclusiveValidators_services]
  constructor
  · rintro ⟨hD, hle⟩
    rw [Finset.inter_eq_left.2 hD] at hle
    exact ⟨hD, hle⟩
  · rintro ⟨hD, hle⟩
    rw [Finset.inter_eq_left.2 hD]
    exact ⟨hD, hle⟩

/-- `G'` is a `C`-local variant of `G` (`main.tex:810-814`) if `C ⊆ S'`, `N_G(C) = N_{G'}(C)`,
`(π_s, α_s) = (π'_s, α'_s)` on `C`, and `(σ_v, N_G({v})) = (σ'_v, N_{G'}({v}))` on `N_G(C)`. -/
structure IsLocalVariant (C : Finset ιS) (G G' : RestakingGraph ιS ιV) : Prop where
  /-- `C` is contained in the services of `G'`. -/
  coalition_subset : C ⊆ G'.services
  /-- The neighborhood of `C` is identical in `G` and `G'`. -/
  serviceNeighbors_eq : G.serviceNeighbors C = G'.serviceNeighbors C
  /-- Corruption profits match on `C`. -/
  pi_eq : ∀ s ∈ C, G.pi s = G'.pi s
  /-- Corruption thresholds match on `C`. -/
  alpha_eq : ∀ s ∈ C, G.alpha s = G'.alpha s
  /-- Validator stakes match on `N_G(C)`. -/
  sigma_eq : ∀ v ∈ G.serviceNeighbors C, G.sigma v = G'.sigma v
  /-- Validator neighborhoods match on `N_G(C)`. -/
  validatorNeighbors_eq : ∀ v ∈ G.serviceNeighbors C,
    G.validatorNeighbors {v} = G'.validatorNeighbors {v}

/-- A Boolean function `f(C, G)` is a local security condition (`main.tex:815`) if it is invariant
across all `C`-local variants `G'` of `G`. -/
def IsLocalSecurityCondition (f : Finset ιS → RestakingGraph ιS ιV → Bool) : Prop :=
  ∀ (C : Finset ιS) (G G' : RestakingGraph ιS ιV),
    C ⊆ G.services → IsLocalVariant C G G' → f C G = f C G'

/-- Characterization of `IsLocalSecurityCondition`. -/
theorem isLocalSecurityCondition_iff (f : Finset ιS → RestakingGraph ιS ιV → Bool) :
    IsLocalSecurityCondition f ↔
      ∀ (C : Finset ιS) (G G' : RestakingGraph ιS ιV),
        C ⊆ G.services → IsLocalVariant C G G' → f C G = f C G' :=
  Iff.rfl

/-- A valid attack `(A, B)` is stable (`eq:stable`, `main.tex:831-834`) if for every proper valid
sub-attack `(A', B') ≠ (A, B)` with `A' ⊆ A` and `B' ⊆ B`, we have `σ_{B \ B'} < π_{A \ A'}`. -/
def IsStableAttack (G : RestakingGraph ιS ιV) (A : Finset ιS) (B : Finset ιV) : Prop :=
  G.IsValidAttack A B ∧
    ∀ A' B', A' ⊆ A → B' ⊆ B → (A', B') ≠ (A, B) →
      G.IsValidAttack A' B' → G.stake (B \ B') < G.profit (A \ A')

/-- Characterization of `IsStableAttack`. -/
theorem isStableAttack_iff (G : RestakingGraph ιS ιV) (A : Finset ιS) (B : Finset ιV) :
    G.IsStableAttack A B ↔
      G.IsValidAttack A B ∧
        ∀ A' B', A' ⊆ A → B' ⊆ B → (A', B') ≠ (A, B) →
          G.IsValidAttack A' B' → G.stake (B \ B') < G.profit (A \ A') :=
  Iff.rfl

/-- A stable attack is in particular a valid attack. -/
theorem IsStableAttack.valid {G : RestakingGraph ιS ιV} {A : Finset ιS} {B : Finset ιV}
    (h : G.IsStableAttack A B) : G.IsValidAttack A B := h.1

/-- Stability inequality for proper valid sub-attacks. -/
theorem IsStableAttack.subattack_lt {G : RestakingGraph ιS ιV} {A : Finset ιS} {B : Finset ιV}
    (h : G.IsStableAttack A B) {A' : Finset ιS} {B' : Finset ιV}
    (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hne : (A', B') ≠ (A, B)) (hval : G.IsValidAttack A' B') :
    G.stake (B \ B') < G.profit (A \ A') :=
  h.2 A' B' hA' hB' hne hval

/-- A disjoint sequence `(A_1, B_1), ..., (A_T, B_T)` is a cascade of stable attacks `∈ 𝒮(G)`
(`main.tex:837`). -/
structure IsStableCascade (G : RestakingGraph ιS ιV)
    (c : List (Finset ιS × Finset ιV)) : Prop where
  /-- Attacked service sets are pairwise disjoint across steps. -/
  services_disjoint : c.Pairwise (fun p q ↦ Disjoint p.1 q.1)
  /-- Attacking validator sets are pairwise disjoint across steps. -/
  validators_disjoint : c.Pairwise (fun p q ↦ Disjoint p.2 q.2)
  /-- Each step `(A_t, B_t)` is a stable attack after deleting previously slashed validators. -/
  step_stable : ∀ (i : ℕ) (hi : i < c.length),
    (G.deleteValidators (cascadeValidators (c.take i))).IsStableAttack c[i].1 c[i].2

/-- Every stable cascade is a valid cascade. -/
theorem IsStableCascade.toValidCascade {G : RestakingGraph ιS ιV}
    {c : List (Finset ιS × Finset ιV)} (h : G.IsStableCascade c) :
    G.IsValidCascade c :=
  ⟨h.services_disjoint, h.validators_disjoint, fun i hi ↦ (h.step_stable i hi).valid⟩

/-- The empty sequence is a stable cascade. -/
theorem isStableCascade_nil (G : RestakingGraph ιS ιV) : G.IsStableCascade [] :=
  ⟨List.Pairwise.nil, List.Pairwise.nil, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- A singleton sequence `[(A, B)]` is a stable cascade iff `(A, B)` is a stable attack. -/
theorem isStableCascade_singleton_iff (G : RestakingGraph ιS ιV)
    (A : Finset ιS) (B : Finset ιV) :
    G.IsStableCascade [(A, B)] ↔ G.IsStableAttack A B := by
  constructor
  · intro h
    simpa using h.step_stable 0 (by simp)
  · intro h
    refine ⟨by simp, by simp, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := Nat.lt_one_iff.1 hi
    subst hi0
    simpa using h

/-- Set of actual local lost-stake fractions over all valid cascades (`main.tex:801`). -/
def achievedLocalLossSet (G : RestakingGraph ιS ιV) (C : Finset ιS) (ψ : ℝ) : Set ℝ :=
  { r | ∃ D ∈ G.localShockSet C ψ, ∃ c, (G.deleteValidators D).IsValidCascade c ∧
      r = (G.stake (D ∩ G.exclusiveValidators C) +
            G.stake (cascadeValidators c ∩ G.exclusiveValidators C)) /
          G.stake (G.exclusiveValidators C) }

/-- Set of cascading local lost-stake fractions over all valid cascades (`main.tex:801`). -/
def achievedLocalCascadeLossSet (G : RestakingGraph ιS ιV) (C : Finset ιS) (ψ : ℝ) : Set ℝ :=
  { r | ∃ D ∈ G.localShockSet C ψ, ∃ c, (G.deleteValidators D).IsValidCascade c ∧
      r = G.stake (cascadeValidators c ∩ G.exclusiveValidators C) /
          G.stake (G.exclusiveValidators C) }

/-- Set of actual local lost-stake fractions over stable cascades (`main.tex:839`). -/
def achievedStableLocalLossSet (G : RestakingGraph ιS ιV) (C : Finset ιS) (ψ : ℝ) : Set ℝ :=
  { r | ∃ D ∈ G.localShockSet C ψ, ∃ c, (G.deleteValidators D).IsStableCascade c ∧
      r = (G.stake (D ∩ G.exclusiveValidators C) +
            G.stake (cascadeValidators c ∩ G.exclusiveValidators C)) /
          G.stake (G.exclusiveValidators C) }

/-- Set of cascading local lost-stake fractions over stable cascades (`main.tex:839`). -/
def achievedStableLocalCascadeLossSet (G : RestakingGraph ιS ιV) (C : Finset ιS)
    (ψ : ℝ) : Set ℝ :=
  { r | ∃ D ∈ G.localShockSet C ψ, ∃ c, (G.deleteValidators D).IsStableCascade c ∧
      r = G.stake (cascadeValidators c ∩ G.exclusiveValidators C) /
          G.stake (G.exclusiveValidators C) }

/-- `achievedLocalLossSet` is finite. -/
theorem achievedLocalLossSet_finite (G : RestakingGraph ιS ιV) (C : Finset ιS) (ψ : ℝ) :
    (G.achievedLocalLossSet C ψ).Finite := by
  let f : Finset ιV × Finset ιV → ℝ := fun p ↦
    (G.stake (p.1 ∩ G.exclusiveValidators C) + G.stake (p.2 ∩ G.exclusiveValidators C)) /
      G.stake (G.exclusiveValidators C)
  refine ((G.validators.powerset ×ˢ G.validators.powerset).finite_toSet.image f).subset ?_
  rintro r ⟨D, hD, c, hc, rfl⟩
  refine ⟨(D, cascadeValidators c), ?_, rfl⟩
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
  have hsub : cascadeValidators c ⊆ G.validators \ D := by
    simpa [deleteValidators_validators] using hc.validators_subset
  exact ⟨((G.mem_localShockSet C ψ).1 hD).1, hsub.trans Finset.sdiff_subset⟩

/-- `achievedLocalCascadeLossSet` is finite. -/
theorem achievedLocalCascadeLossSet_finite (G : RestakingGraph ιS ιV) (C : Finset ιS) (ψ : ℝ) :
    (G.achievedLocalCascadeLossSet C ψ).Finite := by
  let f : Finset ιV → ℝ := fun B ↦
    G.stake (B ∩ G.exclusiveValidators C) / G.stake (G.exclusiveValidators C)
  refine (G.validators.powerset.finite_toSet.image f).subset ?_
  rintro r ⟨D, _, c, hc, rfl⟩
  refine ⟨cascadeValidators c, ?_, rfl⟩
  rw [Finset.mem_coe, Finset.mem_powerset]
  have hsub : cascadeValidators c ⊆ G.validators \ D := by
    simpa [deleteValidators_validators] using hc.validators_subset
  exact hsub.trans Finset.sdiff_subset

/-- `achievedStableLocalLossSet` is finite. -/
theorem achievedStableLocalLossSet_finite (G : RestakingGraph ιS ιV) (C : Finset ιS) (ψ : ℝ) :
    (G.achievedStableLocalLossSet C ψ).Finite :=
  (G.achievedLocalLossSet_finite C ψ).subset fun _ ⟨D, hD, c, hc, hr⟩ ↦
    ⟨D, hD, c, hc.toValidCascade, hr⟩

/-- `achievedStableLocalCascadeLossSet` is finite. -/
theorem achievedStableLocalCascadeLossSet_finite (G : RestakingGraph ιS ιV) (C : Finset ιS)
    (ψ : ℝ) :
    (G.achievedStableLocalCascadeLossSet C ψ).Finite :=
  (G.achievedLocalCascadeLossSet_finite C ψ).subset fun _ ⟨D, hD, c, hc, hr⟩ ↦
    ⟨D, hD, c, hc.toValidCascade, hr⟩

/-- `achievedLocalLossSet` is nonempty for `0 ≤ ψ`. -/
theorem achievedLocalLossSet_nonempty (G : RestakingGraph ιS ιV) (C : Finset ιS)
    {ψ : ℝ} (hψ : 0 ≤ ψ) :
    (G.achievedLocalLossSet C ψ).Nonempty :=
  ⟨0, ∅, G.empty_mem_localShockSet C hψ, [], isValidCascade_nil _, by simp⟩

/-- `achievedStableLocalLossSet` is nonempty for `0 ≤ ψ`. -/
theorem achievedStableLocalLossSet_nonempty (G : RestakingGraph ιS ιV) (C : Finset ιS)
    {ψ : ℝ} (hψ : 0 ≤ ψ) :
    (G.achievedStableLocalLossSet C ψ).Nonempty :=
  ⟨0, ∅, G.empty_mem_localShockSet C hψ, [], isStableCascade_nil _, by simp⟩

/-- `achievedStableLocalCascadeLossSet` is nonempty for `0 ≤ ψ`. -/
theorem achievedStableLocalCascadeLossSet_nonempty (G : RestakingGraph ιS ιV) (C : Finset ιS)
    {ψ : ℝ} (hψ : 0 ≤ ψ) :
    (G.achievedStableLocalCascadeLossSet C ψ).Nonempty :=
  ⟨0, ∅, G.empty_mem_localShockSet C hψ, [], isStableCascade_nil _, by simp⟩

/-- Local worst-case stake loss `R_ψ(C, G)` over all valid cascades (actual total lost stake in
`Γ(C)`, `main.tex:801`, used in Theorem `thm:localimpossible`). -/
noncomputable def localWorstCaseLoss (G : RestakingGraph ιS ιV) (C : Finset ιS) (ψ : ℝ) : ℝ :=
  sSup (G.achievedLocalLossSet C ψ)

/-- Literal local worst-case stake loss `ψ + max_{D, c ∈ 𝒞} ...` over valid cascades
(`main.tex:801`). -/
noncomputable def literalLocalWorstCaseLoss (G : RestakingGraph ιS ιV) (C : Finset ιS)
    (ψ : ℝ) : ℝ :=
  ψ + sSup (G.achievedLocalCascadeLossSet C ψ)

/-- Local worst-case stake loss `R_ψ(C, G)` over stable cascades (actual total lost stake in
`Γ(C)`, `main.tex:839`, used in Theorems `thm:local`, `cor:local`, `cor:localtight`,
`thm:globalinsufficient`, and `thm:localtight2`). -/
noncomputable def stableLocalWorstCaseLoss (G : RestakingGraph ιS ιV) (C : Finset ιS)
    (ψ : ℝ) : ℝ :=
  sSup (G.achievedStableLocalLossSet C ψ)

/-- Literal local worst-case stake loss `ψ + max_{D, c ∈ 𝒮} ...` over stable cascades
(`main.tex:839`). -/
noncomputable def literalStableLocalWorstCaseLoss (G : RestakingGraph ιS ιV) (C : Finset ιS)
    (ψ : ℝ) : ℝ :=
  ψ + sSup (G.achievedStableLocalCascadeLossSet C ψ)

/-- Lower bound witness for `localWorstCaseLoss`. -/
theorem le_localWorstCaseLoss_of_cascade (G : RestakingGraph ιS ιV) {C : Finset ιS} {ψ : ℝ}
    {D : Finset ιV} (hD : D ∈ G.localShockSet C ψ)
    {c : List (Finset ιS × Finset ιV)} (hc : (G.deleteValidators D).IsValidCascade c) :
    (G.stake (D ∩ G.exclusiveValidators C) +
      G.stake (cascadeValidators c ∩ G.exclusiveValidators C)) /
        G.stake (G.exclusiveValidators C) ≤ G.localWorstCaseLoss C ψ :=
  le_csSup (G.achievedLocalLossSet_finite C ψ).bddAbove ⟨D, hD, c, hc, rfl⟩

/-- Lower bound witness for `literalLocalWorstCaseLoss`. -/
theorem le_literalLocalWorstCaseLoss_of_cascade (G : RestakingGraph ιS ιV) {C : Finset ιS} {ψ : ℝ}
    {D : Finset ιV} (hD : D ∈ G.localShockSet C ψ)
    {c : List (Finset ιS × Finset ιV)} (hc : (G.deleteValidators D).IsValidCascade c) :
    ψ + G.stake (cascadeValidators c ∩ G.exclusiveValidators C) /
        G.stake (G.exclusiveValidators C) ≤ G.literalLocalWorstCaseLoss C ψ :=
  add_le_add_right
    (le_csSup (G.achievedLocalCascadeLossSet_finite C ψ).bddAbove ⟨D, hD, c, hc, rfl⟩) ψ

/-- `literalLocalWorstCaseLoss G C 0 ≤ 1` whenever `0 < σ_{Γ(C)}`. -/
theorem literalLocalWorstCaseLoss_zero_le_one (G : RestakingGraph ιS ιV) {C : Finset ιS}
    (hΓ : 0 < G.stake (G.exclusiveValidators C)) :
    G.literalLocalWorstCaseLoss C 0 ≤ 1 := by
  unfold literalLocalWorstCaseLoss
  rw [zero_add]
  refine csSup_le
    ⟨0, ∅, G.empty_mem_localShockSet C le_rfl, [], isValidCascade_nil _, by simp⟩ ?_
  rintro r ⟨_, _, c, _, rfl⟩
  have hle := G.stake_mono (B₁ := cascadeValidators c ∩ G.exclusiveValidators C)
    Finset.inter_subset_right (G.exclusiveValidators_subset_validators C)
  exact (div_le_one hΓ).2 hle

/-- `literalStableLocalWorstCaseLoss G C 0 ≤ 1` whenever `0 < σ_{Γ(C)}`. -/
theorem literalStableLocalWorstCaseLoss_zero_le_one (G : RestakingGraph ιS ιV) {C : Finset ιS}
    (hΓ : 0 < G.stake (G.exclusiveValidators C)) :
    G.literalStableLocalWorstCaseLoss C 0 ≤ 1 := by
  unfold literalStableLocalWorstCaseLoss
  rw [zero_add]
  refine csSup_le (G.achievedStableLocalCascadeLossSet_nonempty C le_rfl) ?_
  rintro r ⟨_, _, c, _, rfl⟩
  have hle := G.stake_mono (B₁ := cascadeValidators c ∩ G.exclusiveValidators C)
    Finset.inter_subset_right (G.exclusiveValidators_subset_validators C)
  exact (div_le_one hΓ).2 hle

/-- `localWorstCaseLoss G C ψ ≤ 1` whenever `0 ≤ ψ` and `0 < σ_{Γ(C)}`. -/
theorem localWorstCaseLoss_le_one (G : RestakingGraph ιS ιV) {C : Finset ιS} {ψ : ℝ}
    (hψ : 0 ≤ ψ) (hΓ : 0 < G.stake (G.exclusiveValidators C)) :
    G.localWorstCaseLoss C ψ ≤ 1 := by
  refine csSup_le (G.achievedLocalLossSet_nonempty C hψ) ?_
  rintro r ⟨D, _, c, hc, rfl⟩
  have hBsub : cascadeValidators c ⊆ G.validators \ D := by
    simpa [deleteValidators_validators] using hc.validators_subset
  have hdisj : Disjoint (D ∩ G.exclusiveValidators C)
      (cascadeValidators c ∩ G.exclusiveValidators C) :=
    Finset.disjoint_left.2 fun v hv1 hv2 ↦
      (Finset.mem_sdiff.1 (hBsub (Finset.mem_inter.1 hv2).1)).2 (Finset.mem_inter.1 hv1).1
  have hunion : (D ∩ G.exclusiveValidators C) ∪
      (cascadeValidators c ∩ G.exclusiveValidators C) ⊆ G.exclusiveValidators C :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hle : G.stake (D ∩ G.exclusiveValidators C) +
      G.stake (cascadeValidators c ∩ G.exclusiveValidators C) ≤
      G.stake (G.exclusiveValidators C) := by
    rw [← G.stake_union_of_disjoint hdisj]
    exact G.stake_mono hunion (G.exclusiveValidators_subset_validators C)
  exact (div_le_one hΓ).2 hle

/-- Lower bound witness for `stableLocalWorstCaseLoss`. -/
theorem le_stableLocalWorstCaseLoss_of_cascade (G : RestakingGraph ιS ιV) {C : Finset ιS} {ψ : ℝ}
    {D : Finset ιV} (hD : D ∈ G.localShockSet C ψ)
    {c : List (Finset ιS × Finset ιV)} (hc : (G.deleteValidators D).IsStableCascade c) :
    (G.stake (D ∩ G.exclusiveValidators C) +
      G.stake (cascadeValidators c ∩ G.exclusiveValidators C)) /
        G.stake (G.exclusiveValidators C) ≤ G.stableLocalWorstCaseLoss C ψ :=
  le_csSup (G.achievedStableLocalLossSet_finite C ψ).bddAbove ⟨D, hD, c, hc, rfl⟩

/-- Lower bound witness for `literalStableLocalWorstCaseLoss`. -/
theorem le_literalStableLocalWorstCaseLoss_of_cascade (G : RestakingGraph ιS ιV) {C : Finset ιS}
    {ψ : ℝ} {D : Finset ιV} (hD : D ∈ G.localShockSet C ψ)
    {c : List (Finset ιS × Finset ιV)} (hc : (G.deleteValidators D).IsStableCascade c) :
    ψ + G.stake (cascadeValidators c ∩ G.exclusiveValidators C) /
        G.stake (G.exclusiveValidators C) ≤ G.literalStableLocalWorstCaseLoss C ψ :=
  add_le_add_right
    (le_csSup (G.achievedStableLocalCascadeLossSet_finite C ψ).bddAbove ⟨D, hD, c, hc, rfl⟩) ψ

/-- `stableLocalWorstCaseLoss G C ψ ≤ 1` whenever `0 ≤ ψ` and `0 < σ_{Γ(C)}`. -/
theorem stableLocalWorstCaseLoss_le_one (G : RestakingGraph ιS ιV) {C : Finset ιS} {ψ : ℝ}
    (hψ : 0 ≤ ψ) (hΓ : 0 < G.stake (G.exclusiveValidators C)) :
    G.stableLocalWorstCaseLoss C ψ ≤ 1 := by
  have hsub : G.achievedStableLocalLossSet C ψ ⊆ G.achievedLocalLossSet C ψ :=
    fun _ ⟨D, hD, c, hc, hr⟩ ↦ ⟨D, hD, c, hc.toValidCascade, hr⟩
  exact (csSup_le_csSup (G.achievedLocalLossSet_finite C ψ).bddAbove
    (G.achievedStableLocalLossSet_nonempty C hψ) hsub).trans (G.localWorstCaseLoss_le_one hψ hΓ)

/-- `stableLocalWorstCaseLoss G C ψ ≤ literalStableLocalWorstCaseLoss G C ψ` for `0 ≤ ψ`. -/
theorem stableLocalWorstCaseLoss_le_literal (G : RestakingGraph ιS ιV) {C : Finset ιS}
    {ψ : ℝ} (hψ : 0 ≤ ψ) :
    G.stableLocalWorstCaseLoss C ψ ≤ G.literalStableLocalWorstCaseLoss C ψ := by
  refine csSup_le (G.achievedStableLocalLossSet_nonempty C hψ) ?_
  rintro r ⟨D, hD, c, hc, rfl⟩
  have hDψ : G.stake (D ∩ G.exclusiveValidators C) / G.stake (G.exclusiveValidators C) ≤ ψ :=
    ((G.mem_localShockSet C ψ).1 hD).2
  have hle := G.le_literalStableLocalWorstCaseLoss_of_cascade hD hc
  rw [add_div]
  linarith

/-- Strict upper bound criterion for `literalStableLocalWorstCaseLoss`. -/
theorem literalStableLocalWorstCaseLoss_lt_of_forall (G : RestakingGraph ιS ιV) {C : Finset ιS}
    {ψ M : ℝ} (hψ : 0 ≤ ψ)
    (h : ∀ D ∈ G.localShockSet C ψ, ∀ c, (G.deleteValidators D).IsStableCascade c →
      ψ + G.stake (cascadeValidators c ∩ G.exclusiveValidators C) /
        G.stake (G.exclusiveValidators C) < M) :
    G.literalStableLocalWorstCaseLoss C ψ < M := by
  have hlt : sSup (G.achievedStableLocalCascadeLossSet C ψ) < M - ψ := by
    rw [(G.achievedStableLocalCascadeLossSet_finite C ψ).csSup_lt_iff
      (G.achievedStableLocalCascadeLossSet_nonempty C hψ)]
    rintro r ⟨D, hD, c, hc, rfl⟩
    linarith [h D hD c hc]
  unfold literalStableLocalWorstCaseLoss
  linarith

/-- A `C`-attack header `(X, Y)` (`main.tex:489-492,896,907-913,925,943`): `X ⊆ C`, `Y ⊆ Γ(C)`,
and there exists `B ⊆ V` disjoint from `Γ(C)` such that `(X, B ∪ Y)` is an attacking coalition
on `G`. -/
def IsCAttackHeader (G : RestakingGraph ιS ιV) (C X : Finset ιS) (Y : Finset ιV) : Prop :=
  X ⊆ C ∧ Y ⊆ G.exclusiveValidators C ∧
    ∃ B ⊆ G.validators, Disjoint B (G.exclusiveValidators C) ∧
      G.IsAttackingCoalition X (B ∪ Y)

/-- Characterization of `IsCAttackHeader`. -/
theorem isCAttackHeader_iff (G : RestakingGraph ιS ιV) (C X : Finset ιS) (Y : Finset ιV) :
    G.IsCAttackHeader C X Y ↔
      X ⊆ C ∧ Y ⊆ G.exclusiveValidators C ∧
        ∃ B ⊆ G.validators, Disjoint B (G.exclusiveValidators C) ∧
          G.IsAttackingCoalition X (B ∪ Y) :=
  Iff.rfl

/-- Literal attack header definition from `main.tex:855-859` using `Γ(X)` instead of `Γ(C)`. -/
def IsLiteralAttackHeader (G : RestakingGraph ιS ιV) (X : Finset ιS) (Y : Finset ιV) : Prop :=
  X ⊆ G.services ∧ Y ⊆ G.exclusiveValidators X ∧
    ∃ B ⊆ G.validators, Disjoint B (G.exclusiveValidators X) ∧
      G.IsAttackingCoalition X (B ∪ Y)

/-- Characterization of `IsLiteralAttackHeader`. -/
theorem isLiteralAttackHeader_iff (G : RestakingGraph ιS ιV) (X : Finset ιS) (Y : Finset ιV) :
    G.IsLiteralAttackHeader X Y ↔
      X ⊆ G.services ∧ Y ⊆ G.exclusiveValidators X ∧
        ∃ B ⊆ G.validators, Disjoint B (G.exclusiveValidators X) ∧
          G.IsAttackingCoalition X (B ∪ Y) :=
  Iff.rfl

/-- The `C`-attack header `γ`-slack condition (`eq:stubslack`, `main.tex:862-865`). -/
def IsCAttackHeaderSlack (G : RestakingGraph ιS ιV) (C : Finset ιS) (γ : ℝ) : Prop :=
  ∀ X Y, G.IsCAttackHeader C X Y → (1 + γ) * G.profit X ≤ G.stake Y

/-- Characterization of `IsCAttackHeaderSlack`. -/
theorem isCAttackHeaderSlack_iff (G : RestakingGraph ιS ιV) (C : Finset ιS) (γ : ℝ) :
    G.IsCAttackHeaderSlack C γ ↔
      ∀ X Y, G.IsCAttackHeader C X Y → (1 + γ) * G.profit X ≤ G.stake Y :=
  Iff.rfl

/-- Every literal `Γ(X)`-attack-header slack condition implies the `C`-attack-header slack
condition. -/
theorem isCAttackHeaderSlack_of_literalAttackHeaderSlack (G : RestakingGraph ιS ιV)
    {C : Finset ιS} (hC : C ⊆ G.services) {γ : ℝ}
    (h : ∀ X Y, X ⊆ C → G.IsLiteralAttackHeader X Y → (1 + γ) * G.profit X ≤ G.stake Y) :
    G.IsCAttackHeaderSlack C γ := by
  intro X Y ⟨hXC, hYΓ, B, hBV, hBdisj, hcoal⟩
  have hΓsub : G.exclusiveValidators X ⊆ G.exclusiveValidators C := G.exclusiveValidators_mono hXC
  let Y' : Finset ιV := Y ∩ G.exclusiveValidators X
  let B' : Finset ιV := B ∪ (Y \ G.exclusiveValidators X)
  have hlit : G.IsLiteralAttackHeader X Y' := by
    refine ⟨hXC.trans hC, Finset.inter_subset_right, B', ?_, ?_, ?_⟩
    · exact Finset.union_subset hBV
        (Finset.sdiff_subset.trans (hYΓ.trans (G.exclusiveValidators_subset_validators C)))
    · refine Finset.disjoint_union_left.2 ⟨?_, Finset.sdiff_disjoint⟩
      exact Finset.disjoint_of_subset_right hΓsub hBdisj
    · have hunion : B' ∪ Y' = B ∪ Y := by
        dsimp [B', Y']
        rw [Finset.union_assoc, Finset.sdiff_union_inter]
      rw [hunion]
      exact hcoal
  have hle := h X Y' hXC hlit
  have hY'le : G.stake Y' ≤ G.stake Y :=
    G.stake_mono Finset.inter_subset_left (hYΓ.trans (G.exclusiveValidators_subset_validators C))
  linarith

/-- For `C = S`, `IsCAttackHeaderSlack G G.services γ` is equivalent to global `γ`-slack security
(`main.tex:504`). -/
theorem isCAttackHeaderSlack_services_iff (G : RestakingGraph ιS ιV) (γ : ℝ) :
    G.IsCAttackHeaderSlack G.services γ ↔ G.IsGammaSlackSecure γ := by
  rw [isGammaSlackSecure_iff]
  constructor
  · intro h A B hAB
    refine h A B ⟨hAB.services_subset, ?_, ∅, Finset.empty_subset _, Finset.disjoint_empty_left _,
      ?_⟩
    · rw [exclusiveValidators_services]
      exact hAB.validators_subset
    · simpa using hAB
  · intro h X Y ⟨_, _, B, _, hBdisj, hcoal⟩
    rw [exclusiveValidators_services] at hBdisj
    have hBempty : B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have hBV : v ∈ G.validators := (Finset.subset_union_left.trans hcoal.validators_subset) hv
      exact Finset.disjoint_left.1 hBdisj hv hBV
    rw [hBempty, Finset.empty_union] at hcoal
    exact h X Y hcoal

/-- Adjusted corruption threshold `α'_s = α_s - σ_{N_G({s}) \ Γ(C)} / σ_{N_G({s})}` for
`s ∈ C` (`main.tex:939`). -/
noncomputable def effectiveAlpha (G : RestakingGraph ιS ιV) (C : Finset ιS) (s : ιS) : ℝ :=
  G.alpha s - G.stake (G.serviceNeighbors {s} \ G.exclusiveValidators C) / G.serviceStake s

/-- Explicit formula for `effectiveAlpha`. -/
theorem effectiveAlpha_eq (G : RestakingGraph ιS ιV) (C : Finset ιS) (s : ιS) :
    G.effectiveAlpha C s =
      G.alpha s - G.stake (G.serviceNeighbors {s} \ G.exclusiveValidators C) / G.serviceStake s :=
  by rfl

/-- Local EigenLayer sufficient condition (`eq:ELlocal`, `main.tex:935-940`). -/
def SatisfiesLocalEigenLayer (G : RestakingGraph ιS ιV) (C : Finset ιS) (γ : ℝ) : Prop :=
  ∀ v ∈ G.serviceNeighbors C, G.validatorNeighbors {v} ⊆ C →
    ∑ s ∈ G.validatorNeighbors {v},
      (G.sigma v / G.serviceStake s) * ((1 + γ) * G.pi s / G.effectiveAlpha C s) ≤ G.sigma v

/-- Characterization of `SatisfiesLocalEigenLayer`. -/
theorem satisfiesLocalEigenLayer_iff (G : RestakingGraph ιS ιV) (C : Finset ιS) (γ : ℝ) :
    G.SatisfiesLocalEigenLayer C γ ↔
      ∀ v ∈ G.serviceNeighbors C, G.validatorNeighbors {v} ⊆ C →
        ∑ s ∈ G.validatorNeighbors {v},
          (G.sigma v / G.serviceStake s) * ((1 + γ) * G.pi s / G.effectiveAlpha C s) ≤
            G.sigma v :=
  Iff.rfl

/-- For `C = S`, `effectiveAlpha G G.services s = G.alpha s`. -/
theorem effectiveAlpha_services (G : RestakingGraph ιS ιV) (s : ιS) :
    G.effectiveAlpha G.services s = G.alpha s := by
  unfold effectiveAlpha
  have hsub : G.serviceNeighbors {s} \ G.exclusiveValidators G.services = ∅ := by
    rw [exclusiveValidators_services, Finset.sdiff_eq_empty_iff_subset]
    exact G.serviceNeighbors_subset_validators {s}
  rw [hsub, stake_empty, zero_div, sub_zero]

end LocalDefinitions

end RestakingGraph

end Papers.arxiv_2407_21785
