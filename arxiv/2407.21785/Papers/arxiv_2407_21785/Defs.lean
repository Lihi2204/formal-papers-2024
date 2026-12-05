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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Robust Restaking Networks

This module defines the bipartite restaking network model, global and local security notions,
cascading and stable attacks, worst-case stake loss metrics, attack headers, EigenLayer sufficient
conditions, and cascade reference depth from Naveen Durvasula and Tim Roughgarden,
*Robust Restaking Networks* (`arXiv:2407.21785`, Sections 2–8).

## Main definitions

- `RestakingGraph`: finite bipartite restaking network `(S, V, E, π, σ, α)`.
- `RestakingGraph.IsAttackingCoalition`, `RestakingGraph.IsValidAttack`,
  `RestakingGraph.IsSecure`, `RestakingGraph.IsGammaSlackSecure`.
- `RestakingGraph.SatisfiesEigenLayer`, `RestakingGraph.SatisfiesEigenLayerSlack`.
- `RestakingGraph.IsValidCascade`, `RestakingGraph.worstCaseLoss`,
  `RestakingGraph.literalWorstCaseLoss`.
- `RestakingGraph.HasReferenceDepth`: reference depth of a cascading attack sequence.
-/

public section

namespace Papers.arxiv_2407_21785

universe u v

/-- A finite bipartite restaking graph `G = (S, V, E, π, σ, α)` (Section 2, `main.tex:595`),
consisting of finite sets of services `S` and validators `V`, bipartite edges `E ⊆ S × V`,
nonnegative service corruption profits `π`, nonnegative validator stakes `σ`, and corruption
threshold fractions `α ∈ (0, 1]`. -/
@[ext]
structure RestakingGraph (ιS : Type u) (ιV : Type v) where
  /-- Finite set `S` of services in the restaking network. -/
  services : Finset ιS
  /-- Finite set `V` of validators in the restaking network. -/
  validators : Finset ιV
  /-- Bipartite edge set `E ⊆ S × V` indicating validator `v` restakes for service `s`. -/
  edges : Finset (ιS × ιV)
  /-- Every edge endpoint on the left belongs to `services`. -/
  mem_services_of_mem_edges : ∀ {s v}, (s, v) ∈ edges → s ∈ services
  /-- Every edge endpoint on the right belongs to `validators`. -/
  mem_validators_of_mem_edges : ∀ {s v}, (s, v) ∈ edges → v ∈ validators
  /-- Profit from corrupting each service `s`. -/
  pi : ιS → ℝ
  /-- Stake posted by each validator `v`. -/
  sigma : ιV → ℝ
  /-- Fraction of total restaked stake required to corrupt each service `s`. -/
  alpha : ιS → ℝ
  /-- Corruption profits are nonnegative on `services`. -/
  pi_nonneg : ∀ {s}, s ∈ services → 0 ≤ pi s
  /-- Validator stakes are nonnegative on `validators`. -/
  sigma_nonneg : ∀ {v}, v ∈ validators → 0 ≤ sigma v
  /-- Corruption thresholds are positive on `services`. -/
  alpha_pos : ∀ {s}, s ∈ services → 0 < alpha s
  /-- Corruption thresholds are at most `1` on `services`. -/
  alpha_le_one : ∀ {s}, s ∈ services → alpha s ≤ 1

namespace RestakingGraph

section BasicOperations

variable {ιS : Type u} {ιV : Type v}

/-- Total stake `σ_B = ∑ v ∈ B, σ_v` controlled by a set of validators `B` (`main.tex:605`). -/
def stake (G : RestakingGraph ιS ιV) (B : Finset ιV) : ℝ :=
  ∑ v ∈ B, G.sigma v

/-- Total profit `π_A = ∑ s ∈ A, π_s` from corrupting a set of services `A` (`main.tex:605`). -/
def profit (G : RestakingGraph ιS ιV) (A : Finset ιS) : ℝ :=
  ∑ s ∈ A, G.pi s

@[simp]
theorem stake_empty (G : RestakingGraph ιS ιV) : G.stake ∅ = 0 := by
  simp [stake]

@[simp]
theorem stake_singleton (G : RestakingGraph ιS ιV) (v : ιV) : G.stake {v} = G.sigma v := by
  simp [stake]

@[simp]
theorem profit_empty (G : RestakingGraph ιS ιV) : G.profit ∅ = 0 := by
  simp [profit]

@[simp]
theorem profit_singleton (G : RestakingGraph ιS ιV) (s : ιS) : G.profit {s} = G.pi s := by
  simp [profit]

/-- `stake` equals the sum of `G.sigma` over `B`. -/
theorem stake_eq_sum (G : RestakingGraph ιS ιV) (B : Finset ιV) :
    G.stake B = ∑ v ∈ B, G.sigma v := by
  rfl

/-- `profit` equals the sum of `G.pi` over `A`. -/
theorem profit_eq_sum (G : RestakingGraph ιS ιV) (A : Finset ιS) :
    G.profit A = ∑ s ∈ A, G.pi s := by
  rfl

/-- Stake of any subset of validators is nonnegative. -/
theorem stake_nonneg (G : RestakingGraph ιS ιV) {B : Finset ιV} (hB : B ⊆ G.validators) :
    0 ≤ G.stake B :=
  Finset.sum_nonneg fun _ hv ↦ G.sigma_nonneg (hB hv)

/-- Profit of any subset of services is nonnegative. -/
theorem profit_nonneg (G : RestakingGraph ιS ιV) {A : Finset ιS} (hA : A ⊆ G.services) :
    0 ≤ G.profit A :=
  Finset.sum_nonneg fun _ hs ↦ G.pi_nonneg (hA hs)

/-- Stake is additive on disjoint validator sets. -/
theorem stake_union_of_disjoint [DecidableEq ιV] (G : RestakingGraph ιS ιV)
    {B₁ B₂ : Finset ιV} (h : Disjoint B₁ B₂) :
    G.stake (B₁ ∪ B₂) = G.stake B₁ + G.stake B₂ :=
  Finset.sum_union h

/-- Profit is additive on disjoint service sets. -/
theorem profit_union_of_disjoint [DecidableEq ιS] (G : RestakingGraph ιS ιV)
    {A₁ A₂ : Finset ιS} (h : Disjoint A₁ A₂) :
    G.profit (A₁ ∪ A₂) = G.profit A₁ + G.profit A₂ :=
  Finset.sum_union h

/-- Stake is monotone on subsets of `G.validators`. -/
theorem stake_mono (G : RestakingGraph ιS ιV) {B₁ B₂ : Finset ιV}
    (h₁₂ : B₁ ⊆ B₂) (h₂ : B₂ ⊆ G.validators) :
    G.stake B₁ ≤ G.stake B₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h₁₂ fun _ hv _ ↦ G.sigma_nonneg (h₂ hv)

/-- Profit is monotone on subsets of `G.services`. -/
theorem profit_mono (G : RestakingGraph ιS ιV) {A₁ A₂ : Finset ιS}
    (h₁₂ : A₁ ⊆ A₂) (h₂ : A₂ ⊆ G.services) :
    G.profit A₁ ≤ G.profit A₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h₁₂ fun _ hs _ ↦ G.pi_nonneg (h₂ hs)

/-- Stake is subadditive on unions of validator subsets. -/
theorem stake_union_le [DecidableEq ιV] (G : RestakingGraph ιS ιV) {B₁ B₂ : Finset ιV}
    (h₁ : B₁ ⊆ G.validators) :
    G.stake (B₁ ∪ B₂) ≤ G.stake B₁ + G.stake B₂ := by
  have h1 : G.stake (B₁ ∪ B₂) + G.stake (B₁ ∩ B₂) = G.stake B₁ + G.stake B₂ :=
    Finset.sum_union_inter
  have hinter : 0 ≤ G.stake (B₁ ∩ B₂) :=
    G.stake_nonneg (Finset.inter_subset_left.trans h₁)
  linarith

/-- Partitioning stake along a subset `B' ⊆ B`. -/
theorem stake_sdiff_add_stake [DecidableEq ιV] (G : RestakingGraph ιS ιV)
    {B' B : Finset ιV} (h : B' ⊆ B) :
    G.stake (B \ B') + G.stake B' = G.stake B :=
  Finset.sum_sdiff h

/-- Partitioning profit along a subset `A' ⊆ A`. -/
theorem profit_sdiff_add_profit [DecidableEq ιS] (G : RestakingGraph ιS ιV)
    {A' A : Finset ιS} (h : A' ⊆ A) :
    G.profit (A \ A') + G.profit A' = G.profit A :=
  Finset.sum_sdiff h

/-- Partitioning stake of `B` into `B \ D` and `B ∩ D`. -/
theorem stake_sdiff_add_stake_inter [DecidableEq ιV] (G : RestakingGraph ιS ιV)
    (B D : Finset ιV) :
    G.stake (B \ D) + G.stake (B ∩ D) = G.stake B := by
  have h := G.stake_sdiff_add_stake (B' := B ∩ D) (B := B) Finset.inter_subset_left
  rwa [Finset.sdiff_inter_self_left] at h

/-- Neighbors `N_G(A)` of a set of services `A` in `G` (`main.tex:595`). -/
def serviceNeighbors [DecidableEq ιS] [DecidableEq ιV] (G : RestakingGraph ιS ιV)
    (A : Finset ιS) : Finset ιV :=
  (G.edges.filter fun e ↦ e.1 ∈ A).image Prod.snd

/-- Neighbors `N_G(B)` of a set of validators `B` in `G` (`main.tex:595`). -/
def validatorNeighbors [DecidableEq ιS] [DecidableEq ιV] (G : RestakingGraph ιS ιV)
    (B : Finset ιV) : Finset ιS :=
  (G.edges.filter fun e ↦ e.2 ∈ B).image Prod.fst

/-- Membership characterization for `serviceNeighbors`. -/
theorem mem_serviceNeighbors [DecidableEq ιS] [DecidableEq ιV] (G : RestakingGraph ιS ιV)
    {A : Finset ιS} {v : ιV} :
    v ∈ G.serviceNeighbors A ↔ ∃ s ∈ A, (s, v) ∈ G.edges := by
  simp only [serviceNeighbors, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨s, v', ⟨he, hs⟩, rfl⟩
    exact ⟨s, hs, he⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨s, v, ⟨he, hs⟩, rfl⟩

/-- Membership characterization for singleton `serviceNeighbors {s}`. -/
theorem mem_serviceNeighbors_singleton [DecidableEq ιS] [DecidableEq ιV]
    (G : RestakingGraph ιS ιV) {s : ιS} {v : ιV} :
    v ∈ G.serviceNeighbors {s} ↔ (s, v) ∈ G.edges := by
  simp [mem_serviceNeighbors]

/-- Membership characterization for `validatorNeighbors`. -/
theorem mem_validatorNeighbors [DecidableEq ιS] [DecidableEq ιV] (G : RestakingGraph ιS ιV)
    {B : Finset ιV} {s : ιS} :
    s ∈ G.validatorNeighbors B ↔ ∃ v ∈ B, (s, v) ∈ G.edges := by
  simp only [validatorNeighbors, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨s', v, ⟨he, hv⟩, rfl⟩
    exact ⟨v, hv, he⟩
  · rintro ⟨v, hv, he⟩
    exact ⟨s, v, ⟨he, hv⟩, rfl⟩

/-- Membership characterization for singleton `validatorNeighbors {v}`. -/
theorem mem_validatorNeighbors_singleton [DecidableEq ιS] [DecidableEq ιV]
    (G : RestakingGraph ιS ιV) {v : ιV} {s : ιS} :
    s ∈ G.validatorNeighbors {v} ↔ (s, v) ∈ G.edges := by
  simp [mem_validatorNeighbors]

/-- Adjacency symmetry between `serviceNeighbors` and `validatorNeighbors`. -/
theorem mem_validatorNeighbors_singleton_iff [DecidableEq ιS] [DecidableEq ιV]
    (G : RestakingGraph ιS ιV) {s : ιS} {v : ιV} :
    s ∈ G.validatorNeighbors {v} ↔ v ∈ G.serviceNeighbors {s} := by
  rw [mem_validatorNeighbors_singleton, mem_serviceNeighbors_singleton]

/-- Service neighbors lie inside `G.validators`. -/
theorem serviceNeighbors_subset_validators [DecidableEq ιS] [DecidableEq ιV]
    (G : RestakingGraph ιS ιV) (A : Finset ιS) :
    G.serviceNeighbors A ⊆ G.validators := by
  intro v hv
  rcases (G.mem_serviceNeighbors).1 hv with ⟨_, _, he⟩
  exact G.mem_validators_of_mem_edges he

/-- Validator neighbors lie inside `G.services`. -/
theorem validatorNeighbors_subset_services [DecidableEq ιS] [DecidableEq ιV]
    (G : RestakingGraph ιS ιV) (B : Finset ιV) :
    G.validatorNeighbors B ⊆ G.services := by
  intro s hs
  rcases (G.mem_validatorNeighbors).1 hs with ⟨_, _, he⟩
  exact G.mem_services_of_mem_edges he

/-- `serviceNeighbors` is monotone in the service set. -/
theorem serviceNeighbors_mono [DecidableEq ιS] [DecidableEq ιV]
    (G : RestakingGraph ιS ιV) {A₁ A₂ : Finset ιS} (h : A₁ ⊆ A₂) :
    G.serviceNeighbors A₁ ⊆ G.serviceNeighbors A₂ := by
  intro v hv
  rcases (G.mem_serviceNeighbors).1 hv with ⟨s, hs, he⟩
  exact (G.mem_serviceNeighbors).2 ⟨s, h hs, he⟩

/-- `serviceNeighbors` distributes over binary unions. -/
theorem serviceNeighbors_union [DecidableEq ιS] [DecidableEq ιV]
    (G : RestakingGraph ιS ιV) (A₁ A₂ : Finset ιS) :
    G.serviceNeighbors (A₁ ∪ A₂) = G.serviceNeighbors A₁ ∪ G.serviceNeighbors A₂ := by
  ext v
  simp only [Finset.mem_union, mem_serviceNeighbors]
  constructor
  · rintro ⟨s, hs | hs, he⟩
    · exact Or.inl ⟨s, hs, he⟩
    · exact Or.inr ⟨s, hs, he⟩
  · rintro (⟨s, hs, he⟩ | ⟨s, hs, he⟩)
    · exact ⟨s, Or.inl hs, he⟩
    · exact ⟨s, Or.inr hs, he⟩

/-- Total stake `σ_{N_G({s})}` restaked in service `s`. -/
def serviceStake [DecidableEq ιS] [DecidableEq ιV] (G : RestakingGraph ιS ιV) (s : ιS) : ℝ :=
  G.stake (G.serviceNeighbors {s})

/-- `serviceStake` equals the stake of `serviceNeighbors {s}`. -/
theorem serviceStake_eq [DecidableEq ιS] [DecidableEq ιV] (G : RestakingGraph ιS ιV) (s : ιS) :
    G.serviceStake s = G.stake (G.serviceNeighbors {s}) := by
  rfl

/-- Total stake restaked in any service is nonnegative. -/
theorem serviceStake_nonneg [DecidableEq ιS] [DecidableEq ιV]
    (G : RestakingGraph ιS ιV) (s : ιS) :
    0 ≤ G.serviceStake s :=
  G.stake_nonneg (G.serviceNeighbors_subset_validators {s})

/-- Induced subgraph `G ↘ D = G[S, V \ D]` after removing validators `D` (`main.tex:605,625`). -/
def deleteValidators [DecidableEq ιV] (G : RestakingGraph ιS ιV) (D : Finset ιV) :
    RestakingGraph ιS ιV where
  services := G.services
  validators := G.validators \ D
  edges := G.edges.filter fun e ↦ e.2 ∉ D
  mem_services_of_mem_edges he := G.mem_services_of_mem_edges (Finset.mem_filter.1 he).1
  mem_validators_of_mem_edges he :=
    Finset.mem_sdiff.2 ⟨G.mem_validators_of_mem_edges (Finset.mem_filter.1 he).1,
      (Finset.mem_filter.1 he).2⟩
  pi := G.pi
  sigma := G.sigma
  alpha := G.alpha
  pi_nonneg hs := G.pi_nonneg hs
  sigma_nonneg hv := G.sigma_nonneg (Finset.mem_sdiff.1 hv).1
  alpha_pos hs := G.alpha_pos hs
  alpha_le_one hs := G.alpha_le_one hs

@[simp]
theorem deleteValidators_services [DecidableEq ιV] (G : RestakingGraph ιS ιV) (D : Finset ιV) :
    (G.deleteValidators D).services = G.services := by
  rfl

@[simp]
theorem deleteValidators_validators [DecidableEq ιV] (G : RestakingGraph ιS ιV) (D : Finset ιV) :
    (G.deleteValidators D).validators = G.validators \ D := by
  rfl

@[simp]
theorem deleteValidators_pi [DecidableEq ιV] (G : RestakingGraph ιS ιV) (D : Finset ιV) :
    (G.deleteValidators D).pi = G.pi := by
  rfl

@[simp]
theorem deleteValidators_sigma [DecidableEq ιV] (G : RestakingGraph ιS ιV) (D : Finset ιV) :
    (G.deleteValidators D).sigma = G.sigma := by
  rfl

@[simp]
theorem deleteValidators_alpha [DecidableEq ιV] (G : RestakingGraph ιS ιV) (D : Finset ιV) :
    (G.deleteValidators D).alpha = G.alpha := by
  rfl

@[simp]
theorem deleteValidators_stake [DecidableEq ιV] (G : RestakingGraph ιS ιV) (D B : Finset ιV) :
    (G.deleteValidators D).stake B = G.stake B := by
  rfl

@[simp]
theorem deleteValidators_profit [DecidableEq ιV] (G : RestakingGraph ιS ιV) (D : Finset ιV)
    (A : Finset ιS) :
    (G.deleteValidators D).profit A = G.profit A := by
  rfl

/-- Edge membership in `G.deleteValidators D`. -/
theorem mem_deleteValidators_edges [DecidableEq ιV] (G : RestakingGraph ιS ιV) (D : Finset ιV)
    {s : ιS} {v : ιV} :
    (s, v) ∈ (G.deleteValidators D).edges ↔ (s, v) ∈ G.edges ∧ v ∉ D := by
  simp [deleteValidators]

/-- Deleting validators removes them from service neighborhoods. -/
theorem serviceNeighbors_deleteValidators [DecidableEq ιS] [DecidableEq ιV]
    (G : RestakingGraph ιS ιV) (D : Finset ιV) (A : Finset ιS) :
    (G.deleteValidators D).serviceNeighbors A = G.serviceNeighbors A \ D := by
  ext v
  simp only [mem_serviceNeighbors, Finset.mem_sdiff, mem_deleteValidators_edges]
  constructor
  · rintro ⟨s, hs, he, hv⟩
    exact ⟨⟨s, hs, he⟩, hv⟩
  · rintro ⟨⟨s, hs, he⟩, hv⟩
    exact ⟨s, hs, he, hv⟩

/-- Deleting `∅` leaves a restaking graph unchanged. -/
@[simp]
theorem deleteValidators_empty [DecidableEq ιV] (G : RestakingGraph ιS ιV) :
    G.deleteValidators ∅ = G := by
  ext <;> simp [deleteValidators]

/-- Sequential validator deletions combine into a union deletion. -/
theorem deleteValidators_deleteValidators [DecidableEq ιV] (G : RestakingGraph ιS ιV)
    (D₁ D₂ : Finset ιV) :
    (G.deleteValidators D₁).deleteValidators D₂ = G.deleteValidators (D₁ ∪ D₂) := by
  ext e
  · rfl
  · simp only [deleteValidators, Finset.mem_sdiff, Finset.mem_union, not_or]
    tauto
  · simp only [deleteValidators, Finset.mem_filter, Finset.mem_union, not_or]
    tauto
  · rfl
  · rfl
  · rfl

/-- Graph obtained by scaling all service corruption profits by a nonnegative factor `c`. -/
def scaleProfit (G : RestakingGraph ιS ιV) (c : ℝ) (hc : 0 ≤ c) : RestakingGraph ιS ιV where
  services := G.services
  validators := G.validators
  edges := G.edges
  mem_services_of_mem_edges := G.mem_services_of_mem_edges
  mem_validators_of_mem_edges := G.mem_validators_of_mem_edges
  pi := fun s ↦ c * G.pi s
  sigma := G.sigma
  alpha := G.alpha
  pi_nonneg hs := mul_nonneg hc (G.pi_nonneg hs)
  sigma_nonneg := G.sigma_nonneg
  alpha_pos := G.alpha_pos
  alpha_le_one := G.alpha_le_one

@[simp]
theorem scaleProfit_services (G : RestakingGraph ιS ιV) (c : ℝ) (hc : 0 ≤ c) :
    (G.scaleProfit c hc).services = G.services := by
  rfl

@[simp]
theorem scaleProfit_validators (G : RestakingGraph ιS ιV) (c : ℝ) (hc : 0 ≤ c) :
    (G.scaleProfit c hc).validators = G.validators := by
  rfl

@[simp]
theorem scaleProfit_edges (G : RestakingGraph ιS ιV) (c : ℝ) (hc : 0 ≤ c) :
    (G.scaleProfit c hc).edges = G.edges := by
  rfl

@[simp]
theorem scaleProfit_pi (G : RestakingGraph ιS ιV) (c : ℝ) (hc : 0 ≤ c) (s : ιS) :
    (G.scaleProfit c hc).pi s = c * G.pi s := by
  rfl

@[simp]
theorem scaleProfit_sigma (G : RestakingGraph ιS ιV) (c : ℝ) (hc : 0 ≤ c) :
    (G.scaleProfit c hc).sigma = G.sigma := by
  rfl

@[simp]
theorem scaleProfit_alpha (G : RestakingGraph ιS ιV) (c : ℝ) (hc : 0 ≤ c) :
    (G.scaleProfit c hc).alpha = G.alpha := by
  rfl

@[simp]
theorem scaleProfit_stake (G : RestakingGraph ιS ιV) (c : ℝ) (hc : 0 ≤ c) (B : Finset ιV) :
    (G.scaleProfit c hc).stake B = G.stake B := by
  rfl

@[simp]
theorem scaleProfit_profit (G : RestakingGraph ιS ιV) (c : ℝ) (hc : 0 ≤ c) (A : Finset ιS) :
    (G.scaleProfit c hc).profit A = c * G.profit A := by
  simp [profit, scaleProfit, Finset.mul_sum]

@[simp]
theorem scaleProfit_serviceNeighbors [DecidableEq ιS] [DecidableEq ιV]
    (G : RestakingGraph ιS ιV) (c : ℝ) (hc : 0 ≤ c) (A : Finset ιS) :
    (G.scaleProfit c hc).serviceNeighbors A = G.serviceNeighbors A := by
  rfl

@[simp]
theorem scaleProfit_validatorNeighbors [DecidableEq ιS] [DecidableEq ιV]
    (G : RestakingGraph ιS ιV) (c : ℝ) (hc : 0 ≤ c) (B : Finset ιV) :
    (G.scaleProfit c hc).validatorNeighbors B = G.validatorNeighbors B := by
  rfl

@[simp]
theorem scaleProfit_serviceStake [DecidableEq ιS] [DecidableEq ιV]
    (G : RestakingGraph ιS ιV) (c : ℝ) (hc : 0 ≤ c) (s : ιS) :
    (G.scaleProfit c hc).serviceStake s = G.serviceStake s := by
  rfl

end BasicOperations

section AttacksAndSecurity

variable {ιS : Type u} {ιV : Type v} [DecidableEq ιS] [DecidableEq ιV]

/-- `(A, B)` is an attacking coalition on `G` (`eq:threat`, `main.tex:597-600`):
`A ⊆ S`, `B ⊆ V`, and for every `s ∈ A`, validators in `B ∩ N_G({s})` control at least an
`α_s` fraction of the total stake restaked in `s`. -/
def IsAttackingCoalition (G : RestakingGraph ιS ιV) (A : Finset ιS) (B : Finset ιV) : Prop :=
  A ⊆ G.services ∧ B ⊆ G.validators ∧
    ∀ s ∈ A, G.stake (B ∩ G.serviceNeighbors {s}) ≥ G.alpha s * G.serviceStake s

/-- Characterization of `IsAttackingCoalition`. -/
theorem isAttackingCoalition_iff (G : RestakingGraph ιS ιV) (A : Finset ιS) (B : Finset ιV) :
    G.IsAttackingCoalition A B ↔
      A ⊆ G.services ∧ B ⊆ G.validators ∧
        ∀ s ∈ A, G.stake (B ∩ G.serviceNeighbors {s}) ≥ G.alpha s * G.serviceStake s :=
  Iff.rfl

/-- Services in an attacking coalition belong to `G.services`. -/
theorem IsAttackingCoalition.services_subset {G : RestakingGraph ιS ιV} {A : Finset ιS}
    {B : Finset ιV} (h : G.IsAttackingCoalition A B) : A ⊆ G.services := h.1

/-- Validators in an attacking coalition belong to `G.validators`. -/
theorem IsAttackingCoalition.validators_subset {G : RestakingGraph ιS ιV} {A : Finset ιS}
    {B : Finset ιV} (h : G.IsAttackingCoalition A B) : B ⊆ G.validators := h.2.1

/-- Threshold inequality for each service in an attacking coalition. -/
theorem IsAttackingCoalition.threshold {G : RestakingGraph ιS ιV} {A : Finset ιS}
    {B : Finset ιV} (h : G.IsAttackingCoalition A B) {s : ιS} (hs : s ∈ A) :
    G.alpha s * G.serviceStake s ≤ G.stake (B ∩ G.serviceNeighbors {s}) := h.2.2 s hs

/-- The empty service set forms an attacking coalition with any subset of validators. -/
theorem isAttackingCoalition_empty (G : RestakingGraph ιS ιV) {B : Finset ιV}
    (hB : B ⊆ G.validators) : G.IsAttackingCoalition ∅ B :=
  ⟨Finset.empty_subset _, hB, fun _ hs ↦ absurd hs (Finset.notMem_empty _)⟩

/-- Enlarging the validator set preserves being an attacking coalition. -/
theorem IsAttackingCoalition.mono_validators {G : RestakingGraph ιS ιV} {A : Finset ιS}
    {B₁ B₂ : Finset ιV} (h : G.IsAttackingCoalition A B₁)
    (h₁₂ : B₁ ⊆ B₂) (h₂ : B₂ ⊆ G.validators) :
    G.IsAttackingCoalition A B₂ := by
  refine ⟨h.1, h₂, fun s hs ↦ ?_⟩
  exact (h.threshold hs).trans <|
    G.stake_mono (Finset.inter_subset_inter_right h₁₂)
      (Finset.inter_subset_left.trans h₂)

/-- Restricting the service set preserves being an attacking coalition. -/
theorem IsAttackingCoalition.mono_services {G : RestakingGraph ιS ιV} {A₁ A₂ : Finset ιS}
    {B : Finset ιV} (h : G.IsAttackingCoalition A₂ B) (h₁₂ : A₁ ⊆ A₂) :
    G.IsAttackingCoalition A₁ B :=
  ⟨h₁₂.trans h.1, h.2.1, fun _ hs ↦ h.threshold (h₁₂ hs)⟩

/-- Union of two attacking coalitions is an attacking coalition. -/
theorem IsAttackingCoalition.union {G : RestakingGraph ιS ιV} {A₁ A₂ : Finset ιS}
    {B₁ B₂ : Finset ιV} (h₁ : G.IsAttackingCoalition A₁ B₁)
    (h₂ : G.IsAttackingCoalition A₂ B₂) :
    G.IsAttackingCoalition (A₁ ∪ A₂) (B₁ ∪ B₂) := by
  have hB : B₁ ∪ B₂ ⊆ G.validators := Finset.union_subset h₁.2.1 h₂.2.1
  refine ⟨Finset.union_subset h₁.1 h₂.1, hB, fun s hs ↦ ?_⟩
  rcases Finset.mem_union.1 hs with hs₁ | hs₂
  · exact (h₁.mono_validators Finset.subset_union_left hB).threshold hs₁
  · exact (h₂.mono_validators Finset.subset_union_right hB).threshold hs₂

/-- Taking all neighbors of `A` always yields an attacking coalition. -/
theorem isAttackingCoalition_of_neighbors_subset {G : RestakingGraph ιS ιV}
    {A : Finset ιS} {B : Finset ιV} (hA : A ⊆ G.services) (hB : B ⊆ G.validators)
    (hN : ∀ s ∈ A, G.serviceNeighbors {s} ⊆ B) :
    G.IsAttackingCoalition A B := by
  refine ⟨hA, hB, fun s hs ↦ ?_⟩
  rw [Finset.inter_eq_right.2 (hN s hs), ← G.serviceStake_eq s]
  have hst : 0 ≤ G.serviceStake s := G.serviceStake_nonneg s
  have hal : G.alpha s ≤ 1 := G.alpha_le_one (hA hs)
  nlinarith

/-- Scaling profits does not change attacking coalitions. -/
theorem scaleProfit_isAttackingCoalition_iff (G : RestakingGraph ιS ιV) (c : ℝ) (hc : 0 ≤ c)
    (A : Finset ιS) (B : Finset ιV) :
    (G.scaleProfit c hc).IsAttackingCoalition A B ↔ G.IsAttackingCoalition A B :=
  Iff.rfl

/-- `(A, B)` is a valid attack on `G` (`eq:balance`, `main.tex:601-604`) if it is an attacking
coalition with strictly positive net profit `π_A > σ_B`. -/
def IsValidAttack (G : RestakingGraph ιS ιV) (A : Finset ιS) (B : Finset ιV) : Prop :=
  G.IsAttackingCoalition A B ∧ G.profit A > G.stake B

/-- Characterization of `IsValidAttack`. -/
theorem isValidAttack_iff (G : RestakingGraph ιS ιV) (A : Finset ιS) (B : Finset ιV) :
    G.IsValidAttack A B ↔ G.IsAttackingCoalition A B ∧ G.profit A > G.stake B :=
  Iff.rfl

/-- A valid attack is an attacking coalition. -/
theorem IsValidAttack.coalition {G : RestakingGraph ιS ιV} {A : Finset ιS} {B : Finset ιV}
    (h : G.IsValidAttack A B) : G.IsAttackingCoalition A B := h.1

/-- A valid attack has strictly greater profit than validator stake. -/
theorem IsValidAttack.profit_gt_stake {G : RestakingGraph ιS ιV} {A : Finset ιS} {B : Finset ιV}
    (h : G.IsValidAttack A B) : G.stake B < G.profit A := h.2

/-- Every valid attack targets a nonempty set of services. -/
theorem IsValidAttack.services_nonempty {G : RestakingGraph ιS ιV} {A : Finset ιS} {B : Finset ιV}
    (h : G.IsValidAttack A B) : A.Nonempty := by
  by_contra hA
  rw [Finset.not_nonempty_iff_eq_empty] at hA
  have hst : 0 ≤ G.stake B := G.stake_nonneg h.coalition.validators_subset
  have hgt := h.profit_gt_stake
  rw [hA, G.profit_empty] at hgt
  linarith

/-- A restaking graph `G` is secure if it admits no valid attacks (`main.tex:605`). -/
def IsSecure (G : RestakingGraph ιS ιV) : Prop :=
  ∀ A B, ¬ G.IsValidAttack A B

/-- Security is equivalent to `π_A ≤ σ_B` for every attacking coalition `(A, B)`. -/
theorem isSecure_iff (G : RestakingGraph ιS ιV) :
    G.IsSecure ↔ ∀ A B, G.IsAttackingCoalition A B → G.profit A ≤ G.stake B := by
  constructor
  · intro h A B hAB
    by_contra hlt
    exact h A B ⟨hAB, lt_of_not_ge hlt⟩
  · intro h A B ⟨hAB, hgt⟩
    exact not_lt_of_ge (h A B hAB) hgt

/-- A secure graph admits no valid attacks. -/
theorem IsSecure.not_isValidAttack {G : RestakingGraph ιS ιV} (h : G.IsSecure)
    (A : Finset ιS) (B : Finset ιV) : ¬ G.IsValidAttack A B :=
  h A B

/-- A restaking graph `G` is secure with `γ`-slack (`eq:slack`, `main.tex:665-668`) if
`(1 + γ) π_A ≤ σ_B` for every attacking coalition `(A, B)`. -/
def IsGammaSlackSecure (G : RestakingGraph ιS ιV) (γ : ℝ) : Prop :=
  ∀ A B, G.IsAttackingCoalition A B → (1 + γ) * G.profit A ≤ G.stake B

/-- Characterization of `IsGammaSlackSecure`. -/
theorem isGammaSlackSecure_iff (G : RestakingGraph ιS ιV) (γ : ℝ) :
    G.IsGammaSlackSecure γ ↔
      ∀ A B, G.IsAttackingCoalition A B → (1 + γ) * G.profit A ≤ G.stake B :=
  Iff.rfl

/-- Applying `γ`-slack security to an attacking coalition. -/
theorem IsGammaSlackSecure.mul_profit_le_stake {G : RestakingGraph ιS ιV} {γ : ℝ}
    (h : G.IsGammaSlackSecure γ) {A : Finset ιS} {B : Finset ιV}
    (hAB : G.IsAttackingCoalition A B) :
    (1 + γ) * G.profit A ≤ G.stake B :=
  h A B hAB

/-- `γ`-slack security with `0 ≤ γ` implies security. -/
theorem IsGammaSlackSecure.isSecure {G : RestakingGraph ιS ιV} {γ : ℝ}
    (h : G.IsGammaSlackSecure γ) (hγ : 0 ≤ γ) : G.IsSecure := by
  rw [isSecure_iff]
  intro A B hAB
  have hp : 0 ≤ G.profit A := G.profit_nonneg hAB.services_subset
  have h1 := h A B hAB
  nlinarith

/-- `γ`-slack security is equivalent to security of `G` with profits scaled by `1 + γ`
(`main.tex:705`). -/
theorem isGammaSlackSecure_iff_scaleProfit_isSecure (G : RestakingGraph ιS ιV)
    {γ : ℝ} (hγ : 0 ≤ 1 + γ) :
    G.IsGammaSlackSecure γ ↔ (G.scaleProfit (1 + γ) hγ).IsSecure := by
  rw [isSecure_iff]
  constructor
  · intro h A B hAB
    rw [scaleProfit_profit, scaleProfit_stake]
    exact h A B hAB
  · intro h A B hAB
    have h' := h A B hAB
    rw [scaleProfit_profit, scaleProfit_stake] at h'
    exact h'

/-- EigenLayer sufficient condition (`eq:EL`, `main.tex:608-613`). -/
def SatisfiesEigenLayer (G : RestakingGraph ιS ιV) : Prop :=
  ∀ v ∈ G.validators,
    ∑ s ∈ G.validatorNeighbors {v}, (G.sigma v / G.serviceStake s) * (G.pi s / G.alpha s) ≤
      G.sigma v

/-- Characterization of `SatisfiesEigenLayer`. -/
theorem satisfiesEigenLayer_iff (G : RestakingGraph ιS ιV) :
    G.SatisfiesEigenLayer ↔
      ∀ v ∈ G.validators,
        ∑ s ∈ G.validatorNeighbors {v}, (G.sigma v / G.serviceStake s) * (G.pi s / G.alpha s) ≤
          G.sigma v :=
  Iff.rfl

/-- Scaled EigenLayer sufficient condition with `γ`-slack (`eq:ELslack`, `main.tex:697-701`). -/
def SatisfiesEigenLayerSlack (G : RestakingGraph ιS ιV) (γ : ℝ) : Prop :=
  ∀ v ∈ G.validators,
    ∑ s ∈ G.validatorNeighbors {v},
      (G.sigma v / G.serviceStake s) * ((1 + γ) * G.pi s / G.alpha s) ≤ G.sigma v

/-- Characterization of `SatisfiesEigenLayerSlack`. -/
theorem satisfiesEigenLayerSlack_iff (G : RestakingGraph ιS ιV) (γ : ℝ) :
    G.SatisfiesEigenLayerSlack γ ↔
      ∀ v ∈ G.validators,
        ∑ s ∈ G.validatorNeighbors {v},
          (G.sigma v / G.serviceStake s) * ((1 + γ) * G.pi s / G.alpha s) ≤ G.sigma v :=
  Iff.rfl

/-- The scaled EigenLayer condition is the EigenLayer condition for scaled profits. -/
theorem satisfiesEigenLayerSlack_iff_scaleProfit (G : RestakingGraph ιS ιV)
    {γ : ℝ} (hγ : 0 ≤ 1 + γ) :
    G.SatisfiesEigenLayerSlack γ ↔ (G.scaleProfit (1 + γ) hγ).SatisfiesEigenLayer :=
  Iff.rfl

end AttacksAndSecurity

section CascadeUnions

variable {ιS : Type u} {ιV : Type v}

/-- Union `⋃_t A_t` of services attacked across a cascade sequence `c`. -/
def cascadeServices [DecidableEq ιS] (c : List (Finset ιS × Finset ιV)) : Finset ιS :=
  c.foldr (fun p acc ↦ p.1 ∪ acc) ∅

/-- Union `⋃_t B_t` of validators participating across a cascade sequence `c`. -/
def cascadeValidators [DecidableEq ιV] (c : List (Finset ιS × Finset ιV)) : Finset ιV :=
  c.foldr (fun p acc ↦ p.2 ∪ acc) ∅

@[simp]
theorem cascadeServices_nil [DecidableEq ιS] :
    cascadeServices ([] : List (Finset ιS × Finset ιV)) = ∅ := by
  rfl

@[simp]
theorem cascadeServices_cons [DecidableEq ιS] (p : Finset ιS × Finset ιV)
    (c : List (Finset ιS × Finset ιV)) :
    cascadeServices (p :: c) = p.1 ∪ cascadeServices c := by
  rfl

@[simp]
theorem cascadeValidators_nil [DecidableEq ιV] :
    cascadeValidators ([] : List (Finset ιS × Finset ιV)) = ∅ := by
  rfl

@[simp]
theorem cascadeValidators_cons [DecidableEq ιV] (p : Finset ιS × Finset ιV)
    (c : List (Finset ιS × Finset ιV)) :
    cascadeValidators (p :: c) = p.2 ∪ cascadeValidators c := by
  rfl

/-- `cascadeServices` distributes over list append. -/
theorem cascadeServices_append [DecidableEq ιS] (c₁ c₂ : List (Finset ιS × Finset ιV)) :
    cascadeServices (c₁ ++ c₂) = cascadeServices c₁ ∪ cascadeServices c₂ := by
  induction c₁ with
  | nil => simp
  | cons p c₁ ih => simp [ih, Finset.union_assoc]

/-- `cascadeValidators` distributes over list append. -/
theorem cascadeValidators_append [DecidableEq ιV] (c₁ c₂ : List (Finset ιS × Finset ιV)) :
    cascadeValidators (c₁ ++ c₂) = cascadeValidators c₁ ∪ cascadeValidators c₂ := by
  induction c₁ with
  | nil => simp
  | cons p c₁ ih => simp [ih, Finset.union_assoc]

/-- Membership in `cascadeServices c`. -/
theorem mem_cascadeServices [DecidableEq ιS] {c : List (Finset ιS × Finset ιV)} {s : ιS} :
    s ∈ cascadeServices c ↔ ∃ p ∈ c, s ∈ p.1 := by
  induction c with
  | nil => simp
  | cons p c ih => simp [ih]

/-- Membership in `cascadeValidators c`. -/
theorem mem_cascadeValidators [DecidableEq ιV] {c : List (Finset ιS × Finset ιV)} {v : ιV} :
    v ∈ cascadeValidators c ↔ ∃ p ∈ c, v ∈ p.2 := by
  induction c with
  | nil => simp
  | cons p c ih => simp [ih]

/-- Profit of a pairwise-disjoint cascade's union of services equals the sum of step profits. -/
theorem profit_cascadeServices_of_pairwise [DecidableEq ιS] (G : RestakingGraph ιS ιV)
    {c : List (Finset ιS × Finset ιV)}
    (hdisj : c.Pairwise (fun p q ↦ Disjoint p.1 q.1)) :
    G.profit (cascadeServices c) = (c.map fun p ↦ G.profit p.1).sum := by
  induction c with
  | nil => simp
  | cons p c ih =>
    rw [List.pairwise_cons] at hdisj
    have hd : Disjoint p.1 (cascadeServices c) := by
      rw [Finset.disjoint_left]
      intro s hs hmem
      rcases mem_cascadeServices.1 hmem with ⟨q, hq, hsq⟩
      exact Finset.disjoint_left.1 (hdisj.1 q hq) hs hsq
    rw [cascadeServices_cons, G.profit_union_of_disjoint hd, List.map_cons, List.sum_cons,
      ih hdisj.2]

/-- Stake of a pairwise-disjoint cascade's union of validators equals the sum of step stakes. -/
theorem stake_cascadeValidators_of_pairwise [DecidableEq ιV] (G : RestakingGraph ιS ιV)
    {c : List (Finset ιS × Finset ιV)}
    (hdisj : c.Pairwise (fun p q ↦ Disjoint p.2 q.2)) :
    G.stake (cascadeValidators c) = (c.map fun p ↦ G.stake p.2).sum := by
  induction c with
  | nil => simp
  | cons p c ih =>
    rw [List.pairwise_cons] at hdisj
    have hd : Disjoint p.2 (cascadeValidators c) := by
      rw [Finset.disjoint_left]
      intro v hv hmem
      rcases mem_cascadeValidators.1 hmem with ⟨q, hq, hvq⟩
      exact Finset.disjoint_left.1 (hdisj.1 q hq) hv hvq
    rw [cascadeValidators_cons, G.stake_union_of_disjoint hd, List.map_cons, List.sum_cons,
      ih hdisj.2]

/-- Set `𝔻_ψ(G)` of initial validator shocks constituting at most a `ψ`-fraction of total stake
(`main.tex:623`). -/
noncomputable def shockSet (G : RestakingGraph ιS ιV) (ψ : ℝ) : Finset (Finset ιV) :=
  G.validators.powerset.filter fun D ↦ G.stake D / G.stake G.validators ≤ ψ

/-- Membership characterization for `shockSet`. -/
theorem mem_shockSet (G : RestakingGraph ιS ιV) (ψ : ℝ) {D : Finset ιV} :
    D ∈ G.shockSet ψ ↔ D ⊆ G.validators ∧ G.stake D / G.stake G.validators ≤ ψ := by
  simp [shockSet]

/-- The empty shock belongs to `shockSet G ψ` whenever `0 ≤ ψ`. -/
theorem empty_mem_shockSet (G : RestakingGraph ιS ιV) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    ∅ ∈ G.shockSet ψ := by
  rw [mem_shockSet]
  exact ⟨Finset.empty_subset _, by simpa using hψ⟩

/-- Monotonicity of `shockSet` in `ψ`. -/
theorem shockSet_mono (G : RestakingGraph ιS ιV) {ψ₁ ψ₂ : ℝ} (h : ψ₁ ≤ ψ₂) :
    G.shockSet ψ₁ ⊆ G.shockSet ψ₂ := by
  intro D hD
  rw [mem_shockSet] at hD ⊢
  exact ⟨hD.1, hD.2.trans h⟩

end CascadeUnions

section CascadesAndGlobalLoss

variable {ιS : Type u} {ιV : Type v} [DecidableEq ιS] [DecidableEq ιV]

/-- A disjoint sequence `(A_1, B_1), ..., (A_T, B_T)` is a valid cascade of attacks `∈ 𝒞(G)`
(`main.tex:618`) if `A_t` are pairwise disjoint, `B_t` are pairwise disjoint, and each `(A_t, B_t)`
is a valid attack on `G ↘ ⋃_{i < t} B_i`. -/
structure IsValidCascade (G : RestakingGraph ιS ιV)
    (c : List (Finset ιS × Finset ιV)) : Prop where
  /-- Attacked service sets are pairwise disjoint across steps. -/
  services_disjoint : c.Pairwise (fun p q ↦ Disjoint p.1 q.1)
  /-- Attacking validator sets are pairwise disjoint across steps. -/
  validators_disjoint : c.Pairwise (fun p q ↦ Disjoint p.2 q.2)
  /-- Each step `(A_t, B_t)` is a valid attack after deleting previously slashed validators. -/
  step_valid : ∀ (i : ℕ) (hi : i < c.length),
    (G.deleteValidators (cascadeValidators (c.take i))).IsValidAttack c[i].1 c[i].2

/-- The empty sequence is always a valid cascade. -/
theorem isValidCascade_nil (G : RestakingGraph ιS ιV) : G.IsValidCascade [] :=
  ⟨List.Pairwise.nil, List.Pairwise.nil, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- A singleton sequence `[(A, B)]` is a valid cascade iff `(A, B)` is a valid attack. -/
theorem isValidCascade_singleton_iff (G : RestakingGraph ιS ιV)
    (A : Finset ιS) (B : Finset ιV) :
    G.IsValidCascade [(A, B)] ↔ G.IsValidAttack A B := by
  constructor
  · intro h
    simpa using h.step_valid 0 (by simp)
  · intro h
    refine ⟨by simp, by simp, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := Nat.lt_one_iff.1 hi
    subst hi0
    simpa using h

/-- All validators appearing in a valid cascade belong to `G.validators`. -/
theorem IsValidCascade.validators_subset {G : RestakingGraph ιS ιV}
    {c : List (Finset ιS × Finset ιV)} (h : G.IsValidCascade c) :
    cascadeValidators c ⊆ G.validators := by
  intro v hv
  rcases mem_cascadeValidators.1 hv with ⟨p, hp, hvp⟩
  rcases List.mem_iff_getElem.1 hp with ⟨i, hi, rfl⟩
  have hsub := (h.step_valid i hi).coalition.validators_subset
  exact (Finset.mem_sdiff.1 (hsub hvp)).1

/-- All services appearing in a valid cascade belong to `G.services`. -/
theorem IsValidCascade.services_subset {G : RestakingGraph ιS ιV}
    {c : List (Finset ιS × Finset ιV)} (h : G.IsValidCascade c) :
    cascadeServices c ⊆ G.services := by
  intro s hs
  rcases mem_cascadeServices.1 hs with ⟨p, hp, hsp⟩
  rcases List.mem_iff_getElem.1 hp with ⟨i, hi, rfl⟩
  exact (h.step_valid i hi).coalition.services_subset hsp

/-- A suffix of a valid cascade is a valid cascade after deleting the prefix validators. -/
theorem IsValidCascade.suffix {G : RestakingGraph ιS ιV}
    {c₁ c₂ : List (Finset ιS × Finset ιV)} (h : G.IsValidCascade (c₁ ++ c₂)) :
    (G.deleteValidators (cascadeValidators c₁)).IsValidCascade c₂ := by
  refine ⟨(List.pairwise_append.1 h.services_disjoint).2.1,
    (List.pairwise_append.1 h.validators_disjoint).2.1, fun i hi ↦ ?_⟩
  have hi' : c₁.length + i < (c₁ ++ c₂).length := by simp [hi]
  have hstep := h.step_valid (c₁.length + i) hi'
  have htake : (c₁ ++ c₂).take (c₁.length + i) = c₁ ++ c₂.take i := by
    simp [List.take_append]
  have hget : (c₁ ++ c₂)[c₁.length + i]'hi' = c₂[i]'hi := by
    simp [List.getElem_append_right]
  rw [htake, cascadeValidators_append, ← G.deleteValidators_deleteValidators, hget] at hstep
  exact hstep

/-- A prefix of a valid cascade is a valid cascade. -/
theorem IsValidCascade.prefix {G : RestakingGraph ιS ιV}
    {c₁ c₂ : List (Finset ιS × Finset ιV)} (h : G.IsValidCascade (c₁ ++ c₂)) :
    G.IsValidCascade c₁ := by
  refine ⟨(List.pairwise_append.1 h.services_disjoint).1,
    (List.pairwise_append.1 h.validators_disjoint).1, fun i hi ↦ ?_⟩
  have hi' : i < (c₁ ++ c₂).length := by simp; omega
  have hstep := h.step_valid i hi'
  have htake : (c₁ ++ c₂).take i = c₁.take i := List.take_append_of_le_length hi.le
  have hget : (c₁ ++ c₂)[i]'hi' = c₁[i]'hi := List.getElem_append_left hi
  rw [htake, hget] at hstep
  exact hstep

/-- Set of actual total lost-stake fractions `(σ_D + σ_{⋃ B_t}) / σ_V` achievable from a shock
`D ∈ 𝔻_ψ(G)` followed by a valid cascade on `G ↘ D`. -/
def achievedLossSet (G : RestakingGraph ιS ιV) (ψ : ℝ) : Set ℝ :=
  { r | ∃ D ∈ G.shockSet ψ, ∃ c, (G.deleteValidators D).IsValidCascade c ∧
      r = (G.stake D + G.stake (cascadeValidators c)) / G.stake G.validators }

/-- Set of cascading lost-stake fractions `σ_{⋃ B_t} / σ_V` achievable from a shock
`D ∈ 𝔻_ψ(G)` followed by a valid cascade on `G ↘ D` (`eq:multiplier`, `main.tex:629`). -/
def achievedCascadeLossSet (G : RestakingGraph ιS ιV) (ψ : ℝ) : Set ℝ :=
  { r | ∃ D ∈ G.shockSet ψ, ∃ c, (G.deleteValidators D).IsValidCascade c ∧
      r = G.stake (cascadeValidators c) / G.stake G.validators }

/-- `achievedLossSet` is finite because `D` and `⋃ B_t` range over subsets of `G.validators`. -/
theorem achievedLossSet_finite (G : RestakingGraph ιS ιV) (ψ : ℝ) :
    (G.achievedLossSet ψ).Finite := by
  let f : Finset ιV × Finset ιV → ℝ :=
    fun p ↦ (G.stake p.1 + G.stake p.2) / G.stake G.validators
  refine ((G.validators.powerset ×ˢ G.validators.powerset).finite_toSet.image f).subset ?_
  rintro r ⟨D, hD, c, hc, rfl⟩
  refine ⟨(D, cascadeValidators c), ?_, rfl⟩
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
  exact ⟨((G.mem_shockSet ψ).1 hD).1,
    hc.validators_subset.trans Finset.sdiff_subset⟩

/-- `achievedCascadeLossSet` is finite because `⋃ B_t` ranges over subsets of `G.validators`. -/
theorem achievedCascadeLossSet_finite (G : RestakingGraph ιS ιV) (ψ : ℝ) :
    (G.achievedCascadeLossSet ψ).Finite := by
  let f : Finset ιV → ℝ := fun B ↦ G.stake B / G.stake G.validators
  refine (G.validators.powerset.finite_toSet.image f).subset ?_
  rintro r ⟨D, _, c, hc, rfl⟩
  refine ⟨cascadeValidators c, ?_, rfl⟩
  rw [Finset.mem_coe, Finset.mem_powerset]
  exact hc.validators_subset.trans Finset.sdiff_subset

/-- `achievedLossSet` is nonempty whenever `0 ≤ ψ`. -/
theorem achievedLossSet_nonempty (G : RestakingGraph ιS ιV) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    (G.achievedLossSet ψ).Nonempty :=
  ⟨0, ∅, G.empty_mem_shockSet hψ, [], isValidCascade_nil _, by simp⟩

/-- `achievedCascadeLossSet` is nonempty whenever `0 ≤ ψ`. -/
theorem achievedCascadeLossSet_nonempty (G : RestakingGraph ιS ιV) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    (G.achievedCascadeLossSet ψ).Nonempty :=
  ⟨0, ∅, G.empty_mem_shockSet hψ, [], isValidCascade_nil _, by simp⟩

/-- Worst-case total fraction of stake lost (actual shock `D` plus cascade `⋃ B_t`),
matching `main.tex:632,717,722,776` (`R_ψ(G) ≤ 1`, `R_1(G) = 1`). -/
noncomputable def worstCaseLoss (G : RestakingGraph ιS ιV) (ψ : ℝ) : ℝ :=
  sSup (G.achievedLossSet ψ)

/-- Literal worst-case loss formula `ψ + max_{D, c} σ_{⋃ B_t} / σ_V` from `eq:multiplier`
(`main.tex:629`). -/
noncomputable def literalWorstCaseLoss (G : RestakingGraph ιS ιV) (ψ : ℝ) : ℝ :=
  ψ + sSup (G.achievedCascadeLossSet ψ)

/-- Every achieved loss is at most `worstCaseLoss`. -/
theorem le_worstCaseLoss_of_cascade (G : RestakingGraph ιS ιV) {ψ : ℝ}
    {D : Finset ιV} (hD : D ∈ G.shockSet ψ)
    {c : List (Finset ιS × Finset ιV)} (hc : (G.deleteValidators D).IsValidCascade c) :
    (G.stake D + G.stake (cascadeValidators c)) / G.stake G.validators ≤ G.worstCaseLoss ψ :=
  le_csSup (G.achievedLossSet_finite ψ).bddAbove ⟨D, hD, c, hc, rfl⟩

/-- Every achieved cascade loss plus `ψ` is at most `literalWorstCaseLoss`. -/
theorem le_literalWorstCaseLoss_of_cascade (G : RestakingGraph ιS ιV) {ψ : ℝ}
    {D : Finset ιV} (hD : D ∈ G.shockSet ψ)
    {c : List (Finset ιS × Finset ιV)} (hc : (G.deleteValidators D).IsValidCascade c) :
    ψ + G.stake (cascadeValidators c) / G.stake G.validators ≤ G.literalWorstCaseLoss ψ :=
  add_le_add_right (le_csSup (G.achievedCascadeLossSet_finite ψ).bddAbove ⟨D, hD, c, hc, rfl⟩) ψ

/-- `ψ ≤ literalWorstCaseLoss G ψ` whenever `0 ≤ ψ`. -/
theorem le_literalWorstCaseLoss (G : RestakingGraph ιS ιV) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    ψ ≤ G.literalWorstCaseLoss ψ := by
  have h := G.le_literalWorstCaseLoss_of_cascade (G.empty_mem_shockSet hψ) (isValidCascade_nil _)
  simpa using h

/-- Strict upper bound criterion for `literalWorstCaseLoss`. -/
theorem literalWorstCaseLoss_lt_of_forall (G : RestakingGraph ιS ιV) {ψ M : ℝ} (hψ : 0 ≤ ψ)
    (h : ∀ D ∈ G.shockSet ψ, ∀ c, (G.deleteValidators D).IsValidCascade c →
      ψ + G.stake (cascadeValidators c) / G.stake G.validators < M) :
    G.literalWorstCaseLoss ψ < M := by
  have hlt : sSup (G.achievedCascadeLossSet ψ) < M - ψ := by
    rw [(G.achievedCascadeLossSet_finite ψ).csSup_lt_iff (G.achievedCascadeLossSet_nonempty hψ)]
    rintro r ⟨D, hD, c, hc, rfl⟩
    linarith [h D hD c hc]
  unfold literalWorstCaseLoss
  linarith

/-- Non-strict upper bound criterion for `worstCaseLoss`. -/
theorem worstCaseLoss_le_of_forall (G : RestakingGraph ιS ιV) {ψ M : ℝ} (hψ : 0 ≤ ψ)
    (h : ∀ D ∈ G.shockSet ψ, ∀ c, (G.deleteValidators D).IsValidCascade c →
      (G.stake D + G.stake (cascadeValidators c)) / G.stake G.validators ≤ M) :
    G.worstCaseLoss ψ ≤ M := by
  refine csSup_le (G.achievedLossSet_nonempty hψ) ?_
  rintro r ⟨D, hD, c, hc, rfl⟩
  exact h D hD c hc

/-- `worstCaseLoss G ψ ≤ literalWorstCaseLoss G ψ` whenever `0 ≤ ψ`. -/
theorem worstCaseLoss_le_literalWorstCaseLoss (G : RestakingGraph ιS ιV) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    G.worstCaseLoss ψ ≤ G.literalWorstCaseLoss ψ := by
  refine G.worstCaseLoss_le_of_forall hψ fun D hD c hc ↦ ?_
  have hDψ : G.stake D / G.stake G.validators ≤ ψ := ((G.mem_shockSet ψ).1 hD).2
  have hle := G.le_literalWorstCaseLoss_of_cascade hD hc
  rw [add_div]
  linarith

/-- `worstCaseLoss G ψ ≤ 1` whenever `0 ≤ ψ` and `0 < G.stake G.validators`. -/
theorem worstCaseLoss_le_one (G : RestakingGraph ιS ιV) {ψ : ℝ} (hψ : 0 ≤ ψ)
    (hV : 0 < G.stake G.validators) :
    G.worstCaseLoss ψ ≤ 1 := by
  refine G.worstCaseLoss_le_of_forall hψ fun D hD c hc ↦ ?_
  have hDsub : D ⊆ G.validators := ((G.mem_shockSet ψ).1 hD).1
  have hBsub : cascadeValidators c ⊆ G.validators \ D := hc.validators_subset
  have hdisj : Disjoint D (cascadeValidators c) :=
    Finset.disjoint_left.2 fun v hv hvc ↦ (Finset.mem_sdiff.1 (hBsub hvc)).2 hv
  have hunion : D ∪ cascadeValidators c ⊆ G.validators :=
    Finset.union_subset hDsub (hBsub.trans Finset.sdiff_subset)
  have hle : G.stake D + G.stake (cascadeValidators c) ≤ G.stake G.validators := by
    rw [← G.stake_union_of_disjoint hdisj]
    exact G.stake_mono hunion (Finset.Subset.refl _)
  exact (div_le_one hV).2 hle

/-- Monotonicity of `sSup (G.achievedCascadeLossSet ψ)` in `ψ`. -/
theorem sSup_achievedCascadeLossSet_mono (G : RestakingGraph ιS ιV) {ψ₁ ψ₂ : ℝ}
    (hψ₁ : 0 ≤ ψ₁) (h : ψ₁ ≤ ψ₂) :
    sSup (G.achievedCascadeLossSet ψ₁) ≤ sSup (G.achievedCascadeLossSet ψ₂) := by
  refine csSup_le_csSup (G.achievedCascadeLossSet_finite ψ₂).bddAbove
    (G.achievedCascadeLossSet_nonempty hψ₁) ?_
  rintro r ⟨D, hD, c, hc, rfl⟩
  exact ⟨D, G.shockSet_mono h hD, c, hc, rfl⟩

/-- `literalWorstCaseLoss` is strictly increasing in `ψ` for `0 ≤ ψ₁ < ψ₂`. -/
theorem literalWorstCaseLoss_strictMono (G : RestakingGraph ιS ιV) {ψ₁ ψ₂ : ℝ}
    (hψ₁ : 0 ≤ ψ₁) (h : ψ₁ < ψ₂) :
    G.literalWorstCaseLoss ψ₁ < G.literalWorstCaseLoss ψ₂ := by
  unfold literalWorstCaseLoss
  have hmono := G.sSup_achievedCascadeLossSet_mono hψ₁ h.le
  linarith

end CascadesAndGlobalLoss

section CascadeDepth

variable {ιS : Type u} {ιV : Type v}

/-- Validator set `B_j` at step `j` of a cascade starting from initial shock `B_0`:
`stepValidators B₀ c 0 = B₀` and `stepValidators B₀ c (t + 1) = c[t].2`. -/
def stepValidators (B₀ : Finset ιV) (c : List (Finset ιS × Finset ιV)) : ℕ → Finset ιV
  | 0 => B₀
  | t + 1 => (c.getD t (∅, ∅)).2

@[simp]
theorem stepValidators_zero (B₀ : Finset ιV) (c : List (Finset ιS × Finset ιV)) :
    stepValidators B₀ c 0 = B₀ := by
  rfl

/-- For `t < c.length`, `stepValidators B₀ c (t + 1) = c[t].2`. -/
theorem stepValidators_succ (B₀ : Finset ιV) (c : List (Finset ιS × Finset ιV))
    {t : ℕ} (ht : t < c.length) :
    stepValidators B₀ c (t + 1) = c[t].2 := by
  simp [stepValidators, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]

/-- A valid cascade `c = [(A_1, B_1), ..., (A_T, B_T)]` on `G ↘ B_0` has reference depth `k`
(`main.tex:984-988`) if `k = max { i ∈ [T] | ∃ t ∈ [T], i ≤ t ∧ N_G(A_t) ∩ B_{t - i} ≠ ∅ }`. -/
structure HasReferenceDepth [DecidableEq ιS] [DecidableEq ιV] (G : RestakingGraph ιS ιV)
    (B₀ : Finset ιV) (c : List (Finset ιS × Finset ιV)) (k : ℕ) : Prop where
  /-- Reference depth is at least `1`. -/
  one_le : 1 ≤ k
  /-- Reference depth is at most the cascade length `T`. -/
  le_length : k ≤ c.length
  /-- The maximum distance `k` is attained at some step `t ∈ [T]`. -/
  attained : ∃ (t : ℕ) (ht : t < c.length), k ≤ t + 1 ∧
    (G.serviceNeighbors c[t].1 ∩ stepValidators B₀ c (t + 1 - k)).Nonempty
  /-- No step `t ∈ [T]` depends on a validator set more than `k` steps earlier. -/
  le_of_nonempty : ∀ (i t : ℕ) (ht : t < c.length), 1 ≤ i → i ≤ t + 1 →
    (G.serviceNeighbors c[t].1 ∩ stepValidators B₀ c (t + 1 - i)).Nonempty → i ≤ k

/-- If a cascade has reference depth `k`, then `N_G(A_{t+1})` is disjoint from `B_u` whenever
`u + k < t + 1`. -/
theorem HasReferenceDepth.disjoint_of_add_lt [DecidableEq ιS] [DecidableEq ιV]
    {G : RestakingGraph ιS ιV} {B₀ : Finset ιV}
    {c : List (Finset ιS × Finset ιV)} {k : ℕ} (h : G.HasReferenceDepth B₀ c k)
    {t u : ℕ} (ht : t < c.length) (huk : u + k < t + 1) :
    Disjoint (G.serviceNeighbors c[t].1) (stepValidators B₀ c u) := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hnonempty : (G.serviceNeighbors c[t].1 ∩ stepValidators B₀ c u).Nonempty :=
    Finset.nonempty_iff_ne_empty.2 hne
  have hi1 : 1 ≤ t + 1 - u := by omega
  have hi2 : t + 1 - u ≤ t + 1 := Nat.sub_le _ _
  have hsub : t + 1 - (t + 1 - u) = u := by omega
  rw [← hsub] at hnonempty
  have hle := h.le_of_nonempty (t + 1 - u) t ht hi1 hi2 hnonempty
  omega

end CascadeDepth

end RestakingGraph

end Papers.arxiv_2407_21785
