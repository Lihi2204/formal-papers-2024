module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Genis Mendoza, Pablo R.
   Baldivieso-Monasterios, Dario Bauso, George Konstantopoulos, "A Coalitional Game for
   Demand-Side Management in a Low-Voltage Resistive Micro-Grid with Multiple Electricity
   Retailers", arXiv:2407.10144v1, https://arxiv.org/abs/2407.10144. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.SpanningTreeGame
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions and System Model (`arXiv:2407.10144` Sections I–III)

This module provides the shared definitions and basic simplification lemmas for the micro-grid
coalitional demand-side management model of Genis Mendoza, Baldivieso-Monasterios, Bauso, and
Konstantopoulos (`arXiv:2407.10144`):

* **Coalitional setting (Section II-A)**: `IsRetailerConsumerPartition`, `retailerCoalition`
  (Definition 1), `IsCoalitionCovering` (Assumption 1), `LiteralAssumption2Part1` and
  `LiteralAssumption2Part2`, repaired `IsViableCoalitions` (Assumption 2), and
  `IsViableCoalitionSubset` (Equation (3)).
* **Profits, admissibility, and Stackelberg optimization (Section I, II-B, III-C)**:
  `retailerProfit`, `consumerProfit`, `IsAdmissibleCost`, `IsAdmissibleUtility` (Assumption 3),
  `IsAdmissibleCostOn`, `IsAdmissibleUtilityOn`, `retailerQuadCost`, `consumerPowerUtil`
  (Equations (4a)–(4b)), `retailerPowerLimitSatisfied` (Equation (2)), `bestResponseSet`,
  `IsTwoPlayerStackelbergEquilibrium`, `IsConsumerBestResponse`, `IsRetailerOptimal`,
  `IsMicroGridStackelbergEquilibrium` (Equations (1a)–(1b)), and coalition-assignment maps
  `consumerPartFromChoice` / `coalitionFromChoice` (Algorithm 1).

## Source correspondence

* `root.tex`: Section I (`root.tex:137`), Definition 1
  (`p4def:coal`), Assumption 1 (`p4ass:union`), Assumption 2 (`p4ass:coalcond`), Assumption 3
  (`assum:costs`), Equations (1)–(2) (`p4eq:opt_mi`, `p4eq:powerlimit`), Equations (4a)–(4b)
  (`eq:cost_util`), Algorithm 1 (`p4alg:alg1`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2407_10144

section CoalitionalSetting

variable {N : Type*}

/-- A partition of the finite player set `N` into disjoint sets of retailers `R` and consumers
`B` covering all of `N` (Section II-A). -/
def IsRetailerConsumerPartition [Fintype N] [DecidableEq N] (R B : Finset N) : Prop :=
  R ∪ B = Finset.univ ∧ Disjoint R B

lemma isRetailerConsumerPartition_def [Fintype N] [DecidableEq N] (R B : Finset N) :
    IsRetailerConsumerPartition R B = (R ∪ B = Finset.univ ∧ Disjoint R B) := by
  rfl

@[simp]
lemma isRetailerConsumerPartition_iff [Fintype N] [DecidableEq N] {R B : Finset N} :
    IsRetailerConsumerPartition R B ↔ R ∪ B = Finset.univ ∧ Disjoint R B := by
  rfl

/-- Definition 1 (`p4def:coal`): the coalition `S_r := {r} ∪ B_r` formed by retailer `r` and a
consumer subset `B_r`. -/
def retailerCoalition [DecidableEq N] (r : N) (B_r : Finset N) : Finset N :=
  insert r B_r

lemma retailerCoalition_def [DecidableEq N] (r : N) (B_r : Finset N) :
    retailerCoalition r B_r = insert r B_r := by
  rfl

@[simp]
lemma mem_retailerCoalition_iff [DecidableEq N] {r x : N} {B_r : Finset N} :
    x ∈ retailerCoalition r B_r ↔ x = r ∨ x ∈ B_r := by
  simp [retailerCoalition_def]

lemma root_mem_retailerCoalition [DecidableEq N] (r : N) (B_r : Finset N) :
    r ∈ retailerCoalition r B_r := by
  simp [retailerCoalition_def]

/-- Assumption 1 (`p4ass:union`): the family `{S_r}_{r ∈ R}` covers all players `N`. -/
def IsCoalitionCovering [Fintype N] [DecidableEq N] (R : Finset N) (S : N → Finset N) : Prop :=
  R.biUnion S = Finset.univ

lemma isCoalitionCovering_def [Fintype N] [DecidableEq N] (R : Finset N) (S : N → Finset N) :
    IsCoalitionCovering R S = (R.biUnion S = Finset.univ) := by
  rfl

@[simp]
lemma isCoalitionCovering_iff [Fintype N] [DecidableEq N] {R : Finset N} {S : N → Finset N} :
    IsCoalitionCovering R S ↔ R.biUnion S = Finset.univ := by
  rfl

/-- Literal compiled Assumption 2 part (1) (`p4eq:nosellers`): for `r ∈ R` and `s ∈ R \ {r}`,
`S_r ∩ (R \ {s}) = ∅`. -/
def LiteralAssumption2Part1 [DecidableEq N] (R : Finset N) (S : N → Finset N) : Prop :=
  ∀ r ∈ R, ∀ s ∈ R.erase r, Disjoint (S r) (R.erase s)

lemma literalAssumption2Part1_def [DecidableEq N] (R : Finset N) (S : N → Finset N) :
    LiteralAssumption2Part1 R S = (∀ r ∈ R, ∀ s ∈ R.erase r, Disjoint (S r) (R.erase s)) := by
  rfl

/-- Literal compiled Assumption 2 part (2) (`p4eq:nooverlap`): for all `r, s ∈ R`,
`S_r ∩ S_s = ∅` (missing `r ≠ s`). -/
def LiteralAssumption2Part2 (R : Finset N) (S : N → Finset N) : Prop :=
  ∀ r ∈ R, ∀ s ∈ R, Disjoint (S r) (S s)

lemma literalAssumption2Part2_def (R : Finset N) (S : N → Finset N) :
    LiteralAssumption2Part2 R S = (∀ r ∈ R, ∀ s ∈ R, Disjoint (S r) (S s)) := by
  rfl

/-- Repaired Assumption 2 (`p4ass:coalcond`): each retailer coalition contains exactly its own
retailer `r` from `R` (`S_r ∩ R = {r}`) and coalitions of distinct retailers are disjoint. -/
def IsViableCoalitions [DecidableEq N] (R : Finset N) (S : N → Finset N) : Prop :=
  (∀ r ∈ R, S r ∩ R = {r}) ∧ ∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (S r) (S s)

lemma isViableCoalitions_def [DecidableEq N] (R : Finset N) (S : N → Finset N) :
    IsViableCoalitions R S =
      ((∀ r ∈ R, S r ∩ R = {r}) ∧ ∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (S r) (S s)) := by
  rfl

@[simp]
lemma isViableCoalitions_iff [DecidableEq N] {R : Finset N} {S : N → Finset N} :
    IsViableCoalitions R S ↔
      (∀ r ∈ R, S r ∩ R = {r}) ∧ ∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (S r) (S s) := by
  rfl

/-- Viability predicate for an arbitrary subset `X ⊆ N`: `X` is a viable single-retailer coalition
iff `|X ∩ R| = 1` (Section III-A, Equation (3)). -/
def IsViableCoalitionSubset [DecidableEq N] (R X : Finset N) : Prop :=
  (X ∩ R).card = 1

lemma isViableCoalitionSubset_def [DecidableEq N] (R X : Finset N) :
    IsViableCoalitionSubset R X = ((X ∩ R).card = 1) := by
  rfl

@[simp]
lemma isViableCoalitionSubset_iff [DecidableEq N] {R X : Finset N} :
    IsViableCoalitionSubset R X ↔ (X ∩ R).card = 1 := by
  rfl

end CoalitionalSetting

section ProfitsAndStackelberg

variable {N : Type*}

/-- Retailer profit function `Π_r(S_r, λ_r, P) = λ_r * P - C_r((1 + α_r^{loss}) * P, S_r)`
(Section II-B). -/
def retailerProfit (C_r : ℝ → Finset N → ℝ) (α_loss : ℝ) (S_r : Finset N) (lam P : ℝ) : ℝ :=
  lam * P - C_r ((1 + α_loss) * P) S_r

lemma retailerProfit_def (C_r : ℝ → Finset N → ℝ) (α_loss : ℝ) (S_r : Finset N) (lam P : ℝ) :
    retailerProfit C_r α_loss S_r lam P = lam * P - C_r ((1 + α_loss) * P) S_r := by
  rfl

@[simp]
lemma retailerProfit_apply (C_r : ℝ → Finset N → ℝ) (α_loss : ℝ) (S_r : Finset N) (lam P : ℝ) :
    retailerProfit C_r α_loss S_r lam P = lam * P - C_r ((1 + α_loss) * P) S_r := by
  rfl

/-- Consumer profit function `Π_b(ζ, r) = U_b(ζ, r) - λ_r * ζ` (Section II-B). -/
def consumerProfit (U_b : ℝ → N → ℝ) (ζ lam_r : ℝ) (r : N) : ℝ :=
  U_b ζ r - lam_r * ζ

lemma consumerProfit_def (U_b : ℝ → N → ℝ) (ζ lam_r : ℝ) (r : N) :
    consumerProfit U_b ζ lam_r r = U_b ζ r - lam_r * ζ := by
  rfl

@[simp]
lemma consumerProfit_apply (U_b : ℝ → N → ℝ) (ζ lam_r : ℝ) (r : N) :
    consumerProfit U_b ζ lam_r r = U_b ζ r - lam_r * ζ := by
  rfl

/-- Assumption 3 (`assum:costs`), cost clause (literal global form on `ℝ`): a cost function is
continuous, monotonically increasing, and convex on `ℝ`. -/
def IsAdmissibleCost (C : ℝ → ℝ) : Prop :=
  Continuous C ∧ Monotone C ∧ ConvexOn ℝ Set.univ C

lemma isAdmissibleCost_def (C : ℝ → ℝ) :
    IsAdmissibleCost C = (Continuous C ∧ Monotone C ∧ ConvexOn ℝ Set.univ C) := by
  rfl

/-- Assumption 3 (`assum:costs`), utility clause (literal global form on `ℝ`): a utility function
is continuous, monotonically increasing, and concave on `ℝ`. -/
def IsAdmissibleUtility (U : ℝ → ℝ) : Prop :=
  Continuous U ∧ Monotone U ∧ ConcaveOn ℝ Set.univ U

lemma isAdmissibleUtility_def (U : ℝ → ℝ) :
    IsAdmissibleUtility U = (Continuous U ∧ Monotone U ∧ ConcaveOn ℝ Set.univ U) := by
  rfl

/-- Domain-restricted cost admissibility on `D ⊆ ℝ` (repair of Assumption 3 / Lemma 1 on
nonnegative power domain `D = [0, ∞)`). -/
def IsAdmissibleCostOn (C : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ContinuousOn C D ∧ MonotoneOn C D ∧ ConvexOn ℝ D C

lemma isAdmissibleCostOn_def (C : ℝ → ℝ) (D : Set ℝ) :
    IsAdmissibleCostOn C D = (ContinuousOn C D ∧ MonotoneOn C D ∧ ConvexOn ℝ D C) := by
  rfl

/-- Domain-restricted utility admissibility on `D ⊆ ℝ` (repair of Assumption 3 / Lemma 1 on
nonnegative power domain `D = [0, ∞)`). -/
def IsAdmissibleUtilityOn (U : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ContinuousOn U D ∧ MonotoneOn U D ∧ ConcaveOn ℝ D U

lemma isAdmissibleUtilityOn_def (U : ℝ → ℝ) (D : Set ℝ) :
    IsAdmissibleUtilityOn U D = (ContinuousOn U D ∧ MonotoneOn U D ∧ ConcaveOn ℝ D U) := by
  rfl

/-- Specific retailer cost function `C(P, S_r) = α_r (λ P)^2 + ν(S_r)` (Equation (4a),
`p4eq:cost`). -/
def retailerQuadCost (α_r lam : ℝ) (ν : Finset N → ℝ) (P : ℝ) (S_r : Finset N) : ℝ :=
  α_r * (lam * P) ^ 2 + ν S_r

lemma retailerQuadCost_def (α_r lam : ℝ) (ν : Finset N → ℝ) (P : ℝ) (S_r : Finset N) :
    retailerQuadCost α_r lam ν P S_r = α_r * (lam * P) ^ 2 + ν S_r := by
  rfl

@[simp]
lemma retailerQuadCost_apply (α_r lam : ℝ) (ν : Finset N → ℝ) (P : ℝ) (S_r : Finset N) :
    retailerQuadCost α_r lam ν P S_r = α_r * (lam * P) ^ 2 + ν S_r := by
  rfl

/-- Specific consumer utility function `U(P^d_b, r) = α_b (P^d_b)^{1/6} + κ_r δ_b^r - ω(r, b)`
(Equation (4b), `p4eq:util`). -/
noncomputable def consumerPowerUtil (α_b κ_r δ_b : ℝ) (ω : N → N → ℝ) (ζ : ℝ) (r b : N) : ℝ :=
  α_b * ζ ^ (1 / 6 : ℝ) + κ_r * δ_b - ω r b

lemma consumerPowerUtil_def (α_b κ_r δ_b : ℝ) (ω : N → N → ℝ) (ζ : ℝ) (r b : N) :
    consumerPowerUtil α_b κ_r δ_b ω ζ r b =
      α_b * ζ ^ (1 / 6 : ℝ) + κ_r * δ_b - ω r b := by
  rfl

@[simp]
lemma consumerPowerUtil_apply (α_b κ_r δ_b : ℝ) (ω : N → N → ℝ) (ζ : ℝ) (r b : N) :
    consumerPowerUtil α_b κ_r δ_b ω ζ r b =
      α_b * ζ ^ (1 / 6 : ℝ) + κ_r * δ_b - ω r b := by
  rfl

/-- Generation capacity constraint (`p4eq:powerlimit`, Equation (2)):
`(1 + α_r^{loss}) * |∑ b ∈ S_r, P^d_b| ≤ P_r^{max}`. -/
def retailerPowerLimitSatisfied (α_loss P_max : ℝ) (P_d : N → ℝ) (S_r : Finset N) : Prop :=
  (1 + α_loss) * |∑ b ∈ S_r, P_d b| ≤ P_max

lemma retailerPowerLimitSatisfied_def (α_loss P_max : ℝ) (P_d : N → ℝ) (S_r : Finset N) :
    retailerPowerLimitSatisfied α_loss P_max P_d S_r =
      ((1 + α_loss) * |∑ b ∈ S_r, P_d b| ≤ P_max) := by
  rfl

@[simp]
lemma retailerPowerLimitSatisfied_iff (α_loss P_max : ℝ) (P_d : N → ℝ) (S_r : Finset N) :
    retailerPowerLimitSatisfied α_loss P_max P_d S_r ↔
      (1 + α_loss) * |∑ b ∈ S_r, P_d b| ≤ P_max := by
  rfl

/-- Follower best-response set `Q_2(h_1) = arg max_{h_2 ∈ H_2} u_2(h_1, h_2)` (Section I
Notation and definitions, `root.tex:137`). -/
def bestResponseSet {H₁ H₂ : Type*} (u₂ : H₁ → H₂ → ℝ) (h₁ : H₁) : Set H₂ :=
  {h₂ | ∀ h₂' : H₂, u₂ h₁ h₂' ≤ u₂ h₁ h₂}

lemma bestResponseSet_def {H₁ H₂ : Type*} (u₂ : H₁ → H₂ → ℝ) (h₁ : H₁) :
    bestResponseSet u₂ h₁ = {h₂ | ∀ h₂' : H₂, u₂ h₁ h₂' ≤ u₂ h₁ h₂} := by
  rfl

@[simp]
lemma mem_bestResponseSet_iff {H₁ H₂ : Type*} {u₂ : H₁ → H₂ → ℝ} {h₁ : H₁} {h₂ : H₂} :
    h₂ ∈ bestResponseSet u₂ h₁ ↔ ∀ h₂' : H₂, u₂ h₁ h₂' ≤ u₂ h₁ h₂ := by
  rfl

/-- Two-player Stackelberg equilibrium `(h_1^S, h_2^S)` for leader player 1: `h_2^S ∈ Q_2(h_1^S)`
and `u_1(h_1^S, h_2^S) ≥ u_1(h_1, h_2)` for all `h_1 ∈ H_1` and `h_2 ∈ Q_2(h_1)` (`root.tex:137`).
-/
def IsTwoPlayerStackelbergEquilibrium {H₁ H₂ : Type*} (u₁ u₂ : H₁ → H₂ → ℝ)
    (h₁S : H₁) (h₂S : H₂) : Prop :=
  h₂S ∈ bestResponseSet u₂ h₁S ∧
    ∀ h₁ : H₁, ∀ h₂ ∈ bestResponseSet u₂ h₁, u₁ h₁ h₂ ≤ u₁ h₁S h₂S

lemma isTwoPlayerStackelbergEquilibrium_def {H₁ H₂ : Type*} (u₁ u₂ : H₁ → H₂ → ℝ)
    (h₁S : H₁) (h₂S : H₂) :
    IsTwoPlayerStackelbergEquilibrium u₁ u₂ h₁S h₂S =
      (h₂S ∈ bestResponseSet u₂ h₁S ∧
        ∀ h₁ : H₁, ∀ h₂ ∈ bestResponseSet u₂ h₁, u₁ h₁ h₂ ≤ u₁ h₁S h₂S) := by
  rfl

@[simp]
lemma isTwoPlayerStackelbergEquilibrium_iff {H₁ H₂ : Type*} {u₁ u₂ : H₁ → H₂ → ℝ}
    {h₁S : H₁} {h₂S : H₂} :
    IsTwoPlayerStackelbergEquilibrium u₁ u₂ h₁S h₂S ↔
      h₂S ∈ bestResponseSet u₂ h₁S ∧
        ∀ h₁ : H₁, ∀ h₂ ∈ bestResponseSet u₂ h₁, u₁ h₁ h₂ ≤ u₁ h₁S h₂S := by
  rfl

/-- Consumer best-response optimality for Equation (1b) (`p4eq:optcons_mi`): `(r*, ζ*)` maximizes
`Π_b(ζ, r)` over `r ∈ R` and `ζ ∈ [ζ_min, ζ_max]`. -/
def IsConsumerBestResponse (U_b : ℝ → N → ℝ) (ζ_min ζ_max : ℝ) (lam : N → ℝ) (R : Finset N)
    (r_star : N) (ζ_star : ℝ) : Prop :=
  r_star ∈ R ∧ ζ_star ∈ Set.Icc ζ_min ζ_max ∧
    ∀ r ∈ R, ∀ ζ ∈ Set.Icc ζ_min ζ_max,
      consumerProfit U_b ζ (lam r) r ≤ consumerProfit U_b ζ_star (lam r_star) r_star

lemma isConsumerBestResponse_def (U_b : ℝ → N → ℝ) (ζ_min ζ_max : ℝ) (lam : N → ℝ) (R : Finset N)
    (r_star : N) (ζ_star : ℝ) :
    IsConsumerBestResponse U_b ζ_min ζ_max lam R r_star ζ_star =
      (r_star ∈ R ∧ ζ_star ∈ Set.Icc ζ_min ζ_max ∧
        ∀ r ∈ R, ∀ ζ ∈ Set.Icc ζ_min ζ_max,
          consumerProfit U_b ζ (lam r) r ≤ consumerProfit U_b ζ_star (lam r_star) r_star) := by
  rfl

/-- Retailer optimality for Equation (1a) (`p4eq:optprice_mi`): `(B_r*, λ_r*)` maximizes
`Π_r({r} ∪ B_r, λ, ∑_{b ∈ B_r} P^d_b)` over `B_r ⊆ B` and `λ ∈ [λ_min, λ_max]`. -/
def IsRetailerOptimal [DecidableEq N] (C_r : ℝ → Finset N → ℝ) (α_loss lam_min lam_max : ℝ)
    (P_d : N → ℝ) (B : Finset N) (r : N) (B_star : Finset N) (lam_star : ℝ) : Prop :=
  B_star ⊆ B ∧ lam_star ∈ Set.Icc lam_min lam_max ∧
    ∀ B_r ⊆ B, ∀ lam ∈ Set.Icc lam_min lam_max,
      retailerProfit C_r α_loss (retailerCoalition r B_r) lam (∑ b ∈ B_r, P_d b) ≤
        retailerProfit C_r α_loss (retailerCoalition r B_star) lam_star (∑ b ∈ B_star, P_d b)

lemma isRetailerOptimal_def [DecidableEq N] (C_r : ℝ → Finset N → ℝ) (α_loss lam_min lam_max : ℝ)
    (P_d : N → ℝ) (B : Finset N) (r : N) (B_star : Finset N) (lam_star : ℝ) :
    IsRetailerOptimal C_r α_loss lam_min lam_max P_d B r B_star lam_star =
      (B_star ⊆ B ∧ lam_star ∈ Set.Icc lam_min lam_max ∧
        ∀ B_r ⊆ B, ∀ lam ∈ Set.Icc lam_min lam_max,
          retailerProfit C_r α_loss (retailerCoalition r B_r) lam (∑ b ∈ B_r, P_d b) ≤
            retailerProfit C_r α_loss (retailerCoalition r B_star) lam_star
              (∑ b ∈ B_star, P_d b)) := by
  rfl

/-- Coupled Stackelberg equilibrium for the micro-grid market (Section I Notation & Equations
(1a)–(2)): viable covering coalition assignment `(B_star, r_choice)`, retailer-optimal prices and
coalitions subject to generation limits, and consumer best responses. -/
def IsMicroGridStackelbergEquilibrium [Fintype N] [DecidableEq N] (R B : Finset N)
    (C_r : N → ℝ → Finset N → ℝ) (U_b : N → ℝ → N → ℝ)
    (α_loss P_max lam_min lam_max ζ_min ζ_max : N → ℝ)
    (B_star : N → Finset N) (lam_star P_star : N → ℝ) (r_choice : N → N) : Prop :=
  IsRetailerConsumerPartition R B ∧
    IsCoalitionCovering R (fun r ↦ retailerCoalition r (B_star r)) ∧
    IsViableCoalitions R (fun r ↦ retailerCoalition r (B_star r)) ∧
    (∀ r ∈ R, IsRetailerOptimal (C_r r) (α_loss r) (lam_min r) (lam_max r)
      P_star B r (B_star r) (lam_star r)) ∧
    (∀ r ∈ R, retailerPowerLimitSatisfied (α_loss r) (P_max r) P_star
      (retailerCoalition r (B_star r))) ∧
    (∀ b ∈ B, IsConsumerBestResponse (U_b b) (ζ_min b) (ζ_max b) lam_star R
      (r_choice b) (P_star b) ∧ b ∈ B_star (r_choice b))

lemma isMicroGridStackelbergEquilibrium_def [Fintype N] [DecidableEq N] (R B : Finset N)
    (C_r : N → ℝ → Finset N → ℝ) (U_b : N → ℝ → N → ℝ)
    (α_loss P_max lam_min lam_max ζ_min ζ_max : N → ℝ)
    (B_star : N → Finset N) (lam_star P_star : N → ℝ) (r_choice : N → N) :
    IsMicroGridStackelbergEquilibrium R B C_r U_b α_loss P_max lam_min lam_max ζ_min ζ_max
      B_star lam_star P_star r_choice =
      (IsRetailerConsumerPartition R B ∧
        IsCoalitionCovering R (fun r ↦ retailerCoalition r (B_star r)) ∧
        IsViableCoalitions R (fun r ↦ retailerCoalition r (B_star r)) ∧
        (∀ r ∈ R, IsRetailerOptimal (C_r r) (α_loss r) (lam_min r) (lam_max r)
          P_star B r (B_star r) (lam_star r)) ∧
        (∀ r ∈ R, retailerPowerLimitSatisfied (α_loss r) (P_max r) P_star
          (retailerCoalition r (B_star r))) ∧
        (∀ b ∈ B, IsConsumerBestResponse (U_b b) (ζ_min b) (ζ_max b) lam_star R
          (r_choice b) (P_star b) ∧ b ∈ B_star (r_choice b))) := by
  rfl

/-- Consumer subset `B_r := {b ∈ B | r_choice b = r}` induced by a consumer selection map
`r_choice : N → N` (Algorithm 1, `p4alg:alg1`). -/
def consumerPartFromChoice [DecidableEq N] (B : Finset N) (r_choice : N → N) (r : N) :
    Finset N :=
  B.filter fun b ↦ r_choice b = r

lemma consumerPartFromChoice_def [DecidableEq N] (B : Finset N) (r_choice : N → N) (r : N) :
    consumerPartFromChoice B r_choice r = B.filter fun b ↦ r_choice b = r := by
  rfl

@[simp]
lemma mem_consumerPartFromChoice_iff [DecidableEq N] {B : Finset N} {r_choice : N → N} {r b : N} :
    b ∈ consumerPartFromChoice B r_choice r ↔ b ∈ B ∧ r_choice b = r := by
  simp [consumerPartFromChoice_def]

/-- Retailer coalition `S_r := {r} ∪ {b ∈ B | r_choice b = r}` induced by a consumer selection
map `r_choice : N → N` (Algorithm 1, `p4alg:alg1`). -/
def coalitionFromChoice [DecidableEq N] (B : Finset N) (r_choice : N → N) (r : N) : Finset N :=
  retailerCoalition r (consumerPartFromChoice B r_choice r)

lemma coalitionFromChoice_def [DecidableEq N] (B : Finset N) (r_choice : N → N) (r : N) :
    coalitionFromChoice B r_choice r =
      retailerCoalition r (consumerPartFromChoice B r_choice r) := by
  rfl

@[simp]
lemma mem_coalitionFromChoice_iff [DecidableEq N] {B : Finset N} {r_choice : N → N} {r x : N} :
    x ∈ coalitionFromChoice B r_choice r ↔ x = r ∨ (x ∈ B ∧ r_choice x = r) := by
  simp [coalitionFromChoice_def]

end ProfitsAndStackelberg

end Papers.arxiv_2407_10144
