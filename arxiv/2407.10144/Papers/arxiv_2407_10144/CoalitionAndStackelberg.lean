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

public import Papers.arxiv_2407_10144.Defs

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coalitional Structure, Admissibility, Algorithm 1, and Stackelberg Equilibrium (`2407.10144`)

Formalizes the coalitional properties of retailer-consumer partitions and choice-induced
coalitions (Section II-A, Section III-A), domain-restricted admissibility of quadratic cost and
power utility functions (Lemma 1 cost counterexample and `[0, ∞)` admissibility repair),
termination and minimum-demand rejection of Algorithm 1 (`p4alg:alg1`), and Stackelberg
equilibrium characterization and non-vacuity (Section III-C–D).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2407_10144

section CoalitionalProperties

variable {N : Type*}

/-- Cardinality partition identity `|R| + |B| = |N|` (Section II-A). -/
theorem IsRetailerConsumerPartition.card_add_card [Fintype N] [DecidableEq N] {R B : Finset N}
    (hpart : IsRetailerConsumerPartition R B) : R.card + B.card = Fintype.card N := by
  rcases isRetailerConsumerPartition_iff.mp hpart with ⟨hcov, hdisj⟩
  rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ]

/-- Every player belongs to at least one retailer coalition under Assumption 1. -/
theorem IsCoalitionCovering.exists_retailer_mem [Fintype N] [DecidableEq N] {R : Finset N}
    {S : N → Finset N} (hcov : IsCoalitionCovering R S) (x : N) :
    ∃ r ∈ R, x ∈ S r := by
  have hx : x ∈ R.biUnion S := by
    rw [isCoalitionCovering_iff.mp hcov]
    exact Finset.mem_univ x
  exact Finset.mem_biUnion.mp hx

/-- Counterexample to literal Assumption 2 part (1): whenever there are at least two
retailers and each coalition contains its own retailer (`r ∈ S_r`, Definition 1), literal
Assumption 2 part (1) is unsatisfiable because choosing `s ∈ R \ {r}` gives `r ∈ R \ {s}`
yet `r ∈ S_r`. -/
theorem literalAssumption2Part1_absurd [DecidableEq N] {R : Finset N} {S : N → Finset N}
    (hR2 : 2 ≤ R.card) (hown : ∀ r ∈ R, r ∈ S r) : ¬ LiteralAssumption2Part1 R S := by
  intro hlit
  rw [literalAssumption2Part1_def] at hlit
  obtain ⟨r, hr, s, hs, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
  have hdisj := hlit r hr s (Finset.mem_erase.mpr ⟨hne.symm, hs⟩)
  exact Finset.disjoint_left.mp hdisj (hown r hr) (Finset.mem_erase.mpr ⟨hne, hr⟩)

/-- Counterexample to literal Assumption 2 part (2): whenever `R` is nonempty and each
coalition contains its own retailer (`r ∈ S_r`, Definition 1), literal Assumption 2 part (2) fails
at `s = r`. -/
theorem literalAssumption2Part2_absurd {R : Finset N} {S : N → Finset N}
    (hR : R.Nonempty) (hown : ∀ r ∈ R, r ∈ S r) : ¬ LiteralAssumption2Part2 R S := by
  intro hlit
  rw [literalAssumption2Part2_def] at hlit
  obtain ⟨r, hr⟩ := hR
  exact Finset.disjoint_left.mp (hlit r hr r hr) (hown r hr) (hown r hr)

/-- Under repaired Assumption 2, each `r ∈ R` belongs to its own coalition `S_r`. -/
theorem IsViableCoalitions.mem_self [DecidableEq N] {R : Finset N} {S : N → Finset N}
    (hv : IsViableCoalitions R S) {r : N} (hr : r ∈ R) : r ∈ S r := by
  have h1 : r ∈ S r ∩ R := by
    rw [(isViableCoalitions_iff.mp hv).1 r hr]
    exact Finset.mem_singleton_self r
  exact (Finset.mem_inter.mp h1).1

/-- Under repaired Assumption 2, retailer `s ∈ R` lies in `S_r` iff `s = r`. -/
theorem IsViableCoalitions.retailer_mem_iff [DecidableEq N] {R : Finset N} {S : N → Finset N}
    (hv : IsViableCoalitions R S) {r s : N} (hr : r ∈ R) (hs : s ∈ R) : s ∈ S r ↔ s = r := by
  constructor
  · intro hsr
    have h1 : s ∈ S r ∩ R := Finset.mem_inter.mpr ⟨hsr, hs⟩
    rw [(isViableCoalitions_iff.mp hv).1 r hr] at h1
    exact Finset.mem_singleton.mp h1
  · rintro rfl
    exact hv.mem_self hr

/-- Under `IsRetailerConsumerPartition` and repaired Assumption 2, every coalition `S_r` is
contained in `{r} ∪ B` (matching Definition 1 `S_r = {r} ∪ B_r` with `B_r ⊆ B`). -/
theorem IsViableCoalitions.subset_insert_consumers [Fintype N] [DecidableEq N] {R B : Finset N}
    {S : N → Finset N} (hpart : IsRetailerConsumerPartition R B)
    (hv : IsViableCoalitions R S) {r : N} (hr : r ∈ R) : S r ⊆ insert r B := by
  intro x hx
  have hxU : x ∈ R ∪ B := (isRetailerConsumerPartition_iff.mp hpart).1.symm ▸ Finset.mem_univ x
  rcases Finset.mem_union.mp hxU with hxR | hxB
  · rw [Finset.mem_insert]
    exact Or.inl ((hv.retailer_mem_iff hr hxR).mp hx)
  · exact Finset.mem_insert_of_mem hxB

/-- Joint non-vacuity of Definition 1, Assumption 1, and repaired Assumption 2: for any nonempty
retailer set `R` partitioning `N` with `B`, there exists a covering family of viable retailer
coalitions. -/
theorem exists_viableCoalition_partition [Fintype N] [DecidableEq N] {R B : Finset N}
    (hpart : IsRetailerConsumerPartition R B) (hR : R.Nonempty) :
    ∃ (B_coal : N → Finset N), (∀ r ∈ R, B_coal r ⊆ B) ∧
      let S := fun r ↦ retailerCoalition r (B_coal r)
      IsCoalitionCovering R S ∧ IsViableCoalitions R S := by
  classical
  let r₀ : N := hR.choose
  have hr₀ : r₀ ∈ R := hR.choose_spec
  let B_coal : N → Finset N := fun r ↦ if r = r₀ then B else ∅
  have hdisj := (isRetailerConsumerPartition_iff.mp hpart).2
  have hBsub : ∀ u, B_coal u ⊆ B := fun u ↦ by by_cases h : u = r₀ <;> simp [B_coal, h]
  refine ⟨B_coal, fun r _ ↦ hBsub r,
    isCoalitionCovering_iff.mpr ?_, isViableCoalitions_iff.mpr ⟨?_, ?_⟩⟩
  · ext x
    simp only [Finset.mem_biUnion, mem_retailerCoalition_iff, Finset.mem_univ, iff_true]
    have hxU : x ∈ R ∪ B := (isRetailerConsumerPartition_iff.mp hpart).1.symm ▸ Finset.mem_univ x
    rcases Finset.mem_union.mp hxU with hxR | hxB
    · exact ⟨x, hxR, Or.inl rfl⟩
    · exact ⟨r₀, hr₀, Or.inr (by simp [B_coal, hxB])⟩
  · intro r hr
    ext x
    simp only [Finset.mem_inter, mem_retailerCoalition_iff, Finset.mem_singleton]
    refine ⟨?_, by rintro rfl; exact ⟨Or.inl rfl, hr⟩⟩
    rintro ⟨rfl | hxB, hxR⟩
    · rfl
    · exact absurd (hBsub r hxB) (Finset.disjoint_left.mp hdisj hxR)
  · intro r hr s hs hrs
    rw [Finset.disjoint_left]
    intro x hxr hxs
    rw [mem_retailerCoalition_iff] at hxr hxs
    rcases hxr with rfl | hxr
    · rcases hxs with hxs | hxs
      · exact hrs hxs
      · exact Finset.disjoint_left.mp hdisj hr (hBsub s hxs)
    · rcases hxs with rfl | hxs
      · exact Finset.disjoint_left.mp hdisj hs (hBsub r hxr)
      · by_cases hr0 : r = r₀ <;> by_cases hs0 : s = r₀ <;>
          simp only [B_coal, hr0, hs0, ↓reduceIte] at hxr hxs
        · exact hrs (hr0.trans hs0.symm)
        · simp at hxs
        · simp at hxr
        · simp at hxr

/-- A subset `X ⊆ N` is viable iff there exists a unique retailer `r ∈ R` with `X ∩ R = {r}`. -/
theorem isViableCoalitionSubset_iff_exists_retailer [DecidableEq N] {R X : Finset N} :
    IsViableCoalitionSubset R X ↔ ∃ r ∈ R, X ∩ R = {r} := by
  rw [isViableCoalitionSubset_iff, Finset.card_eq_one]
  constructor
  · rintro ⟨r, hr⟩
    have hrR : r ∈ R := (Finset.mem_inter.mp (hr ▸ Finset.mem_singleton_self r)).2
    exact ⟨r, hrR, hr⟩
  · rintro ⟨r, _, hr⟩
    exact ⟨r, hr⟩

/-- Any consumer selection map `r_choice : N → N` sending every consumer `b ∈ B` to a retailer
`r_choice b ∈ R` induces a covering family of viable retailer coalitions
`S_r = {r} ∪ {b ∈ B | r_choice b = r}` (Assumptions 1 and 2, Algorithm 1). -/
theorem coalitionFromChoice_covering_and_viable [Fintype N] [DecidableEq N] {R B : Finset N}
    (hpart : IsRetailerConsumerPartition R B) {r_choice : N → N}
    (hchoice : ∀ b ∈ B, r_choice b ∈ R) :
    IsCoalitionCovering R (coalitionFromChoice B r_choice) ∧
      IsViableCoalitions R (coalitionFromChoice B r_choice) := by
  have hdisj := (isRetailerConsumerPartition_iff.mp hpart).2
  rw [isCoalitionCovering_iff, isViableCoalitions_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext x; simp only [Finset.mem_biUnion, mem_coalitionFromChoice_iff, Finset.mem_univ, iff_true]
    have hxU : x ∈ R ∪ B := (isRetailerConsumerPartition_iff.mp hpart).1.symm ▸ Finset.mem_univ x
    rcases Finset.mem_union.mp hxU with hxR | hxB
    · exact ⟨x, hxR, Or.inl rfl⟩
    · exact ⟨r_choice x, hchoice x hxB, Or.inr ⟨hxB, rfl⟩⟩
  · intro r hr; ext x
    simp only [Finset.mem_inter, mem_coalitionFromChoice_iff, Finset.mem_singleton]
    refine ⟨?_, by rintro rfl; exact ⟨Or.inl rfl, hr⟩⟩
    rintro ⟨rfl | ⟨hxB, _⟩, hxR⟩
    · rfl
    · exact absurd hxB (Finset.disjoint_left.mp hdisj hxR)
  · intro r hr s hs hrs; rw [Finset.disjoint_left]; intro x hxr hxs
    rw [mem_coalitionFromChoice_iff] at hxr hxs
    rcases hxr with rfl | ⟨hxB, hxr_eq⟩
    · rcases hxs with hxs | ⟨hxB, _⟩
      · exact hrs hxs
      · exact Finset.disjoint_left.mp hdisj hr hxB
    · rcases hxs with rfl | ⟨_, hxs_eq⟩
      · exact Finset.disjoint_left.mp hdisj hs hxB
      · exact hrs (hxr_eq.symm.trans hxs_eq)

end CoalitionalProperties

section AdmissibilityProperties

variable {N : Type*}

/-- Any globally admissible cost function on `ℝ` is admissible on every convex domain `D ⊆ ℝ`. -/
theorem IsAdmissibleCost.isAdmissibleCostOn {C : ℝ → ℝ} (hC : IsAdmissibleCost C)
    {D : Set ℝ} (hD : Convex ℝ D) : IsAdmissibleCostOn C D := by
  rw [isAdmissibleCost_def] at hC
  rw [isAdmissibleCostOn_def]
  exact ⟨hC.1.continuousOn, hC.2.1.monotoneOn D, hC.2.2.subset (Set.subset_univ D) hD⟩

/-- Any globally admissible utility function on `ℝ` is admissible on every convex domain `D ⊆ ℝ`. -/
theorem IsAdmissibleUtility.isAdmissibleUtilityOn {U : ℝ → ℝ} (hU : IsAdmissibleUtility U)
    {D : Set ℝ} (hD : Convex ℝ D) : IsAdmissibleUtilityOn U D := by
  rw [isAdmissibleUtility_def] at hU
  rw [isAdmissibleUtilityOn_def]
  exact ⟨hU.1.continuousOn, hU.2.1.monotoneOn D, hU.2.2.subset (Set.subset_univ D) hD⟩

/-- Counterexample to literal Lemma 1 (`lem:cost_util`): for any `α_r > 0` and `λ ≠ 0`,
`P ↦ α_r (λ P)^2 + ν(S_r)` is not monotone on all of `ℝ` (evaluating at `-1 < 0` gives
`α_r λ^2 + ν(S_r) > ν(S_r)`). -/
theorem not_monotone_retailerQuadCost {α_r lam : ℝ} (hα : 0 < α_r) (hlam : lam ≠ 0)
    (ν : Finset N → ℝ) (S_r : Finset N) :
    ¬ Monotone (fun P ↦ retailerQuadCost α_r lam ν P S_r) := by
  intro hmono
  have hle := hmono (by norm_num : (-1 : ℝ) ≤ 0)
  simp only [retailerQuadCost_apply, mul_neg_one, neg_sq, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_le_add_iff_right] at hle
  have hpos : 0 < α_r * lam ^ 2 := mul_pos hα (sq_pos_of_ne_zero hlam)
  linarith

/-- Literal Lemma 1 (`lem:cost_util`), cost clause: `retailerQuadCost` does not satisfy global
`IsAdmissibleCost` on `ℝ` whenever `α_r > 0` and `lam ≠ 0`. -/
theorem not_isAdmissibleCost_retailerQuadCost {α_r lam : ℝ} (hα : 0 < α_r) (hlam : lam ≠ 0)
    (ν : Finset N → ℝ) (S_r : Finset N) :
    ¬ IsAdmissibleCost (fun P ↦ retailerQuadCost α_r lam ν P S_r) := by
  rw [isAdmissibleCost_def]
  intro h
  exact not_monotone_retailerQuadCost hα hlam ν S_r h.2.1

/-- Sharp repair of Lemma 1 (`lem:cost_util`), cost clause: for `α_r ≥ 0`, `retailerQuadCost` is
continuous and convex on `ℝ`, and satisfies `IsAdmissibleCostOn` on `[0, ∞)`. -/
theorem retailerQuadCost_admissibleOn_Ici {α_r : ℝ} (hα : 0 ≤ α_r) (lam : ℝ)
    (ν : Finset N → ℝ) (S_r : Finset N) :
    Continuous (fun P ↦ retailerQuadCost α_r lam ν P S_r) ∧
      ConvexOn ℝ Set.univ (fun P ↦ retailerQuadCost α_r lam ν P S_r) ∧
      IsAdmissibleCostOn (fun P ↦ retailerQuadCost α_r lam ν P S_r) (Set.Ici 0) := by
  have hcont : Continuous (fun P ↦ retailerQuadCost α_r lam ν P S_r) := by
    simp only [retailerQuadCost_def]
    fun_prop
  have hconv_univ : ConvexOn ℝ Set.univ (fun P ↦ retailerQuadCost α_r lam ν P S_r) := by
    have hsq : ConvexOn ℝ Set.univ (fun P : ℝ ↦ P ^ 2) := even_two.convexOn_pow
    have h1 : ConvexOn ℝ Set.univ (fun P : ℝ ↦ (α_r * lam ^ 2) * P ^ 2) :=
      hsq.smul (mul_nonneg hα (sq_nonneg lam))
    have h2 := h1.add_const (ν S_r)
    have heq : (fun P ↦ retailerQuadCost α_r lam ν P S_r) =
        (fun P : ℝ ↦ (α_r * lam ^ 2) * P ^ 2) + fun _ ↦ ν S_r := by
      ext P
      simp only [retailerQuadCost_apply, Pi.add_apply]
      ring
    rw [heq]
    exact h2
  rw [isAdmissibleCostOn_def]
  refine ⟨hcont, hconv_univ, hcont.continuousOn, ?_, hconv_univ.subset (Set.subset_univ _)
    (convex_Ici 0)⟩
  intro x hx y _ hxy
  simp only [retailerQuadCost_apply, add_le_add_iff_right]
  have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
  have hsq : (lam * x) ^ 2 ≤ (lam * y) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hxy) (sq_nonneg lam)
  exact mul_le_mul_of_nonneg_left hsq hα

/-- Sharp repair of Lemma 1 (`lem:cost_util`), utility clause: for `α_b ≥ 0`, `consumerPowerUtil`
satisfies `IsAdmissibleUtilityOn` on `[0, ∞)`. -/
theorem consumerPowerUtil_admissibleOn_Ici {α_b : ℝ} (hα : 0 ≤ α_b) (κ_r δ_b : ℝ)
    (ω : N → N → ℝ) (r b : N) :
    IsAdmissibleUtilityOn (fun ζ ↦ consumerPowerUtil α_b κ_r δ_b ω ζ r b) (Set.Ici 0) := by
  rw [isAdmissibleUtilityOn_def]
  refine ⟨?_, ?_, ?_⟩
  · have hcont : Continuous (fun ζ : ℝ ↦ consumerPowerUtil α_b κ_r δ_b ω ζ r b) := by
      simp only [consumerPowerUtil_def]
      exact ((continuous_const.mul (Real.continuous_rpow_const (by norm_num))).add
        continuous_const).sub continuous_const
    exact hcont.continuousOn
  · intro x hx y _ hxy
    simp only [consumerPowerUtil_apply, sub_le_sub_iff_right, add_le_add_iff_right]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Set.mem_Ici.mp hx) hxy (by norm_num)) hα
  · have hconc0 : ConcaveOn ℝ (Set.Ici 0) (fun ζ : ℝ ↦ ζ ^ (1 / 6 : ℝ)) :=
      Real.concaveOn_rpow (by norm_num) (by norm_num)
    have hconc1 : ConcaveOn ℝ (Set.Ici 0) (fun ζ : ℝ ↦ α_b * (ζ ^ (1 / 6 : ℝ))) :=
      hconc0.smul hα
    have hconc2 := hconc1.add_const (κ_r * δ_b - ω r b)
    have heq : (fun ζ ↦ consumerPowerUtil α_b κ_r δ_b ω ζ r b) =
        (fun ζ : ℝ ↦ α_b * (ζ ^ (1 / 6 : ℝ))) + fun _ ↦ κ_r * δ_b - ω r b := by
      ext ζ
      simp only [consumerPowerUtil_apply, Pi.add_apply]
      ring
    rw [heq]
    exact hconc2

end AdmissibilityProperties

section Algorithm1AndStackelberg

variable {N : Type*}

/-- One consumer-rejection step in Algorithm 1 (`p4alg:alg1`): if coalition `S_r` violates the
power capacity limit (Equation (2)) and contains at least one consumer in `S_r \ {r}`, remove a
consumer `b_hat ∈ S_r \ {r}` with minimum demand `P^d_b`. -/
noncomputable def alg1RejectionStep [DecidableEq N] (r : N) (α_loss P_max : ℝ) (P_d : N → ℝ)
    (S_r : Finset N) : Finset N :=
  let _ := Classical.propDecidable (retailerPowerLimitSatisfied α_loss P_max P_d S_r)
  if _hlim : retailerPowerLimitSatisfied α_loss P_max P_d S_r then S_r
  else if hne : (S_r.erase r).Nonempty then
    S_r.erase (Finset.exists_min_image (S_r.erase r) P_d hne).choose
  else S_r

private lemma alg1RejectionStep_card_lt [DecidableEq N] {r : N} {α_loss P_max : ℝ}
    {P_d : N → ℝ} {S_r : Finset N}
    (hviol : ¬ retailerPowerLimitSatisfied α_loss P_max P_d S_r)
    (hne : (S_r.erase r).Nonempty) :
    (alg1RejectionStep r α_loss P_max P_d S_r).card < S_r.card := by
  classical
  rw [alg1RejectionStep, dite_eq_right_of_eq_false (eq_false hviol),
    dite_eq_left_of_eq_true (eq_true hne)]
  have hmem : (Finset.exists_min_image (S_r.erase r) P_d hne).choose ∈ S_r.erase r :=
    (Finset.exists_min_image (S_r.erase r) P_d hne).choose_spec.1
  exact Finset.card_erase_lt_of_mem (Finset.mem_of_mem_erase hmem)

private lemma alg1RejectionStep_subset_and_root [DecidableEq N] {r : N} {α_loss P_max : ℝ}
    {P_d : N → ℝ} {S_r : Finset N}
    (hviol : ¬ retailerPowerLimitSatisfied α_loss P_max P_d S_r)
    (hne : (S_r.erase r).Nonempty) :
    alg1RejectionStep r α_loss P_max P_d S_r ⊆ S_r ∧
      (r ∈ S_r → r ∈ alg1RejectionStep r α_loss P_max P_d S_r) := by
  classical
  rw [alg1RejectionStep, dite_eq_right_of_eq_false (eq_false hviol),
    dite_eq_left_of_eq_true (eq_true hne)]
  have hmem : (Finset.exists_min_image (S_r.erase r) P_d hne).choose ∈ S_r.erase r :=
    (Finset.exists_min_image (S_r.erase r) P_d hne).choose_spec.1
  exact ⟨Finset.erase_subset _ S_r,
    fun hr ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hmem).1.symm, hr⟩⟩

/-- When coalition `S_r` violates the generation limit (Equation (2)) and contains at least one
consumer in `S_r \ {r}`, `alg1RejectionStep` removes a consumer `b_hat ∈ S_r \ {r}` with minimum
power demand `P_d b_hat` (Algorithm 1, `p4alg:alg1`). -/
theorem alg1RejectionStep_min_demand [DecidableEq N] {r : N} {α_loss P_max : ℝ} {P_d : N → ℝ}
    {S_r : Finset N} (hviol : ¬ retailerPowerLimitSatisfied α_loss P_max P_d S_r)
    (hne : (S_r.erase r).Nonempty) :
    ∃ b_hat ∈ S_r.erase r, alg1RejectionStep r α_loss P_max P_d S_r = S_r.erase b_hat ∧
      ∀ b ∈ S_r.erase r, P_d b_hat ≤ P_d b := by
  classical
  have hspec := (Finset.exists_min_image (S_r.erase r) P_d hne).choose_spec
  refine ⟨_, hspec.1, ?_, hspec.2⟩
  rw [alg1RejectionStep, dite_eq_right_of_eq_false (eq_false hviol),
    dite_eq_left_of_eq_true (eq_true hne)]

/-- Inner rejection loop of Algorithm 1 (`p4alg:alg1`): repeatedly rejects lowest-demand consumers
from `S_r \ {r}` until either the power capacity limit holds or only `r` remains. -/
noncomputable def alg1RejectUntilFeasible [DecidableEq N] (r : N) (α_loss P_max : ℝ)
    (P_d : N → ℝ) (S_r : Finset N) : Finset N :=
  let _ := Classical.propDecidable (¬ retailerPowerLimitSatisfied α_loss P_max P_d S_r)
  if hviol : ¬ retailerPowerLimitSatisfied α_loss P_max P_d S_r then
    if hne : (S_r.erase r).Nonempty then
      have _wf : (alg1RejectionStep r α_loss P_max P_d S_r).card < S_r.card :=
        alg1RejectionStep_card_lt hviol hne
      alg1RejectUntilFeasible r α_loss P_max P_d (alg1RejectionStep r α_loss P_max P_d S_r)
    else S_r
  else S_r
termination_by S_r.card

/-- The rejection loop only removes consumers from `S_r` and always preserves membership of `r`. -/
theorem alg1RejectUntilFeasible_subset_and_root [DecidableEq N] (r : N) (α_loss P_max : ℝ)
    (P_d : N → ℝ) (S_r : Finset N) :
    alg1RejectUntilFeasible r α_loss P_max P_d S_r ⊆ S_r ∧
      (r ∈ S_r → r ∈ alg1RejectUntilFeasible r α_loss P_max P_d S_r) := by
  classical
  induction hn : S_r.card using Nat.strong_induction_on generalizing S_r with
  | ind k ih =>
    rw [alg1RejectUntilFeasible]
    by_cases hviol : ¬ retailerPowerLimitSatisfied α_loss P_max P_d S_r
    · rw [dite_eq_left_of_eq_true (eq_true hviol)]
      by_cases hne : (S_r.erase r).Nonempty
      · rw [dite_eq_left_of_eq_true (eq_true hne)]
        have hlt : (alg1RejectionStep r α_loss P_max P_d S_r).card < k := by
          rw [← hn]
          exact alg1RejectionStep_card_lt hviol hne
        have hih := ih _ hlt (alg1RejectionStep r α_loss P_max P_d S_r) rfl
        have hstep := alg1RejectionStep_subset_and_root hviol hne
        exact ⟨hih.1.trans hstep.1, fun hr ↦ hih.2 (hstep.2 hr)⟩
      · rw [dite_eq_right_of_eq_false (eq_false hne)]
        exact ⟨Finset.Subset.rfl, id⟩
    · rw [dite_eq_right_of_eq_false (eq_false hviol)]
      exact ⟨Finset.Subset.rfl, id⟩

/-- Whenever `r ∈ S_r` and the singleton coalition `{r}` satisfies the generation limit
(Equation (2)), `alg1RejectUntilFeasible` terminates with a coalition satisfying Equation (2). -/
theorem alg1RejectUntilFeasible_satisfies_limit [DecidableEq N] {r : N} {α_loss P_max : ℝ}
    {P_d : N → ℝ} {S_r : Finset N} (hr : r ∈ S_r)
    (hsingle : retailerPowerLimitSatisfied α_loss P_max P_d {r}) :
    retailerPowerLimitSatisfied α_loss P_max P_d
      (alg1RejectUntilFeasible r α_loss P_max P_d S_r) := by
  classical
  induction hn : S_r.card using Nat.strong_induction_on generalizing S_r with
  | ind k ih =>
    rw [alg1RejectUntilFeasible]
    by_cases hviol : ¬ retailerPowerLimitSatisfied α_loss P_max P_d S_r
    · rw [dite_eq_left_of_eq_true (eq_true hviol)]
      by_cases hne : (S_r.erase r).Nonempty
      · rw [dite_eq_left_of_eq_true (eq_true hne)]
        have hlt : (alg1RejectionStep r α_loss P_max P_d S_r).card < k := by
          rw [← hn]
          exact alg1RejectionStep_card_lt hviol hne
        have hstep := alg1RejectionStep_subset_and_root hviol hne
        exact ih _ hlt (hstep.2 hr) rfl
      · rw [dite_eq_right_of_eq_false (eq_false hne)]
        have hsub : S_r = {r} := by
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            by_contra hxr
            exact hne ⟨x, Finset.mem_erase.mpr ⟨hxr, hx⟩⟩
          · rintro rfl
            exact hr
        rwa [hsub]
    · rw [dite_eq_right_of_eq_false (eq_false hviol)]
      exact not_not.mp hviol

/-- Any stationary point `(r_choice, lam_star, P_star)` of Algorithm 1 (`p4alg:alg1`) at which
each retailer solves Equation (1a) subject to generation limits (Equation (2)) and each consumer
solves Equation (1b) constitutes a coupled micro-grid Stackelberg equilibrium (Section III-C–D). -/
theorem alg1Stationary_isMicroGridStackelbergEquilibrium [Fintype N] [DecidableEq N]
    {R B : Finset N} {C_r : N → ℝ → Finset N → ℝ} {U_b : N → ℝ → N → ℝ}
    {α_loss P_max lam_min lam_max ζ_min ζ_max : N → ℝ}
    {lam_star P_star : N → ℝ} {r_choice : N → N}
    (hpart : IsRetailerConsumerPartition R B)
    (hchoice : ∀ b ∈ B, r_choice b ∈ R)
    (hopt : ∀ r ∈ R, IsRetailerOptimal (C_r r) (α_loss r) (lam_min r) (lam_max r) P_star B r
      (consumerPartFromChoice B r_choice r) (lam_star r))
    (hlim : ∀ r ∈ R, retailerPowerLimitSatisfied (α_loss r) (P_max r) P_star
      (coalitionFromChoice B r_choice r))
    (hbr : ∀ b ∈ B, IsConsumerBestResponse (U_b b) (ζ_min b) (ζ_max b) lam_star R
      (r_choice b) (P_star b)) :
    IsMicroGridStackelbergEquilibrium R B C_r U_b α_loss P_max lam_min lam_max ζ_min ζ_max
      (consumerPartFromChoice B r_choice) lam_star P_star r_choice := by
  obtain ⟨hcov, hviab⟩ := coalitionFromChoice_covering_and_viable hpart hchoice
  have hcov' : IsCoalitionCovering R
      (fun r ↦ retailerCoalition r (consumerPartFromChoice B r_choice r)) := by
    simp only [← coalitionFromChoice_def]; exact hcov
  have hviab' : IsViableCoalitions R
      (fun r ↦ retailerCoalition r (consumerPartFromChoice B r_choice r)) := by
    simp only [← coalitionFromChoice_def]; exact hviab
  have hlim' : ∀ r ∈ R, retailerPowerLimitSatisfied (α_loss r) (P_max r) P_star
      (retailerCoalition r (consumerPartFromChoice B r_choice r)) := by
    simp only [← coalitionFromChoice_def]; exact hlim
  rw [isMicroGridStackelbergEquilibrium_def]
  refine ⟨hpart, hcov', hviab', hopt, hlim', fun b hb ↦ ⟨hbr b hb, ?_⟩⟩
  exact mem_consumerPartFromChoice_iff.mpr ⟨hb, rfl⟩

private lemma six_rpow_one_sixth_sub_le {ζ : ℝ} (hζ : 0 ≤ ζ) : 6 * ζ ^ (1 / 6 : ℝ) - ζ ≤ 5 := by
  set t : ℝ := ζ ^ (1 / 6 : ℝ)
  have ht0 : 0 ≤ t := Real.rpow_nonneg hζ _
  have ht6 : t ^ 6 = ζ := by simp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hζ]; norm_num
  have hpoly : 0 ≤ (t - 1) ^ 2 * (t ^ 4 + 2 * t ^ 3 + 3 * t ^ 2 + 4 * t + 5) := by positivity
  linarith

/-- Unconditional joint non-vacuity witness on `Fin 3` (`R = {0, 1}`, `B = {2}`) using the
specific quadratic retailer cost `retailerQuadCost` (Equation (4a)) and power consumer utility
`consumerPowerUtil` (Equation (4b)), establishing both `IsMicroGridStackelbergEquilibrium` and
`IsTwoPlayerStackelbergEquilibrium` on the restricted leader-follower action spaces with strictly
positive equilibrium prices and power demands. -/
theorem exists_microGridStackelbergEquilibrium_witness :
    ∃ (R B : Finset (Fin 3)) (C_r : Fin 3 → ℝ → Finset (Fin 3) → ℝ)
      (U_b : Fin 3 → ℝ → Fin 3 → ℝ)
      (α_loss P_max lam_min lam_max ζ_min ζ_max lam_star P_star : Fin 3 → ℝ)
      (r_choice : Fin 3 → Fin 3)
      (hlam0 : lam_star 0 ∈ Set.Icc (lam_min 0) (lam_max 0))
      (hP2 : P_star 2 ∈ Set.Icc (ζ_min 2) (ζ_max 2)),
      R = ({0, 1} : Finset (Fin 3)) ∧ B = ({2} : Finset (Fin 3)) ∧
      (∀ r, C_r r = retailerQuadCost (if r = 0 then (1 / 2 : ℝ) else 1) (lam_star r)
        (fun _ ↦ 0)) ∧
      (∀ b, U_b b = fun ζ r ↦
        consumerPowerUtil 6 1 (if r = 0 then (1 : ℝ) else 0) (fun _ _ ↦ 0) ζ r b) ∧
      (∀ r ∈ R, 0 < lam_star r) ∧ (∀ b ∈ B, 0 < P_star b) ∧
      IsMicroGridStackelbergEquilibrium R B C_r U_b α_loss P_max lam_min lam_max ζ_min ζ_max
        (consumerPartFromChoice B r_choice) lam_star P_star r_choice ∧
      IsTwoPlayerStackelbergEquilibrium
        (fun (lam : Set.Icc (lam_min 0) (lam_max 0)) (ζ : Set.Icc (ζ_min 2) (ζ_max 2)) ↦
          retailerProfit (C_r 0) (α_loss 0) (coalitionFromChoice B r_choice 0) lam.1 ζ.1)
        (fun (lam : Set.Icc (lam_min 0) (lam_max 0)) (ζ : Set.Icc (ζ_min 2) (ζ_max 2)) ↦
          consumerProfit (U_b 2) ζ.1 lam.1 0)
        ⟨lam_star 0, hlam0⟩ ⟨P_star 2, hP2⟩ := by
  let R : Finset (Fin 3) := {0, 1}; let B : Finset (Fin 3) := {2}
  let α_loss : Fin 3 → ℝ := fun _ ↦ 0; let P_max : Fin 3 → ℝ := fun _ ↦ 2
  let lam_min : Fin 3 → ℝ := fun _ ↦ 1 / 2
  let lam_max : Fin 3 → ℝ := fun r ↦ if r = 0 then 1 else 2
  let ζ_min : Fin 3 → ℝ := fun _ ↦ 0; let ζ_max : Fin 3 → ℝ := fun _ ↦ 2
  let lam_star : Fin 3 → ℝ := fun r ↦ if r = 0 then 1 else 2
  let P_star : Fin 3 → ℝ := fun _ ↦ 1; let r_choice : Fin 3 → Fin 3 := fun _ ↦ 0
  let C_r : Fin 3 → ℝ → Finset (Fin 3) → ℝ :=
    fun r ↦ retailerQuadCost (if r = 0 then (1 / 2 : ℝ) else 1) (lam_star r) (fun _ ↦ 0)
  let U_b : Fin 3 → ℝ → Fin 3 → ℝ :=
    fun b ζ r ↦ consumerPowerUtil 6 1 (if r = 0 then (1 : ℝ) else 0) (fun _ _ ↦ 0) ζ r b
  have hlam0 : lam_star 0 ∈ Set.Icc (lam_min 0) (lam_max 0) := by
    simp [lam_min, lam_max, lam_star]; norm_num
  have hP2 : P_star 2 ∈ Set.Icc (ζ_min 2) (ζ_max 2) := by simp [ζ_min, ζ_max, P_star]
  have hpart : IsRetailerConsumerPartition R B :=
    isRetailerConsumerPartition_iff.mpr ⟨by decide, by decide⟩
  have hchoice : ∀ b ∈ B, r_choice b ∈ R := by decide
  have hB0 : consumerPartFromChoice B r_choice 0 = {2} := by rw [consumerPartFromChoice_def]; decide
  have hB1 : consumerPartFromChoice B r_choice 1 = ∅ := by rw [consumerPartFromChoice_def]; decide
  have hS0 : coalitionFromChoice B r_choice 0 = {0, 2} := by
    rw [coalitionFromChoice_def, hB0, retailerCoalition_def]
  have hS1 : coalitionFromChoice B r_choice 1 = {1} := by
    rw [coalitionFromChoice_def, hB1, retailerCoalition_def]; simp
  have hsub_B : ∀ B_r ⊆ B, B_r = ∅ ∨ B_r = {2} := by
    intro B_r hBr
    have : B_r ∈ ({∅, {2}} : Finset (Finset (Fin 3))) := by revert B_r hBr; decide
    simpa using this
  have hopt : ∀ r ∈ R, IsRetailerOptimal (C_r r) (α_loss r) (lam_min r) (lam_max r) P_star B r
      (consumerPartFromChoice B r_choice r) (lam_star r) := by
    intro r hr; fin_cases hr
    · rw [hB0, isRetailerOptimal_def]
      refine ⟨by decide, hlam0, fun B_r hBr lam hlam ↦ ?_⟩
      simp only [Set.mem_Icc, lam_min, lam_max, ↓reduceIte] at hlam
      rcases hsub_B B_r hBr with rfl | rfl
      · simp [C_r, α_loss, lam_star, P_star]; norm_num
      · simp only [C_r, α_loss, lam_star, P_star, Finset.sum_singleton, retailerProfit_apply,
          retailerQuadCost_apply, ↓reduceIte]; linarith [hlam.2]
    · rw [hB1, isRetailerOptimal_def]
      refine ⟨by decide, by simp [lam_min, lam_max, lam_star]; norm_num, fun B_r hBr lam hlam ↦ ?_⟩
      simp only [Set.mem_Icc, lam_min, lam_max, one_ne_zero, ↓reduceIte] at hlam
      rcases hsub_B B_r hBr with rfl | rfl
      · simp [C_r, α_loss, lam_star, P_star]
      · simp only [C_r, α_loss, lam_star, P_star, Finset.sum_empty, Finset.sum_singleton,
          retailerProfit_apply, retailerQuadCost_apply, one_ne_zero, ↓reduceIte]; linarith [hlam.2]
  have hlim : ∀ r ∈ R, retailerPowerLimitSatisfied (α_loss r) (P_max r) P_star
      (coalitionFromChoice B r_choice r) := by
    intro r hr; fin_cases hr
    · rw [hS0]; simp [retailerPowerLimitSatisfied_iff, α_loss, P_max, P_star]
    · rw [hS1]; simp [retailerPowerLimitSatisfied_iff, α_loss, P_max, P_star]
  have hbr : ∀ b ∈ B, IsConsumerBestResponse (U_b b) (ζ_min b) (ζ_max b) lam_star R
      (r_choice b) (P_star b) := by
    intro b hb; obtain rfl : b = 2 := Finset.mem_singleton.mp hb
    rw [isConsumerBestResponse_def]
    refine ⟨by decide, hP2, fun r hr ζ hζ ↦ ?_⟩
    have hζ0 : 0 ≤ ζ := by simpa [ζ_min] using hζ.1
    have h6 := six_rpow_one_sixth_sub_le hζ0
    fin_cases hr
    · simp only [U_b, consumerProfit_apply, consumerPowerUtil_apply, r_choice, P_star, lam_star,
        ↓reduceIte, Real.one_rpow]; linarith
    · simp only [U_b, consumerProfit_apply, consumerPowerUtil_apply, r_choice, P_star, lam_star,
        one_ne_zero, ↓reduceIte, Real.one_rpow]; linarith
  simp only [isTwoPlayerStackelbergEquilibrium_iff, mem_bestResponseSet_iff]
  refine ⟨R, B, C_r, U_b, α_loss, P_max, lam_min, lam_max, ζ_min, ζ_max, lam_star, P_star,
    r_choice, hlam0, hP2, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun r hr ↦ by fin_cases hr <;> simp [lam_star], fun b hb ↦ by fin_cases hb; simp [P_star],
    alg1Stationary_isMicroGridStackelbergEquilibrium hpart hchoice hopt hlim hbr, ?_, ?_⟩
  · intro ζ'
    have h6 := six_rpow_one_sixth_sub_le (by simpa [ζ_min] using ζ'.2.1 : 0 ≤ ζ'.1)
    simp only [U_b, consumerProfit_apply, consumerPowerUtil_apply, P_star, lam_star, ↓reduceIte,
      Real.one_rpow]; linarith
  · intro lam' ζ' _
    have hlam1 : lam'.1 ≤ 1 := by simpa [lam_max] using lam'.2.2
    have hζ0 : 0 ≤ ζ'.1 := by simpa [ζ_min] using ζ'.2.1
    simp only [C_r, α_loss, lam_star, P_star, retailerProfit_apply, retailerQuadCost_apply,
      ↓reduceIte]
    have hsq : 0 ≤ (ζ'.1 - 1) ^ 2 := sq_nonneg _
    nlinarith

/-- Direct standalone producer witness for `IsTwoPlayerStackelbergEquilibrium` on
`[1/2, 1] × [0, 2]`. -/
theorem twoPlayerStackelbergEquilibrium_witness :
    IsTwoPlayerStackelbergEquilibrium
      (fun (lam : Set.Icc (1 / 2 : ℝ) 1) (ζ : Set.Icc (0 : ℝ) 2) ↦
        retailerProfit (retailerQuadCost (1 / 2 : ℝ) 1 (fun _ ↦ 0)) 0 ({0, 2} : Finset (Fin 3))
          lam.1 ζ.1)
      (fun (lam : Set.Icc (1 / 2 : ℝ) 1) (ζ : Set.Icc (0 : ℝ) 2) ↦
        consumerProfit (fun z r ↦ consumerPowerUtil 6 1 1 (fun _ _ ↦ 0) z r (2 : Fin 3))
          ζ.1 lam.1 0)
      ⟨1, by constructor <;> norm_num⟩ ⟨1, by constructor <;> norm_num⟩ := by
  simp only [isTwoPlayerStackelbergEquilibrium_iff, mem_bestResponseSet_iff]
  refine ⟨fun ζ' ↦ ?_, fun lam' ζ' _ ↦ ?_⟩
  · have h6 := six_rpow_one_sixth_sub_le ζ'.2.1
    simp only [consumerProfit_apply, consumerPowerUtil_apply, Real.one_rpow]
    linarith
  · have hlam1 : lam'.1 ≤ 1 := lam'.2.2
    have hζ0 : 0 ≤ ζ'.1 := ζ'.2.1
    simp only [retailerProfit_apply, retailerQuadCost_apply]
    have hsq : 0 ≤ (ζ'.1 - 1) ^ 2 := sq_nonneg _
    nlinarith

end Algorithm1AndStackelberg

end Papers.arxiv_2407_10144
