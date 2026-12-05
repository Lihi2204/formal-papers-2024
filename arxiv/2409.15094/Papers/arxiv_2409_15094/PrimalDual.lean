module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Bender, Aum Desai, Jialin He, Oliver
   Thompson, Pramithas Upreti, "Dynamic Pricing Algorithms for Online Set Cover",
   arXiv:2409.15094, https://arxiv.org/abs/2409.15094. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Defs
public import Papers.arxiv_2409_15094.Defs
public import Papers.arxiv_2409_15094.PathPrice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Primal-Dual by Frequency, Monotonicity, Lower Bound, and Main Theorems (Section 4 & Section 1.3)

This module formalizes Section 4 and Theorem 1 (Section 1.3) of
*Dynamic Pricing Algorithms for Online Set Cover* (`arXiv:2409.15094`):

* **Primal-Dual by Frequency** (reproduced from Buchbinder–Naor 2009): dual state
  `primalDualState`, online algorithm `primalDualAlgorithm`, and an unconditional proof under
  standard Lean axioms of its `f`-competitiveness (`primalDual_isCompetitive`).
* **Lemma 5** (`lemma_primalDual_monotone`, `lemma_primalDual_monotone_and_priceable`): the
  Primal-Dual by Frequency algorithm is monotone and therefore priceable (via `PathPrice`).
* **Lemma 6** (`lemma_det_lower_bound`, reproduced from Alon et al. 2003): no deterministic online
  algorithm for Online Set Cover is better than `f`-competitive, witnessed by the binary hypercube
  instance `binaryLowerBoundInstance` on `{1, ..., 2^k - 1}`.
* **Theorem 3** (`theorem_f_competitive_dynamic_pricing_optimal`) and **Theorem 1**
  (`theorem_main_theta_f_competitive`): `primalDualDynamicPricing` is an `f`-competitive dynamic
  pricing algorithm for OSC, and this competitive ratio is optimal among all deterministic
  algorithms.
-/

public section

namespace Papers.arxiv_2409_15094

universe u v

/-! ### Primal-Dual by Frequency Algorithm (Section 4, Definition 5) -/

section PrimalDualDefs

variable {X : Type u} {ι : Type v} [Fintype ι]

/-- The dual sum `y_S = ∑_{η ∈ S} y_η` for a finitely supported dual assignment `y : X →₀ ℝ`
and set `S = I.sets i` (Section 4). -/
noncomputable def dualSetSum (I : OSCInstance X ι) (y : X →₀ ℝ) (i : ι) : ℝ := by
  classical
  exact y.sum (fun η val ↦ if η ∈ I.sets i then val else 0)

/-- The total dual objective `∑_η y_η`. -/
noncomputable def dualTotal (y : X →₀ ℝ) : ℝ :=
  y.sum (fun _ val ↦ val)

/-- The remaining dual slack `δ(S) = c_S - y_S` of set `S` (Section 4, proof of Lemma 5). -/
noncomputable def dualSlack (I : OSCInstance X ι) (y : X →₀ ℝ) (i : ι) : ℝ :=
  I.cost i - dualSetSum I y i

private theorem dualSetSum_zero (I : OSCInstance X ι) (i : ι) :
    dualSetSum I (0 : X →₀ ℝ) i = 0 := by
  classical
  simp [dualSetSum]

private theorem dualSetSum_add_single_of_mem (I : OSCInstance X ι) (y : X →₀ ℝ) {η : X}
    (Δ : ℝ) {i : ι} (hmem : η ∈ I.sets i) :
    dualSetSum I (y + Finsupp.single η Δ) i = dualSetSum I y i + Δ := by
  classical
  unfold dualSetSum
  rw [Finsupp.sum_add_index' (by intro a; simp)
    (by intro a b₁ b₂; split_ifs <;> simp)]
  rw [Finsupp.sum_single_index (by simp)]
  simp [hmem]

private theorem dualSetSum_add_single_of_notMem (I : OSCInstance X ι) (y : X →₀ ℝ) {η : X}
    (Δ : ℝ) {i : ι} (hmem : η ∉ I.sets i) :
    dualSetSum I (y + Finsupp.single η Δ) i = dualSetSum I y i := by
  classical
  unfold dualSetSum
  rw [Finsupp.sum_add_index' (by intro a; simp)
    (by intro a b₁ b₂; split_ifs <;> simp)]
  rw [Finsupp.sum_single_index (by simp)]
  simp [hmem]

private theorem dualTotal_zero : dualTotal (0 : X →₀ ℝ) = 0 := by
  simp [dualTotal]

private theorem dualTotal_add_single (y : X →₀ ℝ) (η : X) (Δ : ℝ) :
    dualTotal (y + Finsupp.single η Δ) = dualTotal y + Δ := by
  unfold dualTotal
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]

/-- Double-counting identity: summing `y_S` over a collection `C` of sets equals summing
`y_η * |{S ∈ C | η ∈ S}|` over the support of `y`. -/
private theorem sum_dualSetSum_eq (I : OSCInstance X ι) (y : X →₀ ℝ) (C : Finset ι) :
    ∑ i ∈ C, dualSetSum I y i =
      ∑ η ∈ y.support, y η *
        ((by classical exact (C.filter (fun i ↦ η ∈ I.sets i)).card : ℕ) : ℝ) := by
  classical
  have h1 : ∀ i : ι, dualSetSum I y i = ∑ η ∈ y.support, if η ∈ I.sets i then y η else 0 := by
    intro i
    unfold dualSetSum
    rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Minimum remaining dual slack `Δ = min_{S ∈ 𝒮_η} (c_S - y_S)` over sets covering `η`. -/
noncomputable def primalDualDelta (I : OSCInstance X ι) (y : X →₀ ℝ) (η : X) : ℝ := by
  classical
  have hne : (Finset.univ.filter (fun i : ι ↦ η ∈ I.sets i)).Nonempty := by
    obtain ⟨i, hi⟩ := I.coverable η
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  exact (Finset.univ.filter (fun i : ι ↦ η ∈ I.sets i)).inf' hne (dualSlack I y)

private theorem primalDualDelta_le (I : OSCInstance X ι) (y : X →₀ ℝ) {η : X} {i : ι}
    (hi : η ∈ I.sets i) : primalDualDelta I y η ≤ dualSlack I y i := by
  classical
  unfold primalDualDelta
  exact Finset.inf'_le (dualSlack I y) (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)

private theorem le_primalDualDelta (I : OSCInstance X ι) (y : X →₀ ℝ) {η : X} {r : ℝ}
    (h : ∀ i : ι, η ∈ I.sets i → r ≤ dualSlack I y i) : r ≤ primalDualDelta I y η := by
  classical
  unfold primalDualDelta
  rw [Finset.le_inf'_iff]
  intro i hi
  exact h i (Finset.mem_filter.1 hi).2

/-- The set selected by Primal-Dual by Frequency for an arriving uncovered element `η` under
dual vector `y`: the smallest-indexed set in `𝒮_η` minimizing `c_S - y_S` (equivalently, the
smallest-indexed set reaching `y_S = c_S` when `y_η` increases continuously). -/
noncomputable def primalDualPick (I : OSCInstance X ι) [LinearOrder ι] (y : X →₀ ℝ) (η : X) :
    ι := by
  classical
  have hne : (Finset.univ.filter (fun i : ι ↦ η ∈ I.sets i)).Nonempty := by
    obtain ⟨i, hi⟩ := I.coverable η
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  exact (ofLex ((Finset.univ.filter (fun i : ι ↦ η ∈ I.sets i)).inf' hne
    (fun i ↦ toLex (dualSlack I y i, i)))).2

private theorem primalDualPick_spec (I : OSCInstance X ι) [LinearOrder ι] (y : X →₀ ℝ) (η : X) :
    η ∈ I.sets (primalDualPick I y η) ∧
    dualSlack I y (primalDualPick I y η) = primalDualDelta I y η ∧
    ∀ i : ι, η ∈ I.sets i → i ≠ primalDualPick I y η →
      dualSlack I y (primalDualPick I y η) < dualSlack I y i ∨
        (dualSlack I y (primalDualPick I y η) = dualSlack I y i ∧ primalDualPick I y η < i) := by
  classical
  have hne : (Finset.univ.filter (fun i : ι ↦ η ∈ I.sets i)).Nonempty := by
    obtain ⟨i, hi⟩ := I.coverable η
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨j, hj, hjEq⟩ :=
    Finset.exists_mem_eq_inf' hne (fun i : ι ↦ toLex (dualSlack I y i, i))
  have hpick : primalDualPick I y η = j := by
    unfold primalDualPick
    change (ofLex ((Finset.univ.filter (fun i : ι ↦ η ∈ I.sets i)).inf' hne
      (fun i ↦ toLex (dualSlack I y i, i)))).2 = j
    rw [hjEq]
    rfl
  rw [hpick]
  have hmem : η ∈ I.sets j := (Finset.mem_filter.1 hj).2
  have hlex : ∀ i : ι, η ∈ I.sets i → toLex (dualSlack I y j, j) ≤ toLex (dualSlack I y i, i) := by
    intro i hi
    rw [← hjEq]
    exact Finset.inf'_le (fun k : ι ↦ toLex (dualSlack I y k, k))
      (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
  refine ⟨hmem, ?_, ?_⟩
  · apply le_antisymm
    · exact le_primalDualDelta I y fun i hi ↦
        (Prod.Lex.le_iff.1 (hlex i hi)).elim le_of_lt (fun h ↦ h.1.le)
    · exact primalDualDelta_le I y hmem
  · intro i hi hne_ij
    rcases Prod.Lex.le_iff.1 (hlex i hi) with hlt | ⟨heq, hle⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, lt_of_le_of_ne hle (Ne.symm hne_ij)⟩

/-- Single step of Primal-Dual by Frequency on state `(purchased, y)` and arriving element `η`. -/
noncomputable def primalDualStep (I : OSCInstance X ι) [LinearOrder ι]
    (st : Finset ι × (X →₀ ℝ)) (η : X) : Finset ι × (X →₀ ℝ) := by
  classical
  exact if I.CoveredBy st.1 η then
    st
  else
    (insert (primalDualPick I st.2 η) st.1,
      st.2 + Finsupp.single η (primalDualDelta I st.2 η))

/-- The state `(purchased, y)` maintained by Primal-Dual by Frequency after request history `hist`
(Section 4, Definition 5). -/
noncomputable def primalDualState (I : OSCInstance X ι) [LinearOrder ι] (hist : List X) :
    Finset ι × (X →₀ ℝ) :=
  hist.foldl (primalDualStep I) (∅, 0)

/-- **Primal-Dual by Frequency** (Section 4, Definition 5; reproduced from Buchbinder–Naor 2009):
the deterministic online algorithm that increases `y_η` until some set `S ∈ 𝒮_η` becomes tight
(`y_S = c_S`) and purchases the smallest-indexed tight set in `𝒮_η`. -/
noncomputable def primalDualAlgorithm (I : OSCInstance X ι) [LinearOrder ι] :
    OnlineAlgorithm I where
  choose hist η := primalDualPick I (primalDualState I hist).2 η
  choose_mem hist η := (primalDualPick_spec I (primalDualState I hist).2 η).1

/-- The sets purchased by `primalDualAlgorithm` on `reqs` equal `(primalDualState I reqs).1`. -/
theorem primalDualAlgorithm_runPurchased_eq (I : OSCInstance X ι) [LinearOrder ι]
    (reqs : List X) :
    (primalDualAlgorithm I).runPurchased reqs = (primalDualState I reqs).1 := by
  induction reqs using List.reverseRecOn with
  | nil => simp [primalDualState]
  | append_singleton hist η ih =>
    classical
    have hfold : primalDualState I (hist ++ [η]) =
        primalDualStep I (primalDualState I hist) η := by
      simp [primalDualState]
    rw [hfold]
    by_cases hcov : I.CoveredBy ((primalDualAlgorithm I).runPurchased hist) η
    · rw [(primalDualAlgorithm I).runPurchased_append_singleton_of_covered hist η hcov, ih]
      have hcov' : I.CoveredBy (primalDualState I hist).1 η := ih ▸ hcov
      unfold primalDualStep
      simp [hcov']
    · rw [(primalDualAlgorithm I).runPurchased_append_singleton_of_not_covered hist η hcov, ih]
      have hcov' : ¬ I.CoveredBy (primalDualState I hist).1 η := ih ▸ hcov
      unfold primalDualStep
      simp only [hcov', ↓reduceIte]
      rfl

/-- Primal-dual invariants maintained across the request sequence `reqs`. -/
private structure PrimalDualInv (I : OSCInstance X ι) (reqs : List X)
    (P : Finset ι) (y : X →₀ ℝ) : Prop where
  dual_nonneg : ∀ η : X, 0 ≤ y η
  support_sub : ∀ η ∈ y.support, η ∈ reqs
  dual_feasible : ∀ i : ι, dualSetSum I y i ≤ I.cost i
  purchased_tight : ∀ i ∈ P, dualSetSum I y i = I.cost i

private theorem primalDualState_inv (I : OSCInstance X ι) [LinearOrder ι] (reqs : List X) :
    PrimalDualInv I reqs (primalDualState I reqs).1 (primalDualState I reqs).2 := by
  induction reqs using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ ↦ le_rfl, fun η hη ↦ by simp [primalDualState] at hη, fun i ↦ ?_,
      fun i hi ↦ by simp [primalDualState] at hi⟩
    simp only [primalDualState, List.foldl_nil, dualSetSum_zero]
    exact I.cost_nonneg i
  | append_singleton hist η ih =>
    classical
    have hfold : primalDualState I (hist ++ [η]) =
        primalDualStep I (primalDualState I hist) η := by
      simp [primalDualState]
    rw [hfold]
    unfold primalDualStep
    split_ifs with hcov
    · refine ⟨ih.dual_nonneg, fun x hx ↦ List.mem_append_left [η] (ih.support_sub x hx),
        ih.dual_feasible, ih.purchased_tight⟩
    · set P := (primalDualState I hist).1
      set y := (primalDualState I hist).2
      set Δ := primalDualDelta I y η
      set iStar := primalDualPick I y η
      have hΔ_nonneg : 0 ≤ Δ :=
        le_primalDualDelta I y fun i _ ↦ sub_nonneg.2 (ih.dual_feasible i)
      have hspec := primalDualPick_spec I y η
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x
        simp only [Finsupp.add_apply]
        have h1 : 0 ≤ y x := ih.dual_nonneg x
        have h2 : 0 ≤ Finsupp.single η Δ x := by
          by_cases hx : x = η
          · subst hx; simp [hΔ_nonneg]
          · simp [Finsupp.single_eq_of_ne hx]
        linarith
      · intro x hx
        rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hx
        by_cases hEq : x = η
        · subst hEq; simp
        · have hyx : y x ≠ 0 := by
            intro hy0
            apply hx
            rw [hy0, zero_add, Finsupp.single_eq_of_ne hEq]
          exact List.mem_append_left [η] (ih.support_sub x (Finsupp.mem_support_iff.2 hyx))
      · intro i
        by_cases hmem : η ∈ I.sets i
        · rw [dualSetSum_add_single_of_mem I y Δ hmem]
          have hle : Δ ≤ I.cost i - dualSetSum I y i := primalDualDelta_le I y hmem
          linarith
        · rw [dualSetSum_add_single_of_notMem I y Δ hmem]
          exact ih.dual_feasible i
      · intro i hi
        rw [Finset.mem_insert] at hi
        rcases hi with rfl | hiP
        · rw [dualSetSum_add_single_of_mem I y Δ hspec.1]
          have hslack : I.cost iStar - dualSetSum I y iStar = Δ := hspec.2.1
          linarith
        · have hnotmem : η ∉ I.sets i :=
            fun hmem ↦ hcov ((I.coveredBy_iff P η).2 ⟨i, hiP, hmem⟩)
          rw [dualSetSum_add_single_of_notMem I y Δ hnotmem]
          exact ih.purchased_tight i hiP

/-- **Primal-Dual by Frequency is `f`-competitive** (Buchbinder–Naor 2009; Section 4):
proved unconditionally under standard Lean axioms via weak LP duality. -/
theorem primalDual_isCompetitive (I : OSCInstance X ι) [LinearOrder ι] :
    (primalDualAlgorithm I).IsCompetitive (I.frequency : ℝ) := by
  classical
  rw [OnlineAlgorithm.isCompetitive_iff]
  intro reqs
  set P := (primalDualState I reqs).1
  set y := (primalDualState I reqs).2
  have hInv := primalDualState_inv I reqs
  obtain ⟨C, hCcov, hCopt⟩ := I.exists_isCover_optCost reqs
  have hcostP : (primalDualAlgorithm I).algCost reqs = ∑ i ∈ P, dualSetSum I y i := by
    rw [OnlineAlgorithm.algCost_eq_coverCost, primalDualAlgorithm_runPurchased_eq,
      OSCInstance.coverCost_eq_sum]
    exact Finset.sum_congr rfl fun i hi ↦ (hInv.purchased_tight i hi).symm
  have hupper : ∑ i ∈ P, dualSetSum I y i ≤ (I.frequency : ℝ) * dualTotal y := by
    rw [sum_dualSetSum_eq, dualTotal, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun η _ ↦ ?_
    have hcard : (P.filter (fun i ↦ η ∈ I.sets i)).card ≤ I.frequency := by
      have hsub : P.filter (fun i ↦ η ∈ I.sets i) ⊆ Finset.univ.filter (fun i ↦ η ∈ I.sets i) :=
        Finset.filter_subset_filter _ (Finset.subset_univ P)
      have hle1 := Finset.card_le_card hsub
      rw [← I.elemFrequency_eq_card_filter η] at hle1
      exact hle1.trans (I.elemFrequency_le_frequency η)
    have hcard_real : ((P.filter (fun i ↦ η ∈ I.sets i)).card : ℝ) ≤ (I.frequency : ℝ) := by
      exact_mod_cast hcard
    rw [mul_comm (I.frequency : ℝ) (y η)]
    exact mul_le_mul_of_nonneg_left hcard_real (hInv.dual_nonneg η)
  have hlower : dualTotal y ≤ I.coverCost C := by
    have h1 : dualTotal y ≤ ∑ i ∈ C, dualSetSum I y i := by
      rw [dualTotal, Finsupp.sum, sum_dualSetSum_eq]
      refine Finset.sum_le_sum fun η hη ↦ ?_
      have hηreqs : η ∈ reqs := hInv.support_sub η hη
      obtain ⟨i, hiC, hi_mem⟩ := (I.isCover_iff reqs C).1 hCcov η hηreqs
      have hpos : 1 ≤ (C.filter (fun j ↦ η ∈ I.sets j)).card :=
        Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hiC, hi_mem⟩⟩
      have hpos_real : (1 : ℝ) ≤ ((C.filter (fun j ↦ η ∈ I.sets j)).card : ℝ) := by
        exact_mod_cast hpos
      calc y η = y η * 1 := (mul_one _).symm
        _ ≤ y η * ((C.filter (fun j ↦ η ∈ I.sets j)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hpos_real (hInv.dual_nonneg η)
    have h2 : ∑ i ∈ C, dualSetSum I y i ≤ I.coverCost C := by
      rw [OSCInstance.coverCost_eq_sum]
      exact Finset.sum_le_sum fun i _ ↦ hInv.dual_feasible i
    exact h1.trans h2
  rw [hcostP, ← hCopt]
  exact hupper.trans (mul_le_mul_of_nonneg_left hlower (Nat.cast_nonneg I.frequency))

/-! ### Lemma 5: Primal-Dual by Frequency is monotone and therefore priceable -/

/-- **Lemma 5 (monotonicity)** (Section 4): The Primal-Dual by Frequency algorithm is monotone. -/
theorem lemma_primalDual_monotone (I : OSCInstance X ι) [LinearOrder ι] :
    (primalDualAlgorithm I).IsMonotone := by
  rw [OnlineAlgorithm.isMonotone_iff]
  intro hist
  apply lemma_pricing_with_tiebreak_implies_monotone (π := dualSlack I (primalDualState I hist).2)
  intro η _ i hi hne
  simp only [OnlineAlgorithm.assignmentSchemeAt_assign] at hne ⊢
  exact (primalDualPick_spec I (primalDualState I hist).2 η).2.2 i hi hne

/-- **Lemma 5** (Section 4): The Primal-Dual by Frequency algorithm is monotone and therefore
priceable. -/
theorem lemma_primalDual_monotone_and_priceable (I : OSCInstance X ι) [LinearOrder ι] :
    (primalDualAlgorithm I).IsMonotone ∧ (primalDualAlgorithm I).IsPriceable := by
  have hM := lemma_primalDual_monotone I
  exact ⟨hM, OnlineAlgorithm.isPriceable_of_isMonotone hM⟩

/-- The dynamic pricing algorithm obtained by applying `PathPrice` to Primal-Dual by Frequency
(Section 4, Theorem 3). -/
noncomputable def primalDualDynamicPricing (I : OSCInstance X ι) [LinearOrder ι] :
    DynamicPricingAlgorithm I :=
  pathPriceDynamicPricing (primalDualAlgorithm I) (lemma_primalDual_monotone I)

/-- `primalDualDynamicPricing` mimics `primalDualAlgorithm`. -/
theorem primalDualDynamicPricing_mimicsAlg (I : OSCInstance X ι) [LinearOrder ι] :
    (primalDualDynamicPricing I).MimicsAlg (primalDualAlgorithm I) :=
  pathPriceDynamicPricing_mimicsAlg (primalDualAlgorithm I) (lemma_primalDual_monotone I)

/-- `primalDualDynamicPricing` is `f`-competitive: every greedy client responding to its prices
incurs cost at most `I.frequency * I.optCost reqs` on every request sequence `reqs`. -/
theorem primalDualDynamicPricing_isCompetitive (I : OSCInstance X ι) [LinearOrder ι] :
    (primalDualDynamicPricing I).IsCompetitive (I.frequency : ℝ) :=
  (primalDualDynamicPricing I).isCompetitive_of_mimicsAlg
    (primalDualDynamicPricing_mimicsAlg I) (primalDual_isCompetitive I)

end PrimalDualDefs

/-! ### Lemma 6: Deterministic lower bound `f` (Alon et al. 2003, Section 4) -/

section LowerBound

/-- Sum of powers of two over a finset of natural numbers: `∑ i ∈ S, 2 ^ i`. -/
private def natBitMask (S : Finset ℕ) : ℕ :=
  ∑ i ∈ S, 2 ^ i

private theorem natBitMask_split (S : Finset ℕ) :
    natBitMask S = (if 0 ∈ S then 1 else 0) + 2 * ∑ i ∈ S.erase 0, 2 ^ (i - 1) := by
  unfold natBitMask
  by_cases h0 : 0 ∈ S
  · rw [ite_eq_left h0, ← Finset.add_sum_erase S (fun i ↦ 2 ^ i) h0,
      pow_zero, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ 0 := (Finset.mem_erase.1 hi).1
    have : i = (i - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  · rw [ite_eq_right h0, zero_add, Finset.erase_eq_of_notMem h0,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ 0 := fun h ↦ h0 (h ▸ hi)
    have : i = (i - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']

private theorem natBitMask_testBit (j : ℕ) :
    ∀ S : Finset ℕ, (natBitMask S).testBit j = decide (j ∈ S) := by
  induction j with
  | zero =>
    intro S
    rw [natBitMask_split S, Nat.testBit_zero]
    split_ifs with h0 <;> simp [h0, Nat.add_mul_mod_self_left]
  | succ j ih =>
    intro S
    let S' : Finset ℕ := (S.erase 0).image (· - 1)
    have hdiv : natBitMask S / 2 = natBitMask S' := by
      have hsum_img : ∑ i ∈ S.erase 0, 2 ^ (i - 1) = natBitMask S' := by
        unfold natBitMask
        rw [Finset.sum_image]
        intro a ha b hb hab
        have ha0 : a ≠ 0 := (Finset.mem_erase.1 ha).1
        have hb0 : b ≠ 0 := (Finset.mem_erase.1 hb).1
        dsimp only at hab
        omega
      rw [natBitMask_split S, hsum_img]
      split_ifs <;> omega
    rw [Nat.testBit_succ, hdiv, ih S']
    have hmem : j ∈ S' ↔ j + 1 ∈ S := by
      simp only [S', Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨a, ⟨ha0, haS⟩, hsub⟩
        have : a = j + 1 := by omega
        exact this ▸ haS
      · intro hS
        exact ⟨j + 1, ⟨Nat.succ_ne_zero j, hS⟩, Nat.add_sub_cancel j 1⟩
    simp [hmem]

private theorem sum_pow_two_range (k : ℕ) :
    ∑ i ∈ Finset.range k, 2 ^ i = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Binary integer corresponding to a subset `S ⊆ Fin k`: `∑ i ∈ S, 2 ^ i.val`. -/
private def finBitMask {k : ℕ} (S : Finset (Fin k)) : ℕ :=
  natBitMask (S.image Fin.val)

private theorem finBitMask_testBit {k : ℕ} (S : Finset (Fin k)) (j : Fin k) :
    (finBitMask S).testBit j.val = decide (j ∈ S) := by
  rw [finBitMask, natBitMask_testBit]
  have hmem : j.val ∈ S.image Fin.val ↔ j ∈ S := by
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨i, hiS, hval⟩
      exact Fin.ext hval ▸ hiS
    · intro hj
      exact ⟨j, hj, rfl⟩
  simp [hmem]

private theorem finBitMask_lt {k : ℕ} (S : Finset (Fin k)) : finBitMask S < 2 ^ k := by
  have hsub : S.image Fin.val ⊆ Finset.range k := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_range.2 i.isLt
  have hle : natBitMask (S.image Fin.val) ≤ ∑ i ∈ Finset.range k, 2 ^ i :=
    Finset.sum_le_sum_of_subset hsub
  rw [sum_pow_two_range] at hle
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  change natBitMask (S.image Fin.val) < 2 ^ k
  omega

private theorem one_le_finBitMask {k : ℕ} {S : Finset (Fin k)} (hS : S.Nonempty) :
    1 ≤ finBitMask S := by
  obtain ⟨i, hi⟩ := hS
  have hmem : i.val ∈ S.image Fin.val := Finset.mem_image_of_mem Fin.val hi
  have hle : 2 ^ i.val ≤ natBitMask (S.image Fin.val) :=
    Finset.single_le_sum (f := fun n ↦ 2 ^ n) (fun _ _ ↦ Nat.zero_le _) hmem
  have hpos : 1 ≤ 2 ^ i.val := Nat.one_le_two_pow
  exact hpos.trans hle

/-- The binary hypercube lower-bound instance from Section 4 (Lemma 6, reproduced from Alon et al.
2003): universe `𝒳 = {1, ..., 2^k - 1}`, sets `S_0, ..., S_{k-1}` where `S_i` contains all numbers
whose `i`-th least significant bit is `1`, each with unit cost `1`. -/
def binaryLowerBoundInstance (k : ℕ) :
    OSCInstance {n : ℕ // 1 ≤ n ∧ n < 2 ^ k} (Fin k) where
  sets i := {x | x.val.testBit i.val = true}
  cost _ := 1
  cost_nonneg _ := zero_le_one
  coverable x := by
    by_contra hnone
    push Not at hnone
    have hzero : x.val = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.zero_testBit]
      by_cases hjk : j < k
      · have hfalse := hnone ⟨j, hjk⟩
        cases htb : x.val.testBit j
        · rfl
        · exact (hfalse htb).elim
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.2.2
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hjk)))
    have := x.2.1
    omega

/-- For `k ≥ 1`, the frequency of `binaryLowerBoundInstance k` is exactly `k` (attained by
`2^k - 1`, whose binary representation has all `k` bits set to `1`). -/
theorem binaryLowerBoundInstance_frequency {k : ℕ} (hk : 1 ≤ k) :
    (binaryLowerBoundInstance k).frequency = k := by
  apply le_antisymm
  · rw [OSCInstance.frequency_le_iff]
    intro x
    have hle := (binaryLowerBoundInstance k).elemFrequency_le_card x
    simpa only [Fintype.card_fin] using hle
  · have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    let xAll : {n : ℕ // 1 ≤ n ∧ n < 2 ^ k} :=
      ⟨finBitMask Finset.univ, one_le_finBitMask hne, finBitMask_lt Finset.univ⟩
    have hfreq : (binaryLowerBoundInstance k).elemFrequency xAll = k := by
      classical
      rw [OSCInstance.elemFrequency_eq_card_filter]
      have hEq : Finset.univ.filter (fun i : Fin k ↦ xAll ∈ (binaryLowerBoundInstance k).sets i) =
          Finset.univ := by
        ext i
        simp [binaryLowerBoundInstance, xAll, finBitMask_testBit]
      rw [hEq, Finset.card_univ, Fintype.card_fin]
    have hle := (binaryLowerBoundInstance k).elemFrequency_le_frequency xAll
    rwa [hfreq] at hle

/-- Inductive adversary construction for Lemma 6: for every `t ≤ k`, the adversary builds a
request sequence `reqs` of length `t` forcing `alg` to purchase `t` distinct sets, while every
unpurchased set `j ∉ alg.runPurchased reqs` covers every element requested so far. -/
private theorem binaryLowerBound_adversary_step {k : ℕ}
    (alg : OnlineAlgorithm (binaryLowerBoundInstance k)) (t : ℕ) (ht : t ≤ k) :
    ∃ reqs : List {n : ℕ // 1 ≤ n ∧ n < 2 ^ k},
      reqs.length = t ∧
      (alg.runPurchased reqs).card = t ∧
      ∀ x ∈ reqs, ∀ j : Fin k, j ∉ alg.runPurchased reqs →
        x ∈ (binaryLowerBoundInstance k).sets j := by
  induction t with
  | zero =>
    exact ⟨[], rfl, by simp, fun _ hx ↦ by simp at hx⟩
  | succ t ih =>
    obtain ⟨hist, hlen, hcard, huncov_all⟩ := ih (Nat.le_of_succ_le ht)
    let P : Finset (Fin k) := alg.runPurchased hist
    let R : Finset (Fin k) := Finset.univ \ P
    have hRcard : R.card = k - t := by
      have hsub : P ⊆ Finset.univ := Finset.subset_univ P
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
      exact congrArg (k - ·) hcard
    have hRne : R.Nonempty := Finset.card_pos.1 (by omega)
    let η : {n : ℕ // 1 ≤ n ∧ n < 2 ^ k} :=
      ⟨finBitMask R, one_le_finBitMask hRne, finBitMask_lt R⟩
    have hη_uncov : ¬ (binaryLowerBoundInstance k).CoveredBy P η := by
      rw [OSCInstance.coveredBy_iff]
      rintro ⟨i, hiP, hi_mem⟩
      have htb : η.val.testBit i.val = true := hi_mem
      rw [finBitMask_testBit] at htb
      have hiR : i ∈ R := of_decide_eq_true htb
      exact (Finset.mem_sdiff.1 hiR).2 hiP
    have hchoose_not_mem : alg.choose hist η ∉ P := by
      intro hmem
      exact hη_uncov (((binaryLowerBoundInstance k).coveredBy_iff P η).2
        ⟨alg.choose hist η, hmem, alg.choose_mem hist η⟩)
    have hstep : alg.runPurchased (hist ++ [η]) = insert (alg.choose hist η) P :=
      alg.runPurchased_append_singleton_of_not_covered hist η hη_uncov
    refine ⟨hist ++ [η], by simp [hlen], ?_, ?_⟩
    · rw [hstep, Finset.card_insert_of_notMem hchoose_not_mem, hcard]
    · intro x hx j hj
      rw [hstep, Finset.mem_insert, not_or] at hj
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact huncov_all x hx j hj.2
      · change (finBitMask R).testBit j.val = true
        rw [finBitMask_testBit]
        exact decide_eq_true (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj.2⟩)

/-- **Lemma 6 (explicit adversary witness)** (Section 4; reproduced from Alon et al. 2003):
For every `k ≥ 1` and every deterministic online algorithm `alg` on `binaryLowerBoundInstance k`,
there exists a request sequence `reqs` of length `k` with `optCost reqs = 1` and
`alg.algCost reqs = k`. -/
theorem lemma_det_lower_bound_witness {k : ℕ} (hk : 1 ≤ k)
    (alg : OnlineAlgorithm (binaryLowerBoundInstance k)) :
    ∃ reqs : List {n : ℕ // 1 ≤ n ∧ n < 2 ^ k},
      (binaryLowerBoundInstance k).optCost reqs = 1 ∧
      alg.algCost reqs = k := by
  obtain ⟨hist, _, hcard, huncov_all⟩ :=
    binaryLowerBound_adversary_step alg (k - 1) (Nat.sub_le k 1)
  let P : Finset (Fin k) := alg.runPurchased hist
  let R : Finset (Fin k) := Finset.univ \ P
  have hRcard : R.card = 1 := by
    have hsub : P ⊆ Finset.univ := Finset.subset_univ P
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, hcard]
    omega
  obtain ⟨j, hRj⟩ := Finset.card_eq_one.1 hRcard
  have hj_not_P : j ∉ P := by
    have hjR : j ∈ R := by rw [hRj]; exact Finset.mem_singleton_self j
    exact (Finset.mem_sdiff.1 hjR).2
  let η : {n : ℕ // 1 ≤ n ∧ n < 2 ^ k} :=
    ⟨finBitMask R, one_le_finBitMask (by rw [hRj]; exact Finset.singleton_nonempty j),
      finBitMask_lt R⟩
  have hη_uncov : ¬ (binaryLowerBoundInstance k).CoveredBy P η := by
    rw [OSCInstance.coveredBy_iff]
    rintro ⟨i, hiP, hi_mem⟩
    have htb : η.val.testBit i.val = true := hi_mem
    rw [finBitMask_testBit] at htb
    have hiR : i ∈ R := of_decide_eq_true htb
    exact (Finset.mem_sdiff.1 hiR).2 hiP
  have hchoose_eq : alg.choose hist η = j := by
    have htb : η.val.testBit (alg.choose hist η).val = true := alg.choose_mem hist η
    rw [finBitMask_testBit] at htb
    have hmem : alg.choose hist η ∈ R := of_decide_eq_true htb
    rw [hRj, Finset.mem_singleton] at hmem
    exact hmem
  have hstep : alg.runPurchased (hist ++ [η]) = insert j P := by
    rw [alg.runPurchased_append_singleton_of_not_covered hist η hη_uncov, hchoose_eq]
  refine ⟨hist ++ [η], ?_, ?_⟩
  · apply le_antisymm
    · have hcov : (binaryLowerBoundInstance k).IsCover (hist ++ [η]) {j} := by
        rw [OSCInstance.isCover_iff]
        intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        refine ⟨j, Finset.mem_singleton_self j, ?_⟩
        rcases hx with hx | rfl
        · exact huncov_all x hx j hj_not_P
        · change (finBitMask R).testBit j.val = true
          rw [finBitMask_testBit]
          exact decide_eq_true (by rw [hRj]; exact Finset.mem_singleton_self j)
      have hle := (binaryLowerBoundInstance k).optCost_le_coverCost hcov
      simpa [OSCInstance.coverCost_singleton, binaryLowerBoundInstance] using hle
    · rw [OSCInstance.le_optCost_iff]
      intro C hC
      obtain ⟨i, hiC, _⟩ := (binaryLowerBoundInstance k).isCover_iff (hist ++ [η]) C |>.1 hC η
        (List.mem_append_right hist (List.mem_singleton_self η))
      have hle := (binaryLowerBoundInstance k).coverCost_mono (Finset.singleton_subset_iff.2 hiC)
      simpa [OSCInstance.coverCost_singleton, binaryLowerBoundInstance] using hle
  · rw [OnlineAlgorithm.algCost_eq_coverCost, hstep, OSCInstance.coverCost_eq_sum]
    simp only [binaryLowerBoundInstance, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_insert_of_notMem hj_not_P]
    have hPcard : P.card = k - 1 := hcard
    rw [hPcard]
    have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk
    exact_mod_cast hsub

/-- **Lemma 6** (Section 4; reproduced from Alon et al. 2003): No deterministic algorithm for the
Online Set Cover problem is better than `f`-competitive. For every `f ≥ 1` and every `c < f`,
there exists an OSC instance of frequency `f` on which no deterministic online algorithm is
`c`-competitive. -/
theorem lemma_det_lower_bound {f : ℕ} (hf : 1 ≤ f) {c : ℝ} (hc : c < (f : ℝ)) :
    ∃ (I : OSCInstance {n : ℕ // 1 ≤ n ∧ n < 2 ^ f} (Fin f)),
      I.frequency = f ∧
      ∀ alg : OnlineAlgorithm I,
        (∃ reqs : List {n : ℕ // 1 ≤ n ∧ n < 2 ^ f},
          0 < I.optCost reqs ∧ c < alg.algCost reqs / I.optCost reqs) ∧
        ¬ alg.IsCompetitive c := by
  refine ⟨binaryLowerBoundInstance f, binaryLowerBoundInstance_frequency hf, fun alg ↦ ?_⟩
  obtain ⟨reqs, hopt, hcost⟩ := lemma_det_lower_bound_witness hf alg
  refine ⟨⟨reqs, by rw [hopt]; exact zero_lt_one, by rw [hcost, hopt, div_one]; exact hc⟩, ?_⟩
  intro hcomp
  rw [OnlineAlgorithm.isCompetitive_iff] at hcomp
  have hle := hcomp reqs
  rw [hcost, hopt, mul_one] at hle
  linarith

end LowerBound

/-! ### Main Theorems: Theorem 3 (Section 4) and Theorem 1 (Section 1.3) -/

section MainTheorems

/-- **Theorem 3** (Section 4): There is an `f`-competitive dynamic pricing algorithm for the
Online Set Cover problem (`primalDualDynamicPricing`), and this is optimal for deterministic
algorithms (no deterministic online algorithm achieves competitive ratio strictly better than `f`
across all frequency-`f` instances). -/
theorem theorem_f_competitive_dynamic_pricing_optimal :
    (∀ (X : Type u) (ι : Type v) [Fintype ι] [LinearOrder ι] (I : OSCInstance X ι),
      (primalDualDynamicPricing I).IsCompetitive (I.frequency : ℝ)) ∧
    (∀ (f : ℕ), 1 ≤ f → ∀ c : ℝ, c < (f : ℝ) →
      ∃ I : OSCInstance {n : ℕ // 1 ≤ n ∧ n < 2 ^ f} (Fin f),
        I.frequency = f ∧ ∀ alg : OnlineAlgorithm I, ¬ alg.IsCompetitive c) := by
  refine ⟨fun _ _ _ _ I ↦ primalDualDynamicPricing_isCompetitive I, ?_⟩
  intro f hf c hc
  obtain ⟨I, hfreq, hlb⟩ := lemma_det_lower_bound hf hc
  exact ⟨I, hfreq, fun alg ↦ (hlb alg).2⟩

/-- **Theorem 1** (Section 1.3, primary result): There is a `Θ(f)`-competitive dynamic pricing
algorithm for the Online Set Cover problem (specifically achieving exact competitive factor `1 * f`
upper bound and matching `1 * f` lower bound), and this is optimal for deterministic algorithms. -/
theorem theorem_main_theta_f_competitive :
    (∃ C : ℝ, 0 < C ∧
      ∀ (X : Type u) (ι : Type v) [Fintype ι] [LinearOrder ι] (I : OSCInstance X ι),
        (primalDualDynamicPricing I).IsCompetitive (C * (I.frequency : ℝ))) ∧
    (∀ (f : ℕ), 1 ≤ f → ∀ c : ℝ, c < (f : ℝ) →
      ∃ I : OSCInstance {n : ℕ // 1 ≤ n ∧ n < 2 ^ f} (Fin f),
        I.frequency = f ∧ ∀ alg : OnlineAlgorithm I, ¬ alg.IsCompetitive c) := by
  refine ⟨⟨1, zero_lt_one, fun _ _ _ _ I ↦ ?_⟩,
    theorem_f_competitive_dynamic_pricing_optimal.{u, v}.2⟩
  rw [one_mul]
  exact primalDualDynamicPricing_isCompetitive I

end MainTheorems

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete non-degenerate frequency-3 OSC instance with non-uniform costs:
universe `Fin 3`, sets `S_0 = {0, 1}` (cost `2`), `S_1 = {1, 2}` (cost `3`), and
`S_2 = {0, 1, 2}` (cost `4`). -/
def nontrivialWitnessInstance : OSCInstance (Fin 3) (Fin 3) where
  sets
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {1, 2}
    | ⟨2, _⟩ => Set.univ
  cost
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 3
    | ⟨2, _⟩ => 4
  cost_nonneg
    | ⟨0, _⟩ => by norm_num
    | ⟨1, _⟩ => by norm_num
    | ⟨2, _⟩ => by norm_num
  coverable η := ⟨2, Set.mem_univ η⟩

/-- Joint non-vacuity witness on a non-degenerate frequency-3 instance with non-uniform costs:
`nontrivialWitnessInstance` has frequency `3`, its Primal-Dual algorithm is monotone and priceable,
and `primalDualDynamicPricing` strictly mimics it and is `3`-competitive. -/
theorem nonvacuity_nontrivial_osc_instance :
    nontrivialWitnessInstance.frequency = 3 ∧
    (primalDualAlgorithm nontrivialWitnessInstance).IsMonotone ∧
    (primalDualAlgorithm nontrivialWitnessInstance).IsPriceable ∧
    (primalDualDynamicPricing nontrivialWitnessInstance).MimicsAlg
      (primalDualAlgorithm nontrivialWitnessInstance) ∧
    (primalDualDynamicPricing nontrivialWitnessInstance).IsCompetitive 3 := by
  have hfreq : nontrivialWitnessInstance.frequency = 3 := by
    apply le_antisymm
    · rw [OSCInstance.frequency_le_iff]
      intro η
      have hle := nontrivialWitnessInstance.elemFrequency_le_card η
      simpa only [Fintype.card_fin] using hle
    · have h1 : nontrivialWitnessInstance.elemFrequency 1 = 3 := by
        classical
        rw [OSCInstance.elemFrequency_eq_card_filter]
        have hEq : Finset.univ.filter
            (fun i : Fin 3 ↦ (1 : Fin 3) ∈ nontrivialWitnessInstance.sets i) = Finset.univ := by
          ext i
          rw [Finset.mem_filter]
          match i with
          | ⟨0, _⟩ => simp [nontrivialWitnessInstance]
          | ⟨1, _⟩ => simp [nontrivialWitnessInstance]
          | ⟨2, _⟩ => simp [nontrivialWitnessInstance]
        rw [hEq, Finset.card_univ, Fintype.card_fin]
      have hle := nontrivialWitnessInstance.elemFrequency_le_frequency 1
      rwa [h1] at hle
  have hcomp := primalDualDynamicPricing_isCompetitive nontrivialWitnessInstance
  rw [hfreq] at hcomp
  exact ⟨hfreq, lemma_primalDual_monotone _,
    (lemma_primalDual_monotone_and_priceable _).2,
    primalDualDynamicPricing_mimicsAlg _, by simpa using hcomp⟩

/-- Sharpness witness showing monotonicity and priceability are nontrivial: on a 2-element,
2-set instance where both sets cover both elements, an algorithm assigning `0 ↦ S_1` and
`1 ↦ S_0` induces a 2-cycle in the preference graph and is neither monotone nor priceable. -/
theorem witness_non_monotone_not_priceable :
    ∃ (I : OSCInstance (Fin 2) (Fin 2)) (alg : OnlineAlgorithm I),
      ¬ alg.IsMonotone ∧ ¬ alg.IsPriceable := by
  let I : OSCInstance (Fin 2) (Fin 2) :=
    { sets := fun _ ↦ Set.univ
      cost := fun _ ↦ 1
      cost_nonneg := fun _ ↦ zero_le_one
      coverable := fun η ↦ ⟨0, Set.mem_univ η⟩ }
  let alg : OnlineAlgorithm I :=
    { choose := fun _ η ↦ if η = 0 then 1 else 0
      choose_mem := fun _ η ↦ Set.mem_univ η }
  have hnotM : ¬ alg.IsMonotone := by
    intro hM
    rw [OnlineAlgorithm.isMonotone_iff] at hM
    have hA : Relation.Acyclic (preferenceGraph (alg.assignmentSchemeAt [])).Adj :=
      (AssignmentScheme.isMonotone_iff _).1 (hM [])
    have huncov0 : (0 : Fin 2) ∈ alg.uncovered [] := by
      rw [OnlineAlgorithm.mem_uncovered_iff, OnlineAlgorithm.runPurchased_nil,
        OSCInstance.coveredBy_iff]
      simp
    have huncov1 : (1 : Fin 2) ∈ alg.uncovered [] := by
      rw [OnlineAlgorithm.mem_uncovered_iff, OnlineAlgorithm.runPurchased_nil,
        OSCInstance.coveredBy_iff]
      simp
    have h01 : (preferenceGraph (alg.assignmentSchemeAt [])).Adj 0 1 := by
      rw [preferenceGraph_adj_iff]
      refine ⟨by decide, 0, huncov0, Set.mem_univ 0, Set.mem_univ 0, ?_⟩
      simp [alg]
    have h10 : (preferenceGraph (alg.assignmentSchemeAt [])).Adj 1 0 := by
      rw [preferenceGraph_adj_iff]
      refine ⟨by decide, 1, huncov1, Set.mem_univ 1, Set.mem_univ 1, ?_⟩
      simp [alg]
    have hcycle : Relation.TransGen (preferenceGraph (alg.assignmentSchemeAt [])).Adj 0 0 :=
      Relation.TransGen.head h01 (Relation.TransGen.single h10)
    exact hA.irrefl 0 hcycle
  exact ⟨I, alg, hnotM, fun hP ↦ hnotM ((theorem_priceable_iff_monotone alg).1 hP)⟩

end Witnesses

end Papers.arxiv_2409_15094
