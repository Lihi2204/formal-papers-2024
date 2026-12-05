module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Zhang, Yun Hui Lin, Gerardo
   Berbeglia, "Approximate Resolution of Stochastic Choice-based Discrete Planning",
   arXiv:2409.12436, https://arxiv.org/abs/2409.12436. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2409_12436.Applications
public import Papers.arxiv_2409_12436.BendersInteger
public import Papers.arxiv_2409_12436.Defs
public import Papers.arxiv_2409_12436.Formulation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heuristic Cut Separation, Stage-1 Stabilization, and Cooperative-Scenario Reduction

Formalization of the greedy primal rounding heuristic for integer Benders cut separation, Stage-1
stabilization and stopping criterion, and the cooperative-scenario analysis showing redundancy of
customer-choice constraints and reduction of `[MSMFLP]` to `[SAFLP]` from Jiajie Zhang, Yun Hui
Lin, and Gerardo Berbeglia, *Approximate Resolution of Stochastic Choice-based Discrete Planning*
(`arXiv:2409.12436`), proved under standard Lean axioms.

## Main declarations

- **Descending sorting and greedy primal rounding**: `exists_antitone_equiv_fin`,
  `greedyTopKVec`, `isBinaryVec_greedyTopKVec`, `sum_greedyTopKVec_eq`, `caopGreedyRound`,
  `caopGreedyRound_none_eq_one`, `caopGreedyRound_mem_caopDecisionSpace`,
  `caopGreedyRound_eq_self_of_sum_eq`, `caopGreedyRound_integerBendersCut_valid`,
  `flopFacilityMax`, `exists_flopFacilityArgmax`, `flopGreedyRound`,
  `flopGreedyRound_mem_flopDecisionSpace`, `flopGreedyRound_eq_self`, `msmflpGreedyRound`,
  `msmflpGreedyRound_mem_msmflpDecisionSpace`, `msmflpGreedyRound_eq_self`.
- **Stage-1 stabilization and stopping criterion**: `stabilizeIterate`, `updateStabilizer`,
  `stabilizeIterate_eq_smul_add`, `updateStabilizer_eq_convexComb`,
  `stabilizeIterate_mem_of_convex`, `updateStabilizer_mem_of_convex`,
  `stabilizeIterate_mem_polyhedralRelaxSet`, `updateStabilizer_mem_polyhedralRelaxSet`,
  `stabilizeIterate_mem_convexHull`, `updateStabilizer_mem_convexHull`, `stabilizeIterate_one`,
  `stabilizeIterate_self`, `updateStabilizer_self`, `abs_stabilizeIterate_sub`,
  `abs_updateStabilizer_sub`, `stage1_stopping_criterion_bound`.
- **Cooperative scenarios, reduced constraints, and `[MSMFLP]` to `[SAFLP]` reduction**:
  `IsCooperativeScenario`, `cooperativeScenarios`, `mem_cooperativeScenarios_iff_eq_of_unique`,
  `IsSAFLPSPFeasible`, `saflpSpOptVal`, `IsSPFeasible.isSAFLPSPFeasible`,
  `spOptVal_le_saflpSpOptVal`, `saflpSpOptVal_eq_sup'_offerSet`,
  `isCooperativeScenario_iff_spOptVal_eq_saflpSpOptVal`, `IsReducedADPPFeasible`,
  `reducedADPPOptVal`, `IsADPPFeasible.isReducedADPPFeasible`,
  `reducedADPPOptVal_eq_adppOptVal`, `IsSAFLPFeasible`, `saflpOptVal`,
  `IsADPPFeasible.isSAFLPFeasible`, `adppOptVal_le_saflpOptVal`,
  `saflpOptVal_eq_adppOptVal_of_all_cooperative`, `msmflp_cooperativeScenarios_eq_univ`,
  `msmflp_adppOptVal_eq_saflpOptVal`, `msmflp_saflp_opt_isADPPFeasible`.
- **Non-vacuity and contrast check**: `caop_nonredundant_and_msmflp_redundant_check`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2409.12436`):
- Section 3.2.3: `exists_antitone_equiv_fin`,
  `greedyTopKVec`, `caopGreedyRound`, `caopGreedyRound_none_eq_one`,
  `caopGreedyRound_mem_caopDecisionSpace`, `caopGreedyRound_eq_self_of_sum_eq`,
  `caopGreedyRound_integerBendersCut_valid`, `flopFacilityMax`, `flopGreedyRound`,
  `flopGreedyRound_mem_flopDecisionSpace`, `flopGreedyRound_eq_self`, `msmflpGreedyRound`,
  `msmflpGreedyRound_mem_msmflpDecisionSpace`, `msmflpGreedyRound_eq_self`.
- Section 3.2.4 (`\label{sec:implement}`, Eqs. `(34)`–`(35)`): `stabilizeIterate`,
  `updateStabilizer`, `stabilizeIterate_mem_polyhedralRelaxSet`,
  `updateStabilizer_mem_polyhedralRelaxSet`, `stabilizeIterate_mem_convexHull`,
  `updateStabilizer_mem_convexHull`, `abs_stabilizeIterate_sub`, `abs_updateStabilizer_sub`,
  `stage1_stopping_criterion_bound`.
- Section 6, Eqs. `(48)`–`(49)`, Constraint `(50)`, and Model `[SAFLP]` (`\label{model:SAFLP}`,
  Eqs. `(51a)`–`(51b)`):
  `IsCooperativeScenario`, `cooperativeScenarios`, `mem_cooperativeScenarios_iff_eq_of_unique`,
  `IsSAFLPSPFeasible`, `saflpSpOptVal`, `isCooperativeScenario_iff_spOptVal_eq_saflpSpOptVal`,
  `IsReducedADPPFeasible`, `reducedADPPOptVal`, `reducedADPPOptVal_eq_adppOptVal`,
  `IsSAFLPFeasible`, `saflpOptVal`, `saflpOptVal_eq_adppOptVal_of_all_cooperative`,
  `msmflp_cooperativeScenarios_eq_univ`, `msmflp_adppOptVal_eq_saflpOptVal`,
  `msmflp_saflp_opt_isADPPFeasible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_12436

/-! ### Descending sort permutation and greedy primal rounding -/

section GreedyRounding

private lemma card_fin_filter_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun t : Fin n ↦ t.val < k).card = k := by
  have hEq :
      (Finset.univ.filter fun t : Fin n ↦ t.val < k) = Finset.univ.image (Fin.castLE hk) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun ht ↦ ⟨⟨t.val, ht⟩, rfl⟩, ?_⟩
    rintro ⟨s, rfl⟩
    exact s.isLt
  rw [hEq, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]

/-- Every real-valued function on a finite type admits a descending enumeration indexed by
`Fin (Fintype.card α)`. -/
theorem exists_antitone_equiv_fin {α : Type*} [Fintype α] (f : α → ℝ) :
    ∃ π : Fin (Fintype.card α) ≃ α, Antitone (f ∘ π) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let g : Fin (Fintype.card α) → ℝ := fun i ↦ -f (e.symm i)
  let σ : Equiv.Perm (Fin (Fintype.card α)) := Tuple.sort g
  refine ⟨σ.trans e.symm, fun i j hij ↦ ?_⟩
  have hmono : g (σ i) ≤ g (σ j) := Tuple.monotone_sort g hij
  dsimp only [g, Function.comp_apply, Equiv.trans_apply] at hmono ⊢
  linarith

/-- Greedy binary indicator selecting the first `k` coordinates according to the enumeration
`π : Fin (Fintype.card α) ≃ α`. -/
noncomputable def greedyTopKVec {α : Type*} [Fintype α] (k : ℕ)
    (π : Fin (Fintype.card α) ≃ α) (a : α) : ℝ :=
  @ite ℝ ((π.symm a).val < k) (Classical.propDecidable _) 1 0

lemma greedyTopKVec_def {α : Type*} [Fintype α] (k : ℕ) (π : Fin (Fintype.card α) ≃ α) :
    greedyTopKVec k π = fun a ↦ @ite ℝ ((π.symm a).val < k) (Classical.propDecidable _) 1 0 := by
  ext a; simp only [greedyTopKVec]

@[simp, grind =]
lemma greedyTopKVec_apply {α : Type*} [Fintype α] (k : ℕ) (π : Fin (Fintype.card α) ≃ α)
    (a : α) :
    greedyTopKVec k π a = @ite ℝ ((π.symm a).val < k) (Classical.propDecidable _) 1 0 := by
  simp only [greedyTopKVec]

/-- Every greedy top-`k` vector is binary. -/
theorem isBinaryVec_greedyTopKVec {α : Type*} [Fintype α] (k : ℕ)
    (π : Fin (Fintype.card α) ≃ α) :
    Optimization.IsBinaryVec (greedyTopKVec k π) := by
  classical
  intro a
  rw [greedyTopKVec_apply]
  split_ifs
  · exact Optimization.isBinary_one
  · exact Optimization.isBinary_zero

/-- Whenever `k ≤ Fintype.card α`, the coordinates of `greedyTopKVec k π` sum to `k`. -/
theorem sum_greedyTopKVec_eq {α : Type*} [Fintype α] {k : ℕ} (hk : k ≤ Fintype.card α)
    (π : Fin (Fintype.card α) ≃ α) :
    ∑ a : α, greedyTopKVec k π a = (k : ℝ) := by
  classical
  have hcomp :
      ∑ a : α, greedyTopKVec k π a =
        ∑ t : Fin (Fintype.card α), if t.val < k then (1 : ℝ) else 0 := by
    rw [← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [greedyTopKVec_apply]
  rw [hcomp, Finset.sum_boole, card_fin_filter_lt hk]

private lemma greedyTopKVec_eq_self_of_binary {α : Type*} [Fintype α] {k : ℕ} {x : α → ℝ}
    {π : Fin (Fintype.card α) ≃ α} (hx_bin : Optimization.IsBinaryVec x)
    (hsum : ∑ a : α, x a = (k : ℝ)) (hanti : Antitone (x ∘ π)) :
    greedyTopKVec k π = x := by
  classical
  have hcard_offer : (offerSet x).card = k := by
    exact_mod_cast (card_offerSet_eq_sum hx_bin).trans hsum
  let S : Finset (Fin (Fintype.card α)) := Finset.univ.filter fun t ↦ x (π t) = 1
  have hScard : S.card = k := by
    have hmap : S.image π = offerSet x := by
      ext a
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_offerSet_iff]
      exact ⟨by rintro ⟨t, ht, rfl⟩; exact ht, fun ha ↦ ⟨π.symm a, by simpa using ha, by simp⟩⟩
    rw [← Finset.card_image_of_injective S π.injective, hmap, hcard_offer]
  ext a
  rw [greedyTopKVec_apply]
  set i : Fin (Fintype.card α) := π.symm a with hi_def
  have hπi : π i = a := π.apply_symm_apply a
  split_ifs with hilt
  · rcases (Optimization.isBinary_iff (x a)).mp (hx_bin a) with h0 | h1
    · exfalso
      have hsub : S ⊆ Finset.univ.filter fun t : Fin (Fintype.card α) ↦ t.val < i.val := by
        intro t ht
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        by_contra hge
        have hle : i ≤ t := Fin.le_def.mpr (Nat.le_of_not_lt hge)
        have hxt : x (π t) ≤ x (π i) := hanti hle
        rw [hπi, h0, ht] at hxt
        linarith
      have hle_card : S.card ≤ i.val := by
        calc S.card
            ≤ (Finset.univ.filter fun t : Fin (Fintype.card α) ↦ t.val < i.val).card :=
              Finset.card_le_card hsub
          _ = i.val := card_fin_filter_lt i.isLt.le
      omega
    · exact h1.symm
  · rcases (Optimization.isBinary_iff (x a)).mp (hx_bin a) with h0 | h1
    · exact h0.symm
    · exfalso
      have hsub : Finset.univ.filter (fun t : Fin (Fintype.card α) ↦ t.val < i.val + 1) ⊆ S := by
        intro t ht
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        have hle : t ≤ i := Fin.le_def.mpr (Nat.lt_succ_iff.mp ht)
        have hxt : x (π i) ≤ x (π t) := hanti hle
        have hxt_le : x (π t) ≤ 1 := (hx_bin (π t)).le_one
        rw [hπi, h1] at hxt
        linarith
      have hge_card : i.val + 1 ≤ S.card := by
        calc i.val + 1
            = (Finset.univ.filter fun t : Fin (Fintype.card α) ↦ t.val < i.val + 1).card :=
              (card_fin_filter_lt (Nat.succ_le_of_lt i.isLt)).symm
          _ ≤ S.card := Finset.card_le_card hsub
      omega

/-- Greedy primal rounding operator for `[CAOP]`, selecting the top `τ + 1` coordinates of
`Option 𝒜` according to the descending permutation `π`. -/
noncomputable def caopGreedyRound {𝒜 : Type*} [Fintype 𝒜] (τ : ℕ)
    (π : Fin (Fintype.card (Option 𝒜)) ≃ Option 𝒜) : Option 𝒜 → ℝ :=
  greedyTopKVec (τ + 1) π

lemma caopGreedyRound_def {𝒜 : Type*} [Fintype 𝒜] (τ : ℕ)
    (π : Fin (Fintype.card (Option 𝒜)) ≃ Option 𝒜) :
    caopGreedyRound τ π = greedyTopKVec (τ + 1) π := by
  rfl

@[simp, grind =]
lemma caopGreedyRound_apply {𝒜 : Type*} [Fintype 𝒜] (τ : ℕ)
    (π : Fin (Fintype.card (Option 𝒜)) ≃ Option 𝒜) (j : Option 𝒜) :
    caopGreedyRound τ π j = greedyTopKVec (τ + 1) π j := by
  rfl

/-- Under a descending permutation of a relaxed `[CAOP]` vector `xbar ∈ caopRelaxSpace τ`, the
outside option `none` always lies among the top `τ + 1` coordinates and is rounded to `1`. -/
theorem caopGreedyRound_none_eq_one {𝒜 : Type*} [Fintype 𝒜] {τ : ℕ} {xbar : Option 𝒜 → ℝ}
    {π : Fin (Fintype.card (Option 𝒜)) ≃ Option 𝒜}
    (hx : xbar ∈ caopRelaxSpace τ) (hanti : Antitone (xbar ∘ π)) :
    caopGreedyRound τ π none = 1 := by
  classical
  obtain ⟨hx_unit, hx_none, hx_sum⟩ := mem_caopRelaxSpace_iff.mp hx
  rw [caopGreedyRound_apply, greedyTopKVec_apply]
  split_ifs with hlt
  · rfl
  · exfalso
    set i : Fin (Fintype.card (Option 𝒜)) := π.symm none with hi_def
    have hge : τ + 1 ≤ i.val := Nat.le_of_not_lt hlt
    let S : Finset (Fin (Fintype.card (Option 𝒜))) :=
      Finset.univ.filter fun t ↦ t.val < i.val + 1
    have hScard : S.card = i.val + 1 := card_fin_filter_lt (Nat.succ_le_of_lt i.isLt)
    have hsum_ge : (S.card : ℝ) ≤ ∑ j : Option 𝒜, xbar j := by
      rw [← Equiv.sum_comp π]
      calc (S.card : ℝ)
          = ∑ _t ∈ S, (1 : ℝ) := by simp
        _ ≤ ∑ t ∈ S, xbar (π t) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            have hle : t ≤ i := Fin.le_def.mpr (Nat.lt_succ_iff.mp ht)
            have h1 : xbar (π i) ≤ xbar (π t) := hanti hle
            rw [hi_def, π.apply_symm_apply, hx_none] at h1
            exact h1
        _ ≤ ∑ t : Fin (Fintype.card (Option 𝒜)), xbar (π t) :=
            Finset.sum_le_univ_sum_of_nonneg fun t ↦
              (Optimization.isUnitIntervalVec_iff.mp hx_unit (π t)).1
    have hcard_ge : (τ : ℝ) + 2 ≤ (S.card : ℝ) := by
      rw [hScard]
      exact_mod_cast (by omega : τ + 2 ≤ i.val + 1)
    linarith

/-- Greedy rounding maps any relaxed `[CAOP]` vector `xbar ∈ caopRelaxSpace τ` (for
`τ ≤ Fintype.card 𝒜`) into a binary feasible `[CAOP]` decision attaining total sum `τ + 1`. -/
theorem caopGreedyRound_mem_caopDecisionSpace {𝒜 : Type*} [Fintype 𝒜] {τ : ℕ}
    {xbar : Option 𝒜 → ℝ} {π : Fin (Fintype.card (Option 𝒜)) ≃ Option 𝒜}
    (hx : xbar ∈ caopRelaxSpace τ) (hτ : τ ≤ Fintype.card 𝒜) (hanti : Antitone (xbar ∘ π)) :
    caopGreedyRound τ π ∈ caopDecisionSpace τ ∧ ∑ j : Option 𝒜, caopGreedyRound τ π j = (τ : ℝ) + 1
    := by
  have hτ_opt : τ + 1 ≤ Fintype.card (Option 𝒜) := by
    rw [Fintype.card_option]; exact Nat.succ_le_succ hτ
  have hsum : ∑ j : Option 𝒜, caopGreedyRound τ π j = (τ : ℝ) + 1 := by
    simpa [caopGreedyRound_def, Nat.cast_add, Nat.cast_one] using sum_greedyTopKVec_eq hτ_opt π
  refine ⟨mem_caopDecisionSpace_iff.mpr
    ⟨isBinaryVec_greedyTopKVec (τ + 1) π, caopGreedyRound_none_eq_one hx hanti, hsum.le⟩, hsum⟩

/-- On any binary `[CAOP]` decision `xbar` with full cardinality `∑ j, xbar j = τ + 1`, greedy
rounding under any descending permutation recovers `xbar` identically. -/
theorem caopGreedyRound_eq_self_of_sum_eq {𝒜 : Type*} [Fintype 𝒜] {τ : ℕ}
    {xbar : Option 𝒜 → ℝ} {π : Fin (Fintype.card (Option 𝒜)) ≃ Option 𝒜}
    (hx : xbar ∈ caopDecisionSpace τ) (hsum : ∑ j : Option 𝒜, xbar j = (τ : ℝ) + 1)
    (hanti : Antitone (xbar ∘ π)) :
    caopGreedyRound τ π = xbar := by
  refine greedyTopKVec_eq_self_of_binary (mem_caopDecisionSpace_iff.mp hx).1 ?_ hanti
  simpa [Nat.cast_add, Nat.cast_one] using hsum

/-- Heuristic cut separation for `[CAOP]`: rounding a relaxed solution `xbar ∈ caopRelaxSpace τ`
yields a feasible full-cardinality `[CAOP]` decision at which the analytical integer Benders cut is
globally valid for the scenario subproblem and tight at the rounded solution. -/
theorem caopGreedyRound_integerBendersCut_valid {𝒜 : Type*} [Fintype 𝒜] {τ : ℕ}
    {u : Option 𝒜 → ℝ} (r : Option 𝒜 → ℝ) {xbar : Option 𝒜 → ℝ}
    {π : Fin (Fintype.card (Option 𝒜)) ≃ Option 𝒜} {jStar : Option 𝒜}
    (hx : xbar ∈ caopRelaxSpace τ) (hτ : τ ≤ Fintype.card 𝒜) (hanti : Antitone (xbar ∘ π))
    (huniq : IsUniqueUtilityMaximizer u (offerSet (caopGreedyRound τ π)) jStar) :
    caopGreedyRound τ π ∈ caopDecisionSpace τ ∧
      ∑ j : Option 𝒜, caopGreedyRound τ π j = (τ : ℝ) + 1 ∧
      (∀ (x y : Option 𝒜 → ℝ), IsSPFeasible u x y →
        spObj r y ≤ integerBendersCut u r (caopGreedyRound τ π) jStar x) ∧
      (∀ x : Option 𝒜 → ℝ, (∃ y : Option 𝒜 → ℝ, IsSPFeasible u x y) →
        spOptVal u r x ≤ integerBendersCut u r (caopGreedyRound τ π) jStar x) ∧
      integerBendersCut u r (caopGreedyRound τ π) jStar (caopGreedyRound τ π) =
        spOptVal u r (caopGreedyRound τ π) := by
  obtain ⟨hmem, hsum⟩ := caopGreedyRound_mem_caopDecisionSpace hx hτ hanti
  obtain ⟨h1, h2, h3⟩ := integerBendersCut_valid_and_tight r
    (mem_caopDecisionSpace_iff.mp hmem).1 huniq
  exact ⟨hmem, hsum, h1, h2, h3⟩

/-- Facility-wise maximum fractional weight `T_a = max_{l ∈ ℒ} xbar (some (a, l))` used by the
`[FLoP]` greedy rounding heuristic. -/
noncomputable def flopFacilityMax {𝒜 ℒ : Type*} [Fintype ℒ] [Nonempty ℒ]
    (xbar : Option (𝒜 × ℒ) → ℝ) (a : 𝒜) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun l ↦ xbar (some (a, l)))

lemma flopFacilityMax_def {𝒜 ℒ : Type*} [Fintype ℒ] [Nonempty ℒ]
    (xbar : Option (𝒜 × ℒ) → ℝ) :
    flopFacilityMax xbar =
      fun a ↦ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ xbar (some (a, l))) := by
  rfl

@[simp, grind =]
lemma flopFacilityMax_apply {𝒜 ℒ : Type*} [Fintype ℒ] [Nonempty ℒ]
    (xbar : Option (𝒜 × ℒ) → ℝ) (a : 𝒜) :
    flopFacilityMax xbar a =
      Finset.univ.sup' Finset.univ_nonempty (fun l ↦ xbar (some (a, l))) := by
  rfl

/-- Every `[FLoP]` vector admits a facility-wise price selector `K : 𝒜 → ℒ` attaining
`flopFacilityMax xbar a` at every facility `a`. -/
theorem exists_flopFacilityArgmax {𝒜 ℒ : Type*} [Fintype ℒ] [Nonempty ℒ]
    (xbar : Option (𝒜 × ℒ) → ℝ) :
    ∃ K : 𝒜 → ℒ, ∀ a : 𝒜, xbar (some (a, K a)) = flopFacilityMax xbar a := by
  have h : ∀ a : 𝒜, ∃ l : ℒ, xbar (some (a, l)) = flopFacilityMax xbar a := fun a ↦ by
    obtain ⟨l, _, hl⟩ :=
      Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset ℒ).Nonempty)
        (fun l ↦ xbar (some (a, l)))
    exact ⟨l, hl.symm⟩
  exact Classical.axiomOfChoice h

/-- Greedy primal rounding operator for `[FLoP]`, retaining the outside option `none ↦ 1` and
opening the top `τ` facilities under `π` at their selected price levels `K a`. -/
noncomputable def flopGreedyRound {𝒜 ℒ : Type*} [Fintype 𝒜] (τ : ℕ)
    (π : Fin (Fintype.card 𝒜) ≃ 𝒜) (K : 𝒜 → ℒ) : Option (𝒜 × ℒ) → ℝ
  | none => 1
  | some p => @ite ℝ ((π.symm p.1).val < τ ∧ p.2 = K p.1) (Classical.propDecidable _) 1 0

lemma flopGreedyRound_def {𝒜 ℒ : Type*} [Fintype 𝒜] (τ : ℕ)
    (π : Fin (Fintype.card 𝒜) ≃ 𝒜) (K : 𝒜 → ℒ) :
    flopGreedyRound τ π K = fun j ↦
      Option.elim j 1 (fun p ↦
        @ite ℝ ((π.symm p.1).val < τ ∧ p.2 = K p.1) (Classical.propDecidable _) 1 0) := by
  ext (_ | _) <;> rfl

@[simp, grind =]
lemma flopGreedyRound_none {𝒜 ℒ : Type*} [Fintype 𝒜] (τ : ℕ)
    (π : Fin (Fintype.card 𝒜) ≃ 𝒜) (K : 𝒜 → ℒ) :
    flopGreedyRound τ π K none = 1 := by
  rfl

@[simp, grind =]
lemma flopGreedyRound_some {𝒜 ℒ : Type*} [Fintype 𝒜] (τ : ℕ)
    (π : Fin (Fintype.card 𝒜) ≃ 𝒜) (K : 𝒜 → ℒ) (p : 𝒜 × ℒ) :
    flopGreedyRound τ π K (some p) =
      @ite ℝ ((π.symm p.1).val < τ ∧ p.2 = K p.1) (Classical.propDecidable _) 1 0 := by
  rfl

/-- Whenever `τ ≤ Fintype.card 𝒜`, `flopGreedyRound τ π K` produces a feasible binary `[FLoP]`
location-pricing vector. -/
theorem flopGreedyRound_mem_flopDecisionSpace {𝒜 ℒ : Type*} [Fintype 𝒜] [Fintype ℒ] {τ : ℕ}
    (hτ : τ ≤ Fintype.card 𝒜) (π : Fin (Fintype.card 𝒜) ≃ 𝒜) (K : 𝒜 → ℒ) :
    flopGreedyRound τ π K ∈ flopDecisionSpace τ := by
  classical
  have hrow : ∀ a : 𝒜, ∑ l : ℒ, flopGreedyRound τ π K (some (a, l)) = greedyTopKVec τ π a := by
    intro a
    rw [greedyTopKVec_apply]
    split_ifs with ha
    · have hEq :
          ∑ l : ℒ, flopGreedyRound τ π K (some (a, l)) =
            ∑ l : ℒ, if l = K a then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [flopGreedyRound_some]
        simp [ha]
      rw [hEq, Finset.sum_ite_eq']
      simp
    · refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [flopGreedyRound_some]
      simp [ha]
  rw [mem_flopDecisionSpace_iff]
  refine ⟨?_, flopGreedyRound_none τ π K, ?_, fun a ↦ ?_⟩
  · rintro (_ | p)
    · exact Optimization.isBinary_one
    · rw [flopGreedyRound_some]
      split_ifs
      · exact Optimization.isBinary_one
      · exact Optimization.isBinary_zero
  · rw [Fintype.sum_option, flopGreedyRound_none, Fintype.sum_prod_type]
    simp_rw [hrow]
    rw [sum_greedyTopKVec_eq hτ π]
    ring
  · rw [hrow a]
    exact (isBinaryVec_greedyTopKVec τ π a).le_one

/-- On any binary `[FLoP]` decision `xbar ∈ flopDecisionSpace τ`, greedy rounding under any
descending facility permutation `π` of `flopFacilityMax xbar` and attaining price selector `K`
recovers `xbar` identically. -/
theorem flopGreedyRound_eq_self {𝒜 ℒ : Type*} [Fintype 𝒜] [Fintype ℒ] [Nonempty ℒ] {τ : ℕ}
    {xbar : Option (𝒜 × ℒ) → ℝ} {π : Fin (Fintype.card 𝒜) ≃ 𝒜} {K : 𝒜 → ℒ}
    (hx : xbar ∈ flopDecisionSpace τ) (hanti : Antitone (flopFacilityMax xbar ∘ π))
    (hK : ∀ a : 𝒜, xbar (some (a, K a)) = flopFacilityMax xbar a) :
    flopGreedyRound τ π K = xbar := by
  classical
  obtain ⟨hx_bin, hx_none, hx_sum, hx_row⟩ := mem_flopDecisionSpace_iff.mp hx
  have hT_eq_row : ∀ a : 𝒜, flopFacilityMax xbar a = ∑ l : ℒ, xbar (some (a, l)) := by
    intro a
    by_cases h1 : ∃ l₀ : ℒ, xbar (some (a, l₀)) = 1
    · obtain ⟨l₀, hl₀⟩ := h1
      have hT1 : flopFacilityMax xbar a = 1 := by
        rw [flopFacilityMax_apply]
        refine le_antisymm
          (Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ (hx_bin (some (a, l))).le_one) ?_
        have hle :=
          Finset.le_sup' (f := fun l ↦ xbar (some (a, l))) (Finset.mem_univ l₀)
        linarith
      have hrow_ge : 1 ≤ ∑ l : ℒ, xbar (some (a, l)) := by
        have hsingle := Finset.single_le_sum (f := fun l ↦ xbar (some (a, l)))
          (fun l _ ↦ (hx_bin (some (a, l))).nonneg) (Finset.mem_univ l₀)
        linarith
      linarith [hx_row a]
    · push Not at h1
      have hzero : ∀ l : ℒ, xbar (some (a, l)) = 0 := fun l ↦
        (hx_bin (some (a, l))).eq_zero_of_ne_one (h1 l)
      have hT0 : flopFacilityMax xbar a = 0 := by
        rw [flopFacilityMax_apply]
        refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ by rw [hzero l]) ?_
        obtain ⟨l₀⟩ := ‹Nonempty ℒ›
        have hle := Finset.le_sup' (f := fun l ↦ xbar (some (a, l))) (Finset.mem_univ l₀)
        rw [hzero l₀] at hle
        exact hle
      rw [hT0, Finset.sum_eq_zero fun l _ ↦ hzero l]
  have hT_bin : Optimization.IsBinaryVec (flopFacilityMax xbar) := fun a ↦ by
    rw [← hK a]; exact hx_bin (some (a, K a))
  have hT_sum : ∑ a : 𝒜, flopFacilityMax xbar a = (τ : ℝ) := by
    have hopt := hx_sum
    rw [Fintype.sum_option, hx_none, Fintype.sum_prod_type] at hopt
    simp_rw [hT_eq_row]
    linarith
  have hgreedy : greedyTopKVec τ π = flopFacilityMax xbar :=
    greedyTopKVec_eq_self_of_binary hT_bin hT_sum hanti
  ext (_ | ⟨a, l⟩)
  · rw [flopGreedyRound_none, hx_none]
  · rw [flopGreedyRound_some]
    have hTa : greedyTopKVec τ π a = flopFacilityMax xbar a := congrFun hgreedy a
    rw [greedyTopKVec_apply] at hTa
    split_ifs with hcond
    · dsimp only at hcond
      have hT1 : flopFacilityMax xbar a = 1 := by
        rw [← hTa]; simp [hcond.1]
      rw [hcond.2, hK a, hT1]
    · by_cases ha : (π.symm a).val < τ
      · have hlne : l ≠ K a := fun heq ↦ hcond ⟨ha, heq⟩
        have hT1 : flopFacilityMax xbar a = 1 := by
          rw [← hTa]; simp [ha]
        have hKa1 : xbar (some (a, K a)) = 1 := (hK a).trans hT1
        have hsplit := Finset.add_sum_erase Finset.univ (fun l' : ℒ ↦ xbar (some (a, l')))
          (Finset.mem_univ (K a))
        have hrest_le :
            ∑ l' ∈ Finset.univ.erase (K a), xbar (some (a, l')) ≤ 0 := by
          linarith [hx_row a]
        have hsingle :
            xbar (some (a, l)) ≤ ∑ l' ∈ Finset.univ.erase (K a), xbar (some (a, l')) :=
          Finset.single_le_sum (f := fun l' ↦ xbar (some (a, l')))
            (fun l' _ ↦ (hx_bin (some (a, l'))).nonneg)
            (Finset.mem_erase.mpr ⟨hlne, Finset.mem_univ l⟩)
        have hnn : 0 ≤ xbar (some (a, l)) := (hx_bin (some (a, l))).nonneg
        linarith
      · have hT0 : flopFacilityMax xbar a = 0 := by
          rw [← hTa]; simp [ha]
        have hle : xbar (some (a, l)) ≤ flopFacilityMax xbar a := by
          rw [flopFacilityMax_apply]
          exact Finset.le_sup' (f := fun l' ↦ xbar (some (a, l'))) (Finset.mem_univ l)
        have hnn : 0 ≤ xbar (some (a, l)) := (hx_bin (some (a, l))).nonneg
        linarith

/-- Greedy primal rounding operator for `[MSMFLP]`, selecting the top `τ` facilities according to
the descending permutation `π`. -/
noncomputable def msmflpGreedyRound {𝒥 : Type*} [Fintype 𝒥] (τ : ℕ)
    (π : Fin (Fintype.card 𝒥) ≃ 𝒥) : 𝒥 → ℝ :=
  greedyTopKVec τ π

lemma msmflpGreedyRound_def {𝒥 : Type*} [Fintype 𝒥] (τ : ℕ) (π : Fin (Fintype.card 𝒥) ≃ 𝒥) :
    msmflpGreedyRound τ π = greedyTopKVec τ π := by
  rfl

@[simp, grind =]
lemma msmflpGreedyRound_apply {𝒥 : Type*} [Fintype 𝒥] (τ : ℕ)
    (π : Fin (Fintype.card 𝒥) ≃ 𝒥) (j : 𝒥) :
    msmflpGreedyRound τ π j = greedyTopKVec τ π j := by
  rfl

/-- Whenever `τ ≤ Fintype.card 𝒥`, `msmflpGreedyRound τ π` lies in `msmflpDecisionSpace τ`. -/
theorem msmflpGreedyRound_mem_msmflpDecisionSpace {𝒥 : Type*} [Fintype 𝒥] {τ : ℕ}
    (hτ : τ ≤ Fintype.card 𝒥) (π : Fin (Fintype.card 𝒥) ≃ 𝒥) :
    msmflpGreedyRound τ π ∈ msmflpDecisionSpace τ :=
  mem_msmflpDecisionSpace_iff.mpr ⟨isBinaryVec_greedyTopKVec τ π, sum_greedyTopKVec_eq hτ π⟩

/-- On any binary `[MSMFLP]` decision `xbar ∈ msmflpDecisionSpace τ`, greedy rounding under any
descending permutation recovers `xbar` identically. -/
theorem msmflpGreedyRound_eq_self {𝒥 : Type*} [Fintype 𝒥] {τ : ℕ} {xbar : 𝒥 → ℝ}
    {π : Fin (Fintype.card 𝒥) ≃ 𝒥} (hx : xbar ∈ msmflpDecisionSpace τ)
    (hanti : Antitone (xbar ∘ π)) :
    msmflpGreedyRound τ π = xbar := by
  obtain ⟨hx_bin, hx_sum⟩ := mem_msmflpDecisionSpace_iff.mp hx
  exact greedyTopKVec_eq_self_of_binary hx_bin hx_sum hanti

end GreedyRounding

/-! ### Stage-1 stabilization and stopping criterion -/

section Stage1Stabilization

variable {𝒥 : Type*}

/-- Stabilized master iterate `ϱ * x + (1 - ϱ) * xS` blending the current solution `x` with the
stabilizer `xS` using step size `ϱ`. -/
def stabilizeIterate (ϱ : ℝ) (x xS : 𝒥 → ℝ) (j : 𝒥) : ℝ :=
  ϱ * x j + (1 - ϱ) * xS j

lemma stabilizeIterate_def (ϱ : ℝ) (x xS : 𝒥 → ℝ) :
    stabilizeIterate ϱ x xS = fun j ↦ ϱ * x j + (1 - ϱ) * xS j := by
  rfl

@[simp, grind =]
lemma stabilizeIterate_apply (ϱ : ℝ) (x xS : 𝒥 → ℝ) (j : 𝒥) :
    stabilizeIterate ϱ x xS j = ϱ * x j + (1 - ϱ) * xS j := by
  rfl

/-- Midpoint stabilizer update `(xS + stabilizeIterate ϱ x xS) / 2`. -/
noncomputable def updateStabilizer (ϱ : ℝ) (x xS : 𝒥 → ℝ) (j : 𝒥) : ℝ :=
  (xS j + stabilizeIterate ϱ x xS j) / 2

lemma updateStabilizer_def (ϱ : ℝ) (x xS : 𝒥 → ℝ) :
    updateStabilizer ϱ x xS = fun j ↦ (xS j + stabilizeIterate ϱ x xS j) / 2 := by
  rfl

@[simp, grind =]
lemma updateStabilizer_apply (ϱ : ℝ) (x xS : 𝒥 → ℝ) (j : 𝒥) :
    updateStabilizer ϱ x xS j = (xS j + stabilizeIterate ϱ x xS j) / 2 := by
  rfl

/-- Vector-space convex combination form `ϱ • x + (1 - ϱ) • xS` of `stabilizeIterate`. -/
theorem stabilizeIterate_eq_smul_add (ϱ : ℝ) (x xS : 𝒥 → ℝ) :
    stabilizeIterate ϱ x xS = ϱ • x + (1 - ϱ) • xS := by
  ext j; simp [stabilizeIterate_apply]

/-- Convex-combination identity for `updateStabilizer` with effective step size `ϱ / 2`. -/
theorem updateStabilizer_eq_convexComb (ϱ : ℝ) (x xS : 𝒥 → ℝ) (j : 𝒥) :
    updateStabilizer ϱ x xS j = (ϱ / 2) * x j + (1 - ϱ / 2) * xS j := by
  rw [updateStabilizer_apply, stabilizeIterate_apply]; ring

/-- Any convex set `S` is invariant under `stabilizeIterate` for `ϱ ∈ [0, 1]`. -/
theorem stabilizeIterate_mem_of_convex {S : Set (𝒥 → ℝ)} (hS : Convex ℝ S) {ϱ : ℝ}
    (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1) {x xS : 𝒥 → ℝ} (hx : x ∈ S) (hxS : xS ∈ S) :
    stabilizeIterate ϱ x xS ∈ S := by
  rw [stabilizeIterate_eq_smul_add]
  exact hS hx hxS h0 (by linarith) (by ring)

/-- Any convex set `S` is invariant under `updateStabilizer` for `ϱ ∈ [0, 1]`. -/
theorem updateStabilizer_mem_of_convex {S : Set (𝒥 → ℝ)} (hS : Convex ℝ S) {ϱ : ℝ}
    (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1) {x xS : 𝒥 → ℝ} (hx : x ∈ S) (hxS : xS ∈ S) :
    updateStabilizer ϱ x xS ∈ S := by
  have heq : updateStabilizer ϱ x xS = (ϱ / 2) • x + (1 - ϱ / 2) • xS := by
    ext j; simpa using updateStabilizer_eq_convexComb ϱ x xS j
  rw [heq]
  exact hS hx hxS (by linarith) (by linarith) (by ring)

/-- `stabilizeIterate` preserves membership in the continuous polyhedral relaxation
`polyhedralRelaxSet C d H g` whenever `ϱ ∈ [0, 1]`. -/
theorem stabilizeIterate_mem_polyhedralRelaxSet [Fintype 𝒥] {m₁ m₂ : ℕ}
    {C : Fin m₁ → 𝒥 → ℝ} {d : Fin m₁ → ℝ} {H : Fin m₂ → 𝒥 → ℝ} {g : Fin m₂ → ℝ}
    {ϱ : ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1) {x xS : 𝒥 → ℝ}
    (hx : x ∈ polyhedralRelaxSet C d H g) (hxS : xS ∈ polyhedralRelaxSet C d H g) :
    stabilizeIterate ϱ x xS ∈ polyhedralRelaxSet C d H g :=
  stabilizeIterate_mem_of_convex (convex_polyhedralRelaxSet C d H g) h0 h1 hx hxS

/-- `updateStabilizer` preserves membership in `polyhedralRelaxSet C d H g` whenever
`ϱ ∈ [0, 1]`. -/
theorem updateStabilizer_mem_polyhedralRelaxSet [Fintype 𝒥] {m₁ m₂ : ℕ}
    {C : Fin m₁ → 𝒥 → ℝ} {d : Fin m₁ → ℝ} {H : Fin m₂ → 𝒥 → ℝ} {g : Fin m₂ → ℝ}
    {ϱ : ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1) {x xS : 𝒥 → ℝ}
    (hx : x ∈ polyhedralRelaxSet C d H g) (hxS : xS ∈ polyhedralRelaxSet C d H g) :
    updateStabilizer ϱ x xS ∈ polyhedralRelaxSet C d H g :=
  updateStabilizer_mem_of_convex (convex_polyhedralRelaxSet C d H g) h0 h1 hx hxS

/-- `stabilizeIterate` preserves membership in `convexHull ℝ S` whenever `ϱ ∈ [0, 1]`. -/
theorem stabilizeIterate_mem_convexHull {S : Set (𝒥 → ℝ)} {ϱ : ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1)
    {x xS : 𝒥 → ℝ} (hx : x ∈ convexHull ℝ S) (hxS : xS ∈ convexHull ℝ S) :
    stabilizeIterate ϱ x xS ∈ convexHull ℝ S :=
  stabilizeIterate_mem_of_convex (convex_convexHull ℝ S) h0 h1 hx hxS

/-- `updateStabilizer` preserves membership in `convexHull ℝ S` whenever `ϱ ∈ [0, 1]`. -/
theorem updateStabilizer_mem_convexHull {S : Set (𝒥 → ℝ)} {ϱ : ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1)
    {x xS : 𝒥 → ℝ} (hx : x ∈ convexHull ℝ S) (hxS : xS ∈ convexHull ℝ S) :
    updateStabilizer ϱ x xS ∈ convexHull ℝ S :=
  updateStabilizer_mem_of_convex (convex_convexHull ℝ S) h0 h1 hx hxS

/-- Default step size `ϱ = 1` leaves the current iterate `x` unchanged. -/
theorem stabilizeIterate_one (x xS : 𝒥 → ℝ) : stabilizeIterate 1 x xS = x := by
  ext j; simp [stabilizeIterate_apply]

/-- Stabilizing a point against itself leaves it fixed. -/
theorem stabilizeIterate_self (ϱ : ℝ) (x : 𝒥 → ℝ) : stabilizeIterate ϱ x x = x := by
  ext j; rw [stabilizeIterate_apply]; ring

/-- Updating a stabilizer with an identical iterate leaves it fixed. -/
theorem updateStabilizer_self (ϱ : ℝ) (x : 𝒥 → ℝ) : updateStabilizer ϱ x x = x := by
  ext j; rw [updateStabilizer_eq_convexComb]; ring

/-- Coordinate-wise contraction distance between the stabilized iterate and the stabilizer for
`0 ≤ ϱ`. -/
theorem abs_stabilizeIterate_sub {ϱ : ℝ} (h0 : 0 ≤ ϱ) (x xS : 𝒥 → ℝ) (j : 𝒥) :
    |stabilizeIterate ϱ x xS j - xS j| = ϱ * |x j - xS j| := by
  have hsub : stabilizeIterate ϱ x xS j - xS j = ϱ * (x j - xS j) := by
    rw [stabilizeIterate_apply]; ring
  rw [hsub, abs_mul, abs_of_nonneg h0]

/-- Coordinate-wise contraction distance between the updated stabilizer and the previous stabilizer
for `0 ≤ ϱ`. -/
theorem abs_updateStabilizer_sub {ϱ : ℝ} (h0 : 0 ≤ ϱ) (x xS : 𝒥 → ℝ) (j : 𝒥) :
    |updateStabilizer ϱ x xS j - xS j| = (ϱ / 2) * |x j - xS j| := by
  have hsub : updateStabilizer ϱ x xS j - xS j = (ϱ / 2) * (x j - xS j) := by
    rw [updateStabilizer_eq_convexComb]; ring
  rw [hsub, abs_mul, abs_of_nonneg (by linarith)]

/-- Relative stopping criterion guarantee: if `0 < LB ≤ vStar ≤ UB` and `|UB - LB| / LB ≤ ρ`, then
`UB` overestimates `vStar` by at most `ρ * LB` and `vStar ≤ (1 + ρ) * LB`. -/
theorem stage1_stopping_criterion_bound {LB UB vStar ρ : ℝ} (hLB : 0 < LB) (hle₁ : LB ≤ vStar)
    (hle₂ : vStar ≤ UB) (hstop : |UB - LB| / LB ≤ ρ) :
    0 ≤ UB - vStar ∧ UB - vStar ≤ ρ * LB ∧ vStar ≤ (1 + ρ) * LB := by
  have habs : |UB - LB| = UB - LB := abs_of_nonneg (by linarith)
  rw [habs, div_le_iff₀ hLB] at hstop
  refine ⟨by linarith, by linarith, by linarith⟩

end Stage1Stabilization

/-! ### Cooperative scenarios, reduced choice constraints, and `[MSMFLP]` reduction to `[SAFLP]` -/

section CooperativeScenariosAndSAFLP

variable {𝒥 ℐ : Type*}

/-- A scenario `(u, r)` is cooperative at decision vector `x` if some option `j` simultaneously
maximizes customer utility `u` and planner reward `r` over `offerSet x`. -/
def IsCooperativeScenario [Fintype 𝒥] (u r x : 𝒥 → ℝ) : Prop :=
  ∃ j : 𝒥, IsUtilityMaximizer u (offerSet x) j ∧ IsUtilityMaximizer r (offerSet x) j

lemma isCooperativeScenario_def [Fintype 𝒥] (u r x : 𝒥 → ℝ) :
    IsCooperativeScenario u r x =
      (∃ j : 𝒥, IsUtilityMaximizer u (offerSet x) j ∧ IsUtilityMaximizer r (offerSet x) j) := by
  simp only [IsCooperativeScenario]

@[simp, grind =]
lemma isCooperativeScenario_iff [Fintype 𝒥] {u r x : 𝒥 → ℝ} :
    IsCooperativeScenario u r x ↔
      ∃ j : 𝒥, IsUtilityMaximizer u (offerSet x) j ∧ IsUtilityMaximizer r (offerSet x) j :=
  Iff.rfl

/-- Finite set `Γ(x)` of cooperative scenarios at decision vector `x`. -/
noncomputable def cooperativeScenarios [Fintype 𝒥] [Fintype ℐ] (u r : ℐ → 𝒥 → ℝ)
    (x : 𝒥 → ℝ) : Finset ℐ :=
  @Finset.filter ℐ (fun i ↦ IsCooperativeScenario (u i) (r i) x) (Classical.decPred _) Finset.univ

lemma cooperativeScenarios_def [Fintype 𝒥] [Fintype ℐ] (u r : ℐ → 𝒥 → ℝ) :
    cooperativeScenarios u r = fun x ↦
      @Finset.filter ℐ (fun i ↦ IsCooperativeScenario (u i) (r i) x)
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
lemma mem_cooperativeScenarios_iff [Fintype 𝒥] [Fintype ℐ] {u r : ℐ → 𝒥 → ℝ} {x : 𝒥 → ℝ}
    {i : ℐ} :
    i ∈ cooperativeScenarios u r x ↔ IsCooperativeScenario (u i) (r i) x := by
  simp [cooperativeScenarios]

/-- Under unique utility and reward maximizers `jU` and `jR` on `offerSet x`, scenario `i` lies in
`cooperativeScenarios u r x` if and only if `jR = jU`. -/
theorem mem_cooperativeScenarios_iff_eq_of_unique [Fintype 𝒥] [Fintype ℐ] {u r : ℐ → 𝒥 → ℝ}
    {x : 𝒥 → ℝ} {i : ℐ} {jU jR : 𝒥}
    (hU : IsUniqueUtilityMaximizer (u i) (offerSet x) jU)
    (hR : IsUniqueUtilityMaximizer (r i) (offerSet x) jR) :
    i ∈ cooperativeScenarios u r x ↔ jR = jU := by
  rw [mem_cooperativeScenarios_iff, isCooperativeScenario_iff]
  refine ⟨fun ⟨j, hju, hjr⟩ ↦ ?_,
    fun heq ↦ ⟨jU, hU.isUtilityMaximizer, heq ▸ hR.isUtilityMaximizer⟩⟩
  exact (hR.eq_of_isUtilityMaximizer hjr).trans (hU.eq_of_isUtilityMaximizer hju).symm

/-- Choice-constraint-free scenario subproblem feasibility predicate for `[SAFLP]`:
`∑ j, y j = 1`, `y j ≤ x j`, and `0 ≤ y j`. -/
def IsSAFLPSPFeasible [Fintype 𝒥] (x y : 𝒥 → ℝ) : Prop :=
  (∑ j : 𝒥, y j = 1) ∧ (∀ j : 𝒥, y j ≤ x j) ∧ (∀ j : 𝒥, 0 ≤ y j)

lemma isSAFLPSPFeasible_def [Fintype 𝒥] (x y : 𝒥 → ℝ) :
    IsSAFLPSPFeasible x y =
      ((∑ j : 𝒥, y j = 1) ∧ (∀ j : 𝒥, y j ≤ x j) ∧ (∀ j : 𝒥, 0 ≤ y j)) := by
  simp only [IsSAFLPSPFeasible]

@[simp, grind =]
lemma isSAFLPSPFeasible_iff [Fintype 𝒥] {x y : 𝒥 → ℝ} :
    IsSAFLPSPFeasible x y ↔
      (∑ j : 𝒥, y j = 1) ∧ (∀ j : 𝒥, y j ≤ x j) ∧ (∀ j : 𝒥, 0 ≤ y j) :=
  Iff.rfl

/-- Optimal value of the choice-constraint-free scenario subproblem at decision vector `x`. -/
noncomputable def saflpSpOptVal [Fintype 𝒥] (r x : 𝒥 → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ y : 𝒥 → ℝ, IsSAFLPSPFeasible x y ∧ v = spObj r y}

lemma saflpSpOptVal_def [Fintype 𝒥] (r : 𝒥 → ℝ) :
    saflpSpOptVal r = fun x ↦ sSup {v : ℝ | ∃ y : 𝒥 → ℝ, IsSAFLPSPFeasible x y ∧ v = spObj r y}
    := by
  ext x; simp only [saflpSpOptVal]

@[simp, grind =]
lemma saflpSpOptVal_apply [Fintype 𝒥] (r x : 𝒥 → ℝ) :
    saflpSpOptVal r x = sSup {v : ℝ | ∃ y : 𝒥 → ℝ, IsSAFLPSPFeasible x y ∧ v = spObj r y} := by
  simp only [saflpSpOptVal]

private lemma spObj_le_sum_abs [Fintype 𝒥] {r x y : 𝒥 → ℝ} (h : IsSAFLPSPFeasible x y) :
    spObj r y ≤ ∑ j : 𝒥, |r j| := by
  rw [spObj_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hy_le1 : y j ≤ 1 := by
    calc y j
        ≤ ∑ k : 𝒥, y k :=
          Finset.single_le_sum (f := y) (fun k _ ↦ h.2.2 k) (Finset.mem_univ j)
      _ = 1 := h.1
  calc r j * y j
      ≤ |r j| * y j := mul_le_mul_of_nonneg_right (le_abs_self (r j)) (h.2.2 j)
    _ ≤ |r j| * 1 := mul_le_mul_of_nonneg_left hy_le1 (abs_nonneg (r j))
    _ = |r j| := mul_one _

private lemma bddAbove_saflpSpObj [Fintype 𝒥] (r x : 𝒥 → ℝ) :
    BddAbove {v : ℝ | ∃ y : 𝒥 → ℝ, IsSAFLPSPFeasible x y ∧ v = spObj r y} :=
  ⟨∑ j : 𝒥, |r j|, by rintro v ⟨y, hy, rfl⟩; exact spObj_le_sum_abs hy⟩

/-- Every choice-constrained subproblem solution is feasible for the choice-constraint-free
subproblem. -/
theorem IsSPFeasible.isSAFLPSPFeasible [Fintype 𝒥] {u x y : 𝒥 → ℝ} (h : IsSPFeasible u x y) :
    IsSAFLPSPFeasible x y := by
  obtain ⟨h1, h2, _, h4⟩ := isSPFeasible_iff.mp h
  exact ⟨h1, h2, h4⟩

/-- Dropping the customer-choice constraint cannot decrease the optimal scenario subproblem value
whenever the constrained subproblem is feasible. -/
theorem spOptVal_le_saflpSpOptVal [Fintype 𝒥] {u r x : 𝒥 → ℝ}
    (hSP : ∃ y : 𝒥 → ℝ, IsSPFeasible u x y) :
    spOptVal u r x ≤ saflpSpOptVal r x := by
  obtain ⟨y₀, hy₀⟩ := hSP
  rw [spOptVal_apply, saflpSpOptVal_apply]
  refine csSup_le_csSup (bddAbove_saflpSpObj r x) ⟨spObj r y₀, y₀, hy₀, rfl⟩ ?_
  rintro v ⟨y, hy, rfl⟩
  exact ⟨y, hy.isSAFLPSPFeasible, rfl⟩

/-- For any binary vector `x` with nonempty `offerSet x`, the optimal choice-constraint-free
scenario value equals the maximum reward over `offerSet x`. -/
theorem saflpSpOptVal_eq_sup'_offerSet [Fintype 𝒥] (r : 𝒥 → ℝ) {x : 𝒥 → ℝ}
    (hx_bin : Optimization.IsBinaryVec x) (hx_ne : (offerSet x).Nonempty) :
    saflpSpOptVal r x = (offerSet x).sup' hx_ne r := by
  classical
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_sup' hx_ne r
  have hy₀_feas : IsSAFLPSPFeasible x (prop1PrimalY j₀) := by
    refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · have hsum :
          ∑ j : 𝒥, prop1PrimalY j₀ j = ∑ j : 𝒥, if j = j₀ then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ prop1PrimalY_apply j₀ j
      rw [hsum, Finset.sum_ite_eq']
      simp
    · rw [prop1PrimalY_apply]
      split_ifs with hjj
      · rw [hjj, mem_offerSet_iff.mp hj₀_mem]
      · exact (hx_bin j).nonneg
    · rw [prop1PrimalY_apply]
      split_ifs <;> norm_num
  have hy₀_obj : spObj r (prop1PrimalY j₀) = (offerSet x).sup' hx_ne r := by
    rw [spObj_prop1PrimalY, hj₀_eq]
  have hupper : ∀ v ∈ {v : ℝ | ∃ y : 𝒥 → ℝ, IsSAFLPSPFeasible x y ∧ v = spObj r y},
      v ≤ (offerSet x).sup' hx_ne r := by
    rintro v ⟨y, hy, rfl⟩
    have hzero : ∀ j ∉ offerSet x, y j = 0 := fun j hj ↦ by
      have hx0 : x j = 0 := (hx_bin j).eq_zero_of_ne_one fun h1 ↦ hj (mem_offerSet_iff.mpr h1)
      linarith [hy.2.1 j, hy.2.2 j]
    have hsum_y : ∑ j ∈ offerSet x, y j = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ (offerSet x)) fun j _ hj ↦ hzero j hj, hy.1]
    have hsum_ry : spObj r y = ∑ j ∈ offerSet x, r j * y j := by
      rw [spObj_apply]
      exact (Finset.sum_subset (Finset.subset_univ (offerSet x)) fun j _ hj ↦ by
        rw [hzero j hj, mul_zero]).symm
    rw [hsum_ry]
    calc ∑ j ∈ offerSet x, r j * y j
        ≤ ∑ j ∈ offerSet x, ((offerSet x).sup' hx_ne r) * y j :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' r hj) (hy.2.2 j)
      _ = ((offerSet x).sup' hx_ne r) * ∑ j ∈ offerSet x, y j := (Finset.mul_sum _ _ _).symm
      _ = (offerSet x).sup' hx_ne r := by rw [hsum_y, mul_one]
  rw [saflpSpOptVal_apply]
  exact le_antisymm
    (csSup_le ⟨(offerSet x).sup' hx_ne r, prop1PrimalY j₀, hy₀_feas, hy₀_obj.symm⟩ hupper)
    (le_csSup ⟨(offerSet x).sup' hx_ne r, hupper⟩ ⟨prop1PrimalY j₀, hy₀_feas, hy₀_obj.symm⟩)

/-- For any binary vector `x` with nonempty `offerSet x`, a scenario is cooperative if and only if
dropping its customer-choice constraint does not change the optimal scenario reward. -/
theorem isCooperativeScenario_iff_spOptVal_eq_saflpSpOptVal [Fintype 𝒥] {u r x : 𝒥 → ℝ}
    (hx_bin : Optimization.IsBinaryVec x) (hx_ne : (offerSet x).Nonempty) :
    IsCooperativeScenario u r x ↔ spOptVal u r x = saflpSpOptVal r x := by
  let M := utilityMaximizers u (offerSet x)
  have hM : M.Nonempty := utilityMaximizers_nonempty hx_ne
  rw [spOptVal_eq_sup'_utilityMaximizers r hx_bin hx_ne,
    saflpSpOptVal_eq_sup'_offerSet r hx_bin hx_ne]
  constructor
  · rintro ⟨j, hju, hjr⟩
    have hjM : j ∈ M := mem_utilityMaximizers_iff.mpr hju
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le hM _ fun k hk ↦
        Finset.le_sup' r (utilityMaximizers_subset u (offerSet x) hk)
    · exact (Finset.sup'_le hx_ne _ (isUtilityMaximizer_iff.mp hjr).2).trans (Finset.le_sup' r hjM)
  · intro heq
    obtain ⟨j, hjM, hj_eq⟩ := Finset.exists_mem_eq_sup' hM r
    have hju : IsUtilityMaximizer u (offerSet x) j := mem_utilityMaximizers_iff.mp hjM
    refine ⟨j, hju, isUtilityMaximizer_iff.mpr ⟨(isUtilityMaximizer_iff.mp hju).1, fun k hk ↦ ?_⟩⟩
    have hk_le : r k ≤ (offerSet x).sup' hx_ne r := Finset.le_sup' r hk
    linarith [hj_eq, heq]

/-- Reduced-constraint `[ADPP]` feasibility predicate, imposing the customer-choice constraint only
on non-cooperative scenarios `i ∉ cooperativeScenarios u r x`. -/
def IsReducedADPPFeasible [Fintype 𝒥] [Fintype ℐ] (Ω : Set (𝒥 → ℝ)) (u r : ℐ → 𝒥 → ℝ)
    (x : 𝒥 → ℝ) (y : ℐ → 𝒥 → ℝ) : Prop :=
  x ∈ Ω ∧ (∀ i : ℐ, IsSAFLPSPFeasible x (y i)) ∧
    ∀ i : ℐ, i ∉ cooperativeScenarios u r x →
      ∀ k : 𝒥,
        (∑ j ∈ @Finset.filter 𝒥 (fun j ↦ u i j < u i k) (Classical.decPred _) Finset.univ,
          y i j) + x k ≤ 1

lemma isReducedADPPFeasible_def [Fintype 𝒥] [Fintype ℐ] (Ω : Set (𝒥 → ℝ)) (u r : ℐ → 𝒥 → ℝ)
    (x : 𝒥 → ℝ) (y : ℐ → 𝒥 → ℝ) :
    IsReducedADPPFeasible Ω u r x y =
      (x ∈ Ω ∧ (∀ i : ℐ, IsSAFLPSPFeasible x (y i)) ∧
        ∀ i : ℐ, i ∉ cooperativeScenarios u r x →
          ∀ k : 𝒥,
            (∑ j ∈ @Finset.filter 𝒥 (fun j ↦ u i j < u i k) (Classical.decPred _) Finset.univ,
              y i j) + x k ≤ 1) := by
  simp only [IsReducedADPPFeasible]

@[simp, grind =]
lemma isReducedADPPFeasible_iff [Fintype 𝒥] [Fintype ℐ] {Ω : Set (𝒥 → ℝ)} {u r : ℐ → 𝒥 → ℝ}
    {x : 𝒥 → ℝ} {y : ℐ → 𝒥 → ℝ} :
    IsReducedADPPFeasible Ω u r x y ↔
      x ∈ Ω ∧ (∀ i : ℐ, IsSAFLPSPFeasible x (y i)) ∧
        ∀ i : ℐ, i ∉ cooperativeScenarios u r x →
          ∀ k : 𝒥,
            (∑ j ∈ @Finset.filter 𝒥 (fun j ↦ u i j < u i k) (Classical.decPred _) Finset.univ,
              y i j) + x k ≤ 1 :=
  Iff.rfl

/-- Optimal value of the reduced-constraint `[ADPP]` formulation. -/
noncomputable def reducedADPPOptVal [Fintype 𝒥] [Fintype ℐ] (Ω : Set (𝒥 → ℝ))
    (u r : ℐ → 𝒥 → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (x : 𝒥 → ℝ) (y : ℐ → 𝒥 → ℝ),
    IsReducedADPPFeasible Ω u r x y ∧ v = adppObj r y}

lemma reducedADPPOptVal_def [Fintype 𝒥] [Fintype ℐ] (Ω : Set (𝒥 → ℝ)) (u : ℐ → 𝒥 → ℝ) :
    reducedADPPOptVal Ω u = fun r ↦
      sSup {v : ℝ | ∃ (x : 𝒥 → ℝ) (y : ℐ → 𝒥 → ℝ),
        IsReducedADPPFeasible Ω u r x y ∧ v = adppObj r y} := by
  ext r; simp only [reducedADPPOptVal]

@[simp, grind =]
lemma reducedADPPOptVal_apply [Fintype 𝒥] [Fintype ℐ] (Ω : Set (𝒥 → ℝ)) (u r : ℐ → 𝒥 → ℝ) :
    reducedADPPOptVal Ω u r =
      sSup {v : ℝ | ∃ (x : 𝒥 → ℝ) (y : ℐ → 𝒥 → ℝ),
        IsReducedADPPFeasible Ω u r x y ∧ v = adppObj r y} := by
  simp only [reducedADPPOptVal]

/-- Every `[ADPP]`-feasible pair `(x, y)` is feasible for the reduced-constraint formulation. -/
theorem IsADPPFeasible.isReducedADPPFeasible [Fintype 𝒥] [Fintype ℐ] {Ω : Set (𝒥 → ℝ)}
    {u : ℐ → 𝒥 → ℝ} (r : ℐ → 𝒥 → ℝ) {x : 𝒥 → ℝ} {y : ℐ → 𝒥 → ℝ}
    (h : IsADPPFeasible Ω u x y) :
    IsReducedADPPFeasible Ω u r x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := isADPPFeasible_iff.mp h
  exact ⟨h1, fun i ↦ ⟨h2 i, h3 i, h5 i⟩, fun i _ k ↦ h4 i k⟩

private lemma bddAbove_adppObj_of_saflp [Fintype 𝒥] [Fintype ℐ] {P : (𝒥 → ℝ) → (ℐ → 𝒥 → ℝ) → Prop}
    (hP : ∀ x y, P x y → ∀ i : ℐ, IsSAFLPSPFeasible x (y i)) (r : ℐ → 𝒥 → ℝ) :
    BddAbove {v : ℝ | ∃ (x : 𝒥 → ℝ) (y : ℐ → 𝒥 → ℝ), P x y ∧ v = adppObj r y} := by
  refine ⟨(Fintype.card ℐ : ℝ)⁻¹ * ∑ i : ℐ, ∑ j : 𝒥, |r i j|, ?_⟩
  rintro v ⟨x, y, hxy, rfl⟩
  rw [adppObj_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  have hle := spObj_le_sum_abs (r := r i) (hP x y hxy i)
  rwa [spObj_apply] at hle

/-- Redundancy of customer-choice constraints on cooperative scenarios: whenever every `x ∈ Ω` is
binary with nonempty offer set, dropping the choice constraint on `cooperativeScenarios u r x`
preserves the exact optimal value of `[ADPP]`. -/
theorem reducedADPPOptVal_eq_adppOptVal [Fintype 𝒥] [Fintype ℐ] {Ω : Set (𝒥 → ℝ)}
    (u r : ℐ → 𝒥 → ℝ) (hΩ : ∀ x ∈ Ω, Optimization.IsBinaryVec x ∧ (offerSet x).Nonempty) :
    reducedADPPOptVal Ω u r = adppOptVal Ω u r := by
  by_cases hΩ_ne : Ω.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hΩ_ne
    have hADPP_ne : {v : ℝ | ∃ x y, IsADPPFeasible Ω u x y ∧ v = adppObj r y}.Nonempty :=
      ⟨adppObj r (fun i j ↦ choiceIndicator (u i) x₀ j), x₀,
        fun i j ↦ choiceIndicator (u i) x₀ j,
        isADPPFeasible_choiceIndicator u hx₀ (hΩ x₀ hx₀).1 (hΩ x₀ hx₀).2, rfl⟩
    have hADPP_bdd :
        BddAbove {v : ℝ | ∃ x y, IsADPPFeasible Ω u x y ∧ v = adppObj r y} :=
      bddAbove_adppObj_of_saflp (fun _ _ h ↦ (h.isReducedADPPFeasible r).2.1) r
    have hRed_bdd :
        BddAbove {v : ℝ | ∃ x y, IsReducedADPPFeasible Ω u r x y ∧ v = adppObj r y} :=
      bddAbove_adppObj_of_saflp (fun _ _ h ↦ h.2.1) r
    have hRed_ne : {v : ℝ | ∃ x y, IsReducedADPPFeasible Ω u r x y ∧ v = adppObj r y}.Nonempty := by
      obtain ⟨v, x, y, hFeas, hv⟩ := hADPP_ne
      exact ⟨v, x, y, hFeas.isReducedADPPFeasible r, hv⟩
    have hle_right : adppOptVal Ω u r ≤ reducedADPPOptVal Ω u r := by
      rw [adppOptVal_def, reducedADPPOptVal_apply]
      refine csSup_le_csSup hRed_bdd hADPP_ne ?_
      rintro v ⟨x, y, hFeas, rfl⟩
      exact ⟨x, y, hFeas.isReducedADPPFeasible r, rfl⟩
    have hle_left : reducedADPPOptVal Ω u r ≤ adppOptVal Ω u r := by
      rw [reducedADPPOptVal_apply, adppOptVal_def]
      refine csSup_le hRed_ne ?_
      rintro v ⟨x, y, hRed, rfl⟩
      have hx_mem : x ∈ Ω := hRed.1
      have hx := hΩ x hx_mem
      obtain ⟨yStar, hyStar_feas, _, hyStar_sc, _⟩ :=
        exists_binary_adpp_attaining_max_reward u r hx_mem hx.1 hx.2
      have hsc_le : ∀ i : ℐ, ∑ j : 𝒥, r i j * y i j ≤ ∑ j : 𝒥, r i j * yStar i j := by
        intro i
        rw [hyStar_sc i, ← spOptVal_eq_sup'_utilityMaximizers (r i) hx.1 hx.2,
          ← spObj_apply (r i) (y i)]
        by_cases hcoop : i ∈ cooperativeScenarios u r x
        · rw [(isCooperativeScenario_iff_spOptVal_eq_saflpSpOptVal hx.1 hx.2).mp
            (mem_cooperativeScenarios_iff.mp hcoop), saflpSpOptVal_apply]
          exact le_csSup (bddAbove_saflpSpObj (r i) x) ⟨y i, hRed.2.1 i, rfl⟩
        · have hSP : IsSPFeasible (u i) x (y i) :=
            isSPFeasible_iff.mpr
              ⟨(hRed.2.1 i).1, (hRed.2.1 i).2.1, hRed.2.2 i hcoop, (hRed.2.1 i).2.2⟩
          have hADPP_i :
              IsADPPFeasible Set.univ (fun _ : Unit ↦ u i) x (fun _ ↦ y i) :=
            isADPPFeasible_iff_forall_isSPFeasible.mpr ⟨Set.mem_univ x, fun _ ↦ hSP⟩
          rw [spOptVal_eq_sup'_utilityMaximizers (r i) hx.1 hx.2, spObj_apply]
          exact adppObj_le_max_reward (fun _ ↦ r i) hx.1 hADPP_i ()
            (utilityMaximizers_nonempty hx.2)
      have hobj_le : adppObj r y ≤ adppObj r yStar := by
        rw [adppObj_apply, adppObj_apply]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsc_le i) (by positivity)
      exact hobj_le.trans (le_csSup hADPP_bdd ⟨x, yStar, hyStar_feas, rfl⟩)
    exact le_antisymm hle_left hle_right
  · have hΩ_empty : Ω = ∅ := Set.not_nonempty_iff_eq_empty.mp hΩ_ne
    subst hΩ_empty
    rw [reducedADPPOptVal_apply, adppOptVal_def]
    have h1 : {v : ℝ | ∃ x y, IsReducedADPPFeasible ∅ u r x y ∧ v = adppObj r y} = ∅ := by
      ext v; simp [isReducedADPPFeasible_iff]
    have h2 : {v : ℝ | ∃ x y, IsADPPFeasible ∅ u x y ∧ v = adppObj r y} = ∅ := by
      ext v; simp [isADPPFeasible_iff]
    rw [h1, h2]

/-- Feasibility predicate for the choice-constraint-free `[SAFLP]` model: `x ∈ Ω` and
`IsSAFLPSPFeasible x (y i)` for every scenario `i : ℐ`. -/
def IsSAFLPFeasible [Fintype 𝒥] (Ω : Set (𝒥 → ℝ)) (x : 𝒥 → ℝ) (y : ℐ → 𝒥 → ℝ) : Prop :=
  x ∈ Ω ∧ ∀ i : ℐ, IsSAFLPSPFeasible x (y i)

lemma isSAFLPFeasible_def [Fintype 𝒥] (Ω : Set (𝒥 → ℝ)) (x : 𝒥 → ℝ) (y : ℐ → 𝒥 → ℝ) :
    IsSAFLPFeasible Ω x y = (x ∈ Ω ∧ ∀ i : ℐ, IsSAFLPSPFeasible x (y i)) := by
  simp only [IsSAFLPFeasible]

@[simp, grind =]
lemma isSAFLPFeasible_iff [Fintype 𝒥] {Ω : Set (𝒥 → ℝ)} {x : 𝒥 → ℝ} {y : ℐ → 𝒥 → ℝ} :
    IsSAFLPFeasible Ω x y ↔ x ∈ Ω ∧ ∀ i : ℐ, IsSAFLPSPFeasible x (y i) :=
  Iff.rfl

/-- Optimal value of the choice-constraint-free `[SAFLP]` formulation. -/
noncomputable def saflpOptVal [Fintype 𝒥] [Fintype ℐ] (Ω : Set (𝒥 → ℝ)) (r : ℐ → 𝒥 → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (x : 𝒥 → ℝ) (y : ℐ → 𝒥 → ℝ), IsSAFLPFeasible Ω x y ∧ v = adppObj r y}

lemma saflpOptVal_def [Fintype 𝒥] [Fintype ℐ] (Ω : Set (𝒥 → ℝ)) :
    saflpOptVal (ℐ := ℐ) Ω = fun r ↦
      sSup {v : ℝ | ∃ (x : 𝒥 → ℝ) (y : ℐ → 𝒥 → ℝ), IsSAFLPFeasible Ω x y ∧ v = adppObj r y} := by
  ext r; simp only [saflpOptVal]

@[simp, grind =]
lemma saflpOptVal_apply [Fintype 𝒥] [Fintype ℐ] (Ω : Set (𝒥 → ℝ)) (r : ℐ → 𝒥 → ℝ) :
    saflpOptVal Ω r =
      sSup {v : ℝ | ∃ (x : 𝒥 → ℝ) (y : ℐ → 𝒥 → ℝ), IsSAFLPFeasible Ω x y ∧ v = adppObj r y} := by
  simp only [saflpOptVal]

/-- Every `[ADPP]`-feasible solution is feasible for `[SAFLP]`. -/
theorem IsADPPFeasible.isSAFLPFeasible [Fintype 𝒥] {Ω : Set (𝒥 → ℝ)} {u : ℐ → 𝒥 → ℝ}
    {x : 𝒥 → ℝ} {y : ℐ → 𝒥 → ℝ} (h : IsADPPFeasible Ω u x y) :
    IsSAFLPFeasible Ω x y := by
  obtain ⟨h1, h2, h3, _, h5⟩ := isADPPFeasible_iff.mp h
  exact ⟨h1, fun i ↦ ⟨h2 i, h3 i, h5 i⟩⟩

/-- `[SAFLP]` is a relaxation of `[ADPP]`: whenever `[ADPP]` is feasible,
`adppOptVal Ω u r ≤ saflpOptVal Ω r`. -/
theorem adppOptVal_le_saflpOptVal [Fintype 𝒥] [Fintype ℐ] {Ω : Set (𝒥 → ℝ)} {u r : ℐ → 𝒥 → ℝ}
    (hFeas : ∃ (x : 𝒥 → ℝ) (y : ℐ → 𝒥 → ℝ), IsADPPFeasible Ω u x y) :
    adppOptVal Ω u r ≤ saflpOptVal Ω r := by
  obtain ⟨x₀, y₀, h₀⟩ := hFeas
  rw [adppOptVal_def, saflpOptVal_apply]
  refine csSup_le_csSup (bddAbove_adppObj_of_saflp (fun _ _ h ↦ h.2) r)
    ⟨adppObj r y₀, x₀, y₀, h₀, rfl⟩ ?_
  rintro v ⟨x, y, hxy, rfl⟩
  exact ⟨x, y, hxy.isSAFLPFeasible, rfl⟩

/-- Complete choice-constraint redundancy: if every `x ∈ Ω` is binary with nonempty offer set and
every scenario is cooperative at every `x ∈ Ω`, then `[SAFLP]` and `[ADPP]` share the exact same
optimal value. -/
theorem saflpOptVal_eq_adppOptVal_of_all_cooperative [Fintype 𝒥] [Fintype ℐ] {Ω : Set (𝒥 → ℝ)}
    (u r : ℐ → 𝒥 → ℝ) (hΩ : ∀ x ∈ Ω, Optimization.IsBinaryVec x ∧ (offerSet x).Nonempty)
    (hcoop : ∀ x ∈ Ω, cooperativeScenarios u r x = Finset.univ) :
    saflpOptVal Ω r = adppOptVal Ω u r := by
  rw [← reducedADPPOptVal_eq_adppOptVal u r hΩ, saflpOptVal_apply, reducedADPPOptVal_apply]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, isSAFLPFeasible_iff, isReducedADPPFeasible_iff]
  refine ⟨fun ⟨x, y, ⟨hx, hy⟩, hv⟩ ↦ ⟨x, y, ⟨hx, hy, fun i hi ↦ ?_⟩, hv⟩,
    fun ⟨x, y, ⟨hx, hy, _⟩, hv⟩ ↦ ⟨x, y, ⟨hx, hy⟩, hv⟩⟩
  exact absurd (hcoop x hx ▸ Finset.mem_univ i) hi

/-- In `[MSMFLP]` with `1 ≤ τ`, positive utilities, and nonnegative competitor utility `0 ≤ O`,
every scenario is cooperative at every feasible facility selection `x ∈ msmflpDecisionSpace τ`. -/
theorem msmflp_cooperativeScenarios_eq_univ {Ξ : Type*} [Fintype 𝒥] [Fintype ℐ] {τ : ℕ}
    (hτ : 1 ≤ τ) {U : 𝒥 → Ξ → ℝ} {ξ : ℐ → Ξ} {O : ℝ} {x : 𝒥 → ℝ}
    (hx : x ∈ msmflpDecisionSpace τ) (hU : ∀ (i : ℐ) (j : 𝒥), 0 < U j (ξ i)) (hO : 0 ≤ O) :
    cooperativeScenarios (fun i j ↦ U j (ξ i)) (fun i j ↦ msmflpReward U O j (ξ i)) x =
      Finset.univ := by
  ext i
  simp only [mem_cooperativeScenarios_iff, Finset.mem_univ, iff_true, isCooperativeScenario_iff]
  have hx_ne : (offerSet x).Nonempty := msmflpDecisionSpace_offerSet_nonempty hτ hx
  obtain ⟨j, hj⟩ := utilityMaximizers_nonempty (u := fun k ↦ U k (ξ i)) hx_ne
  have hju : IsUtilityMaximizer (fun k ↦ U k (ξ i)) (offerSet x) j :=
    mem_utilityMaximizers_iff.mp hj
  exact ⟨j, hju, msmflp_isUtilityMaximizer_imp_rewardMaximizer (fun k _ ↦ hU i k) hO hju⟩

/-- Exact reduction of `[MSMFLP]` to `[SAFLP]`: when `1 ≤ τ`, utilities are positive, and `0 ≤ O`,
the choice-constrained `[ADPP]` formulation and the choice-constraint-free `[SAFLP]` formulation
attain the exact same optimal value. -/
theorem msmflp_adppOptVal_eq_saflpOptVal {Ξ : Type*} [Fintype 𝒥] [Fintype ℐ] {τ : ℕ}
    (hτ : 1 ≤ τ) {U : 𝒥 → Ξ → ℝ} {ξ : ℐ → Ξ} {O : ℝ}
    (hU : ∀ (i : ℐ) (j : 𝒥), 0 < U j (ξ i)) (hO : 0 ≤ O) :
    adppOptVal (msmflpDecisionSpace τ) (fun i j ↦ U j (ξ i))
      (fun i j ↦ msmflpReward U O j (ξ i)) =
      saflpOptVal (msmflpDecisionSpace τ) (fun i j ↦ msmflpReward U O j (ξ i)) :=
  (saflpOptVal_eq_adppOptVal_of_all_cooperative (fun i j ↦ U j (ξ i))
    (fun i j ↦ msmflpReward U O j (ξ i))
    (fun _ hx ↦
      ⟨(mem_msmflpDecisionSpace_iff.mp hx).1, msmflpDecisionSpace_offerSet_nonempty hτ hx⟩)
    (fun _ hx ↦ msmflp_cooperativeScenarios_eq_univ hτ hx hU hO)).symm

/-- Automatic satisfaction of customer-choice constraints for `[MSMFLP]` when `0 < O`: any
`[SAFLP]`-feasible pair `(x, y)` attaining the maximum scenario reward at every scenario `i` is
automatically `[ADPP]`-feasible. -/
theorem msmflp_saflp_opt_isADPPFeasible {Ξ : Type*} [Fintype 𝒥] {τ : ℕ}
    {U : 𝒥 → Ξ → ℝ} {ξ : ℐ → Ξ} {O : ℝ} {x : 𝒥 → ℝ} {y : ℐ → 𝒥 → ℝ}
    (hU : ∀ (i : ℐ) (j : 𝒥), 0 < U j (ξ i)) (hO : 0 < O)
    (hy : IsSAFLPFeasible (msmflpDecisionSpace τ) x y)
    (hopt : ∀ i : ℐ,
      ∑ j : 𝒥, msmflpReward U O j (ξ i) * y i j =
        saflpSpOptVal (fun j ↦ msmflpReward U O j (ξ i)) x) :
    IsADPPFeasible (msmflpDecisionSpace τ) (fun i j ↦ U j (ξ i)) x y := by
  have hx_bin : Optimization.IsBinaryVec x := (mem_msmflpDecisionSpace_iff.mp hy.1).1
  refine isADPPFeasible_iff.mpr
    ⟨hy.1, fun i ↦ (hy.2 i).1, fun i j ↦ (hy.2 i).2.1 j, fun i k ↦ ?_, fun i j ↦ (hy.2 i).2.2 j⟩
  rcases (Optimization.isBinary_iff (x k)).mp (hx_bin k) with hk0 | hk1
  · rw [hk0, add_zero]
    exact (Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hy.2 i).2.2 j).trans_eq (hy.2 i).1
  · have hx_sum_pos : 0 < ∑ j : 𝒥, x j := by
      have h1 : (1 : ℝ) ≤ ∑ j : 𝒥, x j :=
        (hy.2 i).1 ▸ Finset.sum_le_sum fun j _ ↦ (hy.2 i).2.1 j
      linarith
    have hx_ne : (offerSet x).Nonempty := offerSet_nonempty_of_sum_pos hx_bin hx_sum_pos
    have hk_in : k ∈ offerSet x := mem_offerSet_iff.mpr hk1
    let r_i : 𝒥 → ℝ := fun j ↦ msmflpReward U O j (ξ i)
    let M : ℝ := (offerSet x).sup' hx_ne r_i
    have hM_eq : ∑ j : 𝒥, r_i j * y i j = M := by
      have hopt_i := hopt i
      rwa [saflpSpOptVal_eq_sup'_offerSet r_i hx_bin hx_ne] at hopt_i
    have hzero_out : ∀ j ∉ offerSet x, y i j = 0 := fun j hj ↦ by
      have hx0 : x j = 0 := (hx_bin j).eq_zero_of_ne_one fun h1 ↦ hj (mem_offerSet_iff.mpr h1)
      linarith [(hy.2 i).2.1 j, (hy.2 i).2.2 j]
    have hsum_offer_y : ∑ j ∈ offerSet x, y i j = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ (offerSet x)) fun j _ hj ↦ hzero_out j hj,
        (hy.2 i).1]
    have hsum_offer_ry : ∑ j ∈ offerSet x, r_i j * y i j = M := by
      rw [Finset.sum_subset (Finset.subset_univ (offerSet x)) fun j _ hj ↦ by
        rw [hzero_out j hj, mul_zero]]
      exact hM_eq
    have hgap_sum : ∑ j ∈ offerSet x, (M - r_i j) * y i j = 0 := by
      have hrewrite :
          ∑ j ∈ offerSet x, (M - r_i j) * y i j =
            M * (∑ j ∈ offerSet x, y i j) - ∑ j ∈ offerSet x, r_i j * y i j := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hrewrite, hsum_offer_y, hsum_offer_ry]; ring
    have hgap_nonneg : ∀ j ∈ offerSet x, 0 ≤ (M - r_i j) * y i j := fun j hj ↦
      mul_nonneg (sub_nonneg.mpr (Finset.le_sup' r_i hj)) ((hy.2 i).2.2 j)
    have hgap_zero := (Finset.sum_eq_zero_iff_of_nonneg hgap_nonneg).mp hgap_sum
    have hfilt_zero :
        ∑ j ∈ @Finset.filter 𝒥 (fun j ↦ U j (ξ i) < U k (ξ i)) (Classical.decPred _) Finset.univ,
          y i j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_cases hj_in : j ∈ offerSet x
      · have hprod0 : (M - r_i j) * y i j = 0 := hgap_zero j hj_in
        have hr_lt : r_i j < r_i k := by
          dsimp only [r_i]
          rw [msmflpReward_apply, msmflpReward_apply]
          exact (msmflpReward_lt_iff (hU i j) (hU i k) hO).mpr hj
        have hpos : 0 < M - r_i j := sub_pos.mpr (lt_of_lt_of_le hr_lt (Finset.le_sup' r_i hk_in))
        exact (mul_eq_zero.mp hprod0).resolve_left hpos.ne'
      · exact hzero_out j hj_in
    rw [hfilt_zero, hk1, zero_add]

end CooperativeScenariosAndSAFLP

/-! ### Non-vacuity and contrast sanity checks -/

section NonVacuityChecks

/-- Concrete non-vacuity and contrast check combining:
1. A 2-product `[CAOP]` instance where `cooperativeScenarios ≠ Finset.univ` and
   `adppOptVal < saflpOptVal`, showing that customer-choice constraints are strictly non-redundant;
2. A 3-facility `[MSMFLP]` instance where `cooperativeScenarios = Finset.univ` and
   `adppOptVal = saflpOptVal`;
3. Concrete greedy rounding checks on fractional relaxed vectors for `[CAOP]`, `[FLoP]`, and
   `[MSMFLP]`. -/
theorem caop_nonredundant_and_msmflp_redundant_check :
    let uCAOP : Fin 1 → Option (Fin 2) → ℝ :=
      fun _ j ↦ Option.elim j 2 (fun a ↦ if a = 0 then 1 else 3)
    let rCAOP : Fin 1 → Option (Fin 2) → ℝ := fun _ j ↦ caopReward ![5, 1] j ()
    let xCAOP : Option (Fin 2) → ℝ := caopIndicatorVec {0}
    let U : Fin 3 → ℝ → ℝ := huffUtility (fun _ ↦ 1) (fun j z ↦ |z - (j : ℝ)| + 1)
    let ξ : Fin 2 → ℝ := ![0, 2]
    let xMSM : Fin 3 → ℝ := msmflpIndicatorVec {0, 1}
    let xbarCAOP : Option (Fin 2) → ℝ :=
      fun j ↦ Option.elim j 1 (fun a ↦ if a = 0 then (3 / 4 : ℝ) else 1 / 4)
    let xbarFLoP : Option (Fin 2 × Fin 2) → ℝ :=
      fun j ↦ Option.elim j 1 (fun p ↦
        if p.1 = 0 then (if p.2 = 0 then (1 / 2 : ℝ) else 1 / 4) else (1 / 8 : ℝ))
    let xbarMSM : Fin 3 → ℝ := ![3 / 4, 3 / 4, 1 / 2]
    (xCAOP ∈ caopDecisionSpace 1 ∧
      cooperativeScenarios uCAOP rCAOP xCAOP ≠ Finset.univ ∧
      adppOptVal (caopDecisionSpace 1) uCAOP rCAOP <
        saflpOptVal (caopDecisionSpace 1) rCAOP) ∧
    (xMSM ∈ msmflpDecisionSpace 2 ∧
      cooperativeScenarios (fun i j ↦ U j (ξ i)) (fun i j ↦ msmflpReward U 1 j (ξ i)) xMSM =
        Finset.univ ∧
      adppOptVal (msmflpDecisionSpace 2) (fun i j ↦ U j (ξ i))
        (fun i j ↦ msmflpReward U 1 j (ξ i)) =
        saflpOptVal (msmflpDecisionSpace 2) (fun i j ↦ msmflpReward U 1 j (ξ i))) ∧
    (xbarCAOP ∈ caopRelaxSpace 1 ∧
      ∃ π : Fin (Fintype.card (Option (Fin 2))) ≃ Option (Fin 2),
        Antitone (xbarCAOP ∘ π) ∧ caopGreedyRound 1 π ∈ caopDecisionSpace 1) ∧
    (xbarFLoP ∈ flopRelaxSpace 1 ∧
      ∃ (π : Fin (Fintype.card (Fin 2)) ≃ Fin 2) (K : Fin 2 → Fin 2),
        Antitone (flopFacilityMax xbarFLoP ∘ π) ∧
        (∀ a : Fin 2, xbarFLoP (some (a, K a)) = flopFacilityMax xbarFLoP a) ∧
        flopGreedyRound 1 π K ∈ flopDecisionSpace 1) ∧
    (xbarMSM ∈ msmflpRelaxSpace 2 ∧
      ∃ π : Fin (Fintype.card (Fin 3)) ≃ Fin 3,
        Antitone (xbarMSM ∘ π) ∧ msmflpGreedyRound 2 π ∈ msmflpDecisionSpace 2) := by
  intro uCAOP rCAOP xCAOP U ξ xMSM xbarCAOP xbarFLoP xbarMSM
  have hxCAOP_mem : xCAOP ∈ caopDecisionSpace 1 := caopIndicatorVec_mem_iff.mpr (by decide)
  have hcaop_noncoop : cooperativeScenarios uCAOP rCAOP xCAOP ≠ Finset.univ := by
    intro heq
    have h0 : (0 : Fin 1) ∈ cooperativeScenarios uCAOP rCAOP xCAOP := by
      rw [heq]; exact Finset.mem_univ 0
    obtain ⟨j, hju, hjr⟩ := isCooperativeScenario_iff.mp (mem_cooperativeScenarios_iff.mp h0)
    have hnone : none ∈ offerSet xCAOP := none_mem_offerSet_of_mem_caopDecisionSpace hxCAOP_mem
    have hsome0 : some (0 : Fin 2) ∈ offerSet xCAOP := by
      simp [xCAOP]
    cases j with
    | none =>
      have hle := (isUtilityMaximizer_iff.mp hjr).2 (some 0) hsome0
      simp [rCAOP, caopReward_none, caopReward_some] at hle
      linarith
    | some a =>
      fin_cases a
      · have hle := (isUtilityMaximizer_iff.mp hju).2 none hnone
        simp [uCAOP] at hle
      · have hm := mem_offerSet_iff.mp (isUtilityMaximizer_iff.mp hju).1
        simp [xCAOP, caopIndicatorVec_some] at hm
  have hcaop_gap :
      adppOptVal (caopDecisionSpace 1) uCAOP rCAOP < saflpOptVal (caopDecisionSpace 1) rCAOP := by
    have hadpp_le : adppOptVal (caopDecisionSpace 1) uCAOP rCAOP ≤ 1 := by
      rw [adppOptVal_def]
      have hne :
          {v : ℝ | ∃ x y, IsADPPFeasible (caopDecisionSpace 1) uCAOP x y ∧
            v = adppObj rCAOP y}.Nonempty :=
        ⟨adppObj rCAOP (fun i j ↦ choiceIndicator (uCAOP i) xCAOP j), xCAOP,
          fun i j ↦ choiceIndicator (uCAOP i) xCAOP j,
          isADPPFeasible_choiceIndicator uCAOP hxCAOP_mem
            (mem_caopDecisionSpace_iff.mp hxCAOP_mem).1
            (caopDecisionSpace_offerSet_nonempty hxCAOP_mem), rfl⟩
      refine csSup_le hne ?_
      rintro v ⟨x, y, hFeas, rfl⟩
      obtain ⟨hx_mem, hy_sum, _, _, hy_nn⟩ := isADPPFeasible_iff.mp hFeas
      have hnone : none ∈ offerSet x := none_mem_offerSet_of_mem_caopDecisionSpace hx_mem
      have hy0 : y 0 (some 0) = 0 :=
        hFeas.y_eq_zero_of_not_max (mem_caopDecisionSpace_iff.mp hx_mem).1
          (Or.inr ⟨none, hnone, by norm_num [uCAOP]⟩)
      have hsum_y : y 0 (some 1) ≤ 1 := by
        calc y 0 (some 1)
            ≤ ∑ j : Option (Fin 2), y 0 j :=
              Finset.single_le_sum (f := y 0) (fun j _ ↦ hy_nn 0 j) (Finset.mem_univ _)
          _ = 1 := hy_sum 0
      rw [adppObj_apply, Fintype.card_fin, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one,
        Fintype.sum_option, Fin.sum_univ_two]
      simp only [rCAOP, caopReward_none, caopReward_some, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, zero_add, hy0, mul_zero, one_mul]
      linarith
    have hsaflp_ge : (5 : ℝ) ≤ saflpOptVal (caopDecisionSpace 1) rCAOP := by
      let y₅ : Fin 1 → Option (Fin 2) → ℝ := fun _ ↦ prop1PrimalY (some 0)
      have hy₅_feas : IsSAFLPFeasible (caopDecisionSpace 1) xCAOP y₅ := by
        refine ⟨hxCAOP_mem, fun _ ↦ ⟨?_, fun j ↦ ?_, fun j ↦ ?_⟩⟩
        · simp [y₅, Fintype.sum_option]
        · cases j with
          | none => simp [y₅, xCAOP]
          | some a => fin_cases a <;> simp [y₅, xCAOP]
        · cases j with
          | none => simp [y₅]
          | some a => fin_cases a <;> simp [y₅]
      have hy₅_obj : adppObj rCAOP y₅ = 5 := by
        rw [adppObj_apply, Fintype.card_fin, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
        simp [y₅, rCAOP]
      rw [saflpOptVal_apply]
      exact le_csSup (bddAbove_adppObj_of_saflp (fun _ _ h ↦ h.2) rCAOP)
        ⟨xCAOP, y₅, hy₅_feas, hy₅_obj.symm⟩
    linarith
  have hU_pos : ∀ (i : Fin 2) (j : Fin 3), 0 < U j (ξ i) := fun i j ↦
    huffUtility_pos zero_lt_one (by positivity)
  have hxMSM_mem : xMSM ∈ msmflpDecisionSpace 2 := msmflpIndicatorVec_mem_iff.mpr (by decide)
  have hxbarCAOP_mem : xbarCAOP ∈ caopRelaxSpace 1 := by
    refine mem_caopRelaxSpace_iff.mpr ⟨fun j ↦ ?_, by simp [xbarCAOP], ?_⟩
    · cases j with
      | none => simp [xbarCAOP]
      | some a => fin_cases a <;> norm_num [xbarCAOP]
    · rw [Fintype.sum_option, Fin.sum_univ_two]; norm_num [xbarCAOP]
  have hxbarFLoP_mem : xbarFLoP ∈ flopRelaxSpace 1 := by
    refine mem_flopRelaxSpace_iff.mpr ⟨fun j ↦ ?_, by simp [xbarFLoP], ?_, fun a ↦ ?_⟩
    · cases j with
      | none => simp [xbarFLoP]
      | some p =>
        rcases p with ⟨a, l⟩
        fin_cases a <;> fin_cases l <;> norm_num [xbarFLoP]
    · rw [Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]
      norm_num [xbarFLoP]
    · fin_cases a <;> · rw [Fin.sum_univ_two]; norm_num [xbarFLoP]
  have hxbarMSM_mem : xbarMSM ∈ msmflpRelaxSpace 2 := by
    refine mem_msmflpRelaxSpace_iff.mpr ⟨fun j ↦ ?_, ?_⟩
    · fin_cases j <;> norm_num [xbarMSM]
    · rw [Fin.sum_univ_three]; norm_num [xbarMSM]
  obtain ⟨πCAOP, hπCAOP⟩ := exists_antitone_equiv_fin xbarCAOP
  obtain ⟨πFLoP, hπFLoP⟩ := exists_antitone_equiv_fin (flopFacilityMax xbarFLoP)
  obtain ⟨KFLoP, hKFLoP⟩ := exists_flopFacilityArgmax xbarFLoP
  obtain ⟨πMSM, hπMSM⟩ := exists_antitone_equiv_fin xbarMSM
  exact ⟨⟨hxCAOP_mem, hcaop_noncoop, hcaop_gap⟩,
    ⟨hxMSM_mem, msmflp_cooperativeScenarios_eq_univ (by decide) hxMSM_mem hU_pos zero_le_one,
      msmflp_adppOptVal_eq_saflpOptVal (by decide) hU_pos zero_le_one⟩,
    ⟨hxbarCAOP_mem, πCAOP, hπCAOP,
      (caopGreedyRound_mem_caopDecisionSpace hxbarCAOP_mem (by decide) hπCAOP).1⟩,
    ⟨hxbarFLoP_mem, πFLoP, KFLoP, hπFLoP, hKFLoP,
      flopGreedyRound_mem_flopDecisionSpace (by decide) πFLoP KFLoP⟩,
    ⟨hxbarMSM_mem, πMSM, hπMSM, msmflpGreedyRound_mem_msmflpDecisionSpace (by decide) πMSM⟩⟩

end NonVacuityChecks

end Papers.arxiv_2409_12436
