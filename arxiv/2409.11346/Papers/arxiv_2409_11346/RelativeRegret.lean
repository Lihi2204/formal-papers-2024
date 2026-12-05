module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Brandstetter, Markus Sinnl,
   "Mixed-integer linear programming approaches for nested $p$-center problems with absolute and
   relative regret objectives", arXiv:2409.11346 (v1), https://arxiv.org/abs/2409.11346. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.DiscreteCenter.CriticalSeparation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2409_11346.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relative-Regret MILP Formulations, Lifted Cuts, and Step-Size Separation

Section 5 of `arXiv:2409.11346v1` (*Mixed-integer linear programming approaches for nested
$p$-center problems with absolute and relative regret objectives* by Christof Brandstetter and
Markus Sinnl), formalized on canonical `Optimization.DiscreteCenter` carriers under standard Lean
axioms:

- **Formulation `(nPCR1)` (`IsNPCR1Feasible`, `IsNPCR1Optimal`)**: projected `(y, z, w)` MILP,
  nested-family extraction, lifting, and exact n-$p$CPR optimality (`0 < d^{h*}`).
- **Single-period lifted cut (`npcr1_lift_of_pCenter_lb`) and counterexample
  (`npcr1_lift_printed_subscript_counterexample`)**: sharp validity of the `LB^h`-lifted cut on
  `z^h` for `(nPCR1)` with `y_{j'}^h`, paired with an optimal `(nPCR1)` counterexample on
  `obs13Dist` refuting the literal printed `y_j^h`.
- **Formulation `(nPCR2)` (`IsNPCR2Feasible`, `IsNPCR2Optimal`) and reformulation validity
  (`isNPCR2Feasible_iff_exists_z_isNPCR1Feasible`, `npcr2_valid_formulation`,
  `isNPCR2Optimal_iff`)**: exact Fourier–Motzkin elimination of `z^h`.
- **Relative-regret lifted cuts (`npcr2_lifted_cut_of_lb`, `npcr2_strengthened_lifted_cut_of_lb`,
  `npcr2_initial_dStar_lifted_cut`) and scaled separation (`npcr2_scaled_critical_separation`)**.
- **Step-size tightening (`npCPROptVal_mem_relRegret_candidates`, `exists_nat_npCPROptVal_eq_div`,
  `stepSizeRoundedLb_le_npCPROptVal`, `npcr2_enhanced_lifted_cut_of_lb`,
  `npcr2_enhanced_strengthened_lifted_cut_of_lb`) and concrete 3-period realization of Example 1
  (`ex1Dist`, `ex1_periodPCenterOpt_eq_dStarEx`, `ex1_npCPROptVal_eq`,
  `ex1_joint_npcr_optimal_witness`)**.
-/

public section

namespace Papers.arxiv_2409_11346

open Optimization Optimization.DiscreteCenter

/-! ### First relative-regret formulation `(nPCR1)` -/

section FormulationNPCR1

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]

/-- Feasibility predicate for the `(y, z, w)` projected MILP formulation `(nPCR1)` of the nested
$p$-center problem with maximum relative regret objective. -/
def IsNPCR1Feasible (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ (Finset.univ : Finset κ).card)
    (y : Fin H → κ → ℝ) (z : Fin H → ℝ) (w : ℝ) : Prop :=
  (∀ h : Fin H, ∑ j : κ, y h j = (p h : ℝ)) ∧
    (∀ h : Fin H, ∀ i : ι, ∀ j : κ, cutRhs (d i) (y h) j ≤ z h) ∧
    (∀ h : Fin H,
      (z h - periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h) /
        periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h ≤ w) ∧
    (∀ h : Fin H, ∀ hNext : h.1 + 1 < H, ∀ j : κ, y h j ≤ y ⟨h.1 + 1, hNext⟩ j) ∧
    (∀ h : Fin H, ∀ j : κ, IsBinary (y h j)) ∧ (∀ h : Fin H, 0 ≤ z h) ∧ 0 ≤ w

theorem isNPCR1Feasible_def (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ (Finset.univ : Finset κ).card)
    (y : Fin H → κ → ℝ) (z : Fin H → ℝ) (w : ℝ) :
    IsNPCR1Feasible d p hp hpJ y z w =
      ((∀ h : Fin H, ∑ j : κ, y h j = (p h : ℝ)) ∧
        (∀ h : Fin H, ∀ i : ι, ∀ j : κ, cutRhs (d i) (y h) j ≤ z h) ∧
        (∀ h : Fin H,
          (z h - periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h) /
            periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h ≤ w) ∧
        (∀ h : Fin H, ∀ hNext : h.1 + 1 < H, ∀ j : κ, y h j ≤ y ⟨h.1 + 1, hNext⟩ j) ∧
        (∀ h : Fin H, ∀ j : κ, IsBinary (y h j)) ∧ (∀ h : Fin H, 0 ≤ z h) ∧ 0 ≤ w) := by rfl

@[simp, grind =]
theorem isNPCR1Feasible_iff (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ (Finset.univ : Finset κ).card)
    (y : Fin H → κ → ℝ) (z : Fin H → ℝ) (w : ℝ) :
    IsNPCR1Feasible d p hp hpJ y z w ↔
      (∀ h : Fin H, ∑ j : κ, y h j = (p h : ℝ)) ∧
        (∀ h : Fin H, ∀ i : ι, ∀ j : κ, cutRhs (d i) (y h) j ≤ z h) ∧
        (∀ h : Fin H,
          (z h - periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h) /
            periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h ≤ w) ∧
        (∀ h : Fin H, ∀ hNext : h.1 + 1 < H, ∀ j : κ, y h j ≤ y ⟨h.1 + 1, hNext⟩ j) ∧
        (∀ h : Fin H, ∀ j : κ, IsBinary (y h j)) ∧ (∀ h : Fin H, 0 ≤ z h) ∧ 0 ≤ w := by rfl

/-- Optimality predicate for `(nPCR1)`, minimizing `w` over all feasible `(y, z, w)`. -/
def IsNPCR1Optimal (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ (Finset.univ : Finset κ).card)
    (y : Fin H → κ → ℝ) (z : Fin H → ℝ) (w : ℝ) : Prop :=
  IsNPCR1Feasible d p hp hpJ y z w ∧ ∀ y' z' w', IsNPCR1Feasible d p hp hpJ y' z' w' → w ≤ w'

theorem isNPCR1Optimal_def (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ (Finset.univ : Finset κ).card)
    (y : Fin H → κ → ℝ) (z : Fin H → ℝ) (w : ℝ) :
    IsNPCR1Optimal d p hp hpJ y z w = (IsNPCR1Feasible d p hp hpJ y z w ∧
      ∀ y' z' w', IsNPCR1Feasible d p hp hpJ y' z' w' → w ≤ w') := by rfl

end FormulationNPCR1

section NPCR1Properties

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] {d : ι → κ → ℝ} {H : ℕ}
  {p : Fin H → ℕ} {hp : ∀ h, 0 < p h} {hpJ : ∀ h, p h ≤ (Finset.univ : Finset κ).card}

/-- Every feasible `(y, z, w)` of `(nPCR1)` induces a nested $p$-center feasible facility family
`h ↦ {j | y h j = 1}`. -/
theorem IsNPCR1Feasible.extract_nested {y : Fin H → κ → ℝ} {z : Fin H → ℝ} {w : ℝ}
    (hFeas : IsNPCR1Feasible d p hp hpJ y z w) :
    IsNestedPCenterFeasible Finset.univ p (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1)) := by
  rcases (isNPCR1Feasible_iff d p hp hpJ y z w).mp hFeas with ⟨hCard, _, _, hNest, hyBin, _, _⟩
  rw [isNestedPCenterFeasible_iff]
  refine ⟨fun h ↦ (isPCenterFeasible_iff _ _ _).mpr
    ⟨Finset.subset_univ _, card_filter_eq_of_binary_sum_eq (hyBin h) (hCard h)⟩, ?_⟩
  exact fun h hNext ↦ filter_eq_one_subset_of_le (hyBin ⟨h.1 + 1, hNext⟩) (hNest h hNext)

/-- In any feasible `(y, z, w)` of `(nPCR1)`, `z h` upper-bounds the period `h` service radius. -/
theorem IsNPCR1Feasible.serviceRadius_le_z {y : Fin H → κ → ℝ} {z : Fin H → ℝ} {w : ℝ}
    (hFeas : IsNPCR1Feasible d p hp hpJ y z w) (h : Fin H) :
    serviceRadius d Finset.univ Finset.univ_nonempty (Finset.univ.filter (fun j ↦ y h j = 1))
      ((hFeas.extract_nested.periodFeasible h).nonempty (hp h)) ≤ z h := by
  rcases (isNPCR1Feasible_iff d p hp hpJ y z w).mp hFeas with ⟨_, hCut, _, _, hyBin, _, _⟩
  rw [← maxServiceRadius_def]
  exact (forall_cutRhs_le_iff_maxServiceRadius_le (hyBin h) _).mp (hCut h)

/-- In every feasible `(y, z, w)` of `(nPCR1)`, `z h` is at least the optimal value `d^{h*}`. -/
theorem IsNPCR1Feasible.periodPCenterOpt_le_z {y : Fin H → κ → ℝ} {z : Fin H → ℝ} {w : ℝ}
    (hFeas : IsNPCR1Feasible d p hp hpJ y z w) (h : Fin H) :
    periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h ≤ z h := by
  rw [periodPCenterOpt_def]
  exact le_trans (pCenterOptVal_le_serviceRadius d Finset.univ_nonempty (hp h) (hpJ h)
    (hFeas.extract_nested.periodFeasible h)) (hFeas.serviceRadius_le_z h)

/-- When all `d^{h*} > 0`, every feasible `(y, z, w)` of `(nPCR1)` gives `maxRelRegret ≤ w`. -/
theorem IsNPCR1Feasible.maxRelRegret_le (hH : 0 < H)
    (hdStar : ∀ h, 0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
    {y : Fin H → κ → ℝ} {z : Fin H → ℝ} {w : ℝ} (hFeas : IsNPCR1Feasible d p hp hpJ y z w) :
    maxRelRegret d Finset.univ Finset.univ_nonempty Finset.univ hH p hp hpJ
      (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1))
      (fun h ↦ (hFeas.extract_nested.periodFeasible h).nonempty (hp h)) ≤ w := by
  rcases (isNPCR1Feasible_iff d p hp hpJ y z w).mp hFeas with ⟨_, _, hReg, _, _, _, _⟩
  rw [maxRelRegret_le_iff]
  intro h
  rw [relRegret_def, absRegret_def]
  exact le_trans (div_le_div_of_nonneg_right (sub_le_sub_right (hFeas.serviceRadius_le_z h) _)
    (hdStar h).le) (hReg h)

/-- Under `0 < H`, `Monotone p`, and `0 < d^{h*}`, every feasible `(y, z, w)` of `(nPCR1)`
satisfies `npCPROptVal ≤ w`. -/
theorem IsNPCR1Feasible.npCPROptVal_le (hH : 0 < H) (hMono : Monotone p)
    (hdStar : ∀ h, 0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
    {y : Fin H → κ → ℝ} {z : Fin H → ℝ} {w : ℝ} (hFeas : IsNPCR1Feasible d p hp hpJ y z w) :
    npCPROptVal d Finset.univ Finset.univ_nonempty Finset.univ hH p hMono hp hpJ ≤ w :=
  le_trans
    (Papers.arxiv_2409_11346.npCPROptVal_le d Finset.univ_nonempty hH hMono hp hpJ
      hFeas.extract_nested)
    (hFeas.maxRelRegret_le hH hdStar)

/-- Every nested feasible solution `S` with `maxRelRegret ≤ w` lifts to a feasible `(y, z, w)` of
`(nPCR1)` with `z h = maxServiceRadius d (S h) _` and `{j | y h j = 1} = S h`. -/
theorem isNPCR1Feasible_of_maxRelRegret_le (hH : 0 < H)
    (hdStar : ∀ h, 0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
    {S : Fin H → Finset κ} (hS : IsNestedPCenterFeasible Finset.univ p S) {w : ℝ}
    (hw : maxRelRegret d Finset.univ Finset.univ_nonempty Finset.univ hH p hp hpJ S
      (fun h ↦ (hS.periodFeasible h).nonempty (hp h)) ≤ w) :
    ∃ (y : Fin H → κ → ℝ) (z : Fin H → ℝ), IsNPCR1Feasible d p hp hpJ y z w ∧
      (∀ h, z h = maxServiceRadius d (S h) ((hS.periodFeasible h).nonempty (hp h))) ∧
      (∀ h, Finset.univ.filter (fun j ↦ y h j = 1) = S h) := by
  classical
  let y : Fin H → κ → ℝ := fun h j ↦ if j ∈ S h then 1 else 0
  let z : Fin H → ℝ := fun h ↦
    serviceRadius d Finset.univ Finset.univ_nonempty (S h) ((hS.periodFeasible h).nonempty (hp h))
  have hyBin : ∀ h j, IsBinary (y h j) := fun h j ↦ isBinary_ite (j ∈ S h)
  have hFilt : ∀ h, Finset.univ.filter (fun j ↦ y h j = 1) = S h := fun h ↦ by
    ext j
    simp [y]
  have hCard : ∀ h, ∑ j : κ, y h j = (p h : ℝ) := fun h ↦ by
    rw [sum_eq_card_filter_of_binary (hyBin h), hFilt h, (hS.periodFeasible h).card_eq]
  have hz0 : ∀ h, 0 ≤ z h := fun h ↦ le_trans (hdStar h).le <| by
    rw [periodPCenterOpt_def]
    exact pCenterOptVal_le_serviceRadius d _ (hp h) (hpJ h) (hS.periodFeasible h)
  have hCut : ∀ h : Fin H, ∀ i : ι, ∀ j : κ, cutRhs (d i) (y h) j ≤ z h := fun h ↦ by
    have hSn : (Finset.univ.filter (fun j ↦ y h j = 1)).Nonempty :=
      (hFilt h).symm ▸ (hS.periodFeasible h).nonempty (hp h)
    rw [forall_cutRhs_le_iff_maxServiceRadius_le (hyBin h) hSn, maxServiceRadius_def]
    exact (serviceRadius_congr_set Finset.univ_nonempty Finset.univ_nonempty hSn _ (hFilt h)).le
  have hReg : ∀ h : Fin H,
      (z h - periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h) /
        periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h ≤ w := by
    intro h
    have hPer := (maxRelRegret_le_iff Finset.univ_nonempty hH hp hpJ _).mp hw h
    rwa [relRegret_def, absRegret_def] at hPer
  have hNest : ∀ h : Fin H, ∀ hNext : h.1 + 1 < H, ∀ j : κ, y h j ≤ y ⟨h.1 + 1, hNext⟩ j := by
    intro h hNext j
    have hSub := ((isNestedPCenterFeasible_iff Finset.univ p S).mp hS).2 h hNext
    dsimp [y]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hSub h1) h2
    · exact zero_le_one
    · exact le_rfl
  have hw0 : 0 ≤ w := le_trans
    (relRegret_nonneg d Finset.univ_nonempty hp hpJ ⟨0, hH⟩ (hdStar ⟨0, hH⟩)
      (hS.periodFeasible ⟨0, hH⟩))
    ((maxRelRegret_le_iff Finset.univ_nonempty hH hp hpJ _).mp hw ⟨0, hH⟩)
  exact ⟨y, z, (isNPCR1Feasible_iff d p hp hpJ y z w).mpr
    ⟨hCard, hCut, hReg, hNest, hyBin, hz0, hw0⟩,
    fun h ↦ (maxServiceRadius_def d (S h) _).symm, hFilt⟩

/-- Exact formulation correspondence between n-$p$CPR solutions and feasible `(nPCR1)` tuples. -/
theorem npcr1_valid_formulation (hH : 0 < H)
    (hdStar : ∀ h, 0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
    (S : Fin H → Finset κ) (w : ℝ) :
    (∃ hS : IsNestedPCenterFeasible Finset.univ p S,
      maxRelRegret d Finset.univ Finset.univ_nonempty Finset.univ hH p hp hpJ S
        (fun h ↦ (hS.periodFeasible h).nonempty (hp h)) ≤ w) ↔
      ∃ (y : Fin H → κ → ℝ) (z : Fin H → ℝ), IsNPCR1Feasible d p hp hpJ y z w ∧
        ∀ h : Fin H, Finset.univ.filter (fun j ↦ y h j = 1) = S h := by
  refine ⟨fun ⟨hS, hw⟩ ↦ ?_, fun ⟨y, z, hFeas, hFilt⟩ ↦ ?_⟩
  · obtain ⟨y, z, hFeas, _, hFilt⟩ := isNPCR1Feasible_of_maxRelRegret_le hH hdStar hS hw
    exact ⟨y, z, hFeas, hFilt⟩
  · have hEq : (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1)) = S := funext hFilt
    subst hEq
    exact ⟨hFeas.extract_nested, hFeas.maxRelRegret_le hH hdStar⟩

/-- Exact optimality characterization for `(nPCR1)` via `npCPROptVal` and `IsNPCPROptimal`. -/
theorem isNPCR1Optimal_iff (hH : 0 < H) (hMono : Monotone p)
    (hdStar : ∀ h, 0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
    (y : Fin H → κ → ℝ) (z : Fin H → ℝ) (w : ℝ) :
    IsNPCR1Optimal d p hp hpJ y z w ↔ IsNPCR1Feasible d p hp hpJ y z w ∧
      w = npCPROptVal d Finset.univ Finset.univ_nonempty Finset.univ hH p hMono hp hpJ ∧
      IsNPCPROptimal d Finset.univ Finset.univ_nonempty Finset.univ hH p hp hpJ
        (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1)) := by
  rw [isNPCR1Optimal_def]
  constructor
  · rintro ⟨hFeas, hMin⟩
    obtain ⟨SStar, hSStar, hSStarEq⟩ :=
      exists_nested_maxRelRegret_eq d Finset.univ_nonempty hH hMono hp hpJ
    obtain ⟨yStar, zStar, hFeasStar, _, _⟩ :=
      isNPCR1Feasible_of_maxRelRegret_le hH hdStar hSStar hSStarEq.le
    have hwEq :
        w = npCPROptVal d Finset.univ Finset.univ_nonempty Finset.univ hH p hMono hp hpJ :=
      le_antisymm (hMin yStar zStar _ hFeasStar) (hFeas.npCPROptVal_le hH hMono hdStar)
    refine ⟨hFeas, hwEq, ?_⟩
    rw [isNPCPROptimal_iff_eq_npCPROptVal d Finset.univ_nonempty hH hMono hp hpJ]
    exact ⟨hFeas.extract_nested, le_antisymm (hwEq ▸ hFeas.maxRelRegret_le hH hdStar)
      (npCPROptVal_le d Finset.univ_nonempty hH hMono hp hpJ hFeas.extract_nested)⟩
  · rintro ⟨hFeas, hwEq, _⟩
    exact ⟨hFeas, fun _ _ _ hFeas' ↦ hwEq ▸ hFeas'.npCPROptVal_le hH hMono hdStar⟩

/-- Existence of an optimal solution to `(nPCR1)` achieving `npCPROptVal`. -/
theorem exists_isNPCR1Optimal (hH : 0 < H) (hMono : Monotone p)
    (hdStar : ∀ h,
      0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h) :
    ∃ (y : Fin H → κ → ℝ) (z : Fin H → ℝ), IsNPCR1Optimal d p hp hpJ y z
      (npCPROptVal d Finset.univ Finset.univ_nonempty Finset.univ hH p hMono hp hpJ) := by
  obtain ⟨S, hS, hEq⟩ := exists_nested_maxRelRegret_eq d Finset.univ_nonempty hH hMono hp hpJ
  obtain ⟨y, z, hFeas, _, hFilt⟩ := isNPCR1Feasible_of_maxRelRegret_le hH hdStar hS hEq.le
  refine ⟨y, z, (isNPCR1Optimal_iff hH hMono hdStar y z _).mpr ⟨hFeas, rfl, ?_⟩⟩
  rw [funext hFilt, isNPCPROptimal_iff_eq_npCPROptVal d Finset.univ_nonempty hH hMono hp hpJ]
  exact ⟨hS, hEq⟩

/-! ### Single-period lower-bound cut lifting and printed-subscript counterexample -/

/-- Sharp single-period lower-bound cut lifting for `(nPCR1)`: for any lower bound `lb ≤ d^{h*}`,
every feasible `(y, z, w)` of `(nPCR1)` satisfies the lifted projected cut with `y h j'`. -/
theorem npcr1_lift_of_pCenter_lb {y : Fin H → κ → ℝ} {z : Fin H → ℝ} {w : ℝ}
    (hFeas : IsNPCR1Feasible d p hp hpJ y z w) (h : Fin H) {lb : ℝ}
    (hlb : lb ≤ periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
    (i : ι) (j : κ) :
    max lb (d i j) - ∑ j' ∈ @Finset.univ κ _ |>.filter (fun j' ↦ d i j' < d i j),
      (max lb (d i j) - max lb (d i j')) * y h j' ≤ z h := by
  rcases (isNPCR1Feasible_iff d p hp hpJ y z w).mp hFeas with ⟨_, _, _, _, hyBin, _, _⟩
  have hSn := (hFeas.extract_nested.periodFeasible h).nonempty (hp h)
  have hRadZ : maxServiceRadius d (Finset.univ.filter (fun j ↦ y h j = 1)) hSn ≤ z h := by
    rw [maxServiceRadius_def]
    exact hFeas.serviceRadius_le_z h
  have hLifted := (forall_lifted_cutRhs_le_iff (d := d) (lb := lb) (hyBin h) hSn (z := z h)).mpr
    ⟨le_trans hlb (hFeas.periodPCenterOpt_le_z h), hRadZ⟩ i j
  rwa [cutRhs_max_left] at hLifted

end NPCR1Properties

/-- Genuine-carrier counterexample to the literal printed summation subscript `y_j^h` in the
single-period lifted cut: on `obs13Dist` with `H = 1` and `p = ![1]`, the optimal `(nPCR1)`
solution `(y, z, w)` (`S 0 = {2}`, `z 0 = 15`, `w = 0`) has `d^{0*} = 15 > 0` and violates the
literal printed inequality with `y 0 j` at `(h = 0, i = 0, j = 1)` for every `0 ≤ lb ≤ d^{0*}`. -/
theorem npcr1_lift_printed_subscript_counterexample :
    ∃ (hp : ∀ h : Fin 1, 0 < (![1] : Fin 1 → ℕ) h)
      (hpJ : ∀ h : Fin 1, (![1] : Fin 1 → ℕ) h ≤ (Finset.univ : Finset (Fin 3)).card)
      (y : Fin 1 → Fin 3 → ℝ) (z : Fin 1 → ℝ) (w : ℝ),
      periodPCenterOpt obs13Dist Finset.univ Finset.univ_nonempty Finset.univ (![1]) hp hpJ 0 =
        15 ∧ IsNPCR1Optimal obs13Dist (![1]) hp hpJ y z w ∧
      (∀ lb : ℝ, 0 ≤ lb →
        lb ≤ periodPCenterOpt obs13Dist Finset.univ Finset.univ_nonempty Finset.univ
          (![1]) hp hpJ 0 →
        ¬ (max lb (obs13Dist 0 1) -
            ∑ j' ∈ @Finset.univ (Fin 3) _ |>.filter (fun j' ↦ obs13Dist 0 j' < obs13Dist 0 1),
              (max lb (obs13Dist 0 1) - max lb (obs13Dist 0 j')) * y 0 1 ≤ z 0)) := by
  have hp : ∀ h : Fin 1, 0 < (![1] : Fin 1 → ℕ) h := fun h ↦ by
    fin_cases h
    decide
  have hpJ : ∀ h : Fin 1, (![1] : Fin 1 → ℕ) h ≤ (Finset.univ : Finset (Fin 3)).card :=
    fun h ↦ by
      fin_cases h
      decide
  have hdStar0 :
      periodPCenterOpt obs13Dist Finset.univ Finset.univ_nonempty Finset.univ (![1]) hp hpJ 0 =
        15 := by
    rw [periodPCenterOpt_def]
    exact obs13_one_period_pCenterOptVal (hp 0) (hpJ 0)
  let y : Fin 1 → Fin 3 → ℝ := fun _ ↦ ![0, 0, 1]
  let z : Fin 1 → ℝ := fun _ ↦ 15
  let w : ℝ := 0
  have hFeas : IsNPCR1Feasible obs13Dist (![1]) hp hpJ y z w := by
    rw [isNPCR1Feasible_iff]
    refine ⟨?_, ?_, ?_, fun _ _ ↦ by omega, ?_, ?_, le_rfl⟩
    · intro h
      obtain rfl : h = 0 := Subsingleton.elim h 0
      simp [Fin.sum_univ_three, y]
    · intro h i j
      obtain rfl : h = 0 := Subsingleton.elim h 0
      rw [cutRhs_def, Finset.sum_filter, Fin.sum_univ_three]
      fin_cases i
      · fin_cases j
        · norm_num [y, z]
        · norm_num [y, z]
        · norm_num [y, z]
      · fin_cases j
        · norm_num [y, z]
        · norm_num [y, z]
        · norm_num [y, z]
    · intro h
      obtain rfl : h = 0 := Subsingleton.elim h 0
      rw [hdStar0]
      norm_num [z, w]
    · intro h j
      obtain rfl : h = 0 := Subsingleton.elim h 0
      fin_cases j
      · exact isBinary_zero
      · exact isBinary_zero
      · exact isBinary_one
    · intro h
      obtain rfl : h = 0 := Subsingleton.elim h 0
      norm_num [z]
  have hOpt : IsNPCR1Optimal obs13Dist (![1]) hp hpJ y z w :=
    (isNPCR1Optimal_def _ _ _ _ _ _ _).mpr
      ⟨hFeas, fun y' z' w' hF ↦ ((isNPCR1Feasible_iff _ _ _ _ y' z' w').mp hF).2.2.2.2.2.2⟩
  refine ⟨hp, hpJ, y, z, w, hdStar0, hOpt, fun lb _ hlbLe ↦ ?_⟩
  rw [hdStar0] at hlbLe
  have hMax20 : max lb (obs13Dist 0 1) = 20 := by
    rw [obs13Dist_01]
    exact max_eq_right (by linarith)
  simp only [show y 0 1 = 0 from rfl, mul_zero, Finset.sum_const_zero, sub_zero, hMax20,
    show z 0 = 15 from rfl]
  norm_num

/-! ### Second relative-regret formulation `(nPCR2)` and reformulation validity -/

section FormulationNPCR2

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]

/-- Feasibility predicate for the reduced `(y, w)` MILP formulation `(nPCR2)` obtained by
projecting out the continuous period radius variables `z^h`. -/
def IsNPCR2Feasible (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ (Finset.univ : Finset κ).card) (y : Fin H → κ → ℝ) (w : ℝ) : Prop :=
  (∀ h : Fin H, ∑ j : κ, y h j = (p h : ℝ)) ∧
    (∀ h : Fin H, ∀ i : ι, ∀ j : κ,
      (1 / periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h) *
        cutRhs (d i) (y h) j - 1 ≤ w) ∧
    (∀ h : Fin H, ∀ hNext : h.1 + 1 < H, ∀ j : κ, y h j ≤ y ⟨h.1 + 1, hNext⟩ j) ∧
    (∀ h : Fin H, ∀ j : κ, IsBinary (y h j)) ∧ 0 ≤ w

theorem isNPCR2Feasible_def (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ (Finset.univ : Finset κ).card) (y : Fin H → κ → ℝ) (w : ℝ) :
    IsNPCR2Feasible d p hp hpJ y w =
      ((∀ h : Fin H, ∑ j : κ, y h j = (p h : ℝ)) ∧
        (∀ h : Fin H, ∀ i : ι, ∀ j : κ,
          (1 / periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h) *
            cutRhs (d i) (y h) j - 1 ≤ w) ∧
        (∀ h : Fin H, ∀ hNext : h.1 + 1 < H, ∀ j : κ, y h j ≤ y ⟨h.1 + 1, hNext⟩ j) ∧
        (∀ h : Fin H, ∀ j : κ, IsBinary (y h j)) ∧ 0 ≤ w) := by rfl

@[simp, grind =]
theorem isNPCR2Feasible_iff (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ (Finset.univ : Finset κ).card) (y : Fin H → κ → ℝ) (w : ℝ) :
    IsNPCR2Feasible d p hp hpJ y w ↔
      (∀ h : Fin H, ∑ j : κ, y h j = (p h : ℝ)) ∧
        (∀ h : Fin H, ∀ i : ι, ∀ j : κ,
          (1 / periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h) *
            cutRhs (d i) (y h) j - 1 ≤ w) ∧
        (∀ h : Fin H, ∀ hNext : h.1 + 1 < H, ∀ j : κ, y h j ≤ y ⟨h.1 + 1, hNext⟩ j) ∧
        (∀ h : Fin H, ∀ j : κ, IsBinary (y h j)) ∧ 0 ≤ w := by rfl

/-- Optimality predicate for formulation `(nPCR2)`, minimizing `w` over all feasible `(y, w)`. -/
def IsNPCR2Optimal (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ (Finset.univ : Finset κ).card) (y : Fin H → κ → ℝ) (w : ℝ) : Prop :=
  IsNPCR2Feasible d p hp hpJ y w ∧ ∀ y' w', IsNPCR2Feasible d p hp hpJ y' w' → w ≤ w'

theorem isNPCR2Optimal_def (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ (Finset.univ : Finset κ).card) (y : Fin H → κ → ℝ) (w : ℝ) :
    IsNPCR2Optimal d p hp hpJ y w = (IsNPCR2Feasible d p hp hpJ y w ∧
      ∀ y' w', IsNPCR2Feasible d p hp hpJ y' w' → w ≤ w') := by rfl

end FormulationNPCR2

/-- Algebraic reformulation of `(z - d*) / d* ≤ w` into `(1 / d*) * z ≤ w + 1` for `0 < d*`. -/
theorem relRegret_constraint_iff_inv_mul_le {z dStar w : ℝ} (hdStar : 0 < dStar) :
    (z - dStar) / dStar ≤ w ↔ (1 / dStar) * z ≤ w + 1 := by
  have hEq : (z - dStar) / dStar = (1 / dStar) * z - 1 := by
    rw [sub_div, div_self hdStar.ne', one_div_mul_eq_div]
  rw [hEq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

section NPCR2AndLiftedCuts

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] {d : ι → κ → ℝ} {H : ℕ}
  {p : Fin H → ℕ} {hp : ∀ h, 0 < p h} {hpJ : ∀ h, p h ≤ (Finset.univ : Finset κ).card}

/-- Exact Fourier–Motzkin projection equivalence between `(nPCR2)` and `(nPCR1)` under
`0 < d^{h*}`: `(y, w)` is feasible in `(nPCR2)` iff `∃ z, IsNPCR1Feasible d p hp hpJ y z w`. -/
theorem isNPCR2Feasible_iff_exists_z_isNPCR1Feasible
    (hdStar : ∀ h, 0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
    (y : Fin H → κ → ℝ) (w : ℝ) :
    IsNPCR2Feasible d p hp hpJ y w ↔ ∃ z : Fin H → ℝ, IsNPCR1Feasible d p hp hpJ y z w := by
  let dStar := periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ
  constructor
  · intro h2
    rcases (isNPCR2Feasible_iff d p hp hpJ y w).mp h2 with ⟨hCard, hPush, hNest, hyBin, hw0⟩
    let z : Fin H → ℝ := fun h ↦ (w + 1) * dStar h
    refine ⟨z, (isNPCR1Feasible_iff d p hp hpJ y z w).mpr ⟨hCard, ?_, ?_, hNest, hyBin, ?_, hw0⟩⟩
    · intro h i j
      have hPos : 0 < dStar h := hdStar h
      have hMul := mul_le_mul_of_nonneg_right (show (1 / dStar h) * cutRhs (d i) (y h) j ≤ w + 1
        by linarith [hPush h i j]) hPos.le
      have hCancel : (1 / dStar h) * cutRhs (d i) (y h) j * dStar h = cutRhs (d i) (y h) j := by
        field_simp [hPos.ne']
      rwa [hCancel] at hMul
    · intro h
      have hPos : 0 < dStar h := hdStar h
      rw [relRegret_constraint_iff_inv_mul_le hPos]
      have hCancel : (1 / dStar h) * z h = w + 1 := by
        dsimp [z]
        field_simp [hPos.ne']
      exact hCancel.le
    · exact fun h ↦ mul_nonneg (by linarith) (hdStar h).le
  · rintro ⟨z, hz⟩
    rcases (isNPCR1Feasible_iff d p hp hpJ y z w).mp hz with
      ⟨hCard, hCut, hReg, hNest, hyBin, _, hw0⟩
    refine (isNPCR2Feasible_iff d p hp hpJ y w).mpr ⟨hCard, fun h i j ↦ ?_, hNest, hyBin, hw0⟩
    linarith [(relRegret_constraint_iff_inv_mul_le (hdStar h)).mp (hReg h),
      mul_le_mul_of_nonneg_left (hCut h i j) (one_div_nonneg.mpr (hdStar h).le)]

/-- Every feasible `(y, w)` of `(nPCR2)` induces a nested $p$-center feasible facility family. -/
theorem IsNPCR2Feasible.extract_nested {y : Fin H → κ → ℝ} {w : ℝ}
    (hFeas : IsNPCR2Feasible d p hp hpJ y w) :
    IsNestedPCenterFeasible Finset.univ p (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1)) := by
  rcases (isNPCR2Feasible_iff d p hp hpJ y w).mp hFeas with ⟨hCard, _, hNest, hyBin, _⟩
  rw [isNestedPCenterFeasible_iff]
  refine ⟨fun h ↦ (isPCenterFeasible_iff _ _ _).mpr
    ⟨Finset.subset_univ _, card_filter_eq_of_binary_sum_eq (hyBin h) (hCard h)⟩, ?_⟩
  exact fun h hNext ↦ filter_eq_one_subset_of_le (hyBin ⟨h.1 + 1, hNext⟩) (hNest h hNext)

/-- When `0 < H` and `0 < d^{h*}`, every feasible `(y, w)` of `(nPCR2)` has `maxRelRegret ≤ w`. -/
theorem IsNPCR2Feasible.maxRelRegret_le (hH : 0 < H)
    (hdStar : ∀ h, 0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
    {y : Fin H → κ → ℝ} {w : ℝ} (hFeas : IsNPCR2Feasible d p hp hpJ y w) :
    maxRelRegret d Finset.univ Finset.univ_nonempty Finset.univ hH p hp hpJ
      (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1))
      (fun h ↦ (hFeas.extract_nested.periodFeasible h).nonempty (hp h)) ≤ w := by
  obtain ⟨z, hz⟩ := (isNPCR2Feasible_iff_exists_z_isNPCR1Feasible hdStar y w).mp hFeas
  exact hz.maxRelRegret_le hH hdStar

/-- Under `0 < H`, `Monotone p`, and `0 < d^{h*}`, every feasible `(y, w)` of `(nPCR2)` satisfies
`npCPROptVal ≤ w`. -/
theorem IsNPCR2Feasible.npCPROptVal_le (hH : 0 < H) (hMono : Monotone p)
    (hdStar : ∀ h, 0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
    {y : Fin H → κ → ℝ} {w : ℝ} (hFeas : IsNPCR2Feasible d p hp hpJ y w) :
    npCPROptVal d Finset.univ Finset.univ_nonempty Finset.univ hH p hMono hp hpJ ≤ w :=
  le_trans
    (Papers.arxiv_2409_11346.npCPROptVal_le d Finset.univ_nonempty hH hMono hp hpJ
      hFeas.extract_nested)
    (hFeas.maxRelRegret_le hH hdStar)

/-- Exact formulation validity of `(nPCR2)` for n-$p$CPR. -/
theorem npcr2_valid_formulation (hH : 0 < H)
    (hdStar : ∀ h, 0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
    (S : Fin H → Finset κ) (w : ℝ) :
    (∃ hS : IsNestedPCenterFeasible Finset.univ p S,
      maxRelRegret d Finset.univ Finset.univ_nonempty Finset.univ hH p hp hpJ S
        (fun h ↦ (hS.periodFeasible h).nonempty (hp h)) ≤ w) ↔
      ∃ y : Fin H → κ → ℝ, IsNPCR2Feasible d p hp hpJ y w ∧
        ∀ h : Fin H, Finset.univ.filter (fun j ↦ y h j = 1) = S h := by
  rw [npcr1_valid_formulation hH hdStar S w]
  exact exists_congr fun y ↦ by
    rw [isNPCR2Feasible_iff_exists_z_isNPCR1Feasible hdStar y w, exists_and_right]

/-- Exact optimality characterization for `(nPCR2)` via `npCPROptVal` and `IsNPCPROptimal`. -/
theorem isNPCR2Optimal_iff (hH : 0 < H) (hMono : Monotone p)
    (hdStar : ∀ h, 0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
    (y : Fin H → κ → ℝ) (w : ℝ) :
    IsNPCR2Optimal d p hp hpJ y w ↔ IsNPCR2Feasible d p hp hpJ y w ∧
      w = npCPROptVal d Finset.univ Finset.univ_nonempty Finset.univ hH p hMono hp hpJ ∧
      IsNPCPROptimal d Finset.univ Finset.univ_nonempty Finset.univ hH p hp hpJ
        (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1)) := by
  rw [isNPCR2Optimal_def]
  constructor
  · rintro ⟨hFeas, hMin⟩
    obtain ⟨z, hz⟩ := (isNPCR2Feasible_iff_exists_z_isNPCR1Feasible hdStar y w).mp hFeas
    have hOpt1 : IsNPCR1Optimal d p hp hpJ y z w := (isNPCR1Optimal_def _ _ _ _ _ _ _).mpr
      ⟨hz, fun y' z' w' hz' ↦
        hMin y' w' ((isNPCR2Feasible_iff_exists_z_isNPCR1Feasible hdStar y' w').mpr ⟨z', hz'⟩)⟩
    obtain ⟨_, hwEq, hNPCPROpt⟩ := (isNPCR1Optimal_iff hH hMono hdStar y z w).mp hOpt1
    exact ⟨hFeas, hwEq, hNPCPROpt⟩
  · rintro ⟨hFeas, hwEq, _⟩
    exact ⟨hFeas, fun _ _ hFeas' ↦ hwEq ▸ hFeas'.npCPROptVal_le hH hMono hdStar⟩

/-- Existence of an optimal solution to `(nPCR2)` achieving `npCPROptVal`. -/
theorem exists_isNPCR2Optimal (hH : 0 < H) (hMono : Monotone p)
    (hdStar : ∀ h,
      0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h) :
    ∃ y : Fin H → κ → ℝ, IsNPCR2Optimal d p hp hpJ y
      (npCPROptVal d Finset.univ Finset.univ_nonempty Finset.univ hH p hMono hp hpJ) := by
  obtain ⟨y, z, hOpt1⟩ := exists_isNPCR1Optimal (d := d) hH hMono hdStar
  obtain ⟨hFeas1, hwEq, hNPCPROpt⟩ := (isNPCR1Optimal_iff hH hMono hdStar y z _).mp hOpt1
  exact ⟨y, (isNPCR2Optimal_iff hH hMono hdStar y _).mpr
    ⟨(isNPCR2Feasible_iff_exists_z_isNPCR1Feasible hdStar y _).mpr ⟨z, hFeas1⟩, hwEq, hNPCPROpt⟩⟩

/-! ### Lifted relative-regret optimality cuts and scaled critical-facility separation -/

private theorem npcr2_cut_of_threshold_le
    (hdStar : ∀ h, 0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
    {y : Fin H → κ → ℝ} {w : ℝ} (hFeas : IsNPCR2Feasible d p hp hpJ y w) (h : Fin H) {α : ℝ}
    (hα :
      α ≤ (w + 1) * periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
    (i : ι) (j : κ) :
    (1 / periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h) *
        (max α (d i j) - ∑ j' ∈ @Finset.univ κ _ |>.filter (fun j' ↦ d i j' < d i j),
          (max α (d i j) - max α (d i j')) * y h j') - 1 ≤ w := by
  rcases (isNPCR2Feasible_iff d p hp hpJ y w).mp hFeas with ⟨_, hPush, _, hyBin, _⟩
  let dStar := periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h
  have hPos : 0 < dStar := hdStar h
  have hSn := (hFeas.extract_nested.periodFeasible h).nonempty (hp h)
  have hUnscaled : ∀ i' : ι, ∀ j' : κ, cutRhs (d i') (y h) j' ≤ (w + 1) * dStar := fun i' j' ↦ by
    have hMul := mul_le_mul_of_nonneg_right (show (1 / dStar) * cutRhs (d i') (y h) j' ≤ w + 1
      by linarith [hPush h i' j']) hPos.le
    have hCancel : (1 / dStar) * cutRhs (d i') (y h) j' * dStar = cutRhs (d i') (y h) j' := by
      field_simp [hPos.ne']
    rwa [hCancel] at hMul
  have hRadLe := (forall_cutRhs_le_iff_maxServiceRadius_le (hyBin h) hSn).mp hUnscaled
  have hLiftLe : cutRhs (fun j' ↦ max α (d i j')) (y h) j ≤ (w + 1) * dStar :=
    (forall_lifted_cutRhs_le_iff (d := d) (lb := α) (hyBin h) hSn
      (z := (w + 1) * dStar)).mpr ⟨hα, hRadLe⟩ i j
  rw [cutRhs_max_left] at hLiftLe
  have hScaled := mul_le_mul_of_nonneg_left hLiftLe (one_div_nonneg.mpr hPos.le)
  have hCancelW : (1 / dStar) * ((w + 1) * dStar) = w + 1 := by
    field_simp [hPos.ne']
  rw [hCancelW] at hScaled
  linarith

/-- Strengthened relative-regret lifted cut for `(nPCR2)` with threshold `(LB + 1) * d^{h*}`. -/
theorem npcr2_strengthened_lifted_cut_of_lb (hH : 0 < H) (hMono : Monotone p)
    (hdStar : ∀ h, 0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
    {LB : ℝ}
    (hLB : LB ≤ npCPROptVal d Finset.univ Finset.univ_nonempty Finset.univ hH p hMono hp hpJ)
    {y : Fin H → κ → ℝ} {w : ℝ} (hFeas : IsNPCR2Feasible d p hp hpJ y w)
    (h : Fin H) (i : ι) (j : κ) :
    (1 / periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h) *
        (max ((LB + 1) *
            periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h) (d i j) -
          ∑ j' ∈ @Finset.univ κ _ |>.filter (fun j' ↦ d i j' < d i j),
            (max ((LB + 1) *
                periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
                (d i j) -
              max ((LB + 1) *
                periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
                (d i j')) * y h j') - 1 ≤ w :=
  have hLBLeW : LB ≤ w := le_trans hLB (hFeas.npCPROptVal_le hH hMono hdStar)
  npcr2_cut_of_threshold_le hdStar hFeas h
    (mul_le_mul_of_nonneg_right (by linarith) (hdStar h).le) i j

/-- Verbatim lower-bound lifted cut for `(nPCR2)` with threshold `LB * d^{h*}`. -/
theorem npcr2_lifted_cut_of_lb (hH : 0 < H) (hMono : Monotone p)
    (hdStar : ∀ h, 0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
    {LB : ℝ}
    (hLB : LB ≤ npCPROptVal d Finset.univ Finset.univ_nonempty Finset.univ hH p hMono hp hpJ)
    {y : Fin H → κ → ℝ} {w : ℝ} (hFeas : IsNPCR2Feasible d p hp hpJ y w)
    (h : Fin H) (i : ι) (j : κ) :
    (1 / periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h) *
        (max (LB * periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
            (d i j) -
          ∑ j' ∈ @Finset.univ κ _ |>.filter (fun j' ↦ d i j' < d i j),
            (max (LB * periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
              (d i j) -
            max (LB * periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
              (d i j')) * y h j') - 1 ≤ w :=
  have hLBLeW : LB ≤ w := le_trans hLB (hFeas.npCPROptVal_le hH hMono hdStar)
  npcr2_cut_of_threshold_le hdStar hFeas h
    (mul_le_mul_of_nonneg_right (by linarith) (hdStar h).le) i j

/-- Initial `d^{h*}`-lifted cut for `(nPCR2)` (multiplier `1` on `d^{h*}`, or `LB = 0` in the
strengthened cut): unconditionally valid for every feasible `(y, w)` whenever `0 < d^{h*}`. -/
theorem npcr2_initial_dStar_lifted_cut
    (hdStar : ∀ h, 0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
    {y : Fin H → κ → ℝ} {w : ℝ} (hFeas : IsNPCR2Feasible d p hp hpJ y w)
    (h : Fin H) (i : ι) (j : κ) :
    (1 / periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h) *
        (max (periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
            (d i j) -
          ∑ j' ∈ @Finset.univ κ _ |>.filter (fun j' ↦ d i j' < d i j),
            (max (periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
                (d i j) -
              max (periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
                (d i j')) * y h j') - 1 ≤ w := by
  have hw0 : 0 ≤ w := ((isNPCR2Feasible_iff d p hp hpJ y w).mp hFeas).2.2.2.2
  have h1 : (1 : ℝ) ≤ w + 1 := by linarith
  refine npcr2_cut_of_threshold_le hdStar hFeas h ?_ i j
  simpa [one_mul] using mul_le_mul_of_nonneg_right h1 (hdStar h).le

end NPCR2AndLiftedCuts

/-- Positive affine scaling `(1 / dStar) * · - 1` preserves maximizers of `cutRhs c y`. -/
theorem npcr2_scaled_cut_max_iff {κ : Type*} [Fintype κ] (c : κ → ℝ) (y : κ → ℝ)
    {dStar : ℝ} (hdStar : 0 < dStar) (jStar : κ) :
    (∀ j : κ, (1 / dStar) * cutRhs c y j - 1 ≤ (1 / dStar) * cutRhs c y jStar - 1) ↔
      ∀ j : κ, cutRhs c y j ≤ cutRhs c y jStar := by
  refine forall_congr' fun j ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hMul := mul_le_mul_of_nonneg_right
      (show (1 / dStar) * cutRhs c y j ≤ (1 / dStar) * cutRhs c y jStar by linarith) hdStar.le
    have hL : (1 / dStar) * cutRhs c y j * dStar = cutRhs c y j := by
      field_simp [hdStar.ne']
    have hR : (1 / dStar) * cutRhs c y jStar * dStar = cutRhs c y jStar := by
      field_simp [hdStar.ne']
    rwa [hL, hR] at hMul
  · linarith [mul_le_mul_of_nonneg_left h (one_div_nonneg.mpr hdStar.le)]

/-- Scaled critical-facility separation for `(nPCR2)`: a critical facility `jStar` with
`0 < y jStar` maximizes both `cutRhs c y` and `(1 / dStar) * cutRhs c y · - 1`, and decides
whether any `(nPCR2)` cut is violated at `w`. -/
theorem npcr2_scaled_critical_separation {κ : Type*} [Fintype κ] [Nonempty κ] (c : κ → ℝ)
    (y : κ → ℝ) (hy : ∀ j, 0 ≤ y j) (hSum : 1 ≤ ∑ j : κ, y j) {dStar : ℝ} (hdStar : 0 < dStar)
    (w : ℝ) :
    ∃ jStar : κ, 0 < y jStar ∧ (∀ j : κ, cutRhs c y j ≤ cutRhs c y jStar) ∧
      (∀ j : κ, (1 / dStar) * cutRhs c y j - 1 ≤ (1 / dStar) * cutRhs c y jStar - 1) ∧
      ((∃ j : κ, w < (1 / dStar) * cutRhs c y j - 1) ↔
        w < (1 / dStar) * cutRhs c y jStar - 1) := by
  obtain ⟨jStar, hjPos, hMax⟩ := exists_critical_facility c y hy hSum
  have hScaled := (npcr2_scaled_cut_max_iff c y hdStar jStar).mpr hMax
  exact ⟨jStar, hjPos, hMax, hScaled,
    ⟨fun ⟨j, hj⟩ ↦ lt_of_lt_of_le hj (hScaled j), fun h ↦ ⟨jStar, h⟩⟩⟩

/-! ### Enhanced separation via discrete step-size lower-bound rounding -/

private theorem exists_period_maxRelRegret_eq {ι κ : Type*} (d : ι → κ → ℝ)
    {I : Finset ι} (hI : I.Nonempty) {J : Finset κ} {H : ℕ} (hH : 0 < H)
    {p : Fin H → ℕ} (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card)
    {S : Fin H → Finset κ} (hS : ∀ h, (S h).Nonempty) :
    ∃ h : Fin H,
      maxRelRegret d I hI J hH p hp hpJ S hS = relRegret d I hI J p hp hpJ h (S h) (hS h) := by
  have hFin : (Finset.univ : Finset (Fin H)).Nonempty := ⟨⟨0, hH⟩, Finset.mem_univ _⟩
  let f : Fin H → ℝ := fun h ↦ relRegret d I hI J p hp hpJ h (S h) (hS h)
  have hSupEq : maxRelRegret d I hI J hH p hp hpJ S hS = Finset.univ.sup' hFin f :=
    le_antisymm ((maxRelRegret_le_iff hI hH hp hpJ hS).mpr fun h ↦ Finset.le_sup' f
      (Finset.mem_univ h))
      ((Finset.sup'_le_iff _ _).mpr fun h _ ↦ (maxRelRegret_le_iff hI hH hp hpJ hS).mp le_rfl h)
  obtain ⟨h, _, hEq⟩ := Finset.exists_mem_eq_sup' hFin f
  exact ⟨h, hSupEq.trans hEq⟩

/-- Step-size tightened lower bound `min_{h} ⌈LB * d^{h*}⌉ / d^{h*}` over `Fin H`. -/
noncomputable def stepSizeRoundedLb {H : ℕ} (hH : 0 < H) (dStar : Fin H → ℝ) (LB : ℝ) : ℝ :=
  Finset.univ.inf' (⟨⟨0, hH⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin H)).Nonempty)
    (fun h : Fin H ↦ (⌈LB * dStar h⌉ : ℝ) / dStar h)

theorem stepSizeRoundedLb_def {H : ℕ} (hH : 0 < H) (dStar : Fin H → ℝ) (LB : ℝ) :
    stepSizeRoundedLb hH dStar LB =
      Finset.univ.inf' (⟨⟨0, hH⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin H)).Nonempty)
        (fun h : Fin H ↦ (⌈LB * dStar h⌉ : ℝ) / dStar h) := by rfl

/-- Step-size rounding never decreases `LB`: `LB ≤ stepSizeRoundedLb` for `dStar > 0`. -/
theorem lb_le_stepSizeRoundedLb {H : ℕ} (hH : 0 < H) {dStar : Fin H → ℝ}
    (hdStar : ∀ h, 0 < dStar h) (LB : ℝ) :
    LB ≤ stepSizeRoundedLb hH dStar LB := by
  rw [stepSizeRoundedLb_def]
  exact (Finset.le_inf'_iff _ _).mpr fun h _ ↦
    (le_div_iff₀ (hdStar h)).mpr (Int.le_ceil (LB * dStar h))

section StepSizeGeneral

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] {d : ι → κ → ℝ} {H : ℕ}
  {p : Fin H → ℕ} {hp : ∀ h, 0 < p h} {hpJ : ∀ h, p h ≤ (Finset.univ : Finset κ).card}

/-- The optimal n-$p$CPR value always belongs to the finite candidate set of ratios
`{d i j / d^{h*} - 1 | h, i, j}` with `d^{h*} ≤ d i j` whenever all `d^{h*} > 0`. -/
theorem npCPROptVal_mem_relRegret_candidates (hH : 0 < H) (hMono : Monotone p)
    (hdStar : ∀ h,
      0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h) :
    ∃ (h : Fin H) (i : ι) (j : κ),
      periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h ≤ d i j ∧
      npCPROptVal d Finset.univ Finset.univ_nonempty Finset.univ hH p hMono hp hpJ =
      d i j / periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h - 1 := by
  obtain ⟨S, hS, hOptEq⟩ := exists_nested_maxRelRegret_eq d Finset.univ_nonempty hH hMono hp hpJ
  obtain ⟨h, hMaxEq⟩ := exists_period_maxRelRegret_eq d Finset.univ_nonempty hH hp hpJ
    (fun t ↦ (hS.periodFeasible t).nonempty (hp t))
  obtain ⟨i, _, j, _, hRadEq⟩ :=
    exists_mem_serviceRadius_eq d Finset.univ_nonempty ((hS.periodFeasible h).nonempty (hp h))
  refine ⟨h, i, j, ?_, ?_⟩
  · rw [periodPCenterOpt_def, ← hRadEq]
    exact pCenterOptVal_le_serviceRadius d Finset.univ_nonempty (hp h) (hpJ h)
      (hS.periodFeasible h)
  · rw [← hOptEq, hMaxEq, relRegret_def, absRegret_def, hRadEq, sub_div, div_self (hdStar h).ne']

/-- When all pairwise distances `d i j` are integers and `0 < d^{h*}`, every `d^{h*}` is a
positive integer, and `npCPROptVal = (m : ℝ) / d^{h*}` for some `h : Fin H` and `m : ℕ`. -/
theorem exists_nat_npCPROptVal_eq_div (hdInt : ∀ i : ι, ∀ j : κ, ∃ z : ℤ, d i j = (z : ℝ))
    (hH : 0 < H) (hMono : Monotone p)
    (hdStar : ∀ h,
      0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h) :
    (∀ h : Fin H, ∃ n : ℕ, 0 < n ∧
      periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h = (n : ℝ)) ∧
    (∃ (h : Fin H) (m : ℕ),
      npCPROptVal d Finset.univ Finset.univ_nonempty Finset.univ hH p hMono hp hpJ =
      (m : ℝ) / periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h) := by
  have hdStarNat : ∀ h : Fin H, ∃ n : ℕ, 0 < n ∧
      periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h = (n : ℝ) := by
    intro h
    obtain ⟨i, _, j, _, hEq⟩ := pCenterOptVal_mem_distImage d Finset.univ_nonempty (hp h) (hpJ h)
    obtain ⟨z, hz⟩ := hdInt i j
    have hzEq :
        periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h = (z : ℝ) := by
      rw [periodPCenterOpt_def, ← hEq, hz]
    have hzPos : 0 < z := by exact_mod_cast (hzEq ▸ hdStar h : (0 : ℝ) < (z : ℝ))
    rcases z with n | k
    · refine ⟨n, Nat.pos_of_ne_zero fun h0 ↦ ?_, by simpa using hzEq⟩
      subst h0
      simp at hzPos
    · omega
  refine ⟨hdStarNat, ?_⟩
  obtain ⟨h, i, j, hdStarLe, hOptEq⟩ := npCPROptVal_mem_relRegret_candidates hH hMono hdStar
  obtain ⟨nStar, _, hnStarEq⟩ := hdStarNat h
  obtain ⟨zd, hzd⟩ := hdInt i j
  have hDiffNonneg : 0 ≤ zd - (nStar : ℤ) := by
    have hR : (0 : ℝ) ≤ (zd : ℝ) - (nStar : ℝ) := by
      rw [← hzd, ← hnStarEq]
      exact sub_nonneg.mpr hdStarLe
    exact_mod_cast hR
  rcases hEqDiff : zd - (nStar : ℤ) with m | k
  · refine ⟨h, m, ?_⟩
    have hmEq : (m : ℝ) = d i j -
        periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h := by
      have hCast : ((zd - (nStar : ℤ) : ℤ) : ℝ) = ((m : ℤ) : ℝ) := by
        rw [hEqDiff]
        rfl
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ← hzd, ← hnStarEq] at hCast
      exact hCast.symm
    rw [hOptEq, hmEq, sub_div, div_self (hdStar h).ne']
  · rw [hEqDiff] at hDiffNonneg
    omega

/-- Step-size lower-bound tightening validity: under integer distances and `0 < d^{h*}`, rounding
any valid lower bound `LB ≤ npCPROptVal` up to `min_h ⌈LB * d^{h*}⌉ / d^{h*}` remains valid. -/
theorem stepSizeRoundedLb_le_npCPROptVal (hdInt : ∀ i : ι, ∀ j : κ, ∃ z : ℤ, d i j = (z : ℝ))
    (hH : 0 < H) (hMono : Monotone p)
    (hdStar : ∀ h, 0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
    {LB : ℝ}
    (hLB : LB ≤ npCPROptVal d Finset.univ Finset.univ_nonempty Finset.univ hH p hMono hp hpJ) :
    Finset.univ.inf' ⟨⟨0, hH⟩, Finset.mem_univ _⟩
      (fun h : Fin H ↦
        (⌈LB * periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h⌉ : ℝ) /
          periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h) ≤
      npCPROptVal d Finset.univ Finset.univ_nonempty Finset.univ hH p hMono hp hpJ := by
  obtain ⟨_, h, m, hOptEq⟩ := exists_nat_npCPROptVal_eq_div hdInt hH hMono hdStar
  let dStar := periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ
  refine le_trans
    (Finset.inf'_le (fun h' : Fin H ↦ (⌈LB * dStar h'⌉ : ℝ) / dStar h') (Finset.mem_univ h)) ?_
  rw [hOptEq]
  have hMulLe : LB * dStar h ≤ ((m : ℤ) : ℝ) := by
    rw [Int.cast_natCast]
    exact (le_div_iff₀ (hdStar h)).mp (hOptEq ▸ hLB)
  have hCeilLe : (⌈LB * dStar h⌉ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.ceil_le.mpr hMulLe
  exact div_le_div_of_nonneg_right hCeilLe (hdStar h).le

/-- Enhanced separation validity for `(nPCR2)`: under integer distances and `0 < d^{h*}`,
substituting `stepSizeRoundedLb` for `LB` in the lifted cut remains valid for `(nPCR2)`. -/
theorem npcr2_enhanced_lifted_cut_of_lb (hdInt : ∀ i : ι, ∀ j : κ, ∃ z : ℤ, d i j = (z : ℝ))
    (hH : 0 < H) (hMono : Monotone p)
    (hdStar : ∀ h, 0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
    {LB : ℝ}
    (hLB : LB ≤ npCPROptVal d Finset.univ Finset.univ_nonempty Finset.univ hH p hMono hp hpJ)
    {y : Fin H → κ → ℝ} {w : ℝ} (hFeas : IsNPCR2Feasible d p hp hpJ y w)
    (h : Fin H) (i : ι) (j : κ) :
    let dStar := periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ
    let LBRounded := stepSizeRoundedLb hH dStar LB
    (1 / dStar h) *
        (max (LBRounded * dStar h) (d i j) -
          ∑ j' ∈ @Finset.univ κ _ |>.filter (fun j' ↦ d i j' < d i j),
            (max (LBRounded * dStar h) (d i j) - max (LBRounded * dStar h) (d i j')) *
              y h j') - 1 ≤ w := by
  refine npcr2_lifted_cut_of_lb hH hMono hdStar ?_ hFeas h i j
  rw [stepSizeRoundedLb_def]
  exact stepSizeRoundedLb_le_npCPROptVal hdInt hH hMono hdStar hLB

/-- Strengthened enhanced separation validity for `(nPCR2)`: under integer distances and
`0 < d^{h*}`, substituting `(stepSizeRoundedLb + 1) * d^{h*}` as threshold in `(nPCR2)` remains
valid for every feasible `(y, w)`. -/
theorem npcr2_enhanced_strengthened_lifted_cut_of_lb
    (hdInt : ∀ i : ι, ∀ j : κ, ∃ z : ℤ, d i j = (z : ℝ)) (hH : 0 < H) (hMono : Monotone p)
    (hdStar : ∀ h, 0 < periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
    {LB : ℝ}
    (hLB : LB ≤ npCPROptVal d Finset.univ Finset.univ_nonempty Finset.univ hH p hMono hp hpJ)
    {y : Fin H → κ → ℝ} {w : ℝ} (hFeas : IsNPCR2Feasible d p hp hpJ y w)
    (h : Fin H) (i : ι) (j : κ) :
    let dStar := periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ
    let LBRounded := stepSizeRoundedLb hH dStar LB
    (1 / dStar h) *
        (max ((LBRounded + 1) * dStar h) (d i j) -
          ∑ j' ∈ @Finset.univ κ _ |>.filter (fun j' ↦ d i j' < d i j),
            (max ((LBRounded + 1) * dStar h) (d i j) -
              max ((LBRounded + 1) * dStar h) (d i j')) * y h j') - 1 ≤ w := by
  refine npcr2_strengthened_lifted_cut_of_lb hH hMono hdStar ?_ hFeas h i j
  rw [stepSizeRoundedLb_def]
  exact stepSizeRoundedLb_le_npCPROptVal hdInt hH hMono hdStar hLB

end StepSizeGeneral

/-! ### Three-period step-size rounding benchmark and genuine instance realization -/

/-- Three-period single-period optimal value vector `![25, 20, 10]` (`0.04`, `0.05`, `0.1`). -/
def dStarEx : Fin 3 → ℝ := ![25, 20, 10]

theorem dStarEx_def : dStarEx = ![25, 20, 10] := by rfl

@[simp, grind =] lemma dStarEx_zero : dStarEx 0 = 25 := by rfl
@[simp, grind =] lemma dStarEx_one : dStarEx 1 = 20 := by rfl
@[simp, grind =] lemma dStarEx_two : dStarEx 2 = 10 := by rfl

/-- Period step sizes `1 / dStarEx h` equal `4 / 100`, `5 / 100`, and `10 / 100`. -/
theorem dStarEx_step_sizes :
    1 / dStarEx 0 = 4 / 100 ∧ 1 / dStarEx 1 = 5 / 100 ∧ 1 / dStarEx 2 = 10 / 100 := by norm_num

/-- Step-size lower-bound rounding evaluation: for `dStarEx = ![25, 20, 10]` and LP-relaxation
lower bound `7 / 100` (`0.07`), the tightened lower bound equals `8 / 100` (`0.08`). -/
theorem stepSizeRoundedLb_dStarEx_eq :
    Finset.univ.inf' Finset.univ_nonempty
      (fun h : Fin 3 ↦ (⌈(7 / 100 : ℝ) * dStarEx h⌉ : ℝ) / dStarEx h) = 8 / 100 := by
  have hC0 : ⌈(7 / 100 : ℝ) * dStarEx 0⌉ = 2 := by
    rw [dStarEx_zero]
    exact Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hC1 : ⌈(7 / 100 : ℝ) * dStarEx 1⌉ = 2 := by
    rw [dStarEx_one]
    exact Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hC2 : ⌈(7 / 100 : ℝ) * dStarEx 2⌉ = 1 := by
    rw [dStarEx_two]
    exact Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).mpr fun h _ ↦ ?_)
  · have hLe0 := Finset.inf'_le
      (fun h : Fin 3 ↦ (⌈(7 / 100 : ℝ) * dStarEx h⌉ : ℝ) / dStarEx h) (Finset.mem_univ 0)
    rw [hC0, dStarEx_zero] at hLe0
    linarith
  · fin_cases h
    · dsimp only
      simp only [Fin.zero_eta]
      rw [hC0, dStarEx_zero]
      norm_num
    · dsimp only
      simp only [Fin.mk_one]
      rw [hC1, dStarEx_one]
      norm_num
    · dsimp only
      simp only [Fin.reduceFinMk]
      rw [hC2, dStarEx_two]
      norm_num

/-- Every integer multiple `(m : ℝ) / dStarEx h` (`h : Fin 3`, `m : ℤ`) that is at least
`7 / 100` (`0.07`) is at least `8 / 100` (`0.08`). -/
theorem stepSizeRoundedLb_dStarEx_step_multiple_lower_bound (h : Fin 3) (m : ℤ)
    (hm : (7 : ℝ) / 100 ≤ (m : ℝ) / dStarEx h) :
    (8 : ℝ) / 100 ≤ (m : ℝ) / dStarEx h := by
  have h12 : (1 : ℝ) < (m : ℝ) → (2 : ℝ) ≤ (m : ℝ) := fun hk ↦ by
    have : (1 : ℤ) < m := by exact_mod_cast hk
    exact_mod_cast (show (2 : ℤ) ≤ m by omega)
  have h01 : (0 : ℝ) < (m : ℝ) → (1 : ℝ) ≤ (m : ℝ) := fun hk ↦ by
    have : (0 : ℤ) < m := by exact_mod_cast hk
    exact_mod_cast (show (1 : ℤ) ≤ m by omega)
  fin_cases h
  · dsimp only at hm ⊢
    simp only [Fin.zero_eta, dStarEx_zero] at hm ⊢
    linarith [h12 (by linarith)]
  · dsimp only at hm ⊢
    simp only [Fin.mk_one, dStarEx_one] at hm ⊢
    linarith [h12 (by linarith)]
  · dsimp only at hm ⊢
    simp only [Fin.reduceFinMk, dStarEx_two] at hm ⊢
    linarith [h01 (by linarith)]

section Example1Instance

/-- Explicit `Fin 4 × Fin 4` nonnegative integer distance matrix realizing Example 1 on genuine
`periodPCenterOpt` / `npCPROptVal` carriers with budgets `![1, 2, 3]`: single-period optimal
$p$-center values are `![25, 20, 10] = dStarEx`, and optimal minimax relative regret is
`8 / 100` (`0.08`). -/
def ex1Dist : Fin 4 → Fin 4 → ℝ
  | 0, 0 => 0
  | 0, 1 => 27
  | 0, 2 => 27
  | 0, 3 => 25
  | 1, 0 => 20
  | 1, 1 => 0
  | 1, 2 => 27
  | 1, 3 => 25
  | 2, 0 => 27
  | 2, 1 => 27
  | 2, 2 => 0
  | 2, 3 => 25
  | 3, 0 => 27
  | 3, 1 => 27
  | 3, 2 => 10
  | 3, 3 => 25

/-- All entries of `ex1Dist` are nonnegative. -/
theorem ex1Dist_nonneg (i j : Fin 4) : 0 ≤ ex1Dist i j := by
  fin_cases i
  · fin_cases j
    · norm_num [ex1Dist]
    · norm_num [ex1Dist]
    · norm_num [ex1Dist]
    · norm_num [ex1Dist]
  · fin_cases j
    · norm_num [ex1Dist]
    · norm_num [ex1Dist]
    · norm_num [ex1Dist]
    · norm_num [ex1Dist]
  · fin_cases j
    · norm_num [ex1Dist]
    · norm_num [ex1Dist]
    · norm_num [ex1Dist]
    · norm_num [ex1Dist]
  · fin_cases j
    · norm_num [ex1Dist]
    · norm_num [ex1Dist]
    · norm_num [ex1Dist]
    · norm_num [ex1Dist]

/-- All entries of `ex1Dist` are integers. -/
theorem ex1Dist_int (i j : Fin 4) : ∃ z : ℤ, ex1Dist i j = (z : ℝ) := by
  fin_cases i
  · fin_cases j
    · exact ⟨0, by norm_num [ex1Dist]⟩
    · exact ⟨27, by norm_num [ex1Dist]⟩
    · exact ⟨27, by norm_num [ex1Dist]⟩
    · exact ⟨25, by norm_num [ex1Dist]⟩
  · fin_cases j
    · exact ⟨20, by norm_num [ex1Dist]⟩
    · exact ⟨0, by norm_num [ex1Dist]⟩
    · exact ⟨27, by norm_num [ex1Dist]⟩
    · exact ⟨25, by norm_num [ex1Dist]⟩
  · fin_cases j
    · exact ⟨27, by norm_num [ex1Dist]⟩
    · exact ⟨27, by norm_num [ex1Dist]⟩
    · exact ⟨0, by norm_num [ex1Dist]⟩
    · exact ⟨25, by norm_num [ex1Dist]⟩
  · fin_cases j
    · exact ⟨27, by norm_num [ex1Dist]⟩
    · exact ⟨27, by norm_num [ex1Dist]⟩
    · exact ⟨10, by norm_num [ex1Dist]⟩
    · exact ⟨25, by norm_num [ex1Dist]⟩

/-- Monotonicity of the three-period budgets `![1, 2, 3]`. -/
theorem ex1Budgets_mono : Monotone (![1, 2, 3] : Fin 3 → ℕ) := by
  intro a b hab
  fin_cases a
  · fin_cases b
    · exact le_rfl
    · decide
    · decide
  · fin_cases b
    · simp at hab
    · exact le_rfl
    · decide
  · fin_cases b
    · simp at hab
    · simp at hab
    · exact le_rfl

/-- Positivity of the three-period budgets `![1, 2, 3]`. -/
theorem ex1Budgets_pos (h : Fin 3) : 0 < (![1, 2, 3] : Fin 3 → ℕ) h := by
  fin_cases h
  · decide
  · decide
  · decide

/-- Facility-pool upper bound for budgets `![1, 2, 3]` on `Fin 4`. -/
theorem ex1Budgets_le_card (h : Fin 3) :
    (![1, 2, 3] : Fin 3 → ℕ) h ≤ (Finset.univ : Finset (Fin 4)).card := by
  fin_cases h
  · decide
  · decide
  · decide

private theorem ex1_singleton_rad (j : Fin 4) (hS : ({j} : Finset (Fin 4)).Nonempty) :
    serviceRadius ex1Dist Finset.univ Finset.univ_nonempty {j} hS =
      if j = 3 then 25 else 27 := by
  fin_cases j
  · apply le_antisymm
    · rw [serviceRadius_le_iff]
      intro i _
      refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      fin_cases i
      · norm_num [ex1Dist]
      · norm_num [ex1Dist]
      · norm_num [ex1Dist]
      · norm_num [ex1Dist]
    · have hLe := assignedDist_le_serviceRadius (d := ex1Dist) Finset.univ_nonempty hS
        (Finset.mem_univ 2)
      simpa [assignedDist_def, ex1Dist] using hLe
  · apply le_antisymm
    · rw [serviceRadius_le_iff]
      intro i _
      refine ⟨1, Finset.mem_singleton_self 1, ?_⟩
      fin_cases i
      · norm_num [ex1Dist]
      · norm_num [ex1Dist]
      · norm_num [ex1Dist]
      · norm_num [ex1Dist]
    · have hLe := assignedDist_le_serviceRadius (d := ex1Dist) Finset.univ_nonempty hS
        (Finset.mem_univ 0)
      simpa [assignedDist_def, ex1Dist] using hLe
  · apply le_antisymm
    · rw [serviceRadius_le_iff]
      intro i _
      refine ⟨2, Finset.mem_singleton_self 2, ?_⟩
      fin_cases i
      · norm_num [ex1Dist]
      · norm_num [ex1Dist]
      · norm_num [ex1Dist]
      · norm_num [ex1Dist]
    · have hLe := assignedDist_le_serviceRadius (d := ex1Dist) Finset.univ_nonempty hS
        (Finset.mem_univ 0)
      simpa [assignedDist_def, ex1Dist] using hLe
  · apply le_antisymm
    · rw [serviceRadius_le_iff]
      intro i _
      refine ⟨3, Finset.mem_singleton_self 3, ?_⟩
      fin_cases i
      · norm_num [ex1Dist]
      · norm_num [ex1Dist]
      · norm_num [ex1Dist]
      · norm_num [ex1Dist]
    · have hLe := assignedDist_le_serviceRadius (d := ex1Dist) Finset.univ_nonempty hS
        (Finset.mem_univ 0)
      simpa [assignedDist_def, ex1Dist] using hLe

private theorem ex1_rad_ge_20_of_notMem {S : Finset (Fin 4)} (hS : S.Nonempty) {i₀ : Fin 4}
    (hi₀ : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2) (hNot : i₀ ∉ S) :
    20 ≤ serviceRadius ex1Dist Finset.univ Finset.univ_nonempty S hS := by
  refine le_trans ?_ (assignedDist_le_serviceRadius Finset.univ_nonempty hS (Finset.mem_univ i₀))
  rw [le_assignedDist_iff]
  intro j hj
  have hNe : j ≠ i₀ := fun hEq ↦ hNot (hEq ▸ hj)
  rcases hi₀ with rfl | rfl | rfl
  · fin_cases j
    · exact absurd rfl hNe
    · norm_num [ex1Dist]
    · norm_num [ex1Dist]
    · norm_num [ex1Dist]
  · fin_cases j
    · norm_num [ex1Dist]
    · exact absurd rfl hNe
    · norm_num [ex1Dist]
    · norm_num [ex1Dist]
  · fin_cases j
    · norm_num [ex1Dist]
    · norm_num [ex1Dist]
    · exact absurd rfl hNe
    · norm_num [ex1Dist]

private theorem ex1_rad_02 (hS : ({0, 2} : Finset (Fin 4)).Nonempty) :
    serviceRadius ex1Dist Finset.univ Finset.univ_nonempty {0, 2} hS = 20 := by
  apply le_antisymm
  · rw [serviceRadius_le_iff]
    intro i _
    fin_cases i
    · exact ⟨0, by simp, by norm_num [ex1Dist]⟩
    · exact ⟨0, by simp, by norm_num [ex1Dist]⟩
    · exact ⟨2, by simp, by norm_num [ex1Dist]⟩
    · exact ⟨2, by simp, by norm_num [ex1Dist]⟩
  · exact ex1_rad_ge_20_of_notMem hS (i₀ := 1) (Or.inr (Or.inl rfl)) (by decide)

private theorem ex1_rad_012 (hS : ({0, 1, 2} : Finset (Fin 4)).Nonempty) :
    serviceRadius ex1Dist Finset.univ Finset.univ_nonempty {0, 1, 2} hS = 10 := by
  apply le_antisymm
  · rw [serviceRadius_le_iff]
    intro i _
    fin_cases i
    · exact ⟨0, by simp, by norm_num [ex1Dist]⟩
    · exact ⟨1, by simp, by norm_num [ex1Dist]⟩
    · exact ⟨2, by simp, by norm_num [ex1Dist]⟩
    · exact ⟨2, by simp, by norm_num [ex1Dist]⟩
  · refine le_trans ?_ (assignedDist_le_serviceRadius Finset.univ_nonempty hS (Finset.mem_univ 3))
    rw [le_assignedDist_iff]
    intro j _
    fin_cases j
    · norm_num [ex1Dist]
    · norm_num [ex1Dist]
    · norm_num [ex1Dist]
    · norm_num [ex1Dist]

/-- Single-period optimal $p$-center values on `ex1Dist` with `p = ![1, 2, 3]` equal `dStarEx`
(`![25, 20, 10]`). -/
theorem ex1_periodPCenterOpt_eq_dStarEx :
    periodPCenterOpt ex1Dist Finset.univ Finset.univ_nonempty Finset.univ ![1, 2, 3]
      ex1Budgets_pos ex1Budgets_le_card = dStarEx := by
  funext h
  rw [periodPCenterOpt_def]
  rcases h with ⟨_ | _ | _ | n, hn⟩
  · rw [show (⟨0, hn⟩ : Fin 3) = 0 from rfl, dStarEx_zero]
    apply le_antisymm
    · have hF3 : IsPCenterFeasible Finset.univ ((![1, 2, 3] : Fin 3 → ℕ) 0)
          ({3} : Finset (Fin 4)) := by
        simp [isPCenterFeasible_iff]
      have hLe := pCenterOptVal_le_serviceRadius ex1Dist Finset.univ_nonempty
        (ex1Budgets_pos 0) (ex1Budgets_le_card 0) hF3
      have hRad := ex1_singleton_rad 3 (hF3.nonempty (ex1Budgets_pos 0))
      simp only [↓reduceIte] at hRad
      linarith
    · rw [le_pCenterOptVal_iff]
      intro S hS
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hS.card_eq
      rw [serviceRadius_congr_set Finset.univ_nonempty Finset.univ_nonempty _
        (Finset.singleton_nonempty j) hj, ex1_singleton_rad]
      split_ifs
      · norm_num
      · norm_num
  · rw [show (⟨1, hn⟩ : Fin 3) = 1 from rfl, dStarEx_one]
    apply le_antisymm
    · have hF02 : IsPCenterFeasible Finset.univ ((![1, 2, 3] : Fin 3 → ℕ) 1)
          ({0, 2} : Finset (Fin 4)) := by
        simp [isPCenterFeasible_iff]
      have hLe := pCenterOptVal_le_serviceRadius ex1Dist Finset.univ_nonempty
        (ex1Budgets_pos 1) (ex1Budgets_le_card 1) hF02
      linarith [ex1_rad_02 (hF02.nonempty (ex1Budgets_pos 1))]
    · rw [le_pCenterOptVal_iff]
      intro S hS
      by_cases h0 : (0 : Fin 4) ∈ S
      · by_cases h2 : (2 : Fin 4) ∈ S
        · have hSub : ({0, 2} : Finset (Fin 4)) ⊆ S := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact h0
            · exact h2
          have hCardEq : S.card = 2 := hS.card_eq
          have hCardLe2 : S.card ≤ ({0, 2} : Finset (Fin 4)).card := by
            rw [hCardEq]
            decide
          have hSEq : S = {0, 2} :=
            (Finset.eq_of_subset_of_card_le hSub hCardLe2).symm
          have h1Not : (1 : Fin 4) ∉ S := by
            rw [hSEq]
            decide
          exact ex1_rad_ge_20_of_notMem (hS.nonempty (ex1Budgets_pos 1))
            (Or.inr (Or.inl rfl)) h1Not
        · exact ex1_rad_ge_20_of_notMem (hS.nonempty (ex1Budgets_pos 1))
            (Or.inr (Or.inr rfl)) h2
      · exact ex1_rad_ge_20_of_notMem (hS.nonempty (ex1Budgets_pos 1)) (Or.inl rfl) h0
  · rw [show (⟨2, hn⟩ : Fin 3) = 2 from rfl, dStarEx_two]
    apply le_antisymm
    · have hF012 : IsPCenterFeasible Finset.univ ((![1, 2, 3] : Fin 3 → ℕ) 2)
          ({0, 1, 2} : Finset (Fin 4)) := by
        simp [isPCenterFeasible_iff]
      have hLe := pCenterOptVal_le_serviceRadius ex1Dist Finset.univ_nonempty
        (ex1Budgets_pos 2) (ex1Budgets_le_card 2) hF012
      linarith [ex1_rad_012 (hF012.nonempty (ex1Budgets_pos 2))]
    · rw [le_pCenterOptVal_iff]
      intro S hS
      refine le_trans ?_ (assignedDist_le_serviceRadius Finset.univ_nonempty
        (hS.nonempty (ex1Budgets_pos 2)) (Finset.mem_univ 3))
      rw [le_assignedDist_iff]
      intro j _
      fin_cases j
      · norm_num [ex1Dist]
      · norm_num [ex1Dist]
      · norm_num [ex1Dist]
      · norm_num [ex1Dist]
  · omega

private theorem ex1_dStar_pos (h : Fin 3) :
    0 < periodPCenterOpt ex1Dist Finset.univ Finset.univ_nonempty Finset.univ ![1, 2, 3]
      ex1Budgets_pos ex1Budgets_le_card h := by
  rw [congrFun ex1_periodPCenterOpt_eq_dStarEx h]
  fin_cases h
  · norm_num
  · norm_num
  · norm_num

private theorem ex1_optChain_feasible :
    IsNestedPCenterFeasible Finset.univ ![1, 2, 3]
      ![({0} : Finset (Fin 4)), {0, 2}, {0, 1, 2}] := by
  rw [isNestedPCenterFeasible_iff]
  refine ⟨fun h ↦ ?_, fun h hNext ↦ ?_⟩
  · fin_cases h
    · simp [isPCenterFeasible_iff]
    · simp [isPCenterFeasible_iff]
    · simp [isPCenterFeasible_iff]
  · fin_cases h
    · simp
    · simp
    · simp at hNext

private theorem ex1_optChain_maxRelRegret :
    maxRelRegret ex1Dist Finset.univ Finset.univ_nonempty Finset.univ (Nat.succ_pos 2) ![1, 2, 3]
      ex1Budgets_pos ex1Budgets_le_card ![({0} : Finset (Fin 4)), {0, 2}, {0, 1, 2}]
      (fun h ↦ (ex1_optChain_feasible.periodFeasible h).nonempty (ex1Budgets_pos h)) =
      8 / 100 := by
  let SStar : Fin 3 → Finset (Fin 4) := ![{0}, {0, 2}, {0, 1, 2}]
  have hNe (h : Fin 3) : (SStar h).Nonempty :=
    (ex1_optChain_feasible.periodFeasible h).nonempty (ex1Budgets_pos h)
  have hRel0 : relRegret ex1Dist Finset.univ Finset.univ_nonempty Finset.univ ![1, 2, 3]
      ex1Budgets_pos ex1Budgets_le_card 0 (SStar 0) (hNe 0) = 8 / 100 := by
    rw [relRegret_def, absRegret_def, congrFun ex1_periodPCenterOpt_eq_dStarEx 0, dStarEx_zero,
      serviceRadius_congr_set Finset.univ_nonempty Finset.univ_nonempty (hNe 0)
        (Finset.singleton_nonempty 0) rfl, ex1_singleton_rad]
    norm_num
  apply le_antisymm
  · rw [maxRelRegret_le_iff]
    intro h
    rcases h with ⟨_ | _ | _ | n, hn⟩
    · exact hRel0.le
    · change relRegret ex1Dist Finset.univ Finset.univ_nonempty Finset.univ ![1, 2, 3]
          ex1Budgets_pos ex1Budgets_le_card 1 (SStar 1) (hNe 1) ≤ 8 / 100
      rw [relRegret_def, absRegret_def, congrFun ex1_periodPCenterOpt_eq_dStarEx 1, dStarEx_one,
        serviceRadius_congr_set Finset.univ_nonempty Finset.univ_nonempty (hNe 1)
          (Finset.insert_nonempty 0 {2}) rfl, ex1_rad_02]
      norm_num
    · change relRegret ex1Dist Finset.univ Finset.univ_nonempty Finset.univ ![1, 2, 3]
          ex1Budgets_pos ex1Budgets_le_card 2 (SStar 2) (hNe 2) ≤ 8 / 100
      rw [relRegret_def, absRegret_def, congrFun ex1_periodPCenterOpt_eq_dStarEx 2, dStarEx_two,
        serviceRadius_congr_set Finset.univ_nonempty Finset.univ_nonempty (hNe 2)
          (Finset.insert_nonempty 0 {1, 2}) rfl, ex1_rad_012]
      norm_num
    · omega
  · rw [← hRel0]
    exact (maxRelRegret_le_iff Finset.univ_nonempty (Nat.succ_pos 2) ex1Budgets_pos
      ex1Budgets_le_card hNe).mp le_rfl 0

/-- Exact optimal minimax relative regret `8 / 100` (`0.08`) on `ex1Dist` with `p = ![1, 2, 3]`. -/
theorem ex1_npCPROptVal_eq :
    npCPROptVal ex1Dist Finset.univ Finset.univ_nonempty Finset.univ (Nat.succ_pos 2) ![1, 2, 3]
      ex1Budgets_mono ex1Budgets_pos ex1Budgets_le_card = 8 / 100 := by
  apply le_antisymm
  · exact le_trans (npCPROptVal_le ex1Dist Finset.univ_nonempty (Nat.succ_pos 2) ex1Budgets_mono
      ex1Budgets_pos ex1Budgets_le_card ex1_optChain_feasible) ex1_optChain_maxRelRegret.le
  · rw [le_npCPROptVal_iff]
    intro S hS
    obtain ⟨j₀, hj₀Eq⟩ := Finset.card_eq_one.mp (hS.periodFeasible 0).card_eq
    by_cases hj3 : j₀ = 3
    · subst hj3
      have h3Mem2 : (3 : Fin 4) ∈ S 2 :=
        hS.monotone (by decide : (0 : Fin 3) ≤ 2) (hj₀Eq ▸ Finset.mem_singleton_self 3)
      have hNotAll012 : ¬ ((0 : Fin 4) ∈ S 2 ∧ (1 : Fin 4) ∈ S 2 ∧ (2 : Fin 4) ∈ S 2) := by
        rintro ⟨h0, h1, h2⟩
        have hUnivSub : (Finset.univ : Finset (Fin 4)) ⊆ S 2 := by
          intro x _
          fin_cases x
          · exact h0
          · exact h1
          · exact h2
          · exact h3Mem2
        have hCardGe := Finset.card_le_card hUnivSub
        have hCardEq : (S 2).card = 3 := (hS.periodFeasible 2).card_eq
        rw [hCardEq] at hCardGe
        simp at hCardGe
      have hRad2Ge : 20 ≤ serviceRadius ex1Dist Finset.univ Finset.univ_nonempty (S 2)
          ((hS.periodFeasible 2).nonempty (ex1Budgets_pos 2)) := by
        by_cases h0 : (0 : Fin 4) ∈ S 2
        · by_cases h1 : (1 : Fin 4) ∈ S 2
          · have h2Not : (2 : Fin 4) ∉ S 2 := fun h2 ↦ hNotAll012 ⟨h0, h1, h2⟩
            exact ex1_rad_ge_20_of_notMem _ (Or.inr (Or.inr rfl)) h2Not
          · exact ex1_rad_ge_20_of_notMem _ (Or.inr (Or.inl rfl)) h1
        · exact ex1_rad_ge_20_of_notMem _ (Or.inl rfl) h0
      have hRel2Ge : (8 : ℝ) / 100 ≤ relRegret ex1Dist Finset.univ Finset.univ_nonempty
          Finset.univ ![1, 2, 3] ex1Budgets_pos ex1Budgets_le_card 2 (S 2)
          ((hS.periodFeasible 2).nonempty (ex1Budgets_pos 2)) := by
        rw [relRegret_def, absRegret_def, congrFun ex1_periodPCenterOpt_eq_dStarEx 2, dStarEx_two]
        linarith
      exact le_trans hRel2Ge ((maxRelRegret_le_iff Finset.univ_nonempty (Nat.succ_pos 2)
        ex1Budgets_pos ex1Budgets_le_card
        (fun h ↦ (hS.periodFeasible h).nonempty (ex1Budgets_pos h))).mp le_rfl 2)
    · have hRad0 : serviceRadius ex1Dist Finset.univ Finset.univ_nonempty (S 0)
          ((hS.periodFeasible 0).nonempty (ex1Budgets_pos 0)) = 27 := by
        rw [serviceRadius_congr_set Finset.univ_nonempty Finset.univ_nonempty _
          (Finset.singleton_nonempty j₀) hj₀Eq, ex1_singleton_rad]
        simp [hj3]
      have hRel0Eq : relRegret ex1Dist Finset.univ Finset.univ_nonempty Finset.univ ![1, 2, 3]
          ex1Budgets_pos ex1Budgets_le_card 0 (S 0)
          ((hS.periodFeasible 0).nonempty (ex1Budgets_pos 0)) = 8 / 100 := by
        rw [relRegret_def, absRegret_def, congrFun ex1_periodPCenterOpt_eq_dStarEx 0,
          dStarEx_zero, hRad0]
        norm_num
      rw [← hRel0Eq]
      exact (maxRelRegret_le_iff Finset.univ_nonempty (Nat.succ_pos 2) ex1Budgets_pos
        ex1Budgets_le_card
        (fun h ↦ (hS.periodFeasible h).nonempty (ex1Budgets_pos h))).mp le_rfl 0

/-- Joint multi-period (`H = 3`, `p = ![1, 2, 3]`) non-vacuity and optimality witness on `ex1Dist`:
simultaneously witnesses `IsNPCPROptimal`, `IsRevNPCPROptimal`, `IsNPCR1Optimal`, `IsNPCR2Optimal`,
and exact tightness of step-size rounding from LP bound `7 / 100` to optimal value `8 / 100`. -/
theorem ex1_joint_npcr_optimal_witness :
    ∃ (y : Fin 3 → Fin 4 → ℝ) (z : Fin 3 → ℝ)
      (hq : ∀ h : Fin 3, 0 < (![3, 2, 1] : Fin 3 → ℕ) h)
      (hqJ : ∀ h : Fin 3, (![3, 2, 1] : Fin 3 → ℕ) h ≤ (Finset.univ : Finset (Fin 4)).card),
      IsNPCPROptimal ex1Dist Finset.univ Finset.univ_nonempty Finset.univ (Nat.succ_pos 2)
        ![1, 2, 3] ex1Budgets_pos ex1Budgets_le_card ![({0} : Finset (Fin 4)), {0, 2}, {0, 1, 2}] ∧
      IsRevNPCPROptimal ex1Dist Finset.univ Finset.univ_nonempty Finset.univ (Nat.succ_pos 2)
        ![3, 2, 1] hq hqJ ![({0, 1, 2} : Finset (Fin 4)), {0, 2}, {0}] ∧
      IsNPCR1Optimal ex1Dist ![1, 2, 3] ex1Budgets_pos ex1Budgets_le_card y z (8 / 100) ∧
      IsNPCR2Optimal ex1Dist ![1, 2, 3] ex1Budgets_pos ex1Budgets_le_card y (8 / 100) ∧
      stepSizeRoundedLb (Nat.succ_pos 2)
        (periodPCenterOpt ex1Dist Finset.univ Finset.univ_nonempty Finset.univ ![1, 2, 3]
          ex1Budgets_pos ex1Budgets_le_card) (7 / 100) = 8 / 100 := by
  let SStar : Fin 3 → Finset (Fin 4) := ![{0}, {0, 2}, {0, 1, 2}]
  have hOptS : IsNPCPROptimal ex1Dist Finset.univ Finset.univ_nonempty Finset.univ (Nat.succ_pos 2)
      ![1, 2, 3] ex1Budgets_pos ex1Budgets_le_card SStar :=
    (isNPCPROptimal_iff_eq_npCPROptVal ex1Dist Finset.univ_nonempty (Nat.succ_pos 2) ex1Budgets_mono
      ex1Budgets_pos ex1Budgets_le_card SStar).mpr
      ⟨ex1_optChain_feasible, ex1_optChain_maxRelRegret.trans ex1_npCPROptVal_eq.symm⟩
  have hRevOpt :=
    (isRevNPCPROptimal_comp_rev_iff ex1Dist Finset.univ Finset.univ_nonempty Finset.univ
      (Nat.succ_pos 2) ![1, 2, 3] ex1Budgets_pos ex1Budgets_le_card SStar).mpr hOptS
  have hpRev : ((![1, 2, 3] : Fin 3 → ℕ) ∘ Fin.rev) = ![3, 2, 1] := by
    funext h
    fin_cases h
    · rfl
    · rfl
    · rfl
  have hSRev : (SStar ∘ Fin.rev) = ![({0, 1, 2} : Finset (Fin 4)), {0, 2}, {0}] := by
    funext h
    fin_cases h
    · rfl
    · rfl
    · rfl
  have hq : ∀ h : Fin 3, 0 < (![3, 2, 1] : Fin 3 → ℕ) h :=
    hpRev ▸ fun h ↦ ex1Budgets_pos h.rev
  have hqJ : ∀ h : Fin 3, (![3, 2, 1] : Fin 3 → ℕ) h ≤ (Finset.univ : Finset (Fin 4)).card :=
    hpRev ▸ fun h ↦ ex1Budgets_le_card h.rev
  obtain ⟨y, z, hOpt1⟩ :=
    exists_isNPCR1Optimal (d := ex1Dist) (Nat.succ_pos 2) ex1Budgets_mono ex1_dStar_pos
  obtain ⟨hFeas1, hwEq, hNPCPROptY⟩ :=
    (isNPCR1Optimal_iff (Nat.succ_pos 2) ex1Budgets_mono ex1_dStar_pos y z _).mp hOpt1
  have hOpt2 :
      IsNPCR2Optimal ex1Dist ![1, 2, 3] ex1Budgets_pos ex1Budgets_le_card y (8 / 100) := by
    rw [isNPCR2Optimal_iff (Nat.succ_pos 2) ex1Budgets_mono ex1_dStar_pos]
    exact ⟨(isNPCR2Feasible_iff_exists_z_isNPCR1Feasible ex1_dStar_pos y (8 / 100)).mpr
      ⟨z, ex1_npCPROptVal_eq ▸ hFeas1⟩, ex1_npCPROptVal_eq.symm, hNPCPROptY⟩
  have hStepEq : stepSizeRoundedLb (Nat.succ_pos 2)
      (periodPCenterOpt ex1Dist Finset.univ Finset.univ_nonempty Finset.univ ![1, 2, 3]
        ex1Budgets_pos ex1Budgets_le_card) (7 / 100) = 8 / 100 := by
    rw [ex1_periodPCenterOpt_eq_dStarEx, stepSizeRoundedLb_def]
    exact stepSizeRoundedLb_dStarEx_eq
  exact ⟨y, z, hq, hqJ, hOptS,
    (isRevNPCPROptimal_congr _ hq _ hqJ hpRev hSRev).mp hRevOpt,
    ex1_npCPROptVal_eq ▸ hOpt1, hOpt2, hStepEq⟩

end Example1Instance

end Papers.arxiv_2409_11346
