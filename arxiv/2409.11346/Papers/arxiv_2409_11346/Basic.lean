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

public import PaperLib.Optimization.Combinatorial.DiscreteCenter.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nested $p$-Center Problem Definitions, Regret Objectives, and Single-Period Reductions

Section 1 foundations of `arXiv:2409.11346v1` (*Mixed-integer linear programming approaches for
nested $p$-center problems with absolute and relative regret objectives* by Christof Brandstetter
and Markus Sinnl), formalized on canonical `Optimization.DiscreteCenter` carriers under standard
Lean axioms:

- **Nested feasible solutions (`IsNestedPCenterFeasible`)**: multi-period facility families
  `S : Fin H → Finset κ` with `S h ⊆ J`, `(S h).card = p h`, and nesting `S h ⊆ S (h + 1)`,
  equivalence with `Monotone S`, inductive extension of any initial `p 0`-subset, finite feasible
  family `nestedPCenterFeasibleFinset`, and periodwise service-radius antitonicity.
- **Non-increasing (reverse-nested) equivalence (`IsRevNestedPCenterFeasible`)**: time-reversal
  bijection `S ↦ S ∘ Fin.rev` preserving feasibility, sum of absolute regrets, maximum relative
  regret, and optimality.
- **Absolute and relative regret objectives (`absRegret`, `relRegret`, `IsNPCPAOptimal`,
  `IsNPCPROptimal`)**: exact finite attainment of `npCPAOptRegret`, `npCPAOptDistSum`, and
  `npCPROptVal`.
- **Constant-benchmark elimination (`sumAbsRegret_eq_sumServiceRadius_sub`,
  `isNPCPAOptimal_iff_min_sumServiceRadius`)** and **single-period reduction (`H = 1`)** to the
  classical discrete $p$-center problem.

## Main declarations

- `Papers.arxiv_2409_11346.IsNestedPCenterFeasible`,
  `Papers.arxiv_2409_11346.exists_isNestedPCenterFeasible_extending_first`,
  `Papers.arxiv_2409_11346.exists_isNestedPCenterFeasible`
- `Papers.arxiv_2409_11346.IsRevNestedPCenterFeasible`,
  `Papers.arxiv_2409_11346.isRevNestedPCenterFeasible_comp_rev_iff`
- `Papers.arxiv_2409_11346.periodPCenterOpt`, `Papers.arxiv_2409_11346.absRegret`,
  `Papers.arxiv_2409_11346.relRegret`, `Papers.arxiv_2409_11346.sumServiceRadius`,
  `Papers.arxiv_2409_11346.sumAbsRegret`, `Papers.arxiv_2409_11346.maxRelRegret`
- `Papers.arxiv_2409_11346.IsNPCPAOptimal`, `Papers.arxiv_2409_11346.npCPAOptRegret`,
  `Papers.arxiv_2409_11346.npCPAOptDistSum`,
  `Papers.arxiv_2409_11346.isNPCPAOptimal_iff_min_sumServiceRadius`
- `Papers.arxiv_2409_11346.IsNPCPROptimal`, `Papers.arxiv_2409_11346.npCPROptVal`
- `Papers.arxiv_2409_11346.isNPCPAOptimal_fin_one_iff`,
  `Papers.arxiv_2409_11346.isNPCPROptimal_fin_one_iff`

## Source correspondence

- `nestedpCenterArXiV.tex:164-170`: `IsNestedPCenterFeasible`,
  `nestedPCenterFeasibleFinset`, `exists_isNestedPCenterFeasible`.
- `nestedpCenterArXiV.tex:172-175` (Observation 2): `IsRevNestedPCenterFeasible`,
  `isRevNestedPCenterFeasible_comp_rev_iff`, `sumAbsRegret_comp_rev`, `maxRelRegret_comp_rev`,
  `isRevNPCPAOptimal_comp_rev_iff`, `isRevNPCPROptimal_comp_rev_iff`.
- `nestedpCenterArXiV.tex:178-180` (Definition 3): `periodPCenterOpt`, `absRegret`, `relRegret`.
- `nestedpCenterArXiV.tex:184-188` (Definition 4): `sumAbsRegret`, `maxRelRegret`,
  `IsNPCPAOptimal`, `npCPAOptRegret`, `npCPAOptDistSum`, `IsNPCPROptimal`, `npCPROptVal`.
- `nestedpCenterArXiV.tex:190-193`:
  `sumAbsRegret_eq_sumServiceRadius_sub`, `isNPCPAOptimal_iff_min_sumServiceRadius`,
  `npCPAOptRegret_eq_npCPAOptDistSum_sub`.
- `nestedpCenterArXiV.tex:195-197` (Observation 6): `isNestedPCenterFeasible_fin_one_iff`,
  `isNPCPAOptimal_fin_one_iff`, `npCPAOptRegret_fin_one`, `isNPCPROptimal_fin_one_iff`,
  `npCPROptVal_fin_one`.
- `nestedpCenterArXiV.tex:212, 418-421, 604` (total distinct open facilities under nesting and
  canonical two-customer three-facility instance): `IsNestedPCenterFeasible.biUnion_eq_last`,
  `IsNestedPCenterFeasible.card_biUnion_eq_last`, `obs13Dist`, `obs13Incumbent`,
  `obs13_npCPAOptDistSum`, `obs13_npCPAOptRegret`, `obs13_isNPCPAOptimal_iff`,
  `obs13_revOptimal_witness`.

## Formalization Notes

None in Section 1.
-/

public section

namespace Papers.arxiv_2409_11346

open Optimization.DiscreteCenter

/-! ### Nested $p$-center feasibility and inductive extension -/

section NestedFeasibility

/-- Feasibility predicate for the discrete nested $p$-center problem on candidate pool `J` over
horizon `Fin H` with facility budgets `p : Fin H → ℕ`: each `S h ⊆ J` has cardinality `p h`, and
opened facilities stay open (`S h ⊆ S (h + 1)`). -/
def IsNestedPCenterFeasible {κ : Type*} (J : Finset κ) {H : ℕ} (p : Fin H → ℕ)
    (S : Fin H → Finset κ) : Prop :=
  (∀ h : Fin H, IsPCenterFeasible J (p h) (S h)) ∧
    (∀ h : Fin H, ∀ hNext : h.1 + 1 < H, S h ⊆ S ⟨h.1 + 1, hNext⟩)

theorem isNestedPCenterFeasible_def {κ : Type*} (J : Finset κ) {H : ℕ} (p : Fin H → ℕ)
    (S : Fin H → Finset κ) :
    IsNestedPCenterFeasible J p S =
      ((∀ h : Fin H, IsPCenterFeasible J (p h) (S h)) ∧
        (∀ h : Fin H, ∀ hNext : h.1 + 1 < H, S h ⊆ S ⟨h.1 + 1, hNext⟩)) := by rfl

@[simp, grind =]
theorem isNestedPCenterFeasible_iff {κ : Type*} (J : Finset κ) {H : ℕ} (p : Fin H → ℕ)
    (S : Fin H → Finset κ) :
    IsNestedPCenterFeasible J p S ↔
      (∀ h : Fin H, IsPCenterFeasible J (p h) (S h)) ∧
        (∀ h : Fin H, ∀ hNext : h.1 + 1 < H, S h ⊆ S ⟨h.1 + 1, hNext⟩) := by rfl

/-- Every period `h` of a nested feasible solution is `p h`-center feasible on `J`. -/
theorem IsNestedPCenterFeasible.periodFeasible {κ : Type*} {J : Finset κ} {H : ℕ}
    {p : Fin H → ℕ} {S : Fin H → Finset κ} (hS : IsNestedPCenterFeasible J p S) (h : Fin H) :
    IsPCenterFeasible J (p h) (S h) :=
  ((isNestedPCenterFeasible_iff J p S).mp hS).1 h

/-- Adjacent facility inclusions `S h ⊆ S (h + 1)` extend to full monotonicity `Monotone S`. -/
theorem IsNestedPCenterFeasible.monotone {κ : Type*} {J : Finset κ} {H : ℕ}
    {p : Fin H → ℕ} {S : Fin H → Finset κ} (hS : IsNestedPCenterFeasible J p S) :
    Monotone S := by
  have hAdj := ((isNestedPCenterFeasible_iff J p S).mp hS).2
  intro h₁ h₂ h₁₂
  obtain ⟨m, hm⟩ : ∃ m : ℕ, h₂.1 = h₁.1 + m := ⟨h₂.1 - h₁.1, by omega⟩
  induction m generalizing h₂ with
  | zero =>
    have hEq : h₂ = h₁ := Fin.ext (by omega)
    subst hEq
    exact Finset.Subset.refl _
  | succ m ih =>
    let prev : Fin H := ⟨h₂.1 - 1, by omega⟩
    have hPrev : h₁ ≤ prev := Fin.mk_le_mk.mpr (by omega)
    have hPrevLt : prev.1 + 1 < H := by
      dsimp [prev]
      omega
    have hStep := hAdj prev hPrevLt
    have hEq : (⟨prev.1 + 1, hPrevLt⟩ : Fin H) = h₂ := by
      apply Fin.ext
      dsimp [prev]
      omega
    rw [hEq] at hStep
    have hmPrev : prev.1 = h₁.1 + m := by
      dsimp [prev]
      omega
    exact (ih hPrev hmPrev).trans hStep

/-- Characterization of `IsNestedPCenterFeasible` via periodwise feasibility and `Monotone S`. -/
theorem isNestedPCenterFeasible_iff_monotone {κ : Type*} (J : Finset κ) {H : ℕ}
    (p : Fin H → ℕ) (S : Fin H → Finset κ) :
    IsNestedPCenterFeasible J p S ↔
      (∀ h : Fin H, IsPCenterFeasible J (p h) (S h)) ∧ Monotone S := by
  refine ⟨fun hS ↦ ⟨hS.periodFeasible, hS.monotone⟩, fun ⟨hPer, hMono⟩ ↦ ?_⟩
  rw [isNestedPCenterFeasible_iff]
  exact ⟨hPer, fun h hNext ↦ hMono (Fin.mk_le_mk.mpr (by omega))⟩

/-- Any nested feasible family forces `Monotone p` on the facility budgets. -/
theorem IsNestedPCenterFeasible.budget_monotone {κ : Type*} {J : Finset κ} {H : ℕ}
    {p : Fin H → ℕ} {S : Fin H → Finset κ} (hS : IsNestedPCenterFeasible J p S) :
    Monotone p := by
  intro h₁ h₂ h₁₂
  have hSub := hS.monotone h₁₂
  have hCard := Finset.card_le_card hSub
  rwa [(hS.periodFeasible h₁).card_eq, (hS.periodFeasible h₂).card_eq] at hCard

/-- In any nested feasible solution over a nonempty horizon `0 < H`, the union of open facilities
across all periods equals the final-period facility set `S (H - 1)`. -/
theorem IsNestedPCenterFeasible.biUnion_eq_last {κ : Type*} [DecidableEq κ] {J : Finset κ}
    {H : ℕ} (hH : 0 < H) {p : Fin H → ℕ} {S : Fin H → Finset κ}
    (hS : IsNestedPCenterFeasible J p S) :
    Finset.univ.biUnion S = S ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ := by
  apply Finset.Subset.antisymm
  · exact Finset.biUnion_subset.mpr fun h _ ↦
      hS.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt h.2))
  · exact Finset.subset_biUnion_of_mem S (Finset.mem_univ _)

/-- Across the entire planning horizon `0 < H`, a nested feasible solution opens exactly
`p (H - 1)` distinct facilities in total. -/
theorem IsNestedPCenterFeasible.card_biUnion_eq_last {κ : Type*} [DecidableEq κ] {J : Finset κ}
    {H : ℕ} (hH : 0 < H) {p : Fin H → ℕ} {S : Fin H → Finset κ}
    (hS : IsNestedPCenterFeasible J p S) :
    (Finset.univ.biUnion S).card = p ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ := by
  rw [hS.biUnion_eq_last hH, (hS.periodFeasible _).card_eq]

/-- For any nested feasible solution `S` with positive budgets, `serviceRadius` is antitone across
the planning horizon (`d(S^1) ≥ d(S^2) ≥ ⋯ ≥ d(S^H)`). -/
theorem IsNestedPCenterFeasible.serviceRadius_antitone {ι κ R : Type*} [LinearOrder R]
    (d : ι → κ → R) {I : Finset ι} (hI : I.Nonempty) {J : Finset κ} {H : ℕ}
    {p : Fin H → ℕ} (hp : ∀ h, 0 < p h) {S : Fin H → Finset κ}
    (hS : IsNestedPCenterFeasible J p S) :
    Antitone
      (fun h : Fin H ↦ serviceRadius d I hI (S h) ((hS.periodFeasible h).nonempty (hp h))) :=
  fun _ _ h₁₂ ↦
    serviceRadius_anti_subset d hI ((hS.periodFeasible _).nonempty (hp _))
      ((hS.periodFeasible _).nonempty (hp _)) (hS.monotone h₁₂)

private theorem exists_nested_chain {κ : Type*} (J : Finset κ) :
    ∀ (m : ℕ) (q : Fin (m + 1) → ℕ), Monotone q → (∀ t, q t ≤ J.card) →
      ∀ S₀ : Finset κ, IsPCenterFeasible J (q 0) S₀ →
        ∃ S : Fin (m + 1) → Finset κ,
          IsNestedPCenterFeasible J q S ∧ S 0 = S₀
  | 0, q, _, _, S₀, hS₀ => by
    refine ⟨fun _ ↦ S₀, ?_, rfl⟩
    rw [isNestedPCenterFeasible_iff]
    refine ⟨fun h ↦ ?_, fun h hNext ↦ by omega⟩
    have h0 : h = 0 := Fin.ext (by omega)
    subst h0
    exact hS₀
  | m + 1, q, hMono, hqJ, S₀, hS₀ => by
    classical
    let qInit : Fin (m + 1) → ℕ := fun t ↦ q t.castSucc
    have hMonoInit : Monotone qInit := fun a b hab ↦ hMono (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hqJInit : ∀ t, qInit t ≤ J.card := fun t ↦ hqJ t.castSucc
    obtain ⟨SInit, hSInit, hZero⟩ :=
      exists_nested_chain J m qInit hMonoInit hqJInit S₀ hS₀
    let lastInit : Fin (m + 1) := Fin.last m
    have hLastFeas : IsPCenterFeasible J (q lastInit.castSucc) (SInit lastInit) :=
      hSInit.periodFeasible lastInit
    have hLeLast : q lastInit.castSucc ≤ q (Fin.last (m + 1)) :=
      hMono (Fin.le_last _)
    have hDiff : q (Fin.last (m + 1)) - q lastInit.castSucc ≤ (J \ SInit lastInit).card := by
      rw [Finset.card_sdiff_of_subset hLastFeas.subset, hLastFeas.card_eq]
      have := hqJ (Fin.last (m + 1))
      omega
    obtain ⟨T, hTSub, hTCard⟩ := Finset.exists_subset_card_eq hDiff
    have hDisj : Disjoint (SInit lastInit) T :=
      Finset.disjoint_left.mpr fun x hxS hxT ↦ (Finset.mem_sdiff.mp (hTSub hxT)).2 hxS
    let SLast : Finset κ := SInit lastInit ∪ T
    have hSLastFeas : IsPCenterFeasible J (q (Fin.last (m + 1))) SLast := by
      rw [isPCenterFeasible_iff]
      refine ⟨Finset.union_subset hLastFeas.subset (hTSub.trans Finset.sdiff_subset), ?_⟩
      rw [Finset.card_union_of_disjoint hDisj, hLastFeas.card_eq, hTCard]
      omega
    let S : Fin (m + 2) → Finset κ :=
      fun t ↦ if ht : t.1 < m + 1 then SInit ⟨t.1, ht⟩ else SLast
    refine ⟨S, ?_, ?_⟩
    · rw [isNestedPCenterFeasible_iff]
      refine ⟨fun h ↦ ?_, fun h hNext ↦ ?_⟩
      · by_cases hh : h.1 < m + 1
        · have hCast : h = (⟨h.1, hh⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
          simp only [S, hh, ↓reduceDIte]
          have hqEq : q h = qInit ⟨h.1, hh⟩ := congrArg q hCast
          rw [hqEq]
          exact hSInit.periodFeasible ⟨h.1, hh⟩
        · have hLastEq : h = Fin.last (m + 1) := by
            apply Fin.ext
            simp only [Fin.last]
            omega
          simp only [S, hh, ↓reduceDIte]
          rw [hLastEq]
          exact hSLastFeas
      · by_cases hlt : h.1 < m
        · have h1 : h.1 < m + 1 := by omega
          have h2 : h.1 + 1 < m + 1 := by omega
          simp only [S, h1, h2, ↓reduceDIte]
          exact hSInit.monotone (Fin.mk_le_mk.mpr (by omega))
        · have hmEq : h.1 = m := by omega
          have h1 : h.1 < m + 1 := by omega
          have h2 : ¬ (h.1 + 1 < m + 1) := by omega
          simp only [S, h1, h2, ↓reduceDIte]
          have hIdx : (⟨h.1, h1⟩ : Fin (m + 1)) = lastInit := Fin.ext hmEq
          rw [hIdx]
          exact Finset.subset_union_left
    · simpa [S] using hZero

/-- Any `p 0`-feasible subset `S₀ ⊆ J` extends to a nested feasible family `S` over `Fin H`
whenever `Monotone p` and `∀ h, p h ≤ J.card`. -/
theorem exists_isNestedPCenterFeasible_extending_first {κ : Type*} {J : Finset κ} {H : ℕ}
    (hH : 0 < H) {p : Fin H → ℕ} (hMono : Monotone p) (hpJ : ∀ h, p h ≤ J.card)
    {S₀ : Finset κ} (hS₀ : IsPCenterFeasible J (p ⟨0, hH⟩) S₀) :
    ∃ S : Fin H → Finset κ, IsNestedPCenterFeasible J p S ∧ S ⟨0, hH⟩ = S₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hH)
  exact exists_nested_chain J m p hMono hpJ S₀ hS₀

/-- Existence of a nested feasible solution whenever `Monotone p` and `∀ h, p h ≤ J.card`. -/
theorem exists_isNestedPCenterFeasible {κ : Type*} {J : Finset κ} {H : ℕ}
    {p : Fin H → ℕ} (hMono : Monotone p) (hpJ : ∀ h, p h ≤ J.card) :
    ∃ S : Fin H → Finset κ, IsNestedPCenterFeasible J p S := by
  cases H with
  | zero =>
    exact ⟨Fin.elim0, ⟨fun h ↦ Fin.elim0 h, fun h ↦ Fin.elim0 h⟩⟩
  | succ m =>
    obtain ⟨S₀, hS₀⟩ := exists_isPCenterFeasible (hpJ 0)
    obtain ⟨S, hS, _⟩ :=
      exists_isNestedPCenterFeasible_extending_first (Nat.succ_pos m) hMono hpJ hS₀
    exact ⟨S, hS⟩

/-- Finite family of all nested $p$-center feasible solution tuples on candidate pool `J`. -/
noncomputable def nestedPCenterFeasibleFinset {κ : Type*} (J : Finset κ) {H : ℕ}
    (p : Fin H → ℕ) : Finset (Fin H → Finset κ) := by
  classical
  exact (Fintype.piFinset fun h : Fin H ↦ pCenterFeasibleSets J (p h)).filter
    (fun S ↦ ∀ h : Fin H, ∀ hNext : h.1 + 1 < H, S h ⊆ S ⟨h.1 + 1, hNext⟩)

@[simp, grind =]
theorem mem_nestedPCenterFeasibleFinset_iff {κ : Type*} {J : Finset κ} {H : ℕ}
    {p : Fin H → ℕ} {S : Fin H → Finset κ} :
    S ∈ nestedPCenterFeasibleFinset J p ↔ IsNestedPCenterFeasible J p S := by
  classical
  simp [nestedPCenterFeasibleFinset, Fintype.mem_piFinset]

/-- `nestedPCenterFeasibleFinset J p` is nonempty whenever `Monotone p` and `∀ h, p h ≤ J.card`. -/
theorem nestedPCenterFeasibleFinset_nonempty {κ : Type*} {J : Finset κ} {H : ℕ}
    {p : Fin H → ℕ} (hMono : Monotone p) (hpJ : ∀ h, p h ≤ J.card) :
    (nestedPCenterFeasibleFinset J p).Nonempty := by
  obtain ⟨S, hS⟩ := exists_isNestedPCenterFeasible hMono hpJ
  exact ⟨S, mem_nestedPCenterFeasibleFinset_iff.mpr hS⟩

end NestedFeasibility

/-! ### Reverse-nested (non-increasing) problem variant and time-reversal equivalence -/

section ReverseNested

/-- Feasibility predicate for the non-increasing (closing) nested $p$-center variant: each
`T h ⊆ J` has cardinality `q h` and `T (h + 1) ⊆ T h`. -/
def IsRevNestedPCenterFeasible {κ : Type*} (J : Finset κ) {H : ℕ} (q : Fin H → ℕ)
    (T : Fin H → Finset κ) : Prop :=
  (∀ h : Fin H, IsPCenterFeasible J (q h) (T h)) ∧
    (∀ h : Fin H, ∀ hNext : h.1 + 1 < H, T ⟨h.1 + 1, hNext⟩ ⊆ T h)

@[simp, grind =]
theorem isRevNestedPCenterFeasible_iff {κ : Type*} (J : Finset κ) {H : ℕ} (q : Fin H → ℕ)
    (T : Fin H → Finset κ) :
    IsRevNestedPCenterFeasible J q T ↔
      (∀ h : Fin H, IsPCenterFeasible J (q h) (T h)) ∧
        (∀ h : Fin H, ∀ hNext : h.1 + 1 < H, T ⟨h.1 + 1, hNext⟩ ⊆ T h) := by rfl

/-- Characterization of `IsRevNestedPCenterFeasible` via `Antitone T`. -/
theorem isRevNestedPCenterFeasible_iff_antitone {κ : Type*} (J : Finset κ) {H : ℕ}
    (q : Fin H → ℕ) (T : Fin H → Finset κ) :
    IsRevNestedPCenterFeasible J q T ↔
      (∀ h : Fin H, IsPCenterFeasible J (q h) (T h)) ∧ Antitone T := by
  constructor
  · rintro ⟨hPer, hAdj⟩
    refine ⟨hPer, fun h₁ h₂ h₁₂ ↦ ?_⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, h₂.1 = h₁.1 + m := ⟨h₂.1 - h₁.1, by omega⟩
    induction m generalizing h₂ with
    | zero =>
      have hEq : h₂ = h₁ := Fin.ext (by omega)
      subst hEq
      exact Finset.Subset.refl _
    | succ m ih =>
      let prev : Fin H := ⟨h₂.1 - 1, by omega⟩
      have hPrev : h₁ ≤ prev := Fin.mk_le_mk.mpr (by omega)
      have hPrevLt : prev.1 + 1 < H := by
        dsimp [prev]
        omega
      have hStep := hAdj prev hPrevLt
      have hEq : (⟨prev.1 + 1, hPrevLt⟩ : Fin H) = h₂ := by
        apply Fin.ext
        dsimp [prev]
        omega
      rw [hEq] at hStep
      have hmPrev : prev.1 = h₁.1 + m := by
        dsimp [prev]
        omega
      exact hStep.trans (ih (h₂ := prev) hPrev hmPrev)
  · rintro ⟨hPer, hAnti⟩
    exact ⟨hPer, fun h hNext ↦ hAnti (Fin.mk_le_mk.mpr (by omega))⟩

/-- Time reversal `Fin.rev` establishes an exact bijection between non-decreasing nested solutions
for `p` and non-increasing reverse-nested solutions for `p ∘ Fin.rev`. -/
theorem isRevNestedPCenterFeasible_comp_rev_iff {κ : Type*} (J : Finset κ) {H : ℕ}
    (p : Fin H → ℕ) (S : Fin H → Finset κ) :
    IsRevNestedPCenterFeasible J (p ∘ Fin.rev) (S ∘ Fin.rev) ↔
      IsNestedPCenterFeasible J p S := by
  rw [isRevNestedPCenterFeasible_iff_antitone, isNestedPCenterFeasible_iff_monotone]
  constructor
  · rintro ⟨hPer, hAnti⟩
    refine ⟨fun h ↦ ?_, fun h₁ h₂ h₁₂ ↦ ?_⟩
    · have hPer' := hPer h.rev
      simpa [Function.comp_apply, Fin.rev_rev] using hPer'
    · have hLeRev : h₂.rev ≤ h₁.rev := Fin.rev_le_rev.mpr h₁₂
      simpa [Function.comp_apply, Fin.rev_rev] using hAnti hLeRev
  · rintro ⟨hPer, hMono⟩
    exact ⟨fun h ↦ hPer h.rev, fun h₁ h₂ h₁₂ ↦ hMono (Fin.rev_le_rev.mpr h₁₂)⟩

/-- Existence of a reverse-nested feasible solution when `Antitone q` and `∀ h, q h ≤ J.card`. -/
theorem exists_isRevNestedPCenterFeasible {κ : Type*} {J : Finset κ} {H : ℕ}
    {q : Fin H → ℕ} (hAnti : Antitone q) (hqJ : ∀ h, q h ≤ J.card) :
    ∃ T : Fin H → Finset κ, IsRevNestedPCenterFeasible J q T := by
  have hMono : Monotone (q ∘ Fin.rev) := fun h₁ h₂ h₁₂ ↦ hAnti (Fin.rev_le_rev.mpr h₁₂)
  obtain ⟨S, hS⟩ := exists_isNestedPCenterFeasible (J := J) hMono (fun h ↦ hqJ h.rev)
  have hRev := (isRevNestedPCenterFeasible_comp_rev_iff J (q ∘ Fin.rev) S).mpr hS
  have hqEq : (q ∘ Fin.rev) ∘ Fin.rev = q := by
    funext h
    simp [Function.comp_apply, Fin.rev_rev]
  exact ⟨S ∘ Fin.rev, hqEq ▸ hRev⟩

end ReverseNested

/-! ### Absolute and relative regret objectives and optimal values -/

noncomputable section RegretObjectives

variable {ι κ : Type*}

/-- Optimal single-period $p$-center value `d^{h*}` for period `h : Fin H` with budget `p h`. -/
def periodPCenterOpt (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card) (h : Fin H) : ℝ :=
  pCenterOptVal d I hI J (p h) (hp h) (hpJ h)

theorem periodPCenterOpt_def (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card) (h : Fin H) :
    periodPCenterOpt d I hI J p hp hpJ h = pCenterOptVal d I hI J (p h) (hp h) (hpJ h) := by rfl

/-- Absolute regret `d(Sh) - d^{h*}` in period `h` for a nonempty open facility set `Sh`. -/
def absRegret (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card) (h : Fin H)
    (Sh : Finset κ) (hSh : Sh.Nonempty) : ℝ :=
  serviceRadius d I hI Sh hSh - periodPCenterOpt d I hI J p hp hpJ h

theorem absRegret_def (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card) (h : Fin H)
    (Sh : Finset κ) (hSh : Sh.Nonempty) :
    absRegret d I hI J p hp hpJ h Sh hSh =
      serviceRadius d I hI Sh hSh - periodPCenterOpt d I hI J p hp hpJ h := by rfl

/-- Relative regret `(d(Sh) - d^{h*}) / d^{h*}` in period `h` for a nonempty facility set `Sh`. -/
noncomputable def relRegret (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card) (h : Fin H)
    (Sh : Finset κ) (hSh : Sh.Nonempty) : ℝ :=
  absRegret d I hI J p hp hpJ h Sh hSh / periodPCenterOpt d I hI J p hp hpJ h

theorem relRegret_def (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card) (h : Fin H)
    (Sh : Finset κ) (hSh : Sh.Nonempty) :
    relRegret d I hI J p hp hpJ h Sh hSh =
      absRegret d I hI J p hp hpJ h Sh hSh / periodPCenterOpt d I hI J p hp hpJ h := by rfl

/-- Every `p h`-feasible facility set `Sh` has nonnegative absolute regret `0 ≤ absRegret`. -/
theorem absRegret_nonneg (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty) {J : Finset κ}
    {H : ℕ} {p : Fin H → ℕ} (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card) (h : Fin H)
    {Sh : Finset κ} (hFeas : IsPCenterFeasible J (p h) Sh) :
    0 ≤ absRegret d I hI J p hp hpJ h Sh (hFeas.nonempty (hp h)) :=
  sub_nonneg.mpr (pCenterOptVal_le_serviceRadius d hI (hp h) (hpJ h) hFeas)

/-- When `0 < d^{h*}`, every `p h`-feasible facility set `Sh` has `0 ≤ relRegret`. -/
theorem relRegret_nonneg (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty) {J : Finset κ}
    {H : ℕ} {p : Fin H → ℕ} (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card) (h : Fin H)
    (hdStar : 0 < periodPCenterOpt d I hI J p hp hpJ h)
    {Sh : Finset κ} (hFeas : IsPCenterFeasible J (p h) Sh) :
    0 ≤ relRegret d I hI J p hp hpJ h Sh (hFeas.nonempty (hp h)) :=
  div_nonneg (absRegret_nonneg d hI hp hpJ h hFeas) hdStar.le

/-- Sum of period service radii `∑_{h ∈ H} d(S^h)` for a family `S` of nonempty sets. -/
def sumServiceRadius (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty) {H : ℕ}
    (S : Fin H → Finset κ) (hS : ∀ h, (S h).Nonempty) : ℝ :=
  ∑ h : Fin H, serviceRadius d I hI (S h) (hS h)

theorem sumServiceRadius_def (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty) {H : ℕ}
    (S : Fin H → Finset κ) (hS : ∀ h, (S h).Nonempty) :
    sumServiceRadius d I hI S hS = ∑ h : Fin H, serviceRadius d I hI (S h) (hS h) := by rfl

/-- Sum of absolute regrets `∑_{h ∈ H} R_A(h, S^h)` over all periods. -/
def sumAbsRegret (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card)
    (S : Fin H → Finset κ) (hS : ∀ h, (S h).Nonempty) : ℝ :=
  ∑ h : Fin H, absRegret d I hI J p hp hpJ h (S h) (hS h)

theorem sumAbsRegret_def (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card)
    (S : Fin H → Finset κ) (hS : ∀ h, (S h).Nonempty) :
    sumAbsRegret d I hI J p hp hpJ S hS =
      ∑ h : Fin H, absRegret d I hI J p hp hpJ h (S h) (hS h) := by rfl

/-- Maximum relative regret `max_{h ∈ H} R_R(h, S^h)` over a nonempty horizon `0 < H`. -/
noncomputable def maxRelRegret (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    {H : ℕ} (hH : 0 < H) (p : Fin H → ℕ) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card)
    (S : Fin H → Finset κ) (hS : ∀ h, (S h).Nonempty) : ℝ :=
  have _ : Nonempty (Fin H) := ⟨⟨0, hH⟩⟩
  Finset.univ.sup' Finset.univ_nonempty (fun h ↦ relRegret d I hI J p hp hpJ h (S h) (hS h))

theorem maxRelRegret_le_iff {d : ι → κ → ℝ} {I : Finset ι} (hI : I.Nonempty) {J : Finset κ}
    {H : ℕ} (hH : 0 < H) {p : Fin H → ℕ} (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card)
    {S : Fin H → Finset κ} (hS : ∀ h, (S h).Nonempty) {w : ℝ} :
    maxRelRegret d I hI J hH p hp hpJ S hS ≤ w ↔
      ∀ h : Fin H, relRegret d I hI J p hp hpJ h (S h) (hS h) ≤ w := by
  let _ : Nonempty (Fin H) := ⟨⟨0, hH⟩⟩
  simp [maxRelRegret]

/-- Constant-benchmark decomposition: the sum of absolute regrets equals the sum of period service
radii minus the constant sum of single-period optimal $p$-center values. -/
theorem sumAbsRegret_eq_sumServiceRadius_sub (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty)
    (J : Finset κ) {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card)
    (S : Fin H → Finset κ) (hS : ∀ h, (S h).Nonempty) :
    sumAbsRegret d I hI J p hp hpJ S hS =
      sumServiceRadius d I hI S hS - ∑ h : Fin H, periodPCenterOpt d I hI J p hp hpJ h := by
  simp only [sumAbsRegret_def, sumServiceRadius_def, absRegret_def, Finset.sum_sub_distrib]

/-- Optimality predicate for the nested $p$-center problem with sum of absolute regrets objective
(n-$p$CPA). -/
def IsNPCPAOptimal (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card)
    (S : Fin H → Finset κ) : Prop :=
  ∃ hS : IsNestedPCenterFeasible J p S,
    ∀ S', ∀ hS' : IsNestedPCenterFeasible J p S',
      sumAbsRegret d I hI J p hp hpJ S (fun h ↦ (hS.periodFeasible h).nonempty (hp h)) ≤
        sumAbsRegret d I hI J p hp hpJ S' (fun h ↦ (hS'.periodFeasible h).nonempty (hp h))

theorem isNPCPAOptimal_def (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card)
    (S : Fin H → Finset κ) :
    IsNPCPAOptimal d I hI J p hp hpJ S =
      (∃ hS : IsNestedPCenterFeasible J p S,
        ∀ S', ∀ hS' : IsNestedPCenterFeasible J p S',
          sumAbsRegret d I hI J p hp hpJ S (fun h ↦ (hS.periodFeasible h).nonempty (hp h)) ≤
            sumAbsRegret d I hI J p hp hpJ S'
              (fun h ↦ (hS'.periodFeasible h).nonempty (hp h))) := by rfl

/-- Minimizing the sum of absolute regrets is equivalent to minimizing the sum of period service
radii `∑ h, d(S^h)`. -/
theorem isNPCPAOptimal_iff_min_sumServiceRadius (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty)
    (J : Finset κ) {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card)
    (S : Fin H → Finset κ) :
    IsNPCPAOptimal d I hI J p hp hpJ S ↔
      ∃ hS : IsNestedPCenterFeasible J p S,
        ∀ S', ∀ hS' : IsNestedPCenterFeasible J p S',
          sumServiceRadius d I hI S (fun h ↦ (hS.periodFeasible h).nonempty (hp h)) ≤
            sumServiceRadius d I hI S' (fun h ↦ (hS'.periodFeasible h).nonempty (hp h)) := by
  rw [isNPCPAOptimal_def]
  refine exists_congr fun hS ↦ forall₂_congr fun S' hS' ↦ ?_
  rw [sumAbsRegret_eq_sumServiceRadius_sub, sumAbsRegret_eq_sumServiceRadius_sub]
  exact sub_le_sub_iff_right _

/-- Exact optimal raw distance sum `min_S ∑_{h ∈ H} d(S^h)` of n-$p$CPA. -/
noncomputable def npCPAOptDistSum (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty)
    (J : Finset κ) {H : ℕ} (p : Fin H → ℕ) (hMono : Monotone p) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ J.card) : ℝ :=
  (nestedPCenterFeasibleFinset J p).attach.inf'
    (Finset.attach_nonempty_iff.mpr (nestedPCenterFeasibleFinset_nonempty hMono hpJ))
    (fun S ↦ sumServiceRadius d I hI S.1
      (fun h ↦ ((mem_nestedPCenterFeasibleFinset_iff.mp S.2).periodFeasible h).nonempty (hp h)))

/-- Exact optimal sum of absolute regrets `min_S ∑_{h ∈ H} R_A(h, S^h)` of n-$p$CPA. -/
noncomputable def npCPAOptRegret (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty)
    (J : Finset κ) {H : ℕ} (p : Fin H → ℕ) (hMono : Monotone p) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ J.card) : ℝ :=
  (nestedPCenterFeasibleFinset J p).attach.inf'
    (Finset.attach_nonempty_iff.mpr (nestedPCenterFeasibleFinset_nonempty hMono hpJ))
    (fun S ↦ sumAbsRegret d I hI J p hp hpJ S.1
      (fun h ↦ ((mem_nestedPCenterFeasibleFinset_iff.mp S.2).periodFeasible h).nonempty (hp h)))

/-- Every nested feasible solution has `npCPAOptDistSum ≤ sumServiceRadius`. -/
theorem npCPAOptDistSum_le (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty) {J : Finset κ}
    {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card)
    {S : Fin H → Finset κ} (hS : IsNestedPCenterFeasible J p S) :
    npCPAOptDistSum d I hI J p hMono hp hpJ ≤
      sumServiceRadius d I hI S (fun h ↦ (hS.periodFeasible h).nonempty (hp h)) := by
  unfold npCPAOptDistSum
  exact Finset.inf'_le _ (Finset.mem_attach _ ⟨S, mem_nestedPCenterFeasibleFinset_iff.mpr hS⟩)

/-- `npCPAOptDistSum` is attained by some nested feasible solution `S`. -/
theorem exists_nested_sumServiceRadius_eq (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ J.card) :
    ∃ S, ∃ hS : IsNestedPCenterFeasible J p S,
      sumServiceRadius d I hI S (fun h ↦ (hS.periodFeasible h).nonempty (hp h)) =
        npCPAOptDistSum d I hI J p hMono hp hpJ := by
  unfold npCPAOptDistSum
  obtain ⟨⟨S, hMem⟩, _, hEq⟩ := Finset.exists_mem_eq_inf'
    (Finset.attach_nonempty_iff.mpr (nestedPCenterFeasibleFinset_nonempty hMono hpJ))
    (fun T : {T // T ∈ nestedPCenterFeasibleFinset J p} ↦
      sumServiceRadius d I hI T.1
        (fun h ↦ ((mem_nestedPCenterFeasibleFinset_iff.mp T.2).periodFeasible h).nonempty (hp h)))
  exact ⟨S, mem_nestedPCenterFeasibleFinset_iff.mp hMem, hEq.symm⟩

/-- Universal lower-bound characterization of `npCPAOptDistSum`. -/
theorem le_npCPAOptDistSum_iff (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty) {J : Finset κ}
    {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card)
    {r : ℝ} :
    r ≤ npCPAOptDistSum d I hI J p hMono hp hpJ ↔
      ∀ S, ∀ hS : IsNestedPCenterFeasible J p S,
        r ≤ sumServiceRadius d I hI S (fun h ↦ (hS.periodFeasible h).nonempty (hp h)) := by
  refine ⟨fun hr S hS ↦ le_trans hr (npCPAOptDistSum_le d hI hMono hp hpJ hS), fun hAll ↦ ?_⟩
  obtain ⟨S, hS, hEq⟩ := exists_nested_sumServiceRadius_eq d hI hMono hp hpJ
  exact hEq ▸ hAll S hS

/-- Characterization of `IsNPCPAOptimal` via equality with `npCPAOptDistSum`. -/
theorem isNPCPAOptimal_iff_eq_npCPAOptDistSum (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ J.card) (S : Fin H → Finset κ) :
    IsNPCPAOptimal d I hI J p hp hpJ S ↔
      ∃ hS : IsNestedPCenterFeasible J p S,
        sumServiceRadius d I hI S (fun h ↦ (hS.periodFeasible h).nonempty (hp h)) =
          npCPAOptDistSum d I hI J p hMono hp hpJ := by
  rw [isNPCPAOptimal_iff_min_sumServiceRadius]
  constructor
  · rintro ⟨hS, hMin⟩
    refine ⟨hS, le_antisymm ?_ (npCPAOptDistSum_le d hI hMono hp hpJ hS)⟩
    obtain ⟨S', hS', hEq'⟩ := exists_nested_sumServiceRadius_eq d hI hMono hp hpJ
    exact hEq' ▸ hMin S' hS'
  · rintro ⟨hS, hEq⟩
    exact ⟨hS, fun S' hS' ↦ hEq ▸ npCPAOptDistSum_le d hI hMono hp hpJ hS'⟩

/-- Every valid instance of n-$p$CPA admits an optimal nested solution. -/
theorem exists_isNPCPAOptimal (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty) {J : Finset κ}
    {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card) :
    ∃ S, IsNPCPAOptimal d I hI J p hp hpJ S := by
  obtain ⟨S, hS, hEq⟩ := exists_nested_sumServiceRadius_eq d hI hMono hp hpJ
  exact ⟨S, (isNPCPAOptimal_iff_eq_npCPAOptDistSum d hI hMono hp hpJ S).mpr ⟨hS, hEq⟩⟩

/-- Every nested feasible solution has `npCPAOptRegret ≤ sumAbsRegret`. -/
theorem npCPAOptRegret_le (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty) {J : Finset κ}
    {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card)
    {S : Fin H → Finset κ} (hS : IsNestedPCenterFeasible J p S) :
    npCPAOptRegret d I hI J p hMono hp hpJ ≤
      sumAbsRegret d I hI J p hp hpJ S (fun h ↦ (hS.periodFeasible h).nonempty (hp h)) := by
  unfold npCPAOptRegret
  exact Finset.inf'_le _ (Finset.mem_attach _ ⟨S, mem_nestedPCenterFeasibleFinset_iff.mpr hS⟩)

/-- Exact relation `npCPAOptRegret = npCPAOptDistSum - ∑ h, d^{h*}`. -/
theorem npCPAOptRegret_eq_npCPAOptDistSum_sub (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ J.card) :
    npCPAOptRegret d I hI J p hMono hp hpJ =
      npCPAOptDistSum d I hI J p hMono hp hpJ -
        ∑ h : Fin H, periodPCenterOpt d I hI J p hp hpJ h := by
  obtain ⟨S, hS, hEq⟩ := exists_nested_sumServiceRadius_eq d hI hMono hp hpJ
  apply le_antisymm
  · have hLe := npCPAOptRegret_le d hI hMono hp hpJ hS
    rwa [sumAbsRegret_eq_sumServiceRadius_sub, hEq] at hLe
  · unfold npCPAOptRegret
    rw [Finset.le_inf'_iff]
    rintro ⟨S', hMem'⟩ _
    have hS' := mem_nestedPCenterFeasibleFinset_iff.mp hMem'
    rw [sumAbsRegret_eq_sumServiceRadius_sub]
    exact sub_le_sub_right (npCPAOptDistSum_le d hI hMono hp hpJ hS') _

/-- Optimality predicate for the nested $p$-center problem minimizing maximum relative regret
(n-$p$CPR) over a nonempty horizon `0 < H`. -/
def IsNPCPROptimal (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    {H : ℕ} (hH : 0 < H) (p : Fin H → ℕ) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card)
    (S : Fin H → Finset κ) : Prop :=
  ∃ hS : IsNestedPCenterFeasible J p S,
    ∀ S', ∀ hS' : IsNestedPCenterFeasible J p S',
      maxRelRegret d I hI J hH p hp hpJ S (fun h ↦ (hS.periodFeasible h).nonempty (hp h)) ≤
        maxRelRegret d I hI J hH p hp hpJ S' (fun h ↦ (hS'.periodFeasible h).nonempty (hp h))

theorem isNPCPROptimal_def (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    {H : ℕ} (hH : 0 < H) (p : Fin H → ℕ) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card)
    (S : Fin H → Finset κ) :
    IsNPCPROptimal d I hI J hH p hp hpJ S =
      (∃ hS : IsNestedPCenterFeasible J p S,
        ∀ S', ∀ hS' : IsNestedPCenterFeasible J p S',
          maxRelRegret d I hI J hH p hp hpJ S (fun h ↦ (hS.periodFeasible h).nonempty (hp h)) ≤
            maxRelRegret d I hI J hH p hp hpJ S'
              (fun h ↦ (hS'.periodFeasible h).nonempty (hp h))) := by rfl

/-- Exact optimal maximum relative regret `min_S max_{h ∈ H} R_R(h, S^h)` of n-$p$CPR. -/
noncomputable def npCPROptVal (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty)
    (J : Finset κ) {H : ℕ} (hH : 0 < H) (p : Fin H → ℕ) (hMono : Monotone p)
    (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card) : ℝ :=
  (nestedPCenterFeasibleFinset J p).attach.inf'
    (Finset.attach_nonempty_iff.mpr (nestedPCenterFeasibleFinset_nonempty hMono hpJ))
    (fun S ↦ maxRelRegret d I hI J hH p hp hpJ S.1
      (fun h ↦ ((mem_nestedPCenterFeasibleFinset_iff.mp S.2).periodFeasible h).nonempty (hp h)))

/-- Every nested feasible solution has `npCPROptVal ≤ maxRelRegret`. -/
theorem npCPROptVal_le (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty) {J : Finset κ}
    {H : ℕ} (hH : 0 < H) {p : Fin H → ℕ} (hMono : Monotone p) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ J.card) {S : Fin H → Finset κ} (hS : IsNestedPCenterFeasible J p S) :
    npCPROptVal d I hI J hH p hMono hp hpJ ≤
      maxRelRegret d I hI J hH p hp hpJ S (fun h ↦ (hS.periodFeasible h).nonempty (hp h)) := by
  unfold npCPROptVal
  exact Finset.inf'_le _ (Finset.mem_attach _ ⟨S, mem_nestedPCenterFeasibleFinset_iff.mpr hS⟩)

/-- `npCPROptVal` is attained by some nested feasible solution `S`. -/
theorem exists_nested_maxRelRegret_eq (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} {H : ℕ} (hH : 0 < H) {p : Fin H → ℕ} (hMono : Monotone p)
    (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card) :
    ∃ S, ∃ hS : IsNestedPCenterFeasible J p S,
      maxRelRegret d I hI J hH p hp hpJ S (fun h ↦ (hS.periodFeasible h).nonempty (hp h)) =
        npCPROptVal d I hI J hH p hMono hp hpJ := by
  unfold npCPROptVal
  obtain ⟨⟨S, hMem⟩, _, hEq⟩ := Finset.exists_mem_eq_inf'
    (Finset.attach_nonempty_iff.mpr (nestedPCenterFeasibleFinset_nonempty hMono hpJ))
    (fun T : {T // T ∈ nestedPCenterFeasibleFinset J p} ↦
      maxRelRegret d I hI J hH p hp hpJ T.1
        (fun h ↦ ((mem_nestedPCenterFeasibleFinset_iff.mp T.2).periodFeasible h).nonempty (hp h)))
  exact ⟨S, mem_nestedPCenterFeasibleFinset_iff.mp hMem, hEq.symm⟩

/-- Universal lower-bound characterization of `npCPROptVal`. -/
theorem le_npCPROptVal_iff (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty) {J : Finset κ}
    {H : ℕ} (hH : 0 < H) {p : Fin H → ℕ} (hMono : Monotone p) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ J.card) {w : ℝ} :
    w ≤ npCPROptVal d I hI J hH p hMono hp hpJ ↔
      ∀ S, ∀ hS : IsNestedPCenterFeasible J p S,
        w ≤ maxRelRegret d I hI J hH p hp hpJ S
          (fun h ↦ (hS.periodFeasible h).nonempty (hp h)) := by
  refine ⟨fun hw S hS ↦ le_trans hw (npCPROptVal_le d hI hH hMono hp hpJ hS), fun hAll ↦ ?_⟩
  obtain ⟨S, hS, hEq⟩ := exists_nested_maxRelRegret_eq d hI hH hMono hp hpJ
  exact hEq ▸ hAll S hS

/-- When every period optimal $p$-center value is positive, `0 ≤ npCPROptVal`. -/
theorem npCPROptVal_nonneg (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty) {J : Finset κ}
    {H : ℕ} (hH : 0 < H) {p : Fin H → ℕ} (hMono : Monotone p) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ J.card)
    (hdStar : ∀ h, 0 < periodPCenterOpt d I hI J p hp hpJ h) :
    0 ≤ npCPROptVal d I hI J hH p hMono hp hpJ := by
  rw [le_npCPROptVal_iff]
  intro S hS
  let _ : Nonempty (Fin H) := ⟨⟨0, hH⟩⟩
  have h0 := relRegret_nonneg d hI hp hpJ ⟨0, hH⟩ (hdStar ⟨0, hH⟩) (hS.periodFeasible ⟨0, hH⟩)
  exact le_trans h0 (Finset.le_sup'
    (fun h ↦ relRegret d I hI J p hp hpJ h (S h) ((hS.periodFeasible h).nonempty (hp h)))
    (Finset.mem_univ ⟨0, hH⟩))

/-- Characterization of `IsNPCPROptimal` via equality with `npCPROptVal`. -/
theorem isNPCPROptimal_iff_eq_npCPROptVal (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} {H : ℕ} (hH : 0 < H) {p : Fin H → ℕ} (hMono : Monotone p)
    (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card) (S : Fin H → Finset κ) :
    IsNPCPROptimal d I hI J hH p hp hpJ S ↔
      ∃ hS : IsNestedPCenterFeasible J p S,
        maxRelRegret d I hI J hH p hp hpJ S (fun h ↦ (hS.periodFeasible h).nonempty (hp h)) =
          npCPROptVal d I hI J hH p hMono hp hpJ := by
  rw [isNPCPROptimal_def]
  constructor
  · rintro ⟨hS, hMin⟩
    refine ⟨hS, le_antisymm ?_ (npCPROptVal_le d hI hH hMono hp hpJ hS)⟩
    obtain ⟨S', hS', hEq'⟩ := exists_nested_maxRelRegret_eq d hI hH hMono hp hpJ
    exact hEq' ▸ hMin S' hS'
  · rintro ⟨hS, hEq⟩
    exact ⟨hS, fun S' hS' ↦ hEq ▸ npCPROptVal_le d hI hH hMono hp hpJ hS'⟩

/-- Every valid instance of n-$p$CPR admits an optimal nested solution. -/
theorem exists_isNPCPROptimal (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty) {J : Finset κ}
    {H : ℕ} (hH : 0 < H) {p : Fin H → ℕ} (hMono : Monotone p) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ J.card) :
    ∃ S, IsNPCPROptimal d I hI J hH p hp hpJ S := by
  obtain ⟨S, hS, hEq⟩ := exists_nested_maxRelRegret_eq d hI hH hMono hp hpJ
  exact ⟨S, (isNPCPROptimal_iff_eq_npCPROptVal d hI hH hMono hp hpJ S).mpr ⟨hS, hEq⟩⟩

/-! ### Time-reversal preservation of objectives and optimality -/

/-- Time reversal preserves `sumAbsRegret` identically. -/
theorem sumAbsRegret_comp_rev (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card)
    (hq : ∀ h : Fin H, 0 < (p ∘ Fin.rev) h) (hqJ : ∀ h : Fin H, (p ∘ Fin.rev) h ≤ J.card)
    (S : Fin H → Finset κ) (hS : ∀ h, (S h).Nonempty)
    (hSRev : ∀ h : Fin H, ((S ∘ Fin.rev) h).Nonempty) :
    sumAbsRegret d I hI J (p ∘ Fin.rev) hq hqJ (S ∘ Fin.rev) hSRev =
      sumAbsRegret d I hI J p hp hpJ S hS := by
  simp only [sumAbsRegret_def, absRegret_def, periodPCenterOpt_def]
  have hCongr : ∀ h : Fin H,
      serviceRadius d I hI ((S ∘ Fin.rev) h) (hSRev h) -
          pCenterOptVal d I hI J ((p ∘ Fin.rev) h) (hq h) (hqJ h) =
        serviceRadius d I hI (S h.rev) (hS h.rev) -
          pCenterOptVal d I hI J (p h.rev) (hp h.rev) (hpJ h.rev) := fun _ ↦ rfl
  simp_rw [hCongr]
  exact Equiv.sum_comp Fin.revPerm
    (fun h ↦ serviceRadius d I hI (S h) (hS h) - pCenterOptVal d I hI J (p h) (hp h) (hpJ h))

private theorem pCenterOptVal_congr_budget (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty)
    (J : Finset κ) {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hpJ₁ : p₁ ≤ J.card)
    (hpJ₂ : p₂ ≤ J.card) (hEq : p₁ = p₂) :
    pCenterOptVal d I hI J p₁ hp₁ hpJ₁ = pCenterOptVal d I hI J p₂ hp₂ hpJ₂ := by
  subst hEq
  rfl

/-- Time reversal preserves `maxRelRegret` identically. -/
theorem maxRelRegret_comp_rev (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    {H : ℕ} (hH : 0 < H) (p : Fin H → ℕ) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card)
    (hq : ∀ h : Fin H, 0 < (p ∘ Fin.rev) h) (hqJ : ∀ h : Fin H, (p ∘ Fin.rev) h ≤ J.card)
    (S : Fin H → Finset κ) (hS : ∀ h, (S h).Nonempty)
    (hSRev : ∀ h : Fin H, ((S ∘ Fin.rev) h).Nonempty) :
    maxRelRegret d I hI J hH (p ∘ Fin.rev) hq hqJ (S ∘ Fin.rev) hSRev =
      maxRelRegret d I hI J hH p hp hpJ S hS := by
  apply le_antisymm
  · rw [maxRelRegret_le_iff]
    intro h
    exact (maxRelRegret_le_iff (d := d) hI hH hp hpJ hS).mp le_rfl h.rev
  · rw [maxRelRegret_le_iff]
    intro h
    have hLe := (maxRelRegret_le_iff (d := d) hI hH hq hqJ hSRev).mp le_rfl h.rev
    have hRad : serviceRadius d I hI ((S ∘ Fin.rev) h.rev) (hSRev h.rev) =
        serviceRadius d I hI (S h) (hS h) :=
      serviceRadius_congr_set hI hI (hSRev h.rev) (hS h) (congrArg S (Fin.rev_rev h))
    have hOpt : pCenterOptVal d I hI J ((p ∘ Fin.rev) h.rev) (hq h.rev) (hqJ h.rev) =
        pCenterOptVal d I hI J (p h) (hp h) (hpJ h) :=
      pCenterOptVal_congr_budget d I hI J _ _ _ _ (congrArg p (Fin.rev_rev h))
    have hEq : relRegret d I hI J (p ∘ Fin.rev) hq hqJ h.rev
        ((S ∘ Fin.rev) h.rev) (hSRev h.rev) =
        relRegret d I hI J p hp hpJ h (S h) (hS h) := by
      simp only [relRegret_def, absRegret_def, periodPCenterOpt_def]
      rw [hRad, hOpt]
    rwa [← hEq]

/-- Optimality predicate for the reverse-nested (non-increasing) absolute-regret variant. -/
def IsRevNPCPAOptimal (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    {H : ℕ} (q : Fin H → ℕ) (hq : ∀ h, 0 < q h) (hqJ : ∀ h, q h ≤ J.card)
    (T : Fin H → Finset κ) : Prop :=
  ∃ hT : IsRevNestedPCenterFeasible J q T,
    ∀ T', ∀ hT' : IsRevNestedPCenterFeasible J q T',
      sumAbsRegret d I hI J q hq hqJ T
          (fun h ↦ (((isRevNestedPCenterFeasible_iff J q T).mp hT).1 h).nonempty (hq h)) ≤
        sumAbsRegret d I hI J q hq hqJ T'
          (fun h ↦ (((isRevNestedPCenterFeasible_iff J q T').mp hT').1 h).nonempty (hq h))

/-- Optimality predicate for the reverse-nested (non-increasing) relative-regret variant. -/
def IsRevNPCPROptimal (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    {H : ℕ} (hH : 0 < H) (q : Fin H → ℕ) (hq : ∀ h, 0 < q h) (hqJ : ∀ h, q h ≤ J.card)
    (T : Fin H → Finset κ) : Prop :=
  ∃ hT : IsRevNestedPCenterFeasible J q T,
    ∀ T', ∀ hT' : IsRevNestedPCenterFeasible J q T',
      maxRelRegret d I hI J hH q hq hqJ T
          (fun h ↦ (((isRevNestedPCenterFeasible_iff J q T).mp hT).1 h).nonempty (hq h)) ≤
        maxRelRegret d I hI J hH q hq hqJ T'
          (fun h ↦ (((isRevNestedPCenterFeasible_iff J q T').mp hT').1 h).nonempty (hq h))

/-- Optimal solutions of n-$p$CPA correspond 1-to-1 under `Fin.rev` to optimal solutions of the
non-increasing reverse-nested absolute-regret problem. -/
theorem isRevNPCPAOptimal_comp_rev_iff (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty)
    (J : Finset κ) {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card)
    (S : Fin H → Finset κ) :
    IsRevNPCPAOptimal d I hI J (p ∘ Fin.rev) (fun h ↦ hp h.rev) (fun h ↦ hpJ h.rev)
        (S ∘ Fin.rev) ↔
      IsNPCPAOptimal d I hI J p hp hpJ S := by
  constructor
  · rintro ⟨hRev, hMin⟩
    have hS : IsNestedPCenterFeasible J p S :=
      (isRevNestedPCenterFeasible_comp_rev_iff J p S).mp hRev
    refine ⟨hS, fun S' hS' ↦ ?_⟩
    have hRev' : IsRevNestedPCenterFeasible J (p ∘ Fin.rev) (S' ∘ Fin.rev) :=
      (isRevNestedPCenterFeasible_comp_rev_iff J p S').mpr hS'
    have hLe := hMin (S' ∘ Fin.rev) hRev'
    rwa [sumAbsRegret_comp_rev d I hI J p hp hpJ _ _ S
        (fun h ↦ (hS.periodFeasible h).nonempty (hp h)),
      sumAbsRegret_comp_rev d I hI J p hp hpJ _ _ S'
        (fun h ↦ (hS'.periodFeasible h).nonempty (hp h))] at hLe
  · rintro ⟨hS, hMin⟩
    have hRev : IsRevNestedPCenterFeasible J (p ∘ Fin.rev) (S ∘ Fin.rev) :=
      (isRevNestedPCenterFeasible_comp_rev_iff J p S).mpr hS
    refine ⟨hRev, fun T' hT' ↦ ?_⟩
    let S' : Fin H → Finset κ := T' ∘ Fin.rev
    have hRevS' : IsRevNestedPCenterFeasible J (p ∘ Fin.rev) (S' ∘ Fin.rev) := by
      convert hT' using 1
      ext h
      simp [S', Fin.rev_rev]
    have hS' : IsNestedPCenterFeasible J p S' :=
      (isRevNestedPCenterFeasible_comp_rev_iff J p S').mp hRevS'
    have hLe := hMin S' hS'
    rw [← sumAbsRegret_comp_rev d I hI J p hp hpJ (fun h ↦ hp h.rev) (fun h ↦ hpJ h.rev) S
      (fun h ↦ (hS.periodFeasible h).nonempty (hp h))
      (fun h ↦ (((isRevNestedPCenterFeasible_iff _ _ _).mp hRev).1 h).nonempty (hp h.rev))] at hLe
    have hRhsEq :
        sumAbsRegret d I hI J p hp hpJ S' (fun h ↦ (hS'.periodFeasible h).nonempty (hp h)) =
          sumAbsRegret d I hI J (p ∘ Fin.rev) (fun h ↦ hp h.rev) (fun h ↦ hpJ h.rev) T'
            (fun h ↦ (((isRevNestedPCenterFeasible_iff _ _ _).mp hT').1 h).nonempty
              (hp h.rev)) := by
      have h1 := sumAbsRegret_comp_rev d I hI J (p ∘ Fin.rev)
        (fun h ↦ hp h.rev) (fun h ↦ hpJ h.rev)
        (fun h ↦ by simpa [Fin.rev_rev] using hp h)
        (fun h ↦ by simpa [Fin.rev_rev] using hpJ h)
        T'
        (fun h ↦ (((isRevNestedPCenterFeasible_iff _ _ _).mp hT').1 h).nonempty (hp h.rev))
        (fun h ↦ (hS'.periodFeasible h).nonempty (by simpa [Fin.rev_rev] using hp h))
      refine Eq.trans ?_ h1
      simp only [sumAbsRegret_def, absRegret_def, periodPCenterOpt_def, S']
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have hOpt : pCenterOptVal d I hI J (p h) (hp h) (hpJ h) =
          pCenterOptVal d I hI J (((p ∘ Fin.rev) ∘ Fin.rev) h)
            (by simpa [Fin.rev_rev] using hp h) (by simpa [Fin.rev_rev] using hpJ h) :=
        pCenterOptVal_congr_budget d I hI J _ _ _ _
          (by simp [Function.comp_apply, Fin.rev_rev])
      rw [hOpt]
    rwa [hRhsEq] at hLe

/-- Optimal solutions of n-$p$CPR correspond 1-to-1 under `Fin.rev` to optimal solutions of the
non-increasing reverse-nested relative-regret problem. -/
theorem isRevNPCPROptimal_comp_rev_iff (d : ι → κ → ℝ) (I : Finset ι) (hI : I.Nonempty)
    (J : Finset κ) {H : ℕ} (hH : 0 < H) (p : Fin H → ℕ) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ J.card) (S : Fin H → Finset κ) :
    IsRevNPCPROptimal d I hI J hH (p ∘ Fin.rev) (fun h ↦ hp h.rev) (fun h ↦ hpJ h.rev)
        (S ∘ Fin.rev) ↔
      IsNPCPROptimal d I hI J hH p hp hpJ S := by
  constructor
  · rintro ⟨hRev, hMin⟩
    have hS : IsNestedPCenterFeasible J p S :=
      (isRevNestedPCenterFeasible_comp_rev_iff J p S).mp hRev
    refine ⟨hS, fun S' hS' ↦ ?_⟩
    have hRev' : IsRevNestedPCenterFeasible J (p ∘ Fin.rev) (S' ∘ Fin.rev) :=
      (isRevNestedPCenterFeasible_comp_rev_iff J p S').mpr hS'
    have hLe := hMin (S' ∘ Fin.rev) hRev'
    rwa [maxRelRegret_comp_rev d I hI J hH p hp hpJ _ _ S
        (fun h ↦ (hS.periodFeasible h).nonempty (hp h)),
      maxRelRegret_comp_rev d I hI J hH p hp hpJ _ _ S'
        (fun h ↦ (hS'.periodFeasible h).nonempty (hp h))] at hLe
  · rintro ⟨hS, hMin⟩
    have hRev : IsRevNestedPCenterFeasible J (p ∘ Fin.rev) (S ∘ Fin.rev) :=
      (isRevNestedPCenterFeasible_comp_rev_iff J p S).mpr hS
    refine ⟨hRev, fun T' hT' ↦ ?_⟩
    let S' : Fin H → Finset κ := T' ∘ Fin.rev
    have hRevS' : IsRevNestedPCenterFeasible J (p ∘ Fin.rev) (S' ∘ Fin.rev) := by
      convert hT' using 1
      ext h
      simp [S', Fin.rev_rev]
    have hS' : IsNestedPCenterFeasible J p S' :=
      (isRevNestedPCenterFeasible_comp_rev_iff J p S').mp hRevS'
    have hLe := hMin S' hS'
    rw [← maxRelRegret_comp_rev d I hI J hH p hp hpJ (fun h ↦ hp h.rev) (fun h ↦ hpJ h.rev) S
      (fun h ↦ (hS.periodFeasible h).nonempty (hp h))
      (fun h ↦ (((isRevNestedPCenterFeasible_iff _ _ _).mp hRev).1 h).nonempty (hp h.rev))] at hLe
    refine le_trans hLe ?_
    rw [maxRelRegret_le_iff]
    intro h
    have hBound := (maxRelRegret_le_iff (d := d) hI hH (fun t ↦ hp t.rev) (fun t ↦ hpJ t.rev)
      (fun t ↦ (((isRevNestedPCenterFeasible_iff _ _ _).mp hT').1 t).nonempty
        (hp t.rev))).mp le_rfl h.rev
    have hEq :
        relRegret d I hI J p hp hpJ h (S' h)
            ((hS'.periodFeasible h).nonempty (hp h)) =
          relRegret d I hI J (p ∘ Fin.rev) (fun t ↦ hp t.rev) (fun t ↦ hpJ t.rev) h.rev (T' h.rev)
            ((((isRevNestedPCenterFeasible_iff _ _ _).mp hT').1 h.rev).nonempty
              (hp h.rev.rev)) := by
      have hNeRhs : (T' h.rev).Nonempty :=
        (((isRevNestedPCenterFeasible_iff _ _ _).mp hT').1 h.rev).nonempty (hp h.rev.rev)
      have hRad : serviceRadius d I hI (S' h) ((hS'.periodFeasible h).nonempty (hp h)) =
          serviceRadius d I hI (T' h.rev) hNeRhs :=
        serviceRadius_congr_set hI hI _ hNeRhs rfl
      have hOpt : pCenterOptVal d I hI J (p h) (hp h) (hpJ h) =
          pCenterOptVal d I hI J ((p ∘ Fin.rev) h.rev) (hp h.rev.rev) (hpJ h.rev.rev) :=
        pCenterOptVal_congr_budget d I hI J _ _ _ _
          (by simp [Function.comp_apply, Fin.rev_rev])
      simp only [relRegret_def, absRegret_def, periodPCenterOpt_def]
      rw [hRad, hOpt]
    exact hEq ▸ hBound

/-- Congruence of `IsRevNPCPAOptimal` under judgmentally or propositionally equal budgets and
solution families. -/
theorem isRevNPCPAOptimal_congr {d : ι → κ → ℝ} {I : Finset ι} {hI : I.Nonempty}
    {J : Finset κ} {H : ℕ} {q₁ q₂ : Fin H → ℕ} (hq₁ : ∀ h, 0 < q₁ h) (hq₂ : ∀ h, 0 < q₂ h)
    (hqJ₁ : ∀ h, q₁ h ≤ J.card) (hqJ₂ : ∀ h, q₂ h ≤ J.card) {T₁ T₂ : Fin H → Finset κ}
    (hqEq : q₁ = q₂) (hTEq : T₁ = T₂) :
    IsRevNPCPAOptimal d I hI J q₁ hq₁ hqJ₁ T₁ ↔
      IsRevNPCPAOptimal d I hI J q₂ hq₂ hqJ₂ T₂ := by
  subst hqEq
  subst hTEq
  rfl

/-- Congruence of `IsRevNPCPROptimal` under equal budgets and solution families. -/
theorem isRevNPCPROptimal_congr {d : ι → κ → ℝ} {I : Finset ι} {hI : I.Nonempty}
    {J : Finset κ} {H : ℕ} {hH : 0 < H} {q₁ q₂ : Fin H → ℕ} (hq₁ : ∀ h, 0 < q₁ h)
    (hq₂ : ∀ h, 0 < q₂ h) (hqJ₁ : ∀ h, q₁ h ≤ J.card) (hqJ₂ : ∀ h, q₂ h ≤ J.card)
    {T₁ T₂ : Fin H → Finset κ} (hqEq : q₁ = q₂) (hTEq : T₁ = T₂) :
    IsRevNPCPROptimal d I hI J hH q₁ hq₁ hqJ₁ T₁ ↔
      IsRevNPCPROptimal d I hI J hH q₂ hq₂ hqJ₂ T₂ := by
  subst hqEq
  subst hTEq
  rfl

/-- Every valid non-increasing budget instance admits an optimal reverse-nested absolute-regret
solution. -/
theorem exists_isRevNPCPAOptimal (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} {H : ℕ} {q : Fin H → ℕ} (hAnti : Antitone q) (hq : ∀ h, 0 < q h)
    (hqJ : ∀ h, q h ≤ J.card) :
    ∃ T, IsRevNPCPAOptimal d I hI J q hq hqJ T := by
  have hMono : Monotone (q ∘ Fin.rev) := fun h₁ h₂ h₁₂ ↦ hAnti (Fin.rev_le_rev.mpr h₁₂)
  obtain ⟨S, hSOpt⟩ :=
    exists_isNPCPAOptimal d hI hMono (fun h ↦ hq h.rev) (fun h ↦ hqJ h.rev)
  have hRevOpt : IsRevNPCPAOptimal d I hI J ((q ∘ Fin.rev) ∘ Fin.rev)
      (fun h ↦ hq h.rev.rev) (fun h ↦ hqJ h.rev.rev) (S ∘ Fin.rev) :=
    (isRevNPCPAOptimal_comp_rev_iff d I hI J (q ∘ Fin.rev)
      (fun h ↦ hq h.rev) (fun h ↦ hqJ h.rev) S).mpr hSOpt
  have hqEq : (q ∘ Fin.rev) ∘ Fin.rev = q := by
    funext h
    simp [Function.comp_apply, Fin.rev_rev]
  exact ⟨S ∘ Fin.rev, (isRevNPCPAOptimal_congr _ hq _ hqJ hqEq rfl).mp hRevOpt⟩

/-- Every valid non-increasing budget instance over `0 < H` admits an optimal reverse-nested
relative-regret solution. -/
theorem exists_isRevNPCPROptimal (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} {H : ℕ} (hH : 0 < H) {q : Fin H → ℕ} (hAnti : Antitone q)
    (hq : ∀ h, 0 < q h) (hqJ : ∀ h, q h ≤ J.card) :
    ∃ T, IsRevNPCPROptimal d I hI J hH q hq hqJ T := by
  have hMono : Monotone (q ∘ Fin.rev) := fun h₁ h₂ h₁₂ ↦ hAnti (Fin.rev_le_rev.mpr h₁₂)
  obtain ⟨S, hSOpt⟩ :=
    exists_isNPCPROptimal d hI hH hMono (fun h ↦ hq h.rev) (fun h ↦ hqJ h.rev)
  have hRevOpt : IsRevNPCPROptimal d I hI J hH ((q ∘ Fin.rev) ∘ Fin.rev)
      (fun h ↦ hq h.rev.rev) (fun h ↦ hqJ h.rev.rev) (S ∘ Fin.rev) :=
    (isRevNPCPROptimal_comp_rev_iff d I hI J hH (q ∘ Fin.rev)
      (fun h ↦ hq h.rev) (fun h ↦ hqJ h.rev) S).mpr hSOpt
  have hqEq : (q ∘ Fin.rev) ∘ Fin.rev = q := by
    funext h
    simp [Function.comp_apply, Fin.rev_rev]
  exact ⟨S ∘ Fin.rev, (isRevNPCPROptimal_congr _ hq _ hqJ hqEq rfl).mp hRevOpt⟩

end RegretObjectives

/-! ### Single-period (`H = 1`) reduction to classical $p$-center -/

section SinglePeriodReduction

variable {ι κ : Type*}

/-- For a single time period (`H = 1`), nested feasibility reduces to `IsPCenterFeasible` at `0`. -/
theorem isNestedPCenterFeasible_fin_one_iff (J : Finset κ) (p : Fin 1 → ℕ)
    (S : Fin 1 → Finset κ) :
    IsNestedPCenterFeasible J p S ↔ IsPCenterFeasible J (p 0) (S 0) := by
  rw [isNestedPCenterFeasible_iff]
  refine ⟨fun h ↦ h.1 0, fun h0 ↦ ⟨fun h ↦ ?_, fun h hNext ↦ by omega⟩⟩
  have hEq : h = 0 := Subsingleton.elim h 0
  subst hEq
  exact h0

/-- For `H = 1`, `IsNPCPAOptimal` is equivalent to classical `IsPCenterOptimal` at period `0`. -/
theorem isNPCPAOptimal_fin_one_iff (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} (p : Fin 1 → ℕ) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card)
    (S : Fin 1 → Finset κ) :
    IsNPCPAOptimal d I hI J p hp hpJ S ↔ IsPCenterOptimal d I hI J (p 0) (hp 0) (S 0) := by
  rw [isNPCPAOptimal_iff_min_sumServiceRadius, isPCenterOptimal_iff]
  constructor
  · rintro ⟨hS, hMin⟩
    have hS0 : IsPCenterFeasible J (p 0) (S 0) := hS.periodFeasible 0
    refine ⟨hS0, fun S₀' hS₀' ↦ ?_⟩
    have hNested' : IsNestedPCenterFeasible J p (fun _ ↦ S₀') :=
      (isNestedPCenterFeasible_fin_one_iff J p _).mpr hS₀'
    simpa [sumServiceRadius_def] using hMin (fun _ ↦ S₀') hNested'
  · rintro ⟨hS0, hMin⟩
    have hS : IsNestedPCenterFeasible J p S :=
      (isNestedPCenterFeasible_fin_one_iff J p S).mpr hS0
    refine ⟨hS, fun S' hS' ↦ ?_⟩
    simpa [sumServiceRadius_def] using hMin (S' 0) (hS'.periodFeasible 0)

/-- For `H = 1`, the optimal n-$p$CPA absolute regret vanishes (`0`). -/
theorem npCPAOptRegret_fin_one (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} (p : Fin 1 → ℕ) (hMono : Monotone p) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ J.card) :
    npCPAOptRegret d I hI J p hMono hp hpJ = 0 := by
  obtain ⟨S₀, hS₀, hEq⟩ := exists_isPCenterFeasible_serviceRadius_eq d hI (hp 0) (hpJ 0)
  have hNested : IsNestedPCenterFeasible J p (fun _ ↦ S₀) :=
    (isNestedPCenterFeasible_fin_one_iff J p _).mpr hS₀
  apply le_antisymm
  · have hLe := npCPAOptRegret_le d hI hMono hp hpJ hNested
    simpa [sumAbsRegret_def, absRegret_def, periodPCenterOpt_def, hEq] using hLe
  · unfold npCPAOptRegret
    rw [Finset.le_inf'_iff]
    rintro ⟨S', hMem'⟩ _
    have hS' := mem_nestedPCenterFeasibleFinset_iff.mp hMem'
    simpa [sumAbsRegret_def] using absRegret_nonneg d hI hp hpJ 0 (hS'.periodFeasible 0)

/-- For `H = 1` with positive optimal $p$-center radius `0 < d^{0*}`, `IsNPCPROptimal` is
equivalent to classical `IsPCenterOptimal` at period `0`, with optimal relative regret `0`. -/
theorem isNPCPROptimal_fin_one_iff (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} (p : Fin 1 → ℕ) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card)
    (hdStar : 0 < periodPCenterOpt d I hI J p hp hpJ 0) (S : Fin 1 → Finset κ) :
    IsNPCPROptimal d I hI J Nat.one_pos p hp hpJ S ↔
      IsPCenterOptimal d I hI J (p 0) (hp 0) (S 0) := by
  have hMaxEq : ∀ (T : Fin 1 → Finset κ) (hT : ∀ h, (T h).Nonempty),
      maxRelRegret d I hI J Nat.one_pos p hp hpJ T hT =
        relRegret d I hI J p hp hpJ 0 (T 0) (hT 0) := by
    intro T hT
    apply le_antisymm
    · rw [maxRelRegret_le_iff]
      intro h
      have h0 : h = 0 := Subsingleton.elim h 0
      subst h0
      exact le_rfl
    · exact Finset.le_sup'
        (fun h ↦ relRegret d I hI J p hp hpJ h (T h) (hT h)) (Finset.mem_univ 0)
  rw [isNPCPROptimal_def, isPCenterOptimal_iff]
  constructor
  · rintro ⟨hS, hMin⟩
    have hS0 : IsPCenterFeasible J (p 0) (S 0) := hS.periodFeasible 0
    refine ⟨hS0, fun S₀' hS₀' ↦ ?_⟩
    have hNested' : IsNestedPCenterFeasible J p (fun _ ↦ S₀') :=
      (isNestedPCenterFeasible_fin_one_iff J p _).mpr hS₀'
    have hLe := hMin (fun _ ↦ S₀') hNested'
    rw [hMaxEq, hMaxEq, relRegret_def, relRegret_def, div_le_div_iff_of_pos_right hdStar,
      absRegret_def, absRegret_def] at hLe
    linarith
  · rintro ⟨hS0, hMin⟩
    have hS : IsNestedPCenterFeasible J p S :=
      (isNestedPCenterFeasible_fin_one_iff J p S).mpr hS0
    refine ⟨hS, fun S' hS' ↦ ?_⟩
    rw [hMaxEq, hMaxEq, relRegret_def, relRegret_def, div_le_div_iff_of_pos_right hdStar,
      absRegret_def, absRegret_def]
    linarith [hMin (S' 0) (hS'.periodFeasible 0)]

/-- For `H = 1` with `0 < d^{0*}`, the optimal n-$p$CPR value vanishes (`0`). -/
theorem npCPROptVal_fin_one (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} (p : Fin 1 → ℕ) (hMono : Monotone p) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ J.card) (hdStar : 0 < periodPCenterOpt d I hI J p hp hpJ 0) :
    npCPROptVal d I hI J Nat.one_pos p hMono hp hpJ = 0 := by
  obtain ⟨S₀, hS₀, hEq⟩ := exists_isPCenterFeasible_serviceRadius_eq d hI (hp 0) (hpJ 0)
  have hNested : IsNestedPCenterFeasible J p (fun _ ↦ S₀) :=
    (isNestedPCenterFeasible_fin_one_iff J p _).mpr hS₀
  have hdStarAll : ∀ h : Fin 1, 0 < periodPCenterOpt d I hI J p hp hpJ h := by
    intro h
    have h0 : h = 0 := Subsingleton.elim h 0
    subst h0
    exact hdStar
  refine le_antisymm ?_ (npCPROptVal_nonneg d hI Nat.one_pos hMono hp hpJ hdStarAll)
  have hLe := npCPROptVal_le d hI Nat.one_pos hMono hp hpJ hNested
  have hZero : maxRelRegret d I hI J Nat.one_pos p hp hpJ (fun _ ↦ S₀)
      (fun h ↦ (hNested.periodFeasible h).nonempty (hp h)) ≤ 0 := by
    rw [maxRelRegret_le_iff]
    intro h
    have h0 : h = 0 := Subsingleton.elim h 0
    subst h0
    simp [relRegret_def, absRegret_def, periodPCenterOpt_def, hEq]
  exact le_trans hLe hZero

end SinglePeriodReduction

/-! ### Canonical two-customer three-facility instance from the source text -/

section CanonicalInstance

/-- Two-customer (`{A, B}`), three-facility (`{a, b, c}`) distance matrix from the source text
(`d_{Aa} = d_{Bb} = 0`, `d_{Ab} = d_{Ba} = 20`, `d_{Ac} = d_{Bc} = 15`). -/
def obs13Dist : Fin 2 → Fin 3 → ℝ
  | 0, 0 => 0
  | 0, 1 => 20
  | 0, 2 => 15
  | 1, 0 => 20
  | 1, 1 => 0
  | 1, 2 => 15

@[simp] lemma obs13Dist_00 : obs13Dist 0 0 = 0 := by rfl
@[simp] lemma obs13Dist_01 : obs13Dist 0 1 = 20 := by rfl
@[simp] lemma obs13Dist_02 : obs13Dist 0 2 = 15 := by rfl
@[simp] lemma obs13Dist_10 : obs13Dist 1 0 = 20 := by rfl
@[simp] lemma obs13Dist_11 : obs13Dist 1 1 = 0 := by rfl
@[simp] lemma obs13Dist_12 : obs13Dist 1 2 = 15 := by rfl

/-- All entries of `obs13Dist` are nonnegative. -/
theorem obs13Dist_nonneg (i : Fin 2) (j : Fin 3) : 0 ≤ obs13Dist i j := by
  fin_cases i
  · fin_cases j
    · simp
    · simp
    · simp
  · fin_cases j
    · simp
    · simp
    · simp

/-- Two-period incumbent nested solution `![{2}, {2, 0}]` (`({c}, {c, a})`) on `obs13Dist`. -/
def obs13Incumbent : Fin 2 → Finset (Fin 3) := ![{2}, {2, 0}]

theorem obs13Incumbent_def : obs13Incumbent = ![({2} : Finset (Fin 3)), {2, 0}] := by rfl

@[simp] lemma obs13Incumbent_zero : obs13Incumbent 0 = {2} := by rfl
@[simp] lemma obs13Incumbent_one : obs13Incumbent 1 = {2, 0} := by rfl

/-- Monotonicity of the canonical two-period facility budgets `![1, 2]`. -/
theorem obs13Budgets_mono : Monotone (![1, 2] : Fin 2 → ℕ) := by
  intro a b hab
  fin_cases a
  · fin_cases b
    · exact le_rfl
    · decide
  · fin_cases b
    · simp at hab
    · exact le_rfl

/-- Positivity of the canonical two-period facility budgets `![1, 2]`. -/
theorem obs13Budgets_pos (h : Fin 2) : 0 < (![1, 2] : Fin 2 → ℕ) h := by
  fin_cases h
  · decide
  · decide

/-- Facility-pool upper bound for the canonical two-period budgets `![1, 2]` on `Fin 3`. -/
theorem obs13Budgets_le_card (h : Fin 2) :
    (![1, 2] : Fin 2 → ℕ) h ≤ (Finset.univ : Finset (Fin 3)).card := by
  fin_cases h
  · decide
  · decide

private theorem obs13_serviceRadius_eq (S : Finset (Fin 3)) (hS : S.Nonempty) :
    serviceRadius obs13Dist Finset.univ Finset.univ_nonempty S hS =
      max (assignedDist obs13Dist S hS 0) (assignedDist obs13Dist S hS 1) := by
  apply le_antisymm
  · rw [serviceRadius_def, Finset.sup'_le_iff]
    intro i _
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (assignedDist_le_serviceRadius Finset.univ_nonempty hS (Finset.mem_univ 0))
      (assignedDist_le_serviceRadius Finset.univ_nonempty hS (Finset.mem_univ 1))

/-- Exact singleton service radius on `obs13Dist` (`15` at facility `2`, `20` at `0` or `1`). -/
theorem obs13_singleton_serviceRadius (j : Fin 3) (hS : ({j} : Finset (Fin 3)).Nonempty) :
    serviceRadius obs13Dist Finset.univ Finset.univ_nonempty {j} hS =
      if j = 2 then 15 else 20 := by
  rw [obs13_serviceRadius_eq]
  fin_cases j
  · simp [assignedDist_def]
  · simp [assignedDist_def]
  · simp [assignedDist_def]

/-- Exact singleton `maxServiceRadius` on `obs13Dist`. -/
theorem obs13_singleton_maxServiceRadius (j : Fin 3) :
    maxServiceRadius obs13Dist ({j} : Finset (Fin 3)) (Finset.singleton_nonempty j) =
      if j = 2 then 15 else 20 := by
  rw [maxServiceRadius_def]
  exact obs13_singleton_serviceRadius j (Finset.singleton_nonempty j)

/-- Exact `1`-center optimal value `15` on `obs13Dist`. -/
theorem obs13_one_period_pCenterOptVal (hp : 0 < 1)
    (hpJ : 1 ≤ (Finset.univ : Finset (Fin 3)).card) :
    pCenterOptVal obs13Dist Finset.univ Finset.univ_nonempty Finset.univ 1 hp hpJ = 15 := by
  apply le_antisymm
  · have hFeas : IsPCenterFeasible Finset.univ 1 ({2} : Finset (Fin 3)) := by
      simp [isPCenterFeasible_iff]
    have hLe := pCenterOptVal_le_serviceRadius obs13Dist Finset.univ_nonempty hp hpJ hFeas
    have hRad := obs13_singleton_serviceRadius 2 (hFeas.nonempty hp)
    simp only [↓reduceIte] at hRad
    linarith
  · rw [le_pCenterOptVal_iff]
    intro S hS
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hS.card_eq
    rw [serviceRadius_congr_set Finset.univ_nonempty Finset.univ_nonempty _
      (Finset.singleton_nonempty j) hj, obs13_singleton_serviceRadius]
    split_ifs
    · norm_num
    · norm_num

private theorem obs13_rad_01 (hS : ({0, 1} : Finset (Fin 3)).Nonempty) :
    serviceRadius obs13Dist Finset.univ Finset.univ_nonempty {0, 1} hS = 0 := by
  rw [obs13_serviceRadius_eq]
  norm_num [assignedDist_def]

private theorem obs13_rad_20 (hS : ({2, 0} : Finset (Fin 3)).Nonempty) :
    serviceRadius obs13Dist Finset.univ Finset.univ_nonempty {2, 0} hS = 15 := by
  rw [obs13_serviceRadius_eq]
  norm_num [assignedDist_def]

private theorem obs13_rad_12 (hS : ({1, 2} : Finset (Fin 3)).Nonempty) :
    serviceRadius obs13Dist Finset.univ Finset.univ_nonempty {1, 2} hS = 15 := by
  rw [obs13_serviceRadius_eq]
  norm_num [assignedDist_def]

/-- Exact `2`-center optimal value `0` on `obs13Dist`. -/
theorem obs13_two_facility_pCenterOptVal (hp : 0 < 2)
    (hpJ : 2 ≤ (Finset.univ : Finset (Fin 3)).card) :
    pCenterOptVal obs13Dist Finset.univ Finset.univ_nonempty Finset.univ 2 hp hpJ = 0 := by
  apply le_antisymm
  · have hFeas : IsPCenterFeasible Finset.univ 2 ({0, 1} : Finset (Fin 3)) := by
      simp [isPCenterFeasible_iff]
    have hLe := pCenterOptVal_le_serviceRadius obs13Dist Finset.univ_nonempty hp hpJ hFeas
    linarith [obs13_rad_01 (hFeas.nonempty hp)]
  · exact pCenterOptVal_nonneg Finset.univ_nonempty hp hpJ fun i _ j _ ↦ obs13Dist_nonneg i j

/-- Single-period optimal $p$-center values `![15, 0]` on `obs13Dist` for budgets `![1, 2]`. -/
theorem obs13_periodPCenterOpt (h : Fin 2) :
    periodPCenterOpt obs13Dist Finset.univ Finset.univ_nonempty Finset.univ ![1, 2]
      obs13Budgets_pos obs13Budgets_le_card h = (![15, 0] : Fin 2 → ℝ) h := by
  rw [periodPCenterOpt_def]
  fin_cases h
  · exact obs13_one_period_pCenterOptVal (obs13Budgets_pos 0) (obs13Budgets_le_card 0)
  · exact obs13_two_facility_pCenterOptVal (obs13Budgets_pos 1) (obs13Budgets_le_card 1)

/-- `obs13Incumbent` is nested feasible for budgets `![1, 2]` on `Fin 3`. -/
theorem obs13Incumbent_feasible : IsNestedPCenterFeasible Finset.univ ![1, 2] obs13Incumbent := by
  rw [isNestedPCenterFeasible_iff]
  refine ⟨fun h ↦ ?_, fun h hNext ↦ ?_⟩
  · fin_cases h
    · simp [isPCenterFeasible_iff]
    · simp [isPCenterFeasible_iff]
  · fin_cases h
    · simp
    · simp at hNext

/-- Period service radii of `obs13Incumbent` are both `15`, giving total objective `30`. -/
theorem obs13Incumbent_sumServiceRadius :
    serviceRadius obs13Dist Finset.univ Finset.univ_nonempty (obs13Incumbent 0)
        ((obs13Incumbent_feasible.periodFeasible 0).nonempty (obs13Budgets_pos 0)) = 15 ∧
      serviceRadius obs13Dist Finset.univ Finset.univ_nonempty (obs13Incumbent 1)
        ((obs13Incumbent_feasible.periodFeasible 1).nonempty (obs13Budgets_pos 1)) = 15 ∧
      sumServiceRadius obs13Dist Finset.univ Finset.univ_nonempty obs13Incumbent
        (fun h ↦ (obs13Incumbent_feasible.periodFeasible h).nonempty
          (obs13Budgets_pos h)) = 30 := by
  have h0 : serviceRadius obs13Dist Finset.univ Finset.univ_nonempty (obs13Incumbent 0)
      ((obs13Incumbent_feasible.periodFeasible 0).nonempty (obs13Budgets_pos 0)) = 15 := by
    rw [serviceRadius_congr_set Finset.univ_nonempty Finset.univ_nonempty _
      (Finset.singleton_nonempty 2) obs13Incumbent_zero, obs13_singleton_serviceRadius]
    rfl
  have h1 : serviceRadius obs13Dist Finset.univ Finset.univ_nonempty (obs13Incumbent 1)
      ((obs13Incumbent_feasible.periodFeasible 1).nonempty (obs13Budgets_pos 1)) = 15 := by
    rw [serviceRadius_congr_set Finset.univ_nonempty Finset.univ_nonempty _
      (Finset.insert_nonempty 2 {0}) obs13Incumbent_one]
    exact obs13_rad_20 _
  refine ⟨h0, h1, ?_⟩
  rw [sumServiceRadius_def, Fin.sum_univ_two, h0, h1]
  norm_num

private theorem fin3_card_two_cases {T : Finset (Fin 3)} (hCard : T.card = 2) :
    T = {1, 2} ∨ T = {2, 0} ∨ T = {0, 1} := by
  have hDiffPos : 0 < (Finset.univ \ T).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), hCard]
    decide
  obtain ⟨jOut, hjOut⟩ := Finset.card_pos.mp hDiffPos
  have hEq : T = Finset.univ.erase jOut := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_erase.mpr
        ⟨fun hE ↦ (Finset.mem_sdiff.mp hjOut).2 (hE ▸ hx), Finset.mem_univ x⟩
    · rw [hCard]
      fin_cases jOut
      · decide
      · decide
      · decide
  rw [hEq]
  fin_cases jOut
  · decide
  · decide
  · decide

private theorem obs13_feasible_sum_ge_and_eq_iff {S : Fin 2 → Finset (Fin 3)}
    (hS : IsNestedPCenterFeasible Finset.univ ![1, 2] S) :
    20 ≤ sumServiceRadius obs13Dist Finset.univ Finset.univ_nonempty S
        (fun h ↦ (hS.periodFeasible h).nonempty (obs13Budgets_pos h)) ∧
      (sumServiceRadius obs13Dist Finset.univ Finset.univ_nonempty S
          (fun h ↦ (hS.periodFeasible h).nonempty (obs13Budgets_pos h)) = 20 ↔
        S = ![({0} : Finset (Fin 3)), {0, 1}] ∨ S = ![({1} : Finset (Fin 3)), {0, 1}]) := by
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (hS.periodFeasible 0).card_eq
  have hj₀Mem : j₀ ∈ S 1 :=
    hS.monotone (by decide : (0 : Fin 2) ≤ 1) (hj₀ ▸ Finset.mem_singleton_self j₀)
  have hNotOpt (hNe1 : S 1 ≠ {0, 1}) :
      ¬(S = ![({0} : Finset (Fin 3)), {0, 1}] ∨ S = ![({1} : Finset (Fin 3)), {0, 1}]) := by
    rintro (hEq | hEq)
    · exact hNe1 (congrFun hEq 1)
    · exact hNe1 (congrFun hEq 1)
  rw [sumServiceRadius_def, Fin.sum_univ_two, serviceRadius_congr_set Finset.univ_nonempty
    Finset.univ_nonempty _ (Finset.singleton_nonempty j₀) hj₀, obs13_singleton_serviceRadius]
  rcases fin3_card_two_cases (hS.periodFeasible 1).card_eq with hT | hT | hT
  · rw [serviceRadius_congr_set Finset.univ_nonempty Finset.univ_nonempty _
      (Finset.insert_nonempty 1 {2}) hT, obs13_rad_12 _]
    have hNe : S 1 ≠ {0, 1} := by
      rw [hT]
      decide
    fin_cases j₀
    · rw [hT] at hj₀Mem
      simp at hj₀Mem
    · exact ⟨by norm_num, ⟨by norm_num, fun h ↦ absurd h (hNotOpt hNe)⟩⟩
    · exact ⟨by norm_num, ⟨by norm_num, fun h ↦ absurd h (hNotOpt hNe)⟩⟩
  · rw [serviceRadius_congr_set Finset.univ_nonempty Finset.univ_nonempty _
      (Finset.insert_nonempty 2 {0}) hT, obs13_rad_20 _]
    have hNe : S 1 ≠ {0, 1} := by
      rw [hT]
      decide
    fin_cases j₀
    · exact ⟨by norm_num, ⟨by norm_num, fun h ↦ absurd h (hNotOpt hNe)⟩⟩
    · rw [hT] at hj₀Mem
      simp at hj₀Mem
    · exact ⟨by norm_num, ⟨by norm_num, fun h ↦ absurd h (hNotOpt hNe)⟩⟩
  · rw [serviceRadius_congr_set Finset.univ_nonempty Finset.univ_nonempty _
      (Finset.insert_nonempty 0 {1}) hT, obs13_rad_01 _]
    fin_cases j₀
    · have hSEq : S = ![({0} : Finset (Fin 3)), {0, 1}] := by
        funext h
        fin_cases h
        · exact hj₀
        · exact hT
      exact ⟨by norm_num, ⟨fun _ ↦ Or.inl hSEq, fun _ ↦ by norm_num⟩⟩
    · have hSEq : S = ![({1} : Finset (Fin 3)), {0, 1}] := by
        funext h
        fin_cases h
        · exact hj₀
        · exact hT
      exact ⟨by norm_num, ⟨fun _ ↦ Or.inr hSEq, fun _ ↦ by norm_num⟩⟩
    · rw [hT] at hj₀Mem
      simp at hj₀Mem

private theorem obs13_opt_pair_feasible (j : Fin 3) (hj : j = 0 ∨ j = 1) :
    IsNestedPCenterFeasible Finset.univ ![1, 2] ![({j} : Finset (Fin 3)), {0, 1}] := by
  rw [isNestedPCenterFeasible_iff]
  refine ⟨fun h ↦ ?_, fun h hNext ↦ ?_⟩
  · fin_cases h
    · simp [isPCenterFeasible_iff]
    · simp [isPCenterFeasible_iff]
  · fin_cases h
    · rcases hj with rfl | rfl
      · simp
      · simp
    · simp at hNext

/-- Exact optimal raw distance sum `20` on `obs13Dist` with budgets `![1, 2]`. -/
theorem obs13_npCPAOptDistSum :
    npCPAOptDistSum obs13Dist Finset.univ Finset.univ_nonempty Finset.univ ![1, 2]
      obs13Budgets_mono obs13Budgets_pos obs13Budgets_le_card = 20 := by
  have hF0 := obs13_opt_pair_feasible 0 (Or.inl rfl)
  refine le_antisymm ?_ ((le_npCPAOptDistSum_iff _ _ _ _ _).mpr
    fun _ hS ↦ (obs13_feasible_sum_ge_and_eq_iff hS).1)
  linarith [npCPAOptDistSum_le obs13Dist Finset.univ_nonempty obs13Budgets_mono
    obs13Budgets_pos obs13Budgets_le_card hF0,
    (obs13_feasible_sum_ge_and_eq_iff hF0).2.mpr (Or.inl rfl)]

/-- Exact optimal cumulative absolute regret `5` (`20 - (15 + 0)`) on `obs13Dist` with budgets
`![1, 2]`. -/
theorem obs13_npCPAOptRegret :
    npCPAOptRegret obs13Dist Finset.univ Finset.univ_nonempty Finset.univ ![1, 2]
      obs13Budgets_mono obs13Budgets_pos obs13Budgets_le_card = 5 := by
  rw [npCPAOptRegret_eq_npCPAOptDistSum_sub, obs13_npCPAOptDistSum, Fin.sum_univ_two,
    obs13_periodPCenterOpt 0, obs13_periodPCenterOpt 1]
  norm_num

/-- Exact characterization of all optimal nested solutions on `obs13Dist` with budgets `![1, 2]`:
only `![{0}, {0, 1}]` and `![{1}, {0, 1}]` are optimal. -/
theorem obs13_isNPCPAOptimal_iff (S : Fin 2 → Finset (Fin 3)) :
    IsNPCPAOptimal obs13Dist Finset.univ Finset.univ_nonempty Finset.univ ![1, 2]
      obs13Budgets_pos obs13Budgets_le_card S ↔
      S = ![({0} : Finset (Fin 3)), {0, 1}] ∨ S = ![({1} : Finset (Fin 3)), {0, 1}] := by
  rw [isNPCPAOptimal_iff_eq_npCPAOptDistSum obs13Dist Finset.univ_nonempty obs13Budgets_mono
    obs13Budgets_pos obs13Budgets_le_card, obs13_npCPAOptDistSum]
  refine ⟨fun ⟨hS, hEq⟩ ↦ (obs13_feasible_sum_ge_and_eq_iff hS).2.mp hEq, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨obs13_opt_pair_feasible 0 (Or.inl rfl),
      (obs13_feasible_sum_ge_and_eq_iff (obs13_opt_pair_feasible 0 (Or.inl rfl))).2.mpr
        (Or.inl rfl)⟩
  · exact ⟨obs13_opt_pair_feasible 1 (Or.inr rfl),
      (obs13_feasible_sum_ge_and_eq_iff (obs13_opt_pair_feasible 1 (Or.inr rfl))).2.mpr
        (Or.inr rfl)⟩

/-- Concrete reverse-nested optimal witness on `obs13Dist` with non-increasing budgets `![2, 1]`:
`![{0, 1}, {0}]` is both `IsRevNestedPCenterFeasible` and `IsRevNPCPAOptimal`. -/
theorem obs13_revOptimal_witness :
    ∃ (hq : ∀ h : Fin 2, 0 < (![2, 1] : Fin 2 → ℕ) h)
      (hqJ : ∀ h : Fin 2, (![2, 1] : Fin 2 → ℕ) h ≤ (Finset.univ : Finset (Fin 3)).card),
      IsRevNestedPCenterFeasible Finset.univ ![2, 1] ![({0, 1} : Finset (Fin 3)), {0}] ∧
      IsRevNPCPAOptimal obs13Dist Finset.univ Finset.univ_nonempty Finset.univ ![2, 1]
        hq hqJ ![({0, 1} : Finset (Fin 3)), {0}] := by
  let S : Fin 2 → Finset (Fin 3) := ![{0}, {0, 1}]
  have hOptS : IsNPCPAOptimal obs13Dist Finset.univ Finset.univ_nonempty Finset.univ ![1, 2]
      obs13Budgets_pos obs13Budgets_le_card S :=
    (obs13_isNPCPAOptimal_iff S).mpr (Or.inl rfl)
  have hRevOpt :=
    (isRevNPCPAOptimal_comp_rev_iff obs13Dist Finset.univ Finset.univ_nonempty Finset.univ
      ![1, 2] obs13Budgets_pos obs13Budgets_le_card S).mpr hOptS
  have hpRev : ((![1, 2] : Fin 2 → ℕ) ∘ Fin.rev) = ![2, 1] := by
    funext h
    fin_cases h
    · rfl
    · rfl
  have hSRev : (S ∘ Fin.rev) = ![({0, 1} : Finset (Fin 3)), {0}] := by
    funext h
    fin_cases h
    · rfl
    · rfl
  have hq : ∀ h : Fin 2, 0 < (![2, 1] : Fin 2 → ℕ) h :=
    hpRev ▸ fun h ↦ obs13Budgets_pos h.rev
  have hqJ : ∀ h : Fin 2, (![2, 1] : Fin 2 → ℕ) h ≤ (Finset.univ : Finset (Fin 3)).card :=
    hpRev ▸ fun h ↦ obs13Budgets_le_card h.rev
  exact ⟨hq, hqJ,
    by
      rw [← hpRev, ← hSRev, isRevNestedPCenterFeasible_comp_rev_iff]
      exact obs13_opt_pair_feasible 0 (Or.inl rfl),
    (isRevNPCPAOptimal_congr _ hq _ hqJ hpRev hSRev).mp hRevOpt⟩

end CanonicalInstance

end Papers.arxiv_2409_11346
