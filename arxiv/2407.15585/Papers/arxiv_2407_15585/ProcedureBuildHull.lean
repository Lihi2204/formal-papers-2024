module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Koronakos, Jose H. Dula, and
   Dimitris K. Despotis, "Competing DEA procedures: analysis, testing, and comparisons",
   arXiv:2407.15585 (2024-07-22), https://arxiv.org/abs/2407.15585. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_15585.Model

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Procedure BuildHull (Phase 1): Algorithm, Observations 1–7, and Pre-Score Traces

Formalization of Procedure `BuildHull` (Phase 1) from Section 3.2 and Section 4.2 of
Gregory Koronakos, José H. Dulá, and Dimitris K. Despotis, "Competing DEA procedures: analysis,
testing, and comparisons" (`main.tex`, `arXiv:2407.15585`):

1. **State, loop invariant, and Program (3) step relation**: `DEA.BuildHullState`,
   `DEA.buildHullInit`, `DEA.IsBuildHullInvariant`, `DEA.IsBuildHullStep`,
   `DEA.isBuildHullStep_slackSep_primal_iff`, `DEA.max_barA_eq_max_A`,
   `DEA.exists_isBuildHullStep`, and step invariants/cardinalities.
2. **Traces and Observations 1–7 (`DEA.IsBuildHullTrace`)**: invariant preservation, nested
   partial frames (`DEA.isBuildHullTrace_barF_mono`), remaining-pool countdown, deterministic
   iteration count $n - \hat{m}$ (`DEA.isBuildHullTrace_length_eq`), exact frame termination
   (`DEA.isBuildHullTrace_terminates_frame`), translation count $|\mathcal{F}| - \hat{m}$
   (`DEA.isBuildHullTrace_translation_count`), and LP size bounds/stabilization.
3. **Constructive pre-score execution and 5-DMU witness**: `DEA.buildHullPrescoreTrace`
   processes DMUs in ascending order of `prescore` (Section 4.2, lines 618–620), and
   `DEA.buildHull_benchmark_dimSort` / `DEA.buildHull_benchmark_singleton` verify the 5-DMU
   benchmark with `dimSortFrame` ($T = 3$, `0` translations) and `{a⁰}` ($T = 4$, `1` translation).

## Main declarations

- `DEA.BuildHullState`, `DEA.buildHullInit`, `DEA.buildHullInit_def`, `DEA.buildHullInit_barF`,
  `DEA.buildHullInit_barA`, `DEA.IsBuildHullInvariant`, `DEA.isBuildHullInvariant_def`,
  `DEA.isBuildHullInvariant_iff`, `DEA.isBuildHullInvariant_init`.
- `DEA.IsBuildHullStep`, `DEA.isBuildHullStep_def`, `DEA.isBuildHullStep_iff`,
  `DEA.isBuildHullStep_slackSep_primal_iff`, `DEA.max_barA_eq_max_A`, `DEA.exists_isBuildHullStep`,
  `DEA.isBuildHullStep_invariant`, `DEA.isBuildHullStep_card_barA`,
  `DEA.isBuildHullStep_barF_subset`, `DEA.isBuildHullStep_card_barF_eq`.
- `DEA.IsBuildHullTrace`, `DEA.isBuildHullTrace_def`,
  `DEA.isBuildHullTrace_iff`, `DEA.isBuildHullTrace_invariant`, `DEA.isBuildHullTrace_barF_mono`,
  `DEA.isBuildHullTrace_card_barA`, `DEA.isBuildHullTrace_length_eq`,
  `DEA.isBuildHullTrace_length_eq_of_card_eq_one`, `DEA.isBuildHullTrace_terminates_frame`,
  `DEA.isBuildHullTrace_translation_count`, `DEA.isBuildHullTrace_lp_size_bounds`,
  `DEA.isBuildHullTrace_lp_size_stabilizes`.
- `DEA.buildHullPrescoreChoice`, `DEA.buildHullStepNext`, `DEA.buildHullPrescoreTrace`,
  `DEA.buildHullPrescoreTrace_prescore_mono`, `DEA.buildHullPrescoreTrace_isTrace`,
  `DEA.frameFinset_benchmark`, `DEA.buildHull_benchmark_dimSort`,
  `DEA.buildHull_benchmark_singleton`.

## Source correspondence

- `main.tex`: Section 3.2 (lines 473–577, Algorithm
  `Procedure BuildHull (Phase 1)`, Program (3) `\label{eq:ModelBH}`, Observations 1–7),
  Section 4.2 (lines 618–620), and Table 3 `\label{table:BHImplementations}` (lines 625–644).

## Formalization Notes

- In `main.tex` Observation 4 (line 548), the prose writes
  `\vrs(\bar\calA)` in place of `\vrs(\bar\calF)`.
-/

@[expose] public section

namespace Papers.arxiv_2407_15585

open Set PaperLib
open scoped Matrix

namespace DEA

/-! ### 1. BuildHull State, Loop Invariant, and Program (3) Step Relation -/

/-- Workspace state of Procedure `BuildHull` (Phase 1), storing the current partial frame
`barF` ($\bar{\mathcal{F}}$) and remaining unclassified points `barA` ($\bar{\mathcal{A}}$). -/
@[ext]
structure BuildHullState (m : Type*) where
  /-- Current partial frame $\bar{\mathcal{F}}$. -/
  barF : Finset (m → ℝ)
  /-- Remaining unclassified test points $\bar{\mathcal{A}}$. -/
  barA : Finset (m → ℝ)

section BasicState

variable {m : Type*}

/-- Initializes Procedure `BuildHull` from `A` and `F_hat`, setting `barF := F_hat` and
`barA := A \ F_hat`. -/
noncomputable def buildHullInit (A F_hat : Finset (m → ℝ)) : BuildHullState m :=
  by classical exact ⟨F_hat, A \ F_hat⟩

lemma buildHullInit_def (A F_hat : Finset (m → ℝ)) :
    buildHullInit A F_hat = by classical exact ⟨F_hat, A \ F_hat⟩ := rfl

@[simp, grind =]
lemma buildHullInit_barF (A F_hat : Finset (m → ℝ)) : (buildHullInit A F_hat).barF = F_hat := rfl

@[simp]
lemma buildHullInit_barA [DecidableEq (m → ℝ)] (A F_hat : Finset (m → ℝ)) :
    (buildHullInit A F_hat).barA = A \ F_hat := by classical ext x; simp [buildHullInit]

private lemma mem_buildHullInit_barA_iff (A F_hat : Finset (m → ℝ)) (x : m → ℝ) :
    x ∈ (buildHullInit A F_hat).barA ↔ x ∈ A ∧ x ∉ F_hat := by classical simp [buildHullInit]

/-- Loop invariant of Procedure `BuildHull` on `A`: `barF` and `barA` are disjoint subsets of `A`,
`barF ⊆ extremePoints ℝ (freeDisposabilityHull ℝ A)`, and every processed point `x ∈ A \ barA`
lies in `freeDisposabilityHull ℝ barF`. -/
def IsBuildHullInvariant (A : Finset (m → ℝ)) (s : BuildHullState m) : Prop :=
  s.barF ⊆ A ∧ s.barA ⊆ A ∧ Disjoint s.barF s.barA ∧
    (s.barF : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) ∧
    ∀ x ∈ A, x ∉ s.barA → x ∈ Convex.freeDisposabilityHull ℝ (s.barF : Set (m → ℝ))

lemma isBuildHullInvariant_def (A : Finset (m → ℝ)) (s : BuildHullState m) :
    IsBuildHullInvariant A s = (s.barF ⊆ A ∧ s.barA ⊆ A ∧ Disjoint s.barF s.barA ∧
      (s.barF : Set (m → ℝ)) ⊆
        extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) ∧
      ∀ x ∈ A, x ∉ s.barA → x ∈ Convex.freeDisposabilityHull ℝ (s.barF : Set (m → ℝ))) := rfl

lemma isBuildHullInvariant_iff {A : Finset (m → ℝ)} {s : BuildHullState m} :
    IsBuildHullInvariant A s ↔ s.barF ⊆ A ∧ s.barA ⊆ A ∧ Disjoint s.barF s.barA ∧
      (s.barF : Set (m → ℝ)) ⊆
        extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) ∧
      ∀ x ∈ A, x ∉ s.barA → x ∈ Convex.freeDisposabilityHull ℝ (s.barF : Set (m → ℝ)) := Iff.rfl

/-- Under `IsBuildHullInvariant A s`, `s.barF ⊆ A`. -/
lemma IsBuildHullInvariant.barF_subset {A : Finset (m → ℝ)} {s : BuildHullState m}
    (h : IsBuildHullInvariant A s) : s.barF ⊆ A := h.1

/-- Under `IsBuildHullInvariant A s`, `s.barA ⊆ A`. -/
lemma IsBuildHullInvariant.barA_subset {A : Finset (m → ℝ)} {s : BuildHullState m}
    (h : IsBuildHullInvariant A s) : s.barA ⊆ A := h.2.1

/-- Under `IsBuildHullInvariant A s`, `s.barF` and `s.barA` are disjoint. -/
lemma IsBuildHullInvariant.disjoint {A : Finset (m → ℝ)} {s : BuildHullState m}
    (h : IsBuildHullInvariant A s) : Disjoint s.barF s.barA := h.2.2.1

/-- Under `IsBuildHullInvariant A s`, `s.barF` consists of extreme points of the full VRS hull. -/
lemma IsBuildHullInvariant.barF_subset_extremePoints {A : Finset (m → ℝ)} {s : BuildHullState m}
    (h : IsBuildHullInvariant A s) : (s.barF : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) := h.2.2.2.1

/-- Under `IsBuildHullInvariant A s`, every point `x ∈ A \ s.barA` lies in
`Convex.freeDisposabilityHull ℝ (s.barF : Set (m → ℝ))`. -/
lemma IsBuildHullInvariant.mem_hull_of_notMem_barA {A : Finset (m → ℝ)} {s : BuildHullState m}
    (h : IsBuildHullInvariant A s) {x : m → ℝ} (hxA : x ∈ A) (hx_not : x ∉ s.barA) :
    x ∈ Convex.freeDisposabilityHull ℝ (s.barF : Set (m → ℝ)) := h.2.2.2.2 x hxA hx_not

/-- Initialization `buildHullInit A F_hat` satisfies `IsBuildHullInvariant A` whenever
`F_hat ⊆ A` and every element of `F_hat` is an extreme point of `freeDisposabilityHull ℝ A`. -/
theorem isBuildHullInvariant_init {A F_hat : Finset (m → ℝ)} (hF_sub : F_hat ⊆ A)
    (hF_ext : (F_hat : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ)))) :
    IsBuildHullInvariant A (buildHullInit A F_hat) := by
  classical
  refine ⟨hF_sub, fun x hx ↦ ((mem_buildHullInit_barA_iff A F_hat x).mp hx).1, ?_, hF_ext, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxF hxA
    exact ((mem_buildHullInit_barA_iff A F_hat x).mp hxA).2 hxF
  · intro x hxA hx_not
    have hxF : x ∈ F_hat := by
      by_contra hx_nF
      exact hx_not ((mem_buildHullInit_barA_iff A F_hat x).mpr ⟨hxA, hx_nF⟩)
    exact Convex.mem_freeDisposabilityHull_of_mem (Finset.mem_coe.mpr hxF)

private lemma range_coe_barF (s : BuildHullState m) :
    Set.range (fun i : s.barF ↦ i.1) = (s.barF : Set (m → ℝ)) := by ext x; simp

/-- **Program (3) Membership and Separation Equivalence**: for any primal optimal solution
`(lam, δ)` of Program (3) testing `b` against `s.barF`, the interior branch
`b ∈ freeDisposabilityHull ℝ s.barF` holds iff `δ = 0`, and the translation branch
`b ∉ freeDisposabilityHull ℝ s.barF` holds iff `0 < δ`. -/
theorem isBuildHullStep_slackSep_primal_iff {s : BuildHullState m} {b : m → ℝ}
    {lam : s.barF → ℝ} {δ : ℝ}
    (hopt : Convex.IsSlackSepPrimalOptimal (fun i : s.barF ↦ i.1) b lam δ) :
    (b ∈ Convex.freeDisposabilityHull ℝ (s.barF : Set (m → ℝ)) ↔ δ = 0) ∧
      (b ∉ Convex.freeDisposabilityHull ℝ (s.barF : Set (m → ℝ)) ↔ 0 < δ) := by
  have hrange := range_coe_barF s
  exact ⟨by rw [← hrange]; exact hopt.eq_zero_iff_mem_freeDisposabilityHull.symm,
    by rw [← hrange]; exact hopt.pos_iff_notMem_freeDisposabilityHull.symm⟩

private lemma nonempty_of_isSlackSepDualOptimal [Fintype m] {s : BuildHullState m}
    {b w : m → ℝ} {β : ℝ} (hd : Convex.IsSlackSepDualOptimal (fun i : s.barF ↦ i.1) b w β) :
    s.barF.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hfeas : Convex.IsSlackSepDualFeasible (fun i : s.barF ↦ i.1) w (β + 1) := by
    rw [Convex.isSlackSepDualFeasible_iff]
    exact ⟨hd.isFeasible.nonneg, hd.isFeasible.sum_le_one,
      fun i ↦ False.elim (Finset.notMem_empty i.1 (hne ▸ i.2))⟩
  linarith [hd.le_of_feasible hfeas]

end BasicState

section OrderedStep

variable {m : Type*} [Fintype m] [LinearOrder m]

/-- Single while-loop transition `IsBuildHullStep A s s' b` of Procedure `BuildHull` testing
`b ∈ s.barA`: either `b ∈ freeDisposabilityHull ℝ s.barF` and `b` is discarded from `barA`, or
`b ∉ freeDisposabilityHull ℝ s.barF` and a dual optimal pair `(w, β)` selects a lexicographically
maximal `w`-maximizer `aStar ∈ s.barA` over `A` to insert into `barF` and remove from `barA`. -/
def IsBuildHullStep (A : Finset (m → ℝ)) (s s' : BuildHullState m) (b : m → ℝ) : Prop := by
  classical
  exact b ∈ s.barA ∧
    ((b ∈ Convex.freeDisposabilityHull ℝ (s.barF : Set (m → ℝ)) ∧
        s' = ⟨s.barF, s.barA.erase b⟩) ∨
      (b ∉ Convex.freeDisposabilityHull ℝ (s.barF : Set (m → ℝ)) ∧
        ∃ (w : m → ℝ) (β : ℝ) (aStar : m → ℝ),
          Convex.IsSlackSepDualOptimal (fun i : s.barF ↦ i.1) b w β ∧ aStar ∈ s.barA ∧
          (∀ x ∈ A, w ⬝ᵥ x ≤ w ⬝ᵥ aStar) ∧
          (∀ x ∈ A, w ⬝ᵥ x = w ⬝ᵥ aStar → toLex x ≤ toLex aStar) ∧
          s' = ⟨insert aStar s.barF, s.barA.erase aStar⟩))

lemma isBuildHullStep_def (A : Finset (m → ℝ)) (s s' : BuildHullState m) (b : m → ℝ) :
    IsBuildHullStep A s s' b =
      (by classical exact b ∈ s.barA ∧
        ((b ∈ Convex.freeDisposabilityHull ℝ (s.barF : Set (m → ℝ)) ∧
            s' = ⟨s.barF, s.barA.erase b⟩) ∨
          (b ∉ Convex.freeDisposabilityHull ℝ (s.barF : Set (m → ℝ)) ∧
            ∃ (w : m → ℝ) (β : ℝ) (aStar : m → ℝ),
              Convex.IsSlackSepDualOptimal (fun i : s.barF ↦ i.1) b w β ∧ aStar ∈ s.barA ∧
              (∀ x ∈ A, w ⬝ᵥ x ≤ w ⬝ᵥ aStar) ∧
              (∀ x ∈ A, w ⬝ᵥ x = w ⬝ᵥ aStar → toLex x ≤ toLex aStar) ∧
              s' = ⟨insert aStar s.barF, s.barA.erase aStar⟩))) := rfl

lemma isBuildHullStep_iff [DecidableEq (m → ℝ)] {A : Finset (m → ℝ)} {s s' : BuildHullState m}
    {b : m → ℝ} :
    IsBuildHullStep A s s' b ↔
      b ∈ s.barA ∧
        ((b ∈ Convex.freeDisposabilityHull ℝ (s.barF : Set (m → ℝ)) ∧
            s' = ⟨s.barF, s.barA.erase b⟩) ∨
          (b ∉ Convex.freeDisposabilityHull ℝ (s.barF : Set (m → ℝ)) ∧
            ∃ (w : m → ℝ) (β : ℝ) (aStar : m → ℝ),
              Convex.IsSlackSepDualOptimal (fun i : s.barF ↦ i.1) b w β ∧ aStar ∈ s.barA ∧
              (∀ x ∈ A, w ⬝ᵥ x ≤ w ⬝ᵥ aStar) ∧
              (∀ x ∈ A, w ⬝ᵥ x = w ⬝ᵥ aStar → toLex x ≤ toLex aStar) ∧
              s' = ⟨insert aStar s.barF, s.barA.erase aStar⟩)) := by
  rw [isBuildHullStep_def]
  constructor
  · rintro ⟨hb, (⟨hm, rfl⟩ | ⟨hm, w, β, aStar, hd, ha, hmax, hlex, rfl⟩)⟩
    · exact ⟨hb, Or.inl ⟨hm, congrArg (BuildHullState.mk s.barF) (by ext y; simp)⟩⟩
    · exact ⟨hb, Or.inr ⟨hm, w, β, aStar, hd, ha, hmax, hlex,
        by congr 1 <;> ext y <;> simp only [Finset.mem_insert, Finset.mem_erase, ne_eq]⟩⟩
  · rintro ⟨hb, (⟨hm, rfl⟩ | ⟨hm, w, β, aStar, hd, ha, hmax, hlex, rfl⟩)⟩
    · exact ⟨hb, Or.inl ⟨hm, congrArg (BuildHullState.mk s.barF) (by ext y; simp)⟩⟩
    · exact ⟨hb, Or.inr ⟨hm, w, β, aStar, hd, ha, hmax, hlex,
        by congr 1 <;> ext y <;> simp only [Finset.mem_insert, Finset.mem_erase, ne_eq]⟩⟩

/-- **Scanning `barA` Suffices (Step 8 / Observation 7)**: under `IsBuildHullInvariant A s`, if
`b ∈ s.barA` lies outside `freeDisposabilityHull ℝ s.barF` and `(w, β)` is dual optimal for
Program (3), then any `aStar` maximizing `w ⬝ᵥ ·` with lexicographic tie-breaking over `s.barA`
maximizes `w ⬝ᵥ ·` with lexicographic tie-breaking over the entire dataset `A`. -/
theorem max_barA_eq_max_A {A : Finset (m → ℝ)} {s : BuildHullState m} {b w aStar : m → ℝ} {β : ℝ}
    (hinv : IsBuildHullInvariant A s) (hb : b ∈ s.barA)
    (hb_ext : b ∉ Convex.freeDisposabilityHull ℝ (s.barF : Set (m → ℝ)))
    (hdual : Convex.IsSlackSepDualOptimal (fun i : s.barF ↦ i.1) b w β)
    (hmax : ∀ x ∈ s.barA, w ⬝ᵥ x ≤ w ⬝ᵥ aStar)
    (hlex : ∀ x ∈ s.barA, w ⬝ᵥ x = w ⬝ᵥ aStar → toLex x ≤ toLex aStar) :
    (∀ x ∈ A, w ⬝ᵥ x ≤ w ⬝ᵥ aStar) ∧
      (∀ x ∈ A, w ⬝ᵥ x = w ⬝ᵥ aStar → toLex x ≤ toLex aStar) := by
  have hsF : s.barF.Nonempty := nonempty_of_isSlackSepDualOptimal hdual
  have hne : Nonempty s.barF := hsF.to_subtype
  have hrange := range_coe_barF s
  obtain ⟨-, -, -, hsep_hull, hsep_b⟩ :=
    hdual.separates_of_notMem (by rwa [hrange] : b ∉ Convex.freeDisposabilityHull ℝ _)
  have hstrict_lt : ∀ x ∈ A, x ∉ s.barA → w ⬝ᵥ x < w ⬝ᵥ aStar := by
    intro x hxA hx_not
    have hx_le := hsep_hull x (by rw [hrange]; exact hinv.mem_hull_of_notMem_barA hxA hx_not)
    linarith [hmax b hb]
  refine ⟨fun x hxA ↦ ?_, fun x hxA heq ↦ ?_⟩
  · by_cases hx : x ∈ s.barA
    · exact hmax x hx
    · exact (hstrict_lt x hxA hx).le
  · by_cases hx : x ∈ s.barA
    · exact hlex x hx heq
    · exact absurd heq (hstrict_lt x hxA hx).ne

/-- **Unconditional Step Existence**: from any invariant state `s` with `s.barF.Nonempty` and any
test point `b ∈ s.barA`, there exists a valid next state `s'` satisfying `IsBuildHullStep A s s' b`.
-/
theorem exists_isBuildHullStep [WellFoundedLT m] {A : Finset (m → ℝ)} {s : BuildHullState m}
    {b : m → ℝ} (hinv : IsBuildHullInvariant A s) (hsF : s.barF.Nonempty) (hb : b ∈ s.barA) :
    ∃ s' : BuildHullState m, IsBuildHullStep A s s' b := by
  classical
  have hne : Nonempty s.barF := hsF.to_subtype
  obtain ⟨lam, δ, w, β, hprimal, hdual, -, -⟩ :=
    Convex.exists_isSlackSepPrimalOptimal_and_isSlackSepDualOptimal (fun i : s.barF ↦ i.1) b
  have hiff := isBuildHullStep_slackSep_primal_iff hprimal
  by_cases hδ : δ = 0
  · exact ⟨⟨s.barF, s.barA.erase b⟩, isBuildHullStep_iff.mpr ⟨hb, Or.inl ⟨hiff.1.mpr hδ, rfl⟩⟩⟩
  · have hb_not : b ∉ Convex.freeDisposabilityHull ℝ (s.barF : Set (m → ℝ)) :=
      hiff.2.mpr (hprimal.isFeasible.delta_nonneg.lt_of_ne' hδ)
    let a : ↥(A : Set (m → ℝ)) → (m → ℝ) := Subtype.val
    let F : Finset ↥(A : Set (m → ℝ)) := Finset.univ.filter (fun x ↦ x.1 ∈ s.barF)
    let j₀ : ↥(A : Set (m → ℝ)) := ⟨b, hinv.barA_subset hb⟩
    have hF_ne : F.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hsF
      exact ⟨⟨x₀, hinv.barF_subset hx₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
    have hF_img : a '' (F : Set ↥(A : Set (m → ℝ))) = (s.barF : Set (m → ℝ)) := by
      ext x; dsimp only [F, a]
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hinv.barF_subset hx⟩, hx, rfl⟩⟩
    have hjb_not : a j₀ ∉ Convex.freeDisposabilityHull ℝ (a '' (F : Set ↥(A : Set (m → ℝ)))) := by
      simpa only [j₀, a, hF_img] using hb_not
    have hdual' : Convex.IsSlackSepDualOptimal (fun i : F ↦ a i.1) (a j₀) w β := by
      rw [Convex.isSlackSepDualOptimal_iff]
      have hfeas_equiv : ∀ (w' : m → ℝ) (β' : ℝ),
          Convex.IsSlackSepDualFeasible (fun i : F ↦ a i.1) w' β' ↔
            Convex.IsSlackSepDualFeasible (fun i : s.barF ↦ i.1) w' β' := by
        intro w' β'; simp only [Convex.isSlackSepDualFeasible_iff]
        refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
        · exact h ⟨⟨i.1, hinv.barF_subset i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
        · exact h ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
      exact ⟨(hfeas_equiv w β).mpr hdual.isFeasible,
        fun w' β' h' ↦ hdual.le_of_feasible ((hfeas_equiv w' β').mp h')⟩
    obtain ⟨jStar, -, hjStar_not, -, hmax, hlex⟩ :=
      Convex.exists_hyperplane_translation_extremePoint hF_ne hjb_not hdual'
    let aStar : m → ℝ := jStar.1
    have haStar_barA : aStar ∈ s.barA := by
      by_contra hnot
      exact (by simpa only [aStar, a, hF_img] using hjStar_not :
        aStar ∉ Convex.freeDisposabilityHull ℝ (s.barF : Set (m → ℝ)))
        (hinv.mem_hull_of_notMem_barA jStar.2 hnot)
    exact ⟨⟨insert aStar s.barF, s.barA.erase aStar⟩, isBuildHullStep_iff.mpr
      ⟨hb, Or.inr ⟨hb_not, w, β, aStar, hdual, haStar_barA,
        fun x hx ↦ hmax ⟨x, hx⟩, fun x hx heq ↦ hlex ⟨x, hx⟩ heq, rfl⟩⟩⟩

/-- Any step `IsBuildHullStep A s s' b` preserves `IsBuildHullInvariant A`. -/
theorem isBuildHullStep_invariant [WellFoundedLT m] {A : Finset (m → ℝ)}
    {s s' : BuildHullState m} {b : m → ℝ}
    (hinv : IsBuildHullInvariant A s) (hstep : IsBuildHullStep A s s' b) :
    IsBuildHullInvariant A s' := by
  classical
  obtain ⟨-, (⟨hb_mem, rfl⟩ | ⟨hb_not, w, β, aStar, hdual, haStar, hmax, hlex, rfl⟩)⟩ :=
    isBuildHullStep_iff.mp hstep
  · refine ⟨hinv.barF_subset, (Finset.erase_subset b s.barA).trans hinv.barA_subset,
      hinv.disjoint.mono_right (Finset.erase_subset b s.barA),
      hinv.barF_subset_extremePoints, fun x hxA hx_not ↦ ?_⟩
    rcases eq_or_ne x b with rfl | hxb
    · exact hb_mem
    · exact hinv.mem_hull_of_notMem_barA hxA fun hx ↦ hx_not (Finset.mem_erase.mpr ⟨hxb, hx⟩)
  · have hsF : s.barF.Nonempty := nonempty_of_isSlackSepDualOptimal hdual
    have hne : Nonempty s.barF := hsF.to_subtype
    have hb_not' : b ∉ Convex.freeDisposabilityHull ℝ (Set.range fun i : s.barF ↦ i.1) := by
      rwa [range_coe_barF s]
    obtain ⟨hw_nn, -, -, -, -⟩ := hdual.separates_of_notMem hb_not'
    have haStar_A : aStar ∈ A := hinv.barA_subset haStar
    have haStar_ext :
        aStar ∈ extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) :=
      Convex.lexMax_mem_extremePoints_freeDisposabilityHull A.finite_toSet hw_nn
        (Finset.mem_coe.mpr haStar_A)
        (fun y hy ↦ hmax y (Finset.mem_coe.mp hy))
        (fun y hy heq ↦ hlex y (Finset.mem_coe.mp hy) heq)
    refine ⟨Finset.insert_subset_iff.mpr ⟨haStar_A, hinv.barF_subset⟩,
      (Finset.erase_subset aStar s.barA).trans hinv.barA_subset,
      Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase aStar s.barA,
        hinv.disjoint.mono_right (Finset.erase_subset aStar s.barA)⟩, ?_, fun x hxA hx_not ↦ ?_⟩
    · rw [Finset.coe_insert]; exact Set.insert_subset haStar_ext hinv.barF_subset_extremePoints
    · rcases eq_or_ne x aStar with rfl | hxa
      · exact Convex.mem_freeDisposabilityHull_of_mem
          (Finset.mem_coe.mpr (Finset.mem_insert_self _ s.barF))
      · exact Convex.freeDisposabilityHull_mono
          (Finset.coe_subset.mpr (Finset.subset_insert aStar s.barF))
          (hinv.mem_hull_of_notMem_barA hxA fun hx ↦ hx_not (Finset.mem_erase.mpr ⟨hxa, hx⟩))

/-- Every `BuildHull` step reduces `barA.card` by exactly `1`. -/
theorem isBuildHullStep_card_barA {A : Finset (m → ℝ)} {s s' : BuildHullState m} {b : m → ℝ}
    (hstep : IsBuildHullStep A s s' b) : s'.barA.card + 1 = s.barA.card := by
  classical
  obtain ⟨hb, (⟨-, rfl⟩ | ⟨-, -, -, _, -, haStar, -, -, rfl⟩)⟩ := isBuildHullStep_iff.mp hstep
  · exact Finset.card_erase_add_one hb
  · exact Finset.card_erase_add_one haStar

/-- Every `BuildHull` step preserves the existing partial frame (`s.barF ⊆ s'.barF`). -/
theorem isBuildHullStep_barF_subset {A : Finset (m → ℝ)} {s s' : BuildHullState m} {b : m → ℝ}
    (hstep : IsBuildHullStep A s s' b) : s.barF ⊆ s'.barF := by
  classical
  obtain ⟨-, (⟨-, rfl⟩ | ⟨-, -, -, aStar, -, -, -, -, rfl⟩)⟩ := isBuildHullStep_iff.mp hstep
  · exact Finset.Subset.rfl
  · exact Finset.subset_insert aStar s.barF

/-- Every `BuildHull` step shrinks the unclassified pool (`s'.barA ⊆ s.barA`). -/
lemma isBuildHullStep_barA_subset {A : Finset (m → ℝ)} {s s' : BuildHullState m} {b : m → ℝ}
    (hstep : IsBuildHullStep A s s' b) : s'.barA ⊆ s.barA := by
  classical
  obtain ⟨-, (⟨-, rfl⟩ | ⟨-, -, -, aStar, -, -, -, -, rfl⟩)⟩ := isBuildHullStep_iff.mp hstep
  · exact Finset.erase_subset b s.barA
  · exact Finset.erase_subset aStar s.barA

/-- In the interior branch (`b ∈ freeDisposabilityHull ℝ s.barF`), `barF` is unchanged; in the
translation branch (`b ∉ freeDisposabilityHull ℝ s.barF`), `barF.card` increases by `1`. -/
theorem isBuildHullStep_card_barF_eq {A : Finset (m → ℝ)} {s s' : BuildHullState m} {b : m → ℝ}
    (hinv : IsBuildHullInvariant A s) (hstep : IsBuildHullStep A s s' b) :
    (b ∈ Convex.freeDisposabilityHull ℝ (s.barF : Set (m → ℝ)) → s'.barF = s.barF) ∧
      (b ∉ Convex.freeDisposabilityHull ℝ (s.barF : Set (m → ℝ)) →
        s'.barF.card = s.barF.card + 1) := by
  classical
  obtain ⟨-, (⟨hb_mem, rfl⟩ | ⟨hb_not, -, -, aStar, -, haStar, -, -, rfl⟩)⟩ :=
    isBuildHullStep_iff.mp hstep
  · exact ⟨fun _ ↦ rfl, fun hnot ↦ absurd hb_mem hnot⟩
  · exact ⟨fun hmem ↦ absurd hmem hb_not,
      fun _ ↦ Finset.card_insert_of_notMem (Finset.disjoint_right.mp hinv.disjoint haStar)⟩

end OrderedStep

/-! ### 2. Full Traces and Observations 1–7 -/

section Traces

variable {m : Type*} [Fintype m] [LinearOrder m]

/-- A complete `T`-step execution trace `tr` of Procedure `BuildHull` starting from
`buildHullInit A F_hat`, taking valid steps `IsBuildHullStep` for `t < T`, and terminating with
`(tr T).barA = ∅`. -/
def IsBuildHullTrace (A F_hat : Finset (m → ℝ)) (tr : ℕ → BuildHullState m) (T : ℕ) : Prop :=
  tr 0 = buildHullInit A F_hat ∧
    (∀ t < T, ∃ b, IsBuildHullStep A (tr t) (tr (t + 1)) b) ∧ (tr T).barA = ∅

lemma isBuildHullTrace_def (A F_hat : Finset (m → ℝ)) (tr : ℕ → BuildHullState m) (T : ℕ) :
    IsBuildHullTrace A F_hat tr T = (tr 0 = buildHullInit A F_hat ∧
      (∀ t < T, ∃ b, IsBuildHullStep A (tr t) (tr (t + 1)) b) ∧ (tr T).barA = ∅) := rfl

@[simp, grind =]
lemma isBuildHullTrace_iff {A F_hat : Finset (m → ℝ)} {tr : ℕ → BuildHullState m} {T : ℕ} :
    IsBuildHullTrace A F_hat tr T ↔ tr 0 = buildHullInit A F_hat ∧
      (∀ t < T, ∃ b, IsBuildHullStep A (tr t) (tr (t + 1)) b) ∧ (tr T).barA = ∅ := Iff.rfl

/-- Along any valid `BuildHull` trace initialized from an extreme subset `F_hat ⊆ A`, every state
`tr t` (`t ≤ T`) satisfies `IsBuildHullInvariant A`. -/
theorem isBuildHullTrace_invariant [WellFoundedLT m] {A F_hat : Finset (m → ℝ)}
    {tr : ℕ → BuildHullState m} {T : ℕ} (hF_sub : F_hat ⊆ A)
    (hF_ext : (F_hat : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))))
    (htrace : IsBuildHullTrace A F_hat tr T) : ∀ t ≤ T, IsBuildHullInvariant A (tr t) := by
  intro t ht
  induction t with
  | zero => rw [htrace.1]; exact isBuildHullInvariant_init hF_sub hF_ext
  | succ t ih =>
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    obtain ⟨b, hb⟩ := htrace.2.1 t ht_lt
    exact isBuildHullStep_invariant (ih ht_lt.le) hb

/-- **Observation 1 (Nested Frame Subsets)**: along any valid `BuildHull` trace, the partial frames
`barF` form a nested chain `(tr t₁).barF ⊆ (tr t₂).barF` for `t₁ ≤ t₂ ≤ T`. -/
theorem isBuildHullTrace_barF_mono {A F_hat : Finset (m → ℝ)} {tr : ℕ → BuildHullState m} {T : ℕ}
    (htrace : IsBuildHullTrace A F_hat tr T) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2T : t₂ ≤ T) :
    (tr t₁).barF ⊆ (tr t₂).barF := by
  induction t₂ with
  | zero => obtain rfl := Nat.le_zero.mp h12; exact Finset.Subset.rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact Finset.Subset.rfl
    · have hk_lt : k < T := Nat.lt_of_succ_le h2T
      obtain ⟨b, hb⟩ := htrace.2.1 k hk_lt
      exact (ih (Nat.le_of_lt_succ hlt) hk_lt.le).trans (isBuildHullStep_barF_subset hb)

/-- Along any valid `BuildHull` trace, `(tr t).barA.card + t = A.card - F_hat.card` for all
`t ≤ T`. -/
theorem isBuildHullTrace_card_barA {A F_hat : Finset (m → ℝ)} {tr : ℕ → BuildHullState m} {T : ℕ}
    (hF_sub : F_hat ⊆ A) (htrace : IsBuildHullTrace A F_hat tr T) :
    ∀ t ≤ T, (tr t).barA.card + t = A.card - F_hat.card := by
  classical
  intro t ht
  induction t with
  | zero => rw [add_zero, htrace.1, buildHullInit_barA, Finset.card_sdiff_of_subset hF_sub]
  | succ k ih =>
    have hk_lt : k < T := Nat.lt_of_succ_le ht
    obtain ⟨b, hb⟩ := htrace.2.1 k hk_lt
    have hstep_card := isBuildHullStep_card_barA hb
    have hk_card := ih hk_lt.le
    omega

/-- **Observation 3 (Deterministic Iteration Count)**: any valid `BuildHull` trace terminates in
exactly `T = A.card - F_hat.card` (`n - m̂`) iterations. -/
theorem isBuildHullTrace_length_eq {A F_hat : Finset (m → ℝ)} {tr : ℕ → BuildHullState m} {T : ℕ}
    (hF_sub : F_hat ⊆ A) (htrace : IsBuildHullTrace A F_hat tr T) : T = A.card - F_hat.card := by
  have hT := isBuildHullTrace_card_barA hF_sub htrace T le_rfl
  rw [htrace.2.2, Finset.card_empty, zero_add] at hT
  exact hT

/-- **Table 3 Specialization**: when initialized with a single extreme element (`F_hat.card = 1`),
Procedure `BuildHull` performs `A.card - 1` (`n - 1`) iterations. -/
theorem isBuildHullTrace_length_eq_of_card_eq_one {A F_hat : Finset (m → ℝ)}
    {tr : ℕ → BuildHullState m} {T : ℕ} (hF_sub : F_hat ⊆ A) (hF_card : F_hat.card = 1)
    (htrace : IsBuildHullTrace A F_hat tr T) : T = A.card - 1 := by
  rw [isBuildHullTrace_length_eq hF_sub htrace, hF_card]

/-- **Observations 1 & 5 (Exact Frame Termination)**: upon termination at `T`, `(tr T).barF`
coincides with the minimal frame `extremePoints ℝ (freeDisposabilityHull ℝ A)` (and equals
`frameFinset A`). -/
theorem isBuildHullTrace_terminates_frame [WellFoundedLT m] {A F_hat : Finset (m → ℝ)}
    {tr : ℕ → BuildHullState m} {T : ℕ} (hF_sub : F_hat ⊆ A)
    (hF_ext : (F_hat : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))))
    (htrace : IsBuildHullTrace A F_hat tr T) :
    ((tr T).barF : Set (m → ℝ)) =
        extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) ∧
      (tr T).barF = frameFinset A := by
  have hinvT := isBuildHullTrace_invariant hF_sub hF_ext htrace T le_rfl
  have hA_sub_hull : (A : Set (m → ℝ)) ⊆
      Convex.freeDisposabilityHull ℝ ((tr T).barF : Set (m → ℝ)) := fun x hx ↦
    hinvT.mem_hull_of_notMem_barA (Finset.mem_coe.mp hx) (htrace.2.2 ▸ Finset.notMem_empty x)
  have hhull_eq :
      Convex.freeDisposabilityHull ℝ ((tr T).barF : Set (m → ℝ)) =
        Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ)) :=
    Subset.antisymm (Convex.freeDisposabilityHull_mono (Finset.coe_subset.mpr hinvT.barF_subset))
      (Convex.freeDisposabilityHull_subset_iff.mpr hA_sub_hull)
  have hset_eq : ((tr T).barF : Set (m → ℝ)) =
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))) :=
    Subset.antisymm hinvT.barF_subset_extremePoints
      (Convex.extremePoints_subset_of_freeDisposabilityHull_eq hhull_eq)
  refine ⟨hset_eq, ?_⟩
  ext x; rw [← Finset.mem_coe, hset_eq]; exact mem_frameFinset_iff.symm

/-- **Observation 7 (Exact Count of Hyperplane-Translation Iterations)**: along any valid
`BuildHull` trace, the exact number of iterations that augment `barF` (i.e., require hyperplane
translation) equals `(frameFinset A).card - F_hat.card` (`|F| - m̂`). -/
theorem isBuildHullTrace_translation_count [WellFoundedLT m] [DecidableEq (m → ℝ)]
    {A F_hat : Finset (m → ℝ)} {tr : ℕ → BuildHullState m} {T : ℕ}
    (hF_sub : F_hat ⊆ A)
    (hF_ext : (F_hat : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))))
    (htrace : IsBuildHullTrace A F_hat tr T) :
    ((Finset.range T).filter (fun t ↦ (tr t).barF ≠ (tr (t + 1)).barF)).card =
      (frameFinset A).card - F_hat.card := by
  have hcount : ∀ t ≤ T,
      ((Finset.range t).filter (fun k ↦ (tr k).barF ≠ (tr (k + 1)).barF)).card + F_hat.card =
        (tr t).barF.card := by
    intro t ht
    induction t with
    | zero =>
      rw [Finset.range_zero, Finset.filter_empty, Finset.card_empty, zero_add, htrace.1,
        buildHullInit_barF]
    | succ k ih =>
      have hk_lt : k < T := Nat.lt_of_succ_le ht
      obtain ⟨b, hb⟩ := htrace.2.1 k hk_lt
      have hcard_F :=
        isBuildHullStep_card_barF_eq (isBuildHullTrace_invariant hF_sub hF_ext htrace k hk_lt.le) hb
      have ih_k := ih hk_lt.le
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hmem : b ∈ Convex.freeDisposabilityHull ℝ ((tr k).barF : Set (m → ℝ))
      · have hbarF_eq : (tr (k + 1)).barF = (tr k).barF := hcard_F.1 hmem
        split_ifs with h_eq
        · exact absurd hbarF_eq.symm h_eq
        · rw [hbarF_eq]; exact ih_k
      · have hbarF_card : (tr (k + 1)).barF.card = (tr k).barF.card + 1 := hcard_F.2 hmem
        have hk_not_mem : k ∉ (Finset.range k).filter (fun j ↦ (tr j).barF ≠ (tr (j + 1)).barF) :=
          fun h ↦ Finset.notMem_range_self (Finset.mem_filter.mp h).1
        split_ifs with h_eq
        · rw [Finset.card_insert_of_notMem hk_not_mem, hbarF_card]; omega
        · exact absurd (fun heq ↦ by rw [heq] at hbarF_card; omega) h_eq
  have hT := hcount T le_rfl
  rw [(isBuildHullTrace_terminates_frame hF_sub hF_ext htrace).2] at hT
  omega

/-- **LP Size Bounds (Section 3.2, line 574)**: at every iteration `t ≤ T`, the LP size
`(tr t).barF.card` is bounded between `F_hat.card` and `(frameFinset A).card`. -/
theorem isBuildHullTrace_lp_size_bounds [WellFoundedLT m] {A F_hat : Finset (m → ℝ)}
    {tr : ℕ → BuildHullState m} {T : ℕ} (hF_sub : F_hat ⊆ A)
    (hF_ext : (F_hat : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))))
    (htrace : IsBuildHullTrace A F_hat tr T) :
    ∀ t ≤ T, F_hat.card ≤ (tr t).barF.card ∧ (tr t).barF.card ≤ (frameFinset A).card := by
  intro t ht
  have h0t := isBuildHullTrace_barF_mono htrace (Nat.zero_le t) ht
  have htT := isBuildHullTrace_barF_mono htrace ht le_rfl
  rw [htrace.1, buildHullInit_barF] at h0t
  rw [(isBuildHullTrace_terminates_frame hF_sub hF_ext htrace).2] at htT
  exact ⟨Finset.card_le_card h0t, Finset.card_le_card htT⟩

/-- **LP Size Stabilization (Section 3.2, line 575)**: once `(tr t₀).barF.card` reaches
`(frameFinset A).card`, all subsequent iterations `t ∈ [t₀, T]` solve LPs of fixed size
`(frameFinset A).card`. -/
theorem isBuildHullTrace_lp_size_stabilizes [WellFoundedLT m] {A F_hat : Finset (m → ℝ)}
    {tr : ℕ → BuildHullState m} {T : ℕ} (hF_sub : F_hat ⊆ A)
    (hF_ext : (F_hat : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))))
    (htrace : IsBuildHullTrace A F_hat tr T)
    {t₀ : ℕ} (hfull : (tr t₀).barF.card = (frameFinset A).card) :
    ∀ t, t₀ ≤ t → t ≤ T → (tr t).barF.card = (frameFinset A).card := by
  intro t ht₀t htT
  have hle1 : (frameFinset A).card ≤ (tr t).barF.card :=
    hfull ▸ Finset.card_le_card (isBuildHullTrace_barF_mono htrace ht₀t htT)
  have hle2 := (isBuildHullTrace_lp_size_bounds hF_sub hF_ext htrace t htT).2
  exact le_antisymm hle2 hle1

end Traces

/-! ### 3. Constructive Execution with Pre-Score Ordering and 5-DMU Witness -/

section PrescoreTrace

/-- Deterministic pre-score test-point selector: chooses an element `b ∈ s.barA` minimizing
`prescore` whenever `s.barA.Nonempty`, and `0` otherwise. -/
noncomputable def buildHullPrescoreChoice {m : Type*} (prescore : (m → ℝ) → ℝ)
    (s : BuildHullState m) : m → ℝ :=
  if hA : s.barA.Nonempty then (Finset.exists_min_image s.barA prescore hA).choose else 0

lemma buildHullPrescoreChoice_def {m : Type*} (prescore : (m → ℝ) → ℝ) (s : BuildHullState m) :
    buildHullPrescoreChoice prescore s =
      if hA : s.barA.Nonempty then (Finset.exists_min_image s.barA prescore hA).choose else 0 :=
  rfl

/-- Whenever `s.barA` is nonempty, `buildHullPrescoreChoice prescore s` belongs to `s.barA`. -/
lemma buildHullPrescoreChoice_mem {m : Type*} {prescore : (m → ℝ) → ℝ} {s : BuildHullState m}
    (hA : s.barA.Nonempty) : buildHullPrescoreChoice prescore s ∈ s.barA := by
  simp only [buildHullPrescoreChoice_def, hA, ↓reduceDIte]
  exact (Finset.exists_min_image s.barA prescore hA).choose_spec.1

/-- Whenever `s.barA` is nonempty, `buildHullPrescoreChoice prescore s` minimizes `prescore` over
`s.barA`. -/
lemma buildHullPrescoreChoice_min {m : Type*} {prescore : (m → ℝ) → ℝ} {s : BuildHullState m}
    (hA : s.barA.Nonempty) {y : m → ℝ} (hy : y ∈ s.barA) :
    prescore (buildHullPrescoreChoice prescore s) ≤ prescore y := by
  simp only [buildHullPrescoreChoice_def, hA, ↓reduceDIte]
  exact (Finset.exists_min_image s.barA prescore hA).choose_spec.2 y hy

section PrescoreOrdered

variable {m : Type*} [Fintype m] [LinearOrder m]

/-- Deterministic transition function advancing `s` by one `IsBuildHullStep` testing
`buildHullPrescoreChoice prescore s` when a valid step exists. -/
noncomputable def buildHullStepNext (A : Finset (m → ℝ)) (prescore : (m → ℝ) → ℝ)
    (s : BuildHullState m) : BuildHullState m := by
  classical
  let b := buildHullPrescoreChoice prescore s
  exact if h : ∃ s', IsBuildHullStep A s s' b then h.choose else s

lemma buildHullStepNext_def (A : Finset (m → ℝ)) (prescore : (m → ℝ) → ℝ)
    (s : BuildHullState m) :
    buildHullStepNext A prescore s = by
      classical
      let b := buildHullPrescoreChoice prescore s
      exact if h : ∃ s', IsBuildHullStep A s s' b then h.choose else s := rfl

/-- Constructive `BuildHull` execution trace initialized at `buildHullInit A F_hat` and
iteratively testing `barA` elements of minimal `prescore` (Section 4.2, lines 618–620). -/
noncomputable def buildHullPrescoreTrace (A F_hat : Finset (m → ℝ)) (prescore : (m → ℝ) → ℝ) :
    ℕ → BuildHullState m
  | 0 => buildHullInit A F_hat
  | t + 1 => buildHullStepNext A prescore (buildHullPrescoreTrace A F_hat prescore t)

@[simp, grind =]
lemma buildHullPrescoreTrace_zero (A F_hat : Finset (m → ℝ)) (prescore : (m → ℝ) → ℝ) :
    buildHullPrescoreTrace A F_hat prescore 0 = buildHullInit A F_hat := rfl

@[simp, grind =]
lemma buildHullPrescoreTrace_succ (A F_hat : Finset (m → ℝ)) (prescore : (m → ℝ) → ℝ) (t : ℕ) :
    buildHullPrescoreTrace A F_hat prescore (t + 1) =
      buildHullStepNext A prescore (buildHullPrescoreTrace A F_hat prescore t) := rfl

private lemma buildHullStepNext_step_of_exists {A : Finset (m → ℝ)} {prescore : (m → ℝ) → ℝ}
    {s : BuildHullState m}
    (hex : ∃ s', IsBuildHullStep A s s' (buildHullPrescoreChoice prescore s)) :
    IsBuildHullStep A s (buildHullStepNext A prescore s)
      (buildHullPrescoreChoice prescore s) := by
  classical
  rw [buildHullStepNext_def]
  change IsBuildHullStep A s
    (if h : ∃ s', IsBuildHullStep A s s' (buildHullPrescoreChoice prescore s)
      then h.choose else s) _
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

private lemma buildHullPrescoreTrace_aux [WellFoundedLT m] (A F_hat : Finset (m → ℝ))
    (prescore : (m → ℝ) → ℝ) (hF_ne : F_hat.Nonempty) (hF_sub : F_hat ⊆ A)
    (hF_ext : (F_hat : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ)))) :
    ∀ t ≤ A.card - F_hat.card,
      IsBuildHullInvariant A (buildHullPrescoreTrace A F_hat prescore t) ∧
      (buildHullPrescoreTrace A F_hat prescore t).barF.Nonempty ∧
      (buildHullPrescoreTrace A F_hat prescore t).barA.card + t = A.card - F_hat.card := by
  classical
  intro t ht
  induction t with
  | zero =>
    rw [buildHullPrescoreTrace_zero]
    exact ⟨isBuildHullInvariant_init hF_sub hF_ext, by simpa,
      by rw [add_zero, buildHullInit_barA, Finset.card_sdiff_of_subset hF_sub]⟩
  | succ k ih =>
    have hk_lt : k < A.card - F_hat.card := Nat.lt_of_succ_le ht
    obtain ⟨hinv_k, hneF_k, hcard_k⟩ := ih hk_lt.le
    have hneA_k : (buildHullPrescoreTrace A F_hat prescore k).barA.Nonempty := by
      rw [← Finset.card_pos]; omega
    have hstep_k : IsBuildHullStep A (buildHullPrescoreTrace A F_hat prescore k)
        (buildHullPrescoreTrace A F_hat prescore (k + 1))
        (buildHullPrescoreChoice prescore (buildHullPrescoreTrace A F_hat prescore k)) := by
      rw [buildHullPrescoreTrace_succ]
      exact buildHullStepNext_step_of_exists
        (exists_isBuildHullStep hinv_k hneF_k
          (buildHullPrescoreChoice_mem (prescore := prescore) hneA_k))
    have hsc := isBuildHullStep_card_barA hstep_k
    exact ⟨isBuildHullStep_invariant hinv_k hstep_k,
      hneF_k.mono (isBuildHullStep_barF_subset hstep_k), by omega⟩

private lemma buildHullPrescoreTrace_step_lt [WellFoundedLT m] {A F_hat : Finset (m → ℝ)}
    (prescore : (m → ℝ) → ℝ) (hF_ne : F_hat.Nonempty) (hF_sub : F_hat ⊆ A)
    (hF_ext : (F_hat : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))))
    {t : ℕ} (ht : t < A.card - F_hat.card) :
    IsBuildHullStep A (buildHullPrescoreTrace A F_hat prescore t)
      (buildHullPrescoreTrace A F_hat prescore (t + 1))
      (buildHullPrescoreChoice prescore (buildHullPrescoreTrace A F_hat prescore t)) := by
  obtain ⟨hinv, hneF, hcard⟩ :=
    buildHullPrescoreTrace_aux A F_hat prescore hF_ne hF_sub hF_ext t ht.le
  have hneA : (buildHullPrescoreTrace A F_hat prescore t).barA.Nonempty := by
    rw [← Finset.card_pos]; omega
  rw [buildHullPrescoreTrace_succ]
  exact buildHullStepNext_step_of_exists
    (exists_isBuildHullStep hinv hneF (buildHullPrescoreChoice_mem (prescore := prescore) hneA))

/-- **Constructive Pre-Score Trace Correctness**: initialized with a nonempty extreme subset
`F_hat ⊆ A`, `buildHullPrescoreTrace A F_hat prescore` forms a complete `BuildHull` trace of
length `A.card - F_hat.card`. -/
theorem buildHullPrescoreTrace_isTrace [WellFoundedLT m] {A F_hat : Finset (m → ℝ)}
    (prescore : (m → ℝ) → ℝ) (hF_ne : F_hat.Nonempty) (hF_sub : F_hat ⊆ A)
    (hF_ext : (F_hat : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ)))) :
    IsBuildHullTrace A F_hat (buildHullPrescoreTrace A F_hat prescore) (A.card - F_hat.card) := by
  refine ⟨rfl, fun t ht ↦ ⟨buildHullPrescoreChoice prescore _,
    buildHullPrescoreTrace_step_lt prescore hF_ne hF_sub hF_ext ht⟩, ?_⟩
  have hT := (buildHullPrescoreTrace_aux A F_hat prescore hF_ne hF_sub hF_ext
    (A.card - F_hat.card) le_rfl).2.2
  exact Finset.card_eq_zero.mp (by omega)

/-- **Ascending Pre-Score Processing Order (Section 4.2, lines 618–620)**: along
`buildHullPrescoreTrace`, selected test points are processed in nondecreasing order of `prescore`
for all `t₁ ≤ t₂ < A.card - F_hat.card`. -/
theorem buildHullPrescoreTrace_prescore_mono [WellFoundedLT m] {A F_hat : Finset (m → ℝ)}
    (prescore : (m → ℝ) → ℝ) (hF_ne : F_hat.Nonempty) (hF_sub : F_hat ⊆ A)
    (hF_ext : (F_hat : Set (m → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (A : Set (m → ℝ))))
    {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2T : t₂ < A.card - F_hat.card) :
    prescore (buildHullPrescoreChoice prescore (buildHullPrescoreTrace A F_hat prescore t₁)) ≤
      prescore (buildHullPrescoreChoice prescore (buildHullPrescoreTrace A F_hat prescore t₂)) := by
  have haux := buildHullPrescoreTrace_aux A F_hat prescore hF_ne hF_sub hF_ext
  have hbarA_mono : ∀ a b : ℕ, a ≤ b → b ≤ A.card - F_hat.card →
      (buildHullPrescoreTrace A F_hat prescore b).barA ⊆
        (buildHullPrescoreTrace A F_hat prescore a).barA := by
    intro a b hab hbT
    induction b with
    | zero => obtain rfl := Nat.le_zero.mp hab; exact Finset.Subset.rfl
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact Finset.Subset.rfl
      · have hk_lt : k < A.card - F_hat.card := Nat.lt_of_succ_le hbT
        exact (isBuildHullStep_barA_subset
          (buildHullPrescoreTrace_step_lt prescore hF_ne hF_sub hF_ext hk_lt)).trans
          (ih (Nat.le_of_lt_succ hlt) hk_lt.le)
  have hne1 : (buildHullPrescoreTrace A F_hat prescore t₁).barA.Nonempty := by
    have hc := (haux t₁ (lt_of_le_of_lt h12 h2T).le).2.2; rw [← Finset.card_pos]; omega
  have hne2 : (buildHullPrescoreTrace A F_hat prescore t₂).barA.Nonempty := by
    have hc := (haux t₂ h2T.le).2.2; rw [← Finset.card_pos]; omega
  exact buildHullPrescoreChoice_min hne1
    (hbarA_mono t₁ t₂ h12 h2T.le (buildHullPrescoreChoice_mem hne2))

end PrescoreOrdered

end PrescoreTrace

/-! ### 4. Benchmark Instantiation on the 5-DMU Dataset -/

section BenchmarkWitness

private def toLexPt (x : Fin 1 ⊕ Fin 1 → ℝ) : Fin 1 ⊕ₗ Fin 1 → ℝ := fun k ↦ x (ofLex k)
private def ofLexPt (y : Fin 1 ⊕ₗ Fin 1 → ℝ) : Fin 1 ⊕ Fin 1 → ℝ := fun k ↦ y (toLex k)

private lemma toLexPt_injective : Function.Injective toLexPt :=
  fun _ _ h ↦ congrArg ofLexPt h

private lemma toLexPt_le_iff {x y : Fin 1 ⊕ Fin 1 → ℝ} : toLexPt x ≤ toLexPt y ↔ x ≤ y :=
  ⟨fun h k ↦ h (toLex k), fun h k ↦ h (ofLex k)⟩

private lemma benchmarkFinsetLex_eq_image :
    benchmarkFinsetLex = by classical exact Finset.univ.image benchmarkPointLex := by
  classical
  ext x
  constructor <;> intro hx <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx <;>
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

private lemma coe_benchmarkFinsetLex_eq_image :
    (benchmarkFinsetLex : Set (Fin 1 ⊕ₗ Fin 1 → ℝ)) = toLexPt '' Set.range benchmarkPoint := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact ⟨benchmarkPoint i, Set.mem_range_self i, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private lemma toLexPt_image_convexHull (S : Set (Fin 1 ⊕ Fin 1 → ℝ)) :
    toLexPt '' convexHull ℝ S = convexHull ℝ (toLexPt '' S) := by
  refine Subset.antisymm ?_ (convexHull_min (Set.image_mono (subset_convexHull ℝ S)) ?_)
  · rw [Set.image_subset_iff]
    exact convexHull_min (fun x hx ↦ subset_convexHull ℝ (toLexPt '' S) ⟨x, hx, rfl⟩)
      fun _ hx _ hy _ _ ha hb hab ↦ convex_convexHull ℝ (toLexPt '' S) hx hy ha hb hab
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    exact ⟨a • x + b • y, convex_convexHull ℝ S hx hy ha hb hab, rfl⟩

private lemma toLexPt_image_freeDisposabilityHull (S : Set (Fin 1 ⊕ Fin 1 → ℝ)) :
    toLexPt '' Convex.freeDisposabilityHull ℝ S =
      Convex.freeDisposabilityHull ℝ (toLexPt '' S) := by
  ext z
  simp only [Set.mem_image, Convex.mem_freeDisposabilityHull_iff]
  constructor
  · rintro ⟨w, ⟨y, hy, hwy⟩, rfl⟩
    exact ⟨toLexPt y, (toLexPt_image_convexHull S).subset ⟨y, hy, rfl⟩, toLexPt_le_iff.mpr hwy⟩
  · rintro ⟨y, hy, hzy⟩
    rw [← toLexPt_image_convexHull S] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    exact ⟨ofLexPt z, ⟨u, hu, toLexPt_le_iff.mp hzy⟩, rfl⟩

private lemma toLexPt_mem_extremePoints_iff {S : Set (Fin 1 ⊕ Fin 1 → ℝ)} {x : Fin 1 ⊕ Fin 1 → ℝ} :
    toLexPt x ∈ extremePoints ℝ (Convex.freeDisposabilityHull ℝ (toLexPt '' S)) ↔
      x ∈ extremePoints ℝ (Convex.freeDisposabilityHull ℝ S) := by
  rw [← toLexPt_image_freeDisposabilityHull S]
  simp only [mem_extremePoints_iff_left, Set.mem_image]
  constructor
  · rintro ⟨⟨y, hy, hyx⟩, hext⟩
    obtain rfl := toLexPt_injective hyx
    refine ⟨hy, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩
    have hseg : toLexPt y ∈ openSegment ℝ (toLexPt x₁) (toLexPt x₂) :=
      ⟨a, b, ha, hb, hab, by change toLexPt (a • x₁ + b • x₂) = toLexPt y; rw [hmix]⟩
    exact toLexPt_injective (hext (toLexPt x₁) ⟨x₁, hx₁, rfl⟩ (toLexPt x₂) ⟨x₂, hx₂, rfl⟩ hseg)
  · rintro ⟨hx, hext⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ ⟨a, b, ha, hb, hab, hmix⟩
    exact congrArg toLexPt (hext x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, toLexPt_injective hmix⟩)

private lemma benchmarkPointLex_eq_vec (i : Fin 5) :
    (benchmarkPointLex i (toLex (.inl 0)), benchmarkPointLex i (toLex (.inr 0))) =
      match i with
      | 0 => (-1, 1) | 1 => (-2, 3) | 2 => (-3, 3) | 3 => (-(3 / 2 : ℝ), 2) | 4 => (-2, 2) := by
  fin_cases i <;> rfl

private lemma benchmarkPointLex_injective : Function.Injective benchmarkPointLex := by
  intro i j hij
  have hi := benchmarkPointLex_eq_vec i
  have hj := benchmarkPointLex_eq_vec j
  have hinl : benchmarkPointLex i (toLex (.inl 0)) = benchmarkPointLex j (toLex (.inl 0)) :=
    congrFun hij _
  have hinr : benchmarkPointLex i (toLex (.inr 0)) = benchmarkPointLex j (toLex (.inr 0)) :=
    congrFun hij _
  fin_cases i <;> fin_cases j <;> simp only at hi hj <;> first
    | rfl
    | (exfalso; linarith [(Prod.ext_iff.mp hi).1, (Prod.ext_iff.mp hi).2,
        (Prod.ext_iff.mp hj).1, (Prod.ext_iff.mp hj).2])

private lemma benchmarkPointLex_extreme_iff (i : Fin 5) :
    benchmarkPointLex i ∈
        extremePoints ℝ (Convex.freeDisposabilityHull ℝ (benchmarkFinsetLex : Set _)) ↔
      i = 0 ∨ i = 1 := by
  rw [coe_benchmarkFinsetLex_eq_image]
  change toLexPt (benchmarkPoint i) ∈
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (toLexPt '' Set.range benchmarkPoint)) ↔
    i = 0 ∨ i = 1
  rw [toLexPt_mem_extremePoints_iff]
  have hnot2 : benchmarkPoint 2 ∉
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (Set.range benchmarkPoint)) := fun h ↦
    benchmarkPoint_two_frontier_not_paretoEfficient.2
      (extremePoints_freeDisposabilityHull_subset_paretoEfficient h)
  have hnot4 : benchmarkPoint 4 ∉
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (Set.range benchmarkPoint)) := fun h ↦
    (Convex.extremePoints_freeDisposabilityHull_subset_frontier
      (Set.finite_range benchmarkPoint) h).2 benchmarkPoint_four_mem_interior
  fin_cases i
  · exact iff_of_true benchmarkPoint_zero_mem_extremePoints (Or.inl rfl)
  · exact iff_of_true benchmarkPoint_one_mem_extremePoints (Or.inr rfl)
  · exact iff_of_false hnot2 (by decide)
  · exact iff_of_false benchmarkPoint_three_classification.2.2 (by decide)
  · exact iff_of_false hnot4 (by decide)

/-- On `benchmarkFinsetLex`, the dataset cardinality is `5` and its exact frame `frameFinset` is
`{benchmarkPointLex 0, benchmarkPointLex 1}` (cardinality `2`). -/
theorem frameFinset_benchmark :
    benchmarkFinsetLex.card = 5 ∧
      frameFinset benchmarkFinsetLex = {benchmarkPointLex 0, benchmarkPointLex 1} ∧
      (frameFinset benchmarkFinsetLex).card = 2 := by
  classical
  have hcard5 : benchmarkFinsetLex.card = 5 := by
    rw [benchmarkFinsetLex_eq_image,
      Finset.card_image_of_injective _ benchmarkPointLex_injective, Finset.card_fin]
  have hframe : frameFinset benchmarkFinsetLex = {benchmarkPointLex 0, benchmarkPointLex 1} := by
    ext x
    simp only [mem_frameFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp
        (Finset.mem_coe.mp (Convex.extremePoints_freeDisposabilityHull_subset _ hx))
      exact ((benchmarkPointLex_extreme_iff i).mp hx).imp
        (congrArg benchmarkPointLex) (congrArg benchmarkPointLex)
    · rintro (rfl | rfl)
      · exact (benchmarkPointLex_extreme_iff 0).mpr (Or.inl rfl)
      · exact (benchmarkPointLex_extreme_iff 1).mpr (Or.inr rfl)
  have hne : benchmarkPointLex 0 ≠ benchmarkPointLex 1 :=
    benchmarkPointLex_injective.ne (by decide)
  exact ⟨hcard5, hframe, by rw [hframe, Finset.card_pair hne]⟩

/-- **Benchmark Instantiation with Dimension Sorting (Section 4.2 & Table 3)**: initializing
`buildHullPrescoreTrace` on `benchmarkFinsetLex` with `dimSortFrame benchmarkFinsetLex` (size `2`)
yields a valid `3`-step (`5 - 2`) trace ending at `{benchmarkPointLex 0, benchmarkPointLex 1}` with
`0` hyperplane-translation iterations. -/
theorem buildHull_benchmark_dimSort (prescore : (Fin 1 ⊕ₗ Fin 1 → ℝ) → ℝ) :
    let F_hat := dimSortFrame benchmarkFinsetLex
    let tr := buildHullPrescoreTrace benchmarkFinsetLex F_hat prescore
    IsBuildHullTrace benchmarkFinsetLex F_hat tr 3 ∧
      (tr 3).barF = {benchmarkPointLex 0, benchmarkPointLex 1} ∧
      ((Finset.range 3).filter (fun t ↦ (tr t).barF ≠ (tr (t + 1)).barF)).card = 0 := by
  intro F_hat tr
  have hds := dimSortFrame_benchmark
  have hne : F_hat.Nonempty := ⟨benchmarkPointLex 0, hds.1⟩
  have hsub : F_hat ⊆ benchmarkFinsetLex := dimSortFrame_subset benchmarkFinsetLex
  have hext : (F_hat : Set (Fin 1 ⊕ₗ Fin 1 → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (benchmarkFinsetLex : Set _)) :=
    dimSortFrame_subset_extremePoints benchmarkFinsetLex
  have hlen : benchmarkFinsetLex.card - F_hat.card = 3 := by rw [frameFinset_benchmark.1, hds.2.2.2]
  have htr : IsBuildHullTrace benchmarkFinsetLex F_hat tr 3 := by
    simpa only [hlen] using buildHullPrescoreTrace_isTrace prescore hne hsub hext
  have hterm := (isBuildHullTrace_terminates_frame hsub hext htr).2
  rw [frameFinset_benchmark.2.1] at hterm
  have htrans := isBuildHullTrace_translation_count hsub hext htr
  rw [frameFinset_benchmark.2.2, hds.2.2.2] at htrans
  exact ⟨htr, hterm, htrans⟩

/-- **Benchmark Instantiation with Singleton Frame (Table 3 & Observation 7)**: initializing
`buildHullPrescoreTrace` on `benchmarkFinsetLex` with `{benchmarkPointLex 0}` (size `1`) produces
a valid `4`-step (`5 - 1`) trace with `1` hyperplane-translation iteration (`2 - 1`), terminating
at `{benchmarkPointLex 0, benchmarkPointLex 1}`. -/
theorem buildHull_benchmark_singleton (prescore : (Fin 1 ⊕ₗ Fin 1 → ℝ) → ℝ) :
    let F_hat : Finset (Fin 1 ⊕ₗ Fin 1 → ℝ) := {benchmarkPointLex 0}
    let tr := buildHullPrescoreTrace benchmarkFinsetLex F_hat prescore
    IsBuildHullTrace benchmarkFinsetLex F_hat tr 4 ∧
      (tr 4).barF = {benchmarkPointLex 0, benchmarkPointLex 1} ∧
      ((Finset.range 4).filter (fun t ↦ (tr t).barF ≠ (tr (t + 1)).barF)).card = 1 := by
  intro F_hat tr
  have hne : F_hat.Nonempty := Finset.singleton_nonempty (benchmarkPointLex 0)
  have hsub : F_hat ⊆ benchmarkFinsetLex :=
    Finset.singleton_subset_iff.mpr (dimSortFrame_subset _ dimSortFrame_benchmark.1)
  have hext : (F_hat : Set (Fin 1 ⊕ₗ Fin 1 → ℝ)) ⊆
      extremePoints ℝ (Convex.freeDisposabilityHull ℝ (benchmarkFinsetLex : Set _)) := by
    rw [Finset.coe_singleton, Set.singleton_subset_iff]
    exact (benchmarkPointLex_extreme_iff 0).mpr (Or.inl rfl)
  have hcard1 : F_hat.card = 1 := Finset.card_singleton _
  have hlen : benchmarkFinsetLex.card - F_hat.card = 4 := by rw [frameFinset_benchmark.1, hcard1]
  have htr : IsBuildHullTrace benchmarkFinsetLex F_hat tr 4 := by
    have htr' := buildHullPrescoreTrace_isTrace prescore hne hsub hext; rwa [hlen] at htr'
  have hterm := (isBuildHullTrace_terminates_frame hsub hext htr).2
  rw [frameFinset_benchmark.2.1] at hterm
  have htrans := isBuildHullTrace_translation_count hsub hext htr
  rw [frameFinset_benchmark.2.2, hcard1] at htrans
  exact ⟨htr, hterm, htrans⟩

end BenchmarkWitness

end DEA

end Papers.arxiv_2407_15585
