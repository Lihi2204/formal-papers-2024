module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   "Redundancy Is All You Need (for CSP Sparsification)", arXiv:2411.03451 (v2),
   https://arxiv.org/abs/2411.03451. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CSPs, Non-Linear Boolean Codes, Weighted Sparsification, and Chain Length

Foundational definitions, bridges, and structural inequalities for `arXiv:2411.03451v2` (*Redundancy
Is All You Need (for CSP Sparsification)* by Joshua Brakensiek and Venkatesan Guruswami), proved
under standard Lean axioms.

## Source correspondence (`arxiv-v2.tex`)

- §2.1 (`def:NRD-CSP`, `def:SPR-CSP`, `prop:spr-lb`): `CSPPredicate`, `CSPInstance`,
  `satisfiesClause`, `satCSP`, `cspWeight`, `cspWeightedVal`, `IsNonRedundantCSP`,
  `isNonRedundantCSP_iff_satCSP_ne`, `nrdCSPInstance`, `nrdCSP`, `weightSuppCard`,
  `IsCSPSparsifier`, `sprCSPInstance`, `sprCSP`, `nrdCSP_compl_le_sprCSP`.
- §2.2 (`def:NRD-code`, `def:SPR-code`): `BooleanCode`, `codewordSupp`, `hammingWeight`, `codeSupp`,
  `codeLe`, `punctureWord`, `punctureCode`, `reindexCode`, `IsNonRedundantCode`, `nrdCode`,
  `codeInner`, `IsCodeSparsifier`, `sprCode`.
- §2.3 (`eq:build-code`, `prop:csp-to-code`, line 519): `satCodeword`, `satCode`,
  `sprCSPInstance_eq_sprCode_satCode`, `nrdCSPInstance_compl_eq_nrdCode_satCode`,
  `sprCSP_eq_sup_sprCode_satCode`, `nrdCSP_compl_eq_sup_nrdCode_satCode`,
  `sprCSP_bounds_of_sprCode_bound`.
- §7.1 (`def:cond-nrd`, `prop:nrd-tri`): `IsCondNonRedundantCSP`, `condNrdCSP`,
  `condNrdCSP_univ_eq_nrdCSP`, `condNrdCSP_le_and_triangle`, `condNrdCSP_le_nrdCSP_and_add`.
- §5 & §5.1–§5.2 (`prop:wspr-code-csp`, `def:chain-code`, `prop:cl-ge-nrd`, `def:chain-csp`,
  `prop:cl-code-csp`, `cor:chain-csp`, line 1340): `IsWeightedCodeSparsifier`, `wsprCodeFixed`,
  `wsprCode`, `IsWeightedCSPSparsifier`, `wsprCSPInstance`, `wsprCSP`,
  `wsprCSP_eq_sup_wsprCode_satCode`, `IsCodeChain`, `clCode`, `nrdCode_le_clCode`, `IsCSPChain`,
  `clCSP`, `clCSP_compl_sub_one_eq_sup_clCode_satCode`, `add_one_le_clCSP_iff`,
  `wsprCSP_bounds_of_wsprCode_bounds`.
- Note on §5 (`arxiv-v2.tex`, line 1195): `wSPR(R, n, ε) ≥ SPR(R, n, ε) ≥ NRD(Rᶜ, n)` holds for
  CSPs, whereas for non-linear Boolean codes unweighted `\mathrm{SPR}(C, ε)` can be strictly below
  `\mathrm{NRD}(C)` (`exists_code_sprCode_lt_nrdCode`), while
  `\mathrm{SPR}(C|_I, ε) = \mathrm{NRD}(C)` on a witnessing non-redundant coordinate set `I`
  (`exists_punctureCode_sprCode_eq_nrdCode`) and `sprCode_le_wsprCode` holds for all `C`.
-/

public section

namespace Papers.arxiv_2411_03451

open Finset
open scoped BigOperators

/-! ### Section 1: CSPs, Non-Redundancy, Conditional Non-Redundancy, and Sparsifiers -/

/-- A CSP predicate (relation) of arity `r` over domain `D`. -/
abbrev CSPPredicate (r : ℕ) (D : Type*) : Type _ := Set (Fin r → D)
/-- A CSP clause instance of arity `r` over variable type `X`. -/
abbrev CSPInstance (r : ℕ) (X : Type*) : Type _ := Finset (Fin r → X)

section CSP
variable {r : ℕ} {D X X' : Type*}

/-- Assignment `σ : X → D` satisfies clause `y : Fin r → X` with respect to `R`. -/
@[expose] def satisfiesClause (R : Set (Fin r → D)) (σ : X → D) (y : Fin r → X) : Prop :=
  (σ ∘ y) ∈ R
theorem satisfiesClause_def (R : Set (Fin r → D)) (σ : X → D) (y : Fin r → X) :
    satisfiesClause R σ y = ((σ ∘ y) ∈ R) := rfl
@[simp, grind =] theorem satisfiesClause_iff {R : Set (Fin r → D)} {σ : X → D} {y : Fin r → X} :
    satisfiesClause R σ y ↔ (σ ∘ y) ∈ R := Iff.rfl

/-- Set of assignments `σ : X → D` satisfying every clause in `Ψ` with respect to `R`. -/
@[expose] def satCSP (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) : Set (X → D) :=
  {σ | ∀ y ∈ Ψ, (σ ∘ y) ∈ R}
theorem satCSP_def (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) :
    satCSP R Ψ = {σ | ∀ y ∈ Ψ, (σ ∘ y) ∈ R} := rfl
@[simp, grind =] theorem mem_satCSP {R : Set (Fin r → D)} {Ψ : Finset (Fin r → X)} {σ : X → D} :
    σ ∈ satCSP R Ψ ↔ ∀ y ∈ Ψ, (σ ∘ y) ∈ R := Iff.rfl
@[simp] theorem satCSP_empty (R : Set (Fin r → D)) :
    satCSP R (∅ : Finset (Fin r → X)) = Set.univ := by ext; simp
theorem satCSP_anti {R : Set (Fin r → D)} {Ψ₁ Ψ₂ : Finset (Fin r → X)} (h : Ψ₁ ⊆ Ψ₂) :
    satCSP R Ψ₂ ⊆ satCSP R Ψ₁ := fun _ hσ y hy ↦ hσ y (h hy)

/-- Number of clauses in `Ψ` satisfied by assignment `σ` with respect to `R`. -/
noncomputable def cspWeight (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) (σ : X → D) : ℕ := by
  classical exact #(Ψ.filter fun y ↦ (σ ∘ y) ∈ R)
theorem cspWeight_def (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) (σ : X → D)
    [DecidablePred fun y ↦ (σ ∘ y) ∈ R] :
    cspWeight R Ψ σ = #(Ψ.filter fun y ↦ (σ ∘ y) ∈ R) := by unfold cspWeight; congr 1; ext; simp
@[simp] theorem cspWeight_empty (R : Set (Fin r → D)) (σ : X → D) :
    cspWeight R (∅ : Finset (Fin r → X)) σ = 0 := by classical simp [cspWeight_def]
theorem cspWeight_le_card (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) (σ : X → D) :
    cspWeight R Ψ σ ≤ #Ψ := by
  classical
  rw [cspWeight_def]; exact card_filter_le _ _

/-- Weighted value of assignment `σ` on instance `Ψ` under clause weights `w : Ψ → ℝ`. -/
noncomputable def cspWeightedVal (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) (w : Ψ → ℝ)
    (σ : X → D) : ℝ := by classical exact ∑ y : Ψ, if (σ ∘ y.1) ∈ R then w y else 0
theorem cspWeightedVal_def (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) (w : Ψ → ℝ) (σ : X → D)
    [DecidablePred fun y : Ψ ↦ (σ ∘ y.1) ∈ R] :
    cspWeightedVal R Ψ w σ = ∑ y : Ψ, if (σ ∘ y.1) ∈ R then w y else 0 := by
  unfold cspWeightedVal; exact sum_congr rfl fun _ _ ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
@[simp] theorem cspWeightedVal_zero (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) (σ : X → D) :
    cspWeightedVal R Ψ (fun _ ↦ 0) σ = 0 := by classical simp [cspWeightedVal_def]
@[simp] theorem cspWeightedVal_one (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) (σ : X → D) :
    cspWeightedVal R Ψ (fun _ ↦ 1) σ = (cspWeight R Ψ σ : ℝ) := by
  classical
  rw [cspWeightedVal_def, cspWeight_def, sum_boole]; congr 1
  exact card_bij (fun y _ ↦ y.1) (fun y hy ↦ mem_filter.mpr ⟨y.2, (mem_filter.mp hy).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun y hy ↦
      ⟨⟨y, (mem_filter.mp hy).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, rfl⟩
theorem cspWeightedVal_nonneg {R : Set (Fin r → D)} {Ψ : Finset (Fin r → X)} {w : Ψ → ℝ}
    (hw : ∀ y, 0 ≤ w y) (σ : X → D) : 0 ≤ cspWeightedVal R Ψ w σ := by
  classical
  rw [cspWeightedVal_def]; exact sum_nonneg fun y _ ↦ by split_ifs <;> [exact hw y; rfl]

/-- A CSP instance `Ψ` is non-redundant for `R` if every `y ∈ Ψ` has an assignment violating `y`
and satisfying `Ψ \ {y}`. -/
@[expose] def IsNonRedundantCSP (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) : Prop :=
  ∀ y ∈ Ψ, ∃ σ : X → D, (σ ∘ y) ∉ R ∧ ∀ y' ∈ Ψ, y' ≠ y → (σ ∘ y') ∈ R
theorem isNonRedundantCSP_def (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) :
    IsNonRedundantCSP R Ψ =
      (∀ y ∈ Ψ, ∃ σ : X → D, (σ ∘ y) ∉ R ∧ ∀ y' ∈ Ψ, y' ≠ y → (σ ∘ y') ∈ R) := rfl
@[simp] theorem isNonRedundantCSP_empty (R : Set (Fin r → D)) :
    IsNonRedundantCSP R (∅ : Finset (Fin r → X)) := by simp [IsNonRedundantCSP]
theorem IsNonRedundantCSP.subset {R : Set (Fin r → D)} {Ψ₁ Ψ₂ : Finset (Fin r → X)}
    (h : IsNonRedundantCSP R Ψ₂) (hsub : Ψ₁ ⊆ Ψ₂) : IsNonRedundantCSP R Ψ₁ :=
  fun y hy ↦ let ⟨σ, hn, hall⟩ := h y (hsub hy); ⟨σ, hn, fun y' hy' ↦ hall y' (hsub hy')⟩

/-- Equivalence between per-clause witness assignments and strict change in `satCSP` upon removing
any single clause. -/
theorem isNonRedundantCSP_iff_satCSP_ne (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) :
    IsNonRedundantCSP R Ψ ↔ ∀ Y' ⊆ Ψ, #Y' + 1 = #Ψ → satCSP R Y' ≠ satCSP R Ψ := by
  classical
  refine ⟨fun h Y' hsub _ hEq ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨y, hyΨ, hyY⟩ := exists_mem_notMem_of_card_lt_card (show #Y' < #Ψ by omega)
    obtain ⟨σ, hny, hall⟩ := h y hyΨ
    have hσY' : σ ∈ satCSP R Y' := fun y' hy' ↦ hall y' (hsub hy') (fun e ↦ hyY (e ▸ hy'))
    rw [hEq] at hσY'; exact hny (hσY' y hyΨ)
  · have hne := h (Ψ.erase y) (erase_subset y Ψ) (card_erase_add_one hy)
    obtain ⟨σ, hσ1, hσ2⟩ := Set.not_subset.mp fun h' ↦
      hne (Set.Subset.antisymm h' (satCSP_anti (erase_subset y Ψ)))
    rw [mem_satCSP] at hσ1 hσ2; push Not at hσ2; obtain ⟨y₀, hy₀, hny₀⟩ := hσ2
    have hy₀_eq : y₀ = y := by by_contra h'; exact hny₀ (hσ1 y₀ (mem_erase.mpr ⟨h', hy₀⟩))
    subst hy₀_eq; exact ⟨σ, hny₀, fun y' hy' hne' ↦ hσ1 y' (mem_erase.mpr ⟨hne', hy'⟩)⟩

theorem isNonRedundantCSP_iff_satCSP_ne_sub_one (R : Set (Fin r → D)) {Ψ : Finset (Fin r → X)}
    (hΨ : Ψ.Nonempty) :
    IsNonRedundantCSP R Ψ ↔ ∀ Y' ⊆ Ψ, #Y' = #Ψ - 1 → satCSP R Y' ≠ satCSP R Ψ := by
  have := card_pos.mpr hΨ; rw [isNonRedundantCSP_iff_satCSP_ne]
  exact forall₂_congr fun _ _ ↦ imp_congr_left (by omega)

/-- Reindex a CSP instance along a variable equivalence `e : X ≃ X'`. -/
noncomputable def reindexCSPInstance (e : X ≃ X') (Ψ : Finset (Fin r → X)) :
    Finset (Fin r → X') := by classical exact Ψ.image fun y ↦ e ∘ y
@[simp, grind =] theorem mem_reindexCSPInstance {e : X ≃ X'} {Ψ : Finset (Fin r → X)}
    {y' : Fin r → X'} : y' ∈ reindexCSPInstance e Ψ ↔ ∃ y ∈ Ψ, e ∘ y = y' := by
  classical
  unfold reindexCSPInstance; exact mem_image
@[simp] theorem card_reindexCSPInstance (e : X ≃ X') (Ψ : Finset (Fin r → X)) :
    #(reindexCSPInstance e Ψ) = #Ψ := by
  classical
  unfold reindexCSPInstance
  exact card_image_of_injective Ψ fun _ _ h ↦ funext fun i ↦ e.injective (congr_fun h i)

/-- A CSP instance `Ψ` of `P` is `Q`-conditionally non-redundant if every `y ∈ Ψ` has an assignment
`σ` with `σ ∘ y ∈ Q \ P` and `σ ∘ y' ∈ P` for all `y' ∈ Ψ \ {y}`. -/
@[expose] def IsCondNonRedundantCSP (P Q : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) : Prop :=
  ∀ y ∈ Ψ, ∃ σ : X → D, (σ ∘ y) ∈ Q \ P ∧ ∀ y' ∈ Ψ, y' ≠ y → (σ ∘ y') ∈ P
theorem isCondNonRedundantCSP_def (P Q : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) :
    IsCondNonRedundantCSP P Q Ψ =
      (∀ y ∈ Ψ, ∃ σ : X → D, (σ ∘ y) ∈ Q \ P ∧ ∀ y' ∈ Ψ, y' ≠ y → (σ ∘ y') ∈ P) := rfl
@[simp] theorem isCondNonRedundantCSP_empty (P Q : Set (Fin r → D)) :
    IsCondNonRedundantCSP P Q (∅ : Finset (Fin r → X)) := by simp [IsCondNonRedundantCSP]
@[simp] theorem isCondNonRedundantCSP_univ (P : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) :
    IsCondNonRedundantCSP P Set.univ Ψ ↔ IsNonRedundantCSP P Ψ := by
  simp [IsCondNonRedundantCSP, IsNonRedundantCSP]
theorem IsCondNonRedundantCSP.subset {P Q : Set (Fin r → D)} {Ψ₁ Ψ₂ : Finset (Fin r → X)}
    (h : IsCondNonRedundantCSP P Q Ψ₂) (hsub : Ψ₁ ⊆ Ψ₂) : IsCondNonRedundantCSP P Q Ψ₁ :=
  fun y hy ↦ let ⟨σ, hyQ, hall⟩ := h y (hsub hy); ⟨σ, hyQ, fun y' hy' ↦ hall y' (hsub hy')⟩
theorem IsCondNonRedundantCSP.mono_right {P Q₁ Q₂ : Set (Fin r → D)} {Ψ : Finset (Fin r → X)}
    (h : IsCondNonRedundantCSP P Q₁ Ψ) (hQ : Q₁ ⊆ Q₂) : IsCondNonRedundantCSP P Q₂ Ψ :=
  fun y hy ↦ let ⟨σ, ⟨hyQ, hyP⟩, hall⟩ := h y hy; ⟨σ, ⟨hQ hyQ, hyP⟩, hall⟩

@[simp] theorem isCondNonRedundantCSP_reindexCSPInstance (e : X ≃ X') (P Q : Set (Fin r → D))
    (Ψ : Finset (Fin r → X)) :
    IsCondNonRedundantCSP P Q (reindexCSPInstance e Ψ) ↔ IsCondNonRedundantCSP P Q Ψ := by
  refine ⟨fun h y hy ↦ ?_, fun h y' hy' ↦ ?_⟩
  · obtain ⟨σ', hn, hall⟩ := h (e ∘ y) (mem_reindexCSPInstance.mpr ⟨y, hy, rfl⟩)
    exact ⟨σ' ∘ e, hn, fun y' hy' hne ↦ hall (e ∘ y') (mem_reindexCSPInstance.mpr ⟨y', hy', rfl⟩)
      fun heq ↦ hne (funext fun i ↦ e.injective (congr_fun heq i))⟩
  · obtain ⟨y, hy, rfl⟩ := mem_reindexCSPInstance.mp hy'; obtain ⟨σ, hn, hall⟩ := h y hy
    refine ⟨σ ∘ e.symm, by simpa [Function.comp_def] using hn, fun z' hz' hne ↦ ?_⟩
    obtain ⟨z, hz, rfl⟩ := mem_reindexCSPInstance.mp hz'
    simpa [Function.comp_def] using hall z hz (fun hEq ↦ hne (hEq ▸ rfl))
@[simp] theorem isNonRedundantCSP_reindexCSPInstance (e : X ≃ X') (R : Set (Fin r → D))
    (Ψ : Finset (Fin r → X)) :
    IsNonRedundantCSP R (reindexCSPInstance e Ψ) ↔ IsNonRedundantCSP R Ψ := by
  simpa only [isCondNonRedundantCSP_univ] using
    isCondNonRedundantCSP_reindexCSPInstance e R Set.univ Ψ

/-- Non-redundancy of a single CSP instance `Ψ`. -/
noncomputable def nrdCSPInstance (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) : ℕ := by
  classical exact Ψ.powerset.sup fun Y' ↦ if IsNonRedundantCSP R Y' then #Y' else 0
theorem nrdCSPInstance_def (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X))
    [DecidablePred (IsNonRedundantCSP (X := X) R)] :
    nrdCSPInstance R Ψ = Ψ.powerset.sup fun Y' ↦ if IsNonRedundantCSP R Y' then #Y' else 0 := by
  unfold nrdCSPInstance; exact sup_congr rfl fun _ _ ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
theorem le_nrdCSPInstance_iff {R : Set (Fin r → D)} {Ψ : Finset (Fin r → X)} {k : ℕ} :
    k ≤ nrdCSPInstance R Ψ ↔ ∃ Y' ⊆ Ψ, IsNonRedundantCSP R Y' ∧ k ≤ #Y' := by
  classical
  rw [nrdCSPInstance_def]; refine ⟨fun hk ↦ ?_, fun ⟨Y', hsub, hnr, hk⟩ ↦ hk.trans ?_⟩
  · obtain ⟨Y', hY', hkY'⟩ := exists_mem_eq_sup Ψ.powerset ⟨∅, mem_powerset.mpr (empty_subset Ψ)⟩
      (fun Y' ↦ if IsNonRedundantCSP R Y' then #Y' else 0)
    rw [hkY'] at hk; split_ifs at hk with hnr
    · exact ⟨Y', mem_powerset.mp hY', hnr, hk⟩
    · exact ⟨∅, empty_subset Ψ, isNonRedundantCSP_empty R, by omega⟩
  · simpa [hnr] using le_sup (f := fun Z ↦ if IsNonRedundantCSP R Z then #Z else 0)
      (mem_powerset.mpr hsub)
theorem nrdCSPInstance_le_iff {R : Set (Fin r → D)} {Ψ : Finset (Fin r → X)} {k : ℕ} :
    nrdCSPInstance R Ψ ≤ k ↔ ∀ Y' ⊆ Ψ, IsNonRedundantCSP R Y' → #Y' ≤ k := by
  classical
  rw [nrdCSPInstance_def, Finset.sup_le_iff]
  refine ⟨fun h Y' hsub hnr ↦ by simpa [hnr] using h Y' (mem_powerset.mpr hsub), fun h Y' hY' ↦ ?_⟩
  split_ifs with hnr <;> [exact h Y' (mem_powerset.mp hY') hnr; exact Nat.zero_le k]
theorem nrdCSPInstance_le_card (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) :
    nrdCSPInstance R Ψ ≤ #Ψ := nrdCSPInstance_le_iff.mpr fun _ hsub _ ↦ card_le_card hsub
theorem IsNonRedundantCSP.nrdCSPInstance_eq_card {R : Set (Fin r → D)} {Ψ : Finset (Fin r → X)}
    (h : IsNonRedundantCSP R Ψ) : nrdCSPInstance R Ψ = #Ψ :=
  le_antisymm (nrdCSPInstance_le_card R Ψ) (le_nrdCSPInstance_iff.mpr ⟨Ψ, Subset.rfl, h, le_rfl⟩)
theorem nrdCSPInstance_mono (R : Set (Fin r → D)) {Ψ₁ Ψ₂ : Finset (Fin r → X)} (h : Ψ₁ ⊆ Ψ₂) :
    nrdCSPInstance R Ψ₁ ≤ nrdCSPInstance R Ψ₂ :=
  nrdCSPInstance_le_iff.mpr fun Y' hY' hnr ↦
    le_nrdCSPInstance_iff.mpr ⟨Y', hY'.trans h, hnr, le_rfl⟩

/-- Non-redundancy `\mathrm{NRD}(R, n)` of a predicate `R` on `n` variables. -/
@[expose] noncomputable def nrdCSP (R : Set (Fin r → D)) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ Ψ : Finset (Fin r → Fin n), IsNonRedundantCSP R Ψ ∧ #Ψ = k}
theorem nrdCSP_def (R : Set (Fin r → D)) (n : ℕ) :
    nrdCSP R n = sSup {k : ℕ | ∃ Ψ : Finset (Fin r → Fin n), IsNonRedundantCSP R Ψ ∧ #Ψ = k} := rfl

/-- Conditional non-redundancy `\mathrm{NRD}(P \mid Q, n)` of `P` relative to `Q` on `n`
variables. -/
@[expose] noncomputable def condNrdCSP (P Q : Set (Fin r → D)) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ Ψ : Finset (Fin r → Fin n), IsCondNonRedundantCSP P Q Ψ ∧ #Ψ = k}
theorem condNrdCSP_def (P Q : Set (Fin r → D)) (n : ℕ) : condNrdCSP P Q n =
    sSup {k : ℕ | ∃ Ψ : Finset (Fin r → Fin n), IsCondNonRedundantCSP P Q Ψ ∧ #Ψ = k} := rfl
@[simp] theorem condNrdCSP_univ_eq_nrdCSP (P : Set (Fin r → D)) (n : ℕ) :
    condNrdCSP P Set.univ n = nrdCSP P n := by simp [condNrdCSP_def, nrdCSP_def]

private lemma condNrdCSP_set_nonempty (P Q : Set (Fin r → D)) (n : ℕ) :
    {k : ℕ | ∃ Ψ : Finset (Fin r → Fin n), IsCondNonRedundantCSP P Q Ψ ∧ #Ψ = k}.Nonempty :=
  ⟨0, ∅, isCondNonRedundantCSP_empty P Q, card_empty⟩
private lemma bddAbove_condNrdCSP_set (P Q : Set (Fin r → D)) (n : ℕ) :
    BddAbove {k : ℕ | ∃ Ψ : Finset (Fin r → Fin n), IsCondNonRedundantCSP P Q Ψ ∧ #Ψ = k} :=
  ⟨n ^ r, fun _ ⟨Ψ, _, hk⟩ ↦ hk ▸ by simpa using card_le_univ Ψ⟩

theorem le_condNrdCSP_iff {P Q : Set (Fin r → D)} {n k : ℕ} :
    k ≤ condNrdCSP P Q n ↔ ∃ Ψ : Finset (Fin r → Fin n), IsCondNonRedundantCSP P Q Ψ ∧ k ≤ #Ψ := by
  refine ⟨fun hk ↦ ?_, fun ⟨Ψ, hnr, hk⟩ ↦
    hk.trans (le_csSup (bddAbove_condNrdCSP_set P Q n) ⟨Ψ, hnr, rfl⟩)⟩
  obtain ⟨Ψ, hnr, hc⟩ := Nat.sSup_mem (condNrdCSP_set_nonempty P Q n)
    (bddAbove_condNrdCSP_set P Q n)
  exact ⟨Ψ, hnr, hc ▸ hk⟩
theorem condNrdCSP_le_iff {P Q : Set (Fin r → D)} {n k : ℕ} :
    condNrdCSP P Q n ≤ k ↔ ∀ Ψ : Finset (Fin r → Fin n), IsCondNonRedundantCSP P Q Ψ → #Ψ ≤ k := by
  rw [condNrdCSP_def, csSup_le_iff (bddAbove_condNrdCSP_set P Q n) (condNrdCSP_set_nonempty P Q n)]
  refine ⟨fun h Ψ hnr ↦ h #Ψ ⟨Ψ, hnr, rfl⟩, ?_⟩; rintro h _ ⟨Ψ, hnr, rfl⟩; exact h Ψ hnr
theorem IsCondNonRedundantCSP.card_le_condNrdCSP [Fintype X] {P Q : Set (Fin r → D)}
    {Ψ : Finset (Fin r → X)} (h : IsCondNonRedundantCSP P Q Ψ) :
    #Ψ ≤ condNrdCSP P Q (Fintype.card X) := by
  let e := Fintype.equivFin X; rw [← card_reindexCSPInstance e Ψ]
  exact le_condNrdCSP_iff.mpr ⟨_, (isCondNonRedundantCSP_reindexCSPInstance e P Q Ψ).mpr h, le_rfl⟩
theorem le_condNrdCSP_iff_of_card_eq [Fintype X] {P Q : Set (Fin r → D)} {n k : ℕ}
    (hn : Fintype.card X = n) :
    k ≤ condNrdCSP P Q n ↔ ∃ Ψ : Finset (Fin r → X), IsCondNonRedundantCSP P Q Ψ ∧ k ≤ #Ψ := by
  let e : X ≃ Fin n := Fintype.equivFinOfCardEq hn; rw [le_condNrdCSP_iff]
  exact ⟨fun ⟨Ψ, hnr, hk⟩ ↦ ⟨reindexCSPInstance e.symm Ψ,
      (isCondNonRedundantCSP_reindexCSPInstance e.symm P Q Ψ).mpr hnr, by simpa using hk⟩,
    fun ⟨Ψ, hnr, hk⟩ ↦ ⟨reindexCSPInstance e Ψ,
      (isCondNonRedundantCSP_reindexCSPInstance e P Q Ψ).mpr hnr, by simpa using hk⟩⟩

theorem le_nrdCSP_iff {R : Set (Fin r → D)} {n k : ℕ} :
    k ≤ nrdCSP R n ↔ ∃ Ψ : Finset (Fin r → Fin n), IsNonRedundantCSP R Ψ ∧ k ≤ #Ψ := by
  simpa using le_condNrdCSP_iff (P := R) (Q := Set.univ) (n := n) (k := k)
theorem nrdCSP_le_iff {R : Set (Fin r → D)} {n k : ℕ} :
    nrdCSP R n ≤ k ↔ ∀ Ψ : Finset (Fin r → Fin n), IsNonRedundantCSP R Ψ → #Ψ ≤ k := by
  simpa using condNrdCSP_le_iff (P := R) (Q := Set.univ) (n := n) (k := k)
theorem nrdCSP_le_pow (R : Set (Fin r → D)) (n : ℕ) : nrdCSP R n ≤ n ^ r :=
  nrdCSP_le_iff.mpr fun Ψ _ ↦ by simpa using card_le_univ Ψ
theorem IsNonRedundantCSP.card_le_nrdCSP [Fintype X] {R : Set (Fin r → D)}
    {Ψ : Finset (Fin r → X)} (h : IsNonRedundantCSP R Ψ) : #Ψ ≤ nrdCSP R (Fintype.card X) := by
  simpa using IsCondNonRedundantCSP.card_le_condNrdCSP ((isCondNonRedundantCSP_univ R Ψ).mpr h)
theorem le_nrdCSP_iff_of_card_eq [Fintype X] {R : Set (Fin r → D)} {n k : ℕ}
    (hn : Fintype.card X = n) :
    k ≤ nrdCSP R n ↔ ∃ Ψ : Finset (Fin r → X), IsNonRedundantCSP R Ψ ∧ k ≤ #Ψ := by
  simpa using le_condNrdCSP_iff_of_card_eq (P := R) (Q := Set.univ) (k := k) hn
theorem nrdCSP_eq_sup_nrdCSPInstance (R : Set (Fin r → D)) (n : ℕ) :
    nrdCSP R n = (Finset.univ : Finset (Finset (Fin r → Fin n))).sup (nrdCSPInstance R) := by
  refine le_antisymm (nrdCSP_le_iff.mpr fun Ψ hnr ↦ ?_) (Finset.sup_le fun Ψ _ ↦
    nrdCSPInstance_le_iff.mpr fun Y' _ hnr ↦ le_nrdCSP_iff.mpr ⟨Y', hnr, le_rfl⟩)
  rw [← hnr.nrdCSPInstance_eq_card]; exact le_sup (f := nrdCSPInstance R) (mem_univ Ψ)

theorem condNrdCSP_mono_right {P Q R : Set (Fin r → D)} (hQR : Q ⊆ R) (n : ℕ) :
    condNrdCSP P Q n ≤ condNrdCSP P R n :=
  condNrdCSP_le_iff.mpr fun Ψ hΨ ↦ le_condNrdCSP_iff.mpr ⟨Ψ, hΨ.mono_right hQR, le_rfl⟩

/-- Subadditivity of conditional non-redundancy for `P ⊆ Q`. -/
theorem condNrdCSP_triangle {P Q R : Set (Fin r → D)} (hPQ : P ⊆ Q) (n : ℕ) :
    condNrdCSP P R n ≤ condNrdCSP P Q n + condNrdCSP Q R n := by
  classical
  refine condNrdCSP_le_iff.mpr fun Ψ hΨ ↦ ?_
  let ΨR := Ψ.filter fun y ↦ ∃ σ' : Fin n → D,
    (σ' ∘ y) ∈ R \ Q ∧ ∀ y' ∈ Ψ, y' ≠ y → (σ' ∘ y') ∈ P
  have hQR_nr : IsCondNonRedundantCSP Q R ΨR := fun y hy ↦ by
    obtain ⟨-, σ', hyRQ, hall⟩ := mem_filter.mp hy
    exact ⟨σ', hyRQ, fun y' hy' hne ↦ hPQ (hall y' (mem_of_mem_filter y' hy') hne)⟩
  have hPQ_nr : IsCondNonRedundantCSP P Q (Ψ \ ΨR) := fun y hy ↦ by
    obtain ⟨hyΨ, hyNot⟩ := mem_sdiff.mp hy; obtain ⟨σ, ⟨hyR, hyP⟩, hall⟩ := hΨ y hyΨ
    have hyQ : (σ ∘ y) ∈ Q := by
      by_contra hnQ; exact hyNot (mem_filter.mpr ⟨hyΨ, σ, ⟨hyR, hnQ⟩, hall⟩)
    exact ⟨σ, ⟨hyQ, hyP⟩, fun y' hy' hne ↦ hall y' (mem_sdiff.mp hy').1 hne⟩
  rw [(card_sdiff_add_card_eq_card (filter_subset _ Ψ : ΨR ⊆ Ψ)).symm]
  exact Nat.add_le_add (le_condNrdCSP_iff.mpr ⟨Ψ \ ΨR, hPQ_nr, le_rfl⟩)
    (le_condNrdCSP_iff.mpr ⟨ΨR, hQR_nr, le_rfl⟩)

/-- Monotonicity and triangle inequality for conditional non-redundancy (`P ⊆ Q ⊆ R`). -/
theorem condNrdCSP_le_and_triangle {P Q R : Set (Fin r → D)} (hPQ : P ⊆ Q) (hQR : Q ⊆ R) (n : ℕ) :
    condNrdCSP P Q n ≤ condNrdCSP P R n ∧
      condNrdCSP P R n ≤ condNrdCSP P Q n + condNrdCSP Q R n :=
  ⟨condNrdCSP_mono_right hQR n, condNrdCSP_triangle hPQ n⟩
/-- Specialization of the conditional non-redundancy triangle inequality to `R = Set.univ`. -/
theorem condNrdCSP_le_nrdCSP_and_add {P Q : Set (Fin r → D)} (hPQ : P ⊆ Q) (n : ℕ) :
    condNrdCSP P Q n ≤ nrdCSP P n ∧ nrdCSP P n ≤ condNrdCSP P Q n + nrdCSP Q n := by
  simpa using condNrdCSP_le_and_triangle hPQ (Set.subset_univ Q) n

end CSP

/-- Support size (number of nonzero coordinates) of a finite weight function `w : ι → ℝ`. -/
noncomputable def weightSuppCard {ι : Type*} [Fintype ι] (w : ι → ℝ) : ℕ := by
  classical exact #(Finset.univ.filter fun i ↦ w i ≠ 0)
theorem weightSuppCard_def {ι : Type*} [Fintype ι] (w : ι → ℝ) [DecidablePred fun i ↦ w i ≠ 0] :
    weightSuppCard w = #(Finset.univ.filter fun i ↦ w i ≠ 0) := by
  unfold weightSuppCard; congr 1; ext; simp
@[simp] theorem weightSuppCard_zero {ι : Type*} [Fintype ι] :
    weightSuppCard (fun _ : ι ↦ (0 : ℝ)) = 0 := by classical simp [weightSuppCard_def]
theorem weightSuppCard_le_card {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    weightSuppCard w ≤ Fintype.card ι := by
  classical
  rw [weightSuppCard_def]; exact card_filter_le _ _
@[simp] theorem weightSuppCard_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (w : ι' → ℝ) : weightSuppCard (w ∘ e) = weightSuppCard w := by
  classical
  rw [weightSuppCard_def, weightSuppCard_def]
  exact card_bij (fun i _ ↦ e i) (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ e.injective h) fun j hj ↦ ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩

private lemma sInf_weightSuppCard_le_card {α : Type*} [Fintype α] (P : (α → ℝ) → Prop) :
    sInf {k : ℕ | ∃ w : α → ℝ, P w ∧ weightSuppCard w = k} ≤ Fintype.card α := by
  by_cases hne : {k : ℕ | ∃ w : α → ℝ, P w ∧ weightSuppCard w = k}.Nonempty
  · obtain ⟨_, w, hw, rfl⟩ := hne
    exact (Nat.sInf_le (s := {k : ℕ | ∃ w : α → ℝ, P w ∧ weightSuppCard w = k}) ⟨w, hw, rfl⟩).trans
      (weightSuppCard_le_card w)
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [hne]

section CSPSparsifier
variable {r : ℕ} {D X : Type*}

/-- `w : Ψ → ℝ` is an `ε`-sparsifier of CSP instance `Ψ` for predicate `R`. -/
@[expose] def IsCSPSparsifier (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) (ε : ℝ)
    (w : Ψ → ℝ) : Prop :=
  (∀ y, 0 ≤ w y) ∧ ∀ σ : X → D, (1 - ε) * (cspWeight R Ψ σ : ℝ) ≤ cspWeightedVal R Ψ w σ ∧
    cspWeightedVal R Ψ w σ ≤ (1 + ε) * (cspWeight R Ψ σ : ℝ)
theorem isCSPSparsifier_def (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) (ε : ℝ) (w : Ψ → ℝ) :
    IsCSPSparsifier R Ψ ε w = ((∀ y, 0 ≤ w y) ∧ ∀ σ : X → D,
      (1 - ε) * (cspWeight R Ψ σ : ℝ) ≤ cspWeightedVal R Ψ w σ ∧
        cspWeightedVal R Ψ w σ ≤ (1 + ε) * (cspWeight R Ψ σ : ℝ)) := rfl
theorem isCSPSparsifier_one (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) {ε : ℝ} (hε : 0 ≤ ε) :
    IsCSPSparsifier R Ψ ε (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ zero_le_one, fun σ ↦ ?_⟩; rw [cspWeightedVal_one]
  have : (0 : ℝ) ≤ cspWeight R Ψ σ := Nat.cast_nonneg _; constructor <;> nlinarith

/-- Minimum support size `\mathrm{SPR}(Ψ, ε)` of an `ε`-sparsifier of CSP instance `Ψ`. -/
@[expose] noncomputable def sprCSPInstance (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X))
    (ε : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ w : Ψ → ℝ, IsCSPSparsifier R Ψ ε w ∧ weightSuppCard w = k}
theorem sprCSPInstance_def (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) (ε : ℝ) :
    sprCSPInstance R Ψ ε =
      sInf {k : ℕ | ∃ w : Ψ → ℝ, IsCSPSparsifier R Ψ ε w ∧ weightSuppCard w = k} := rfl
theorem sprCSPInstance_le_of_isCSPSparsifier {R : Set (Fin r → D)} {Ψ : Finset (Fin r → X)}
    {ε : ℝ} {w : Ψ → ℝ} (hw : IsCSPSparsifier R Ψ ε w) :
    sprCSPInstance R Ψ ε ≤ weightSuppCard w := Nat.sInf_le ⟨w, hw, rfl⟩
theorem exists_isCSPSparsifier_eq_sprCSPInstance (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X))
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ w : Ψ → ℝ, IsCSPSparsifier R Ψ ε w ∧ weightSuppCard w = sprCSPInstance R Ψ ε :=
  Nat.sInf_mem (s := {k : ℕ | ∃ w : Ψ → ℝ, IsCSPSparsifier R Ψ ε w ∧ weightSuppCard w = k})
    ⟨_, _, isCSPSparsifier_one R Ψ hε, rfl⟩
theorem sprCSPInstance_le_card (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) (ε : ℝ) :
    sprCSPInstance R Ψ ε ≤ #Ψ :=
  (sInf_weightSuppCard_le_card (IsCSPSparsifier R Ψ ε)).trans_eq (Fintype.card_coe Ψ)

/-- Worst-case `ε`-sparsity `\mathrm{SPR}(R, n, ε)` of predicate `R` on `n` variables. -/
@[expose] noncomputable def sprCSP (R : Set (Fin r → D)) (n : ℕ) (ε : ℝ) : ℕ :=
  (Finset.univ : Finset (Finset (Fin r → Fin n))).sup fun Ψ ↦ sprCSPInstance R Ψ ε
theorem sprCSP_def (R : Set (Fin r → D)) (n : ℕ) (ε : ℝ) : sprCSP R n ε =
    (Finset.univ : Finset (Finset (Fin r → Fin n))).sup fun Ψ ↦ sprCSPInstance R Ψ ε := rfl
theorem sprCSPInstance_le_sprCSP (R : Set (Fin r → D)) {n : ℕ} (Ψ : Finset (Fin r → Fin n))
    (ε : ℝ) : sprCSPInstance R Ψ ε ≤ sprCSP R n ε :=
  le_sup (f := fun Φ ↦ sprCSPInstance R Φ ε) (mem_univ Ψ)

/-- Lower bound `\mathrm{NRD}(Rᶜ, n) ≤ \mathrm{SPR}(R, n, ε)` for every `ε ∈ (0, 1)`. -/
theorem nrdCSP_compl_le_sprCSP (R : Set (Fin r → D)) (n : ℕ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) : nrdCSP Rᶜ n ≤ sprCSP R n ε := by
  classical
  refine nrdCSP_le_iff.mpr fun Ψ hnr ↦ le_trans ?_ (sprCSPInstance_le_sprCSP R Ψ ε)
  obtain ⟨w, hw, hcard⟩ := exists_isCSPSparsifier_eq_sprCSPInstance R Ψ hε0.le; rw [← hcard]
  have hall_nz : ∀ y : Ψ, w y ≠ 0 := fun y ↦ by
    obtain ⟨σ, hyR, hall⟩ := hnr y.1 y.2; rw [Set.mem_compl_iff, not_not] at hyR
    have hfilt : Ψ.filter (fun y' ↦ (σ ∘ y') ∈ R) = {y.1} := by
      ext y'; simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hy'Ψ, hy'R⟩ ↦ by by_contra hne; exact hall y' hy'Ψ hne hy'R,
        fun hEq ↦ hEq ▸ ⟨y.2, hyR⟩⟩
    have hwt : cspWeight R Ψ σ = 1 := by simp [cspWeight_def, hfilt]
    have hwval : cspWeightedVal R Ψ w σ = w y := by
      rw [cspWeightedVal_def, sum_eq_single y]
      · simp [hyR]
      · intro y' _ hne; simp [show (σ ∘ y'.1) ∉ R from hall y'.1 y'.2 (Subtype.coe_ne_coe.mpr hne)]
      · intro h; exact absurd (mem_univ y) h
    have hlo := (hw.2 σ).1; rw [hwt, Nat.cast_one, mul_one, hwval] at hlo; linarith
  simp [weightSuppCard_def, filter_true_of_mem fun y _ ↦ hall_nz y]

end CSPSparsifier

/-! ### Section 2: Non-Linear Boolean Codes -/

/-- A (non-linear) Boolean code of block length `m`. -/
abbrev BooleanCode (m : ℕ) : Type := Finset (Fin m → Bool)

section Codes
variable {ι ι' : Type*}

/-- Coordinate support `{i | c i = true}` of a Boolean word `c : ι → Bool`. -/
@[expose] def codewordSupp [Fintype ι] (c : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i ↦ c i = true
theorem codewordSupp_def [Fintype ι] (c : ι → Bool) :
    codewordSupp c = Finset.univ.filter fun i ↦ c i = true := rfl
@[simp, grind =] theorem mem_codewordSupp [Fintype ι] {c : ι → Bool} {i : ι} :
    i ∈ codewordSupp c ↔ c i = true := by simp [codewordSupp_def]

/-- Hamming weight `\mathrm{Ham}(c)` of a Boolean word `c : ι → Bool`. -/
@[expose] def hammingWeight [Fintype ι] (c : ι → Bool) : ℕ := #(codewordSupp c)
theorem hammingWeight_def [Fintype ι] (c : ι → Bool) :
    hammingWeight c = #(Finset.univ.filter fun i ↦ c i = true) := rfl
@[simp] theorem hammingWeight_zero [Fintype ι] : hammingWeight (fun _ : ι ↦ false) = 0 := by
  simp [hammingWeight_def]
theorem hammingWeight_eq_zero_iff [Fintype ι] {c : ι → Bool} :
    hammingWeight c = 0 ↔ c = fun _ ↦ false := by
  rw [hammingWeight_def, card_eq_zero, filter_eq_empty_iff]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h _ _ ↦ by simp [h]⟩
  cases hci : c i <;> [rfl; exact absurd hci (h (mem_univ i))]
theorem hammingWeight_le_card [Fintype ι] (c : ι → Bool) : hammingWeight c ≤ Fintype.card ι :=
  card_filter_le _ _
@[simp] theorem hammingWeight_comp_equiv [Fintype ι] [Fintype ι'] (e : ι ≃ ι') (c : ι' → Bool) :
    hammingWeight (c ∘ e) = hammingWeight c := by
  rw [hammingWeight_def, hammingWeight_def]
  exact card_bij (fun i _ ↦ e i) (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ e.injective h) fun j hj ↦ ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩

/-- Union support `\mathrm{supp}(C) = ⋃_{c ∈ C} \mathrm{supp}(c)` of a Boolean code `C`. -/
noncomputable def codeSupp [Fintype ι] (C : Finset (ι → Bool)) : Finset ι := by
  classical exact C.biUnion codewordSupp
theorem codeSupp_def [Fintype ι] [DecidableEq ι] (C : Finset (ι → Bool)) :
    codeSupp C = C.biUnion codewordSupp := by unfold codeSupp; ext; simp
@[simp, grind =] theorem mem_codeSupp [Fintype ι] {C : Finset (ι → Bool)} {i : ι} :
    i ∈ codeSupp C ↔ ∃ c ∈ C, c i = true := by
  classical
  rw [codeSupp_def]; simp
@[simp] theorem codeSupp_empty [Fintype ι] : codeSupp (∅ : Finset (ι → Bool)) = ∅ := by ext; simp
theorem codeSupp_mono [Fintype ι] {C₁ C₂ : Finset (ι → Bool)} (h : C₁ ⊆ C₂) :
    codeSupp C₁ ⊆ codeSupp C₂ :=
  fun _ hi ↦ let ⟨c, hc, hci⟩ := mem_codeSupp.mp hi; mem_codeSupp.mpr ⟨c, h hc, hci⟩

/-- Subcode `C_{≤ d}` of codewords in `C` having Hamming weight at most `d`. -/
@[expose] def codeLe [Fintype ι] (C : Finset (ι → Bool)) (d : ℕ) : Finset (ι → Bool) :=
  C.filter fun c ↦ hammingWeight c ≤ d
theorem codeLe_def [Fintype ι] (C : Finset (ι → Bool)) (d : ℕ) :
    codeLe C d = C.filter fun c ↦ hammingWeight c ≤ d := rfl
@[simp, grind =] theorem mem_codeLe [Fintype ι] {C : Finset (ι → Bool)} {d : ℕ} {c : ι → Bool} :
    c ∈ codeLe C d ↔ c ∈ C ∧ hammingWeight c ≤ d := mem_filter
theorem codeLe_subset [Fintype ι] (C : Finset (ι → Bool)) (d : ℕ) : codeLe C d ⊆ C :=
  filter_subset _ _

/-- Restriction `c|_S : S → Bool` of a Boolean word `c : ι → Bool` to `S : Finset ι`. -/
@[expose] def punctureWord (S : Finset ι) (c : ι → Bool) : S → Bool := fun i ↦ c i.1
theorem punctureWord_def (S : Finset ι) (c : ι → Bool) : punctureWord S c = fun i ↦ c i.1 := rfl
@[simp, grind =] theorem punctureWord_apply (S : Finset ι) (c : ι → Bool) (i : S) :
    punctureWord S c i = c i.1 := rfl

/-- Punctured code `C|_S = {c|_S : c ∈ C}` restricted to coordinate subset `S : Finset ι`. -/
noncomputable def punctureCode (S : Finset ι) (C : Finset (ι → Bool)) : Finset (S → Bool) := by
  classical exact C.image (punctureWord S)
theorem punctureCode_def (S : Finset ι) [DecidableEq (S → Bool)] (C : Finset (ι → Bool)) :
    punctureCode S C = C.image (punctureWord S) := by unfold punctureCode; ext; simp
@[simp, grind =] theorem mem_punctureCode {S : Finset ι} {C : Finset (ι → Bool)} {c' : S → Bool} :
    c' ∈ punctureCode S C ↔ ∃ c ∈ C, punctureWord S c = c' := by
  classical
  rw [punctureCode_def]; exact mem_image
theorem card_punctureCode_le (S : Finset ι) (C : Finset (ι → Bool)) :
    #(punctureCode S C) ≤ #C := by
  classical
  rw [punctureCode_def]; exact card_image_le
theorem punctureCode_mono (S : Finset ι) {C₁ C₂ : Finset (ι → Bool)} (h : C₁ ⊆ C₂) :
    punctureCode S C₁ ⊆ punctureCode S C₂ := by
  classical
  rw [punctureCode_def, punctureCode_def]; exact image_subset_image h

/-- Transport a Boolean code `C : Finset (ι → Bool)` along a coordinate equivalence `e : ι ≃ ι'`. -/
noncomputable def reindexCode (e : ι ≃ ι') (C : Finset (ι → Bool)) : Finset (ι' → Bool) := by
  classical exact C.image fun c ↦ c ∘ e.symm
theorem reindexCode_def (e : ι ≃ ι') [DecidableEq (ι' → Bool)] (C : Finset (ι → Bool)) :
    reindexCode e C = C.image fun c ↦ c ∘ e.symm := by unfold reindexCode; ext; simp
@[simp, grind =] theorem mem_reindexCode {e : ι ≃ ι'} {C : Finset (ι → Bool)} {c' : ι' → Bool} :
    c' ∈ reindexCode e C ↔ (c' ∘ e) ∈ C := by
  classical
  rw [reindexCode_def, mem_image]
  refine ⟨?_, fun hc ↦ ⟨c' ∘ e, hc, by ext j; simp⟩⟩
  rintro ⟨c, hc, rfl⟩; rwa [Function.comp_assoc, e.symm_comp_self, Function.comp_id]
@[simp] theorem card_reindexCode (e : ι ≃ ι') (C : Finset (ι → Bool)) :
    #(reindexCode e C) = #C := by
  classical
  rw [reindexCode_def]
  exact card_image_of_injective C fun _ _ h ↦ funext fun i ↦ by simpa using congr_fun h (e i)
theorem reindexCode_symm_reindexCode (e : ι ≃ ι') (C : Finset (ι → Bool)) :
    reindexCode e.symm (reindexCode e C) = C := by ext c; simp [Function.comp_def]

/-- Coordinate subset `I` is non-redundant for code `C` if `C|_I` contains every unit basis vector
on `I`. -/
@[expose] def IsNonRedundantCode (C : Finset (ι → Bool)) (I : Finset ι) : Prop :=
  ∀ i ∈ I, ∃ c ∈ C, ∀ i' ∈ I, (c i' = true ↔ i' = i)
theorem isNonRedundantCode_def (C : Finset (ι → Bool)) (I : Finset ι) :
    IsNonRedundantCode C I = (∀ i ∈ I, ∃ c ∈ C, ∀ i' ∈ I, (c i' = true ↔ i' = i)) := rfl
@[simp] theorem isNonRedundantCode_empty (C : Finset (ι → Bool)) :
    IsNonRedundantCode C (∅ : Finset ι) := by simp [IsNonRedundantCode]
theorem IsNonRedundantCode.mono_code {C₁ C₂ : Finset (ι → Bool)} {I : Finset ι}
    (h : IsNonRedundantCode C₁ I) (hC : C₁ ⊆ C₂) : IsNonRedundantCode C₂ I :=
  fun i hi ↦ let ⟨c, hc, hci⟩ := h i hi; ⟨c, hC hc, hci⟩
theorem IsNonRedundantCode.subset {C : Finset (ι → Bool)} {I₁ I₂ : Finset ι}
    (h : IsNonRedundantCode C I₂) (hI : I₁ ⊆ I₂) : IsNonRedundantCode C I₁ :=
  fun i hi ↦ let ⟨c, hc, hci⟩ := h i (hI hi); ⟨c, hc, fun i' hi' ↦ hci i' (hI hi')⟩

/-- Non-redundancy `\mathrm{NRD}(C)` of a Boolean code `C`. -/
noncomputable def nrdCode [Fintype ι] (C : Finset (ι → Bool)) : ℕ := by
  classical exact Finset.univ.powerset.sup fun I ↦ if IsNonRedundantCode C I then #I else 0
theorem nrdCode_def [Fintype ι] (C : Finset (ι → Bool)) [DecidablePred (IsNonRedundantCode C)] :
    nrdCode C = Finset.univ.powerset.sup fun I ↦ if IsNonRedundantCode C I then #I else 0 := by
  unfold nrdCode; exact sup_congr rfl fun _ _ ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
theorem le_nrdCode_iff [Fintype ι] {C : Finset (ι → Bool)} {k : ℕ} :
    k ≤ nrdCode C ↔ ∃ I : Finset ι, IsNonRedundantCode C I ∧ k ≤ #I := by
  classical
  rw [nrdCode_def]; refine ⟨fun hk ↦ ?_, fun ⟨I, hnr, hk⟩ ↦ hk.trans ?_⟩
  · obtain ⟨I, _, hkI⟩ := exists_mem_eq_sup Finset.univ.powerset
      ⟨∅, mem_powerset.mpr (empty_subset _)⟩ (fun I ↦ if IsNonRedundantCode C I then #I else 0)
    rw [hkI] at hk; split_ifs at hk with hnr
    · exact ⟨I, hnr, hk⟩
    · exact ⟨∅, isNonRedundantCode_empty C, by omega⟩
  · simpa [hnr] using le_sup (f := fun J ↦ if IsNonRedundantCode C J then #J else 0)
      (mem_powerset.mpr (subset_univ I))
theorem nrdCode_le_iff [Fintype ι] {C : Finset (ι → Bool)} {k : ℕ} :
    nrdCode C ≤ k ↔ ∀ I : Finset ι, IsNonRedundantCode C I → #I ≤ k := by
  classical
  rw [nrdCode_def, Finset.sup_le_iff]
  refine ⟨fun h I hnr ↦ by simpa [hnr] using h I (mem_powerset.mpr (subset_univ I)), fun h I _ ↦ ?_⟩
  split_ifs with hnr <;> [exact h I hnr; exact Nat.zero_le k]
theorem IsNonRedundantCode.card_le_nrdCode [Fintype ι] {C : Finset (ι → Bool)} {I : Finset ι}
    (h : IsNonRedundantCode C I) : #I ≤ nrdCode C := le_nrdCode_iff.mpr ⟨I, h, le_rfl⟩
theorem exists_isNonRedundantCode_card_eq_nrdCode [Fintype ι] (C : Finset (ι → Bool)) :
    ∃ I : Finset ι, IsNonRedundantCode C I ∧ #I = nrdCode C :=
  let ⟨I, hnr, hle⟩ := le_nrdCode_iff.mp (le_refl (nrdCode C))
  ⟨I, hnr, le_antisymm hnr.card_le_nrdCode hle⟩
theorem nrdCode_le_card [Fintype ι] (C : Finset (ι → Bool)) : nrdCode C ≤ Fintype.card ι :=
  nrdCode_le_iff.mpr fun I _ ↦ card_le_univ I
theorem nrdCode_mono [Fintype ι] {C₁ C₂ : Finset (ι → Bool)} (h : C₁ ⊆ C₂) :
    nrdCode C₁ ≤ nrdCode C₂ :=
  nrdCode_le_iff.mpr fun I hI ↦ le_nrdCode_iff.mpr ⟨I, hI.mono_code h, le_rfl⟩
theorem nrdCode_punctureCode_le [Fintype ι] (S : Finset ι) (C : Finset (ι → Bool)) :
    nrdCode (punctureCode S C) ≤ nrdCode C := by
  classical
  refine nrdCode_le_iff.mpr fun I hnr ↦ ?_
  have hnr' : IsNonRedundantCode C (I.image Subtype.val) := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; obtain ⟨c', hc', hci⟩ := hnr i hi
    obtain ⟨c, hc, rfl⟩ := mem_punctureCode.mp hc'; refine ⟨c, hc, fun y hy ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy; rw [← Subtype.ext_iff]; exact hci j hj
  rw [← card_image_of_injective I Subtype.val_injective]; exact hnr'.card_le_nrdCode
@[simp] theorem nrdCode_empty [Fintype ι] : nrdCode (∅ : Finset (ι → Bool)) = 0 := by
  rw [← Nat.le_zero, nrdCode_le_iff]; intro I hnr; by_cases hI : I.Nonempty
  · obtain ⟨i, hi⟩ := hI; obtain ⟨_, hc, _⟩ := hnr i hi; exact absurd hc (notMem_empty _)
  · rw [not_nonempty_iff_eq_empty.mp hI, card_empty]
theorem nrdCode_eq_zero_iff [Fintype ι] {C : Finset (ι → Bool)} :
    nrdCode C = 0 ↔ ∀ c ∈ C, c = fun _ ↦ false := by
  classical
  refine ⟨fun h0 c hc ↦ funext fun i ↦ ?_, fun hall ↦ ?_⟩
  · cases h' : c i
    · rfl
    · have hnr : IsNonRedundantCode C {i} := fun j hj ↦ by
        rw [mem_singleton] at hj; subst hj
        exact ⟨c, hc, fun i' hi' ↦ by rw [mem_singleton.mp hi']; simp [h']⟩
      have : 1 ≤ nrdCode C := le_nrdCode_iff.mpr ⟨{i}, hnr, by simp⟩; omega
  · rw [← Nat.le_zero, nrdCode_le_iff]; intro I hnr; by_cases hI : I.Nonempty
    · obtain ⟨i, hi⟩ := hI; obtain ⟨c, hc, hci⟩ := hnr i hi
      have htrue := (hci i hi).mpr rfl; rw [hall c hc] at htrue; simp at htrue
    · rw [not_nonempty_iff_eq_empty.mp hI, card_empty]

private lemma nrdCode_reindexCode_le [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (C : Finset (ι → Bool)) : nrdCode (reindexCode e C) ≤ nrdCode C := by
  classical
  refine nrdCode_le_iff.mpr fun J hnr ↦ ?_
  have hnrI : IsNonRedundantCode C (J.image e.symm) := fun i hi ↦ by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi; obtain ⟨c', hc', hcj⟩ := hnr j hj
    refine ⟨c' ∘ e, mem_reindexCode.mp hc', fun i' hi' ↦ ?_⟩
    obtain ⟨j', hj', rfl⟩ := mem_image.mp hi'; simpa [e.symm.injective.eq_iff] using hcj j' hj'
  exact (card_image_of_injective J e.symm.injective).symm ▸ hnrI.card_le_nrdCode
@[simp] theorem nrdCode_reindexCode [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (C : Finset (ι → Bool)) : nrdCode (reindexCode e C) = nrdCode C := by
  refine le_antisymm (nrdCode_reindexCode_le e C) ?_
  simpa only [reindexCode_symm_reindexCode] using nrdCode_reindexCode_le e.symm (reindexCode e C)

/-- Weighted coordinate sum `⟨w, c⟩ = ∑_{i : c_i = 1} w(i)` of a Boolean word `c`. -/
@[expose] def codeInner [Fintype ι] (w : ι → ℝ) (c : ι → Bool) : ℝ :=
  ∑ i : ι, if c i then w i else 0
theorem codeInner_def [Fintype ι] (w : ι → ℝ) (c : ι → Bool) :
    codeInner w c = ∑ i : ι, if c i then w i else 0 := rfl
@[simp] theorem codeInner_zero_left [Fintype ι] (c : ι → Bool) :
    codeInner (fun _ : ι ↦ 0) c = 0 := by simp [codeInner_def]
@[simp] theorem codeInner_zero_right [Fintype ι] (w : ι → ℝ) :
    codeInner w (fun _ : ι ↦ false) = 0 := by simp [codeInner_def]
@[simp] theorem codeInner_one_left [Fintype ι] (c : ι → Bool) :
    codeInner (fun _ : ι ↦ 1) c = (hammingWeight c : ℝ) := by
  rw [codeInner_def, hammingWeight_def, sum_boole]
theorem codeInner_nonneg [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (c : ι → Bool) :
    0 ≤ codeInner w c := sum_nonneg fun i _ ↦ by cases c i <;> [exact le_rfl; exact hw i]
@[simp] theorem codeInner_comp_equiv [Fintype ι] [Fintype ι'] (e : ι ≃ ι') (w : ι' → ℝ)
    (c : ι' → Bool) : codeInner (w ∘ e) (c ∘ e) = codeInner w c :=
  Fintype.sum_equiv e (fun i ↦ if c (e i) then w (e i) else 0) (fun j ↦ if c j then w j else 0)
    fun _ ↦ rfl

/-- `w : ι → ℝ` is an `ε`-sparsifier of Boolean code `C`. -/
@[expose] def IsCodeSparsifier [Fintype ι] (C : Finset (ι → Bool)) (ε : ℝ) (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ c ∈ C, (1 - ε) * (hammingWeight c : ℝ) ≤ codeInner w c ∧
    codeInner w c ≤ (1 + ε) * (hammingWeight c : ℝ)
theorem isCodeSparsifier_def [Fintype ι] (C : Finset (ι → Bool)) (ε : ℝ) (w : ι → ℝ) :
    IsCodeSparsifier C ε w = ((∀ i, 0 ≤ w i) ∧ ∀ c ∈ C,
      (1 - ε) * (hammingWeight c : ℝ) ≤ codeInner w c ∧
        codeInner w c ≤ (1 + ε) * (hammingWeight c : ℝ)) := rfl
theorem isCodeSparsifier_one [Fintype ι] (C : Finset (ι → Bool)) {ε : ℝ} (hε : 0 ≤ ε) :
    IsCodeSparsifier C ε (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ zero_le_one, fun c _ ↦ ?_⟩; rw [codeInner_one_left]
  have : (0 : ℝ) ≤ hammingWeight c := Nat.cast_nonneg _; constructor <;> nlinarith
theorem IsCodeSparsifier.anti_code [Fintype ι] {C₁ C₂ : Finset (ι → Bool)} {ε : ℝ} {w : ι → ℝ}
    (h : IsCodeSparsifier C₂ ε w) (hC : C₁ ⊆ C₂) : IsCodeSparsifier C₁ ε w :=
  ⟨h.1, fun c hc ↦ h.2 c (hC hc)⟩

/-- Minimum support size `\mathrm{SPR}(C, ε)` of an `ε`-sparsifier of Boolean code `C`. -/
@[expose] noncomputable def sprCode [Fintype ι] (C : Finset (ι → Bool)) (ε : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ w : ι → ℝ, IsCodeSparsifier C ε w ∧ weightSuppCard w = k}
theorem sprCode_def [Fintype ι] (C : Finset (ι → Bool)) (ε : ℝ) :
    sprCode C ε = sInf {k : ℕ | ∃ w : ι → ℝ, IsCodeSparsifier C ε w ∧ weightSuppCard w = k} := rfl

theorem sprCode_le_of_isCodeSparsifier [Fintype ι] {C : Finset (ι → Bool)} {ε : ℝ} {w : ι → ℝ}
    (hw : IsCodeSparsifier C ε w) : sprCode C ε ≤ weightSuppCard w := Nat.sInf_le ⟨w, hw, rfl⟩
theorem exists_isCodeSparsifier_eq_sprCode [Fintype ι] (C : Finset (ι → Bool)) {ε : ℝ}
    (hε : 0 ≤ ε) : ∃ w : ι → ℝ, IsCodeSparsifier C ε w ∧ weightSuppCard w = sprCode C ε :=
  Nat.sInf_mem (s := {k : ℕ | ∃ w : ι → ℝ, IsCodeSparsifier C ε w ∧ weightSuppCard w = k})
    ⟨_, _, isCodeSparsifier_one C hε, rfl⟩
theorem sprCode_le_card [Fintype ι] (C : Finset (ι → Bool)) (ε : ℝ) :
    sprCode C ε ≤ Fintype.card ι := sInf_weightSuppCard_le_card (IsCodeSparsifier C ε)
theorem sprCode_mono [Fintype ι] {C₁ C₂ : Finset (ι → Bool)} {ε : ℝ} (hε : 0 ≤ ε)
    (hC : C₁ ⊆ C₂) : sprCode C₁ ε ≤ sprCode C₂ ε :=
  let ⟨_, hw, hcard⟩ := exists_isCodeSparsifier_eq_sprCode C₂ hε
  hcard ▸ sprCode_le_of_isCodeSparsifier (hw.anti_code hC)

/-- Puncturing `C` to any non-redundant set `I` yields exact sparsity `#I` for `ε ∈ (0, 1)`. -/
theorem sprCode_punctureCode_eq_card_of_isNonRedundantCode {C : Finset (ι → Bool)} {I : Finset ι}
    (hnr : IsNonRedundantCode C I) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    sprCode (punctureCode I C) ε = #I := by
  classical
  refine le_antisymm (by simpa using sprCode_le_card (punctureCode I C) ε) ?_
  obtain ⟨w, hw, hcard⟩ := exists_isCodeSparsifier_eq_sprCode (punctureCode I C) hε0.le
  rw [← hcard]
  have hall : ∀ i : I, w i ≠ 0 := fun i ↦ by
    obtain ⟨c, hc, hci⟩ := hnr i.1 i.2
    have hmem : punctureWord I c ∈ punctureCode I C := mem_punctureCode.mpr ⟨c, hc, rfl⟩
    have hfilt : (Finset.univ.filter fun j : I ↦ punctureWord I c j = true) = {i} := by
      ext j; rw [mem_filter, mem_singleton, punctureWord_apply, hci j.1 j.2, ← Subtype.ext_iff]
      simp
    have hham : hammingWeight (punctureWord I c) = 1 := by
      rw [hammingWeight_def, hfilt, card_singleton]
    have hinner : codeInner w (punctureWord I c) = w i := by
      rw [codeInner_def, sum_eq_single i]
      · simp [punctureWord_apply, (hci i.1 i.2).mpr rfl]
      · intro j _ hne
        have hj : c j.1 = false := by
          cases hcj : c j.1 <;> [rfl; exact absurd (Subtype.ext ((hci j.1 j.2).mp hcj)) hne]
        simp [punctureWord_apply, hj]
      · intro h; exact absurd (mem_univ i) h
    have hlo := (hw.2 _ hmem).1; rw [hham, Nat.cast_one, mul_one, hinner] at hlo; linarith
  simp [weightSuppCard_def, filter_true_of_mem fun i _ ↦ hall i]

/-- Punctured non-redundancy lower bound `\mathrm{SPR}(C|_I, ε) = \mathrm{NRD}(C)`. -/
theorem exists_punctureCode_sprCode_eq_nrdCode [Fintype ι] (C : Finset (ι → Bool)) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) : ∃ I : Finset ι, sprCode (punctureCode I C) ε = nrdCode C :=
  let ⟨I, hnr, hcard⟩ := exists_isNonRedundantCode_card_eq_nrdCode C
  ⟨I, (sprCode_punctureCode_eq_card_of_isNonRedundantCode hnr hε0 hε1).trans hcard⟩

end Codes

/-- Non-linear `3`-bit code counterexample showing that unweighted `\mathrm{SPR}(C, ε)` can be
strictly smaller than `\mathrm{NRD}(C)` for every `ε ∈ (0, 1)`: `C = {(1, 0, 1), (0, 1, 1)}` has
`\mathrm{NRD}(C) = 2` and `\mathrm{SPR}(C, ε) = 1`. -/
theorem exists_code_sprCode_lt_nrdCode :
    ∃ C : Finset (Fin 3 → Bool), C.Nonempty ∧ (fun _ ↦ false) ∉ C ∧ nrdCode C = 2 ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → sprCode C ε = 1 := by
  classical
  let c₀ : Fin 3 → Bool := ![true, false, true]
  let c₁ : Fin 3 → Bool := ![false, true, true]
  let C : Finset (Fin 3 → Bool) := {c₀, c₁}
  refine ⟨C, ⟨c₀, by simp [C]⟩, ?_, ?_, fun ε hε0 hε1 ↦ ?_⟩
  · intro h0; simp only [C, mem_insert, mem_singleton] at h0
    rcases h0 with h | h <;> { have h2 := congr_fun h 2; simp [c₀, c₁] at h2 }
  · refine le_antisymm (nrdCode_le_iff.mpr fun I hnr ↦ ?_)
      (le_nrdCode_iff.mpr ⟨{0, 1}, ?_, by decide⟩)
    · by_contra hgt; have hcardI : #I = 3 := by have := card_le_univ I; simp at this; omega
      have hI : I = Finset.univ := eq_of_subset_of_card_le (subset_univ I) (by simp [hcardI])
      obtain ⟨c, hc, hci⟩ := hnr 2 (by simp [hI])
      have hc0 : c 0 = false := by
        cases h' : c 0 <;> [rfl; { have := (hci 0 (by simp [hI])).mp h'; omega }]
      have hc1 : c 1 = false := by
        cases h' : c 1 <;> [rfl; { have := (hci 1 (by simp [hI])).mp h'; omega }]
      simp only [C, mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl <;> [simp [c₀] at hc0; simp [c₁] at hc1]
    · intro i hi; simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> [refine ⟨c₀, by simp [C], ?_⟩; refine ⟨c₁, by simp [C], ?_⟩] <;>
        { intro i' hi'; simp only [mem_insert, mem_singleton] at hi'
          rcases hi' with rfl | rfl <;> decide }
  · have hham0 : hammingWeight c₀ = 2 := by decide
    have hham1 : hammingWeight c₁ = 2 := by decide
    refine le_antisymm ?_ ?_
    · let w : Fin 3 → ℝ := ![0, 0, 2]
      have hw : IsCodeSparsifier C ε w := by
        refine ⟨fun i ↦ by fin_cases i <;> norm_num [w], fun c hc ↦ ?_⟩
        simp only [C, mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl
        · have hin : codeInner w c₀ = 2 := by simp [codeInner_def, Fin.sum_univ_three, w, c₀]
          rw [hham0, hin]; push_cast; constructor <;> linarith
        · have hin : codeInner w c₁ = 2 := by simp [codeInner_def, Fin.sum_univ_three, w, c₁]
          rw [hham1, hin]; push_cast; constructor <;> linarith
      have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ w i ≠ 0) = {2} := by
        ext i; fin_cases i <;> simp [w]
      have hsupp : weightSuppCard w = 1 := by simp [weightSuppCard_def, hfilt]
      exact hsupp ▸ sprCode_le_of_isCodeSparsifier hw
    · obtain ⟨w, hw, hcard⟩ := exists_isCodeSparsifier_eq_sprCode C hε0.le; rw [← hcard]
      by_contra hlt; have h0 : weightSuppCard w = 0 := by omega
      rw [weightSuppCard_def, card_eq_zero, filter_eq_empty_iff] at h0
      have hwz : w = fun _ ↦ 0 := funext fun i ↦ not_not.mp (h0 (mem_univ i))
      have hlo := (hw.2 c₀ (by simp [C])).1
      rw [hwz, codeInner_zero_left, hham0] at hlo; push_cast at hlo; linarith

/-! ### Section 3: CSP ↔ Code Bridge and Weighted Sparsification -/

section BridgeAndWeighted
variable {ι ι' : Type*} {r : ℕ} {D X : Type*}

/-- `w : ι → ℝ` is a `(w₀, ε)`-sparsifier of Boolean code `C`. -/
@[expose] def IsWeightedCodeSparsifier [Fintype ι] (C : Finset (ι → Bool)) (w₀ : ι → ℝ) (ε : ℝ)
    (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ c ∈ C,
    (1 - ε) * codeInner w₀ c ≤ codeInner w c ∧ codeInner w c ≤ (1 + ε) * codeInner w₀ c
theorem isWeightedCodeSparsifier_def [Fintype ι] (C : Finset (ι → Bool)) (w₀ : ι → ℝ) (ε : ℝ)
    (w : ι → ℝ) : IsWeightedCodeSparsifier C w₀ ε w = ((∀ i, 0 ≤ w i) ∧ ∀ c ∈ C,
      (1 - ε) * codeInner w₀ c ≤ codeInner w c ∧ codeInner w c ≤ (1 + ε) * codeInner w₀ c) := rfl
@[simp] theorem isWeightedCodeSparsifier_one_iff [Fintype ι] (C : Finset (ι → Bool)) (ε : ℝ)
    (w : ι → ℝ) : IsWeightedCodeSparsifier C (fun _ ↦ 1) ε w ↔ IsCodeSparsifier C ε w := by
  simp [IsWeightedCodeSparsifier, IsCodeSparsifier]
theorem isWeightedCodeSparsifier_self [Fintype ι] (C : Finset (ι → Bool)) {w₀ : ι → ℝ}
    (hw₀ : ∀ i, 0 ≤ w₀ i) {ε : ℝ} (hε : 0 ≤ ε) : IsWeightedCodeSparsifier C w₀ ε w₀ := by
  refine ⟨hw₀, fun c _ ↦ ?_⟩; have := codeInner_nonneg hw₀ c; constructor <;> nlinarith

@[simp] theorem isWeightedCodeSparsifier_reindexCode_iff [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (C : Finset (ι → Bool)) (w₀' : ι' → ℝ) (ε : ℝ) (w' : ι' → ℝ) :
    IsWeightedCodeSparsifier (reindexCode e C) w₀' ε w' ↔
      IsWeightedCodeSparsifier C (w₀' ∘ e) ε (w' ∘ e) := by
  refine ⟨fun ⟨hw', hC'⟩ ↦ ⟨fun i ↦ hw' (e i), fun c hc ↦ ?_⟩,
    fun ⟨hw, hC⟩ ↦ ⟨fun j ↦ by rw [← e.apply_symm_apply j]; exact hw (e.symm j), fun c' hc' ↦ ?_⟩⟩
  · have hcomp : (c ∘ e.symm) ∘ e = c := by ext i; simp
    have hb := hC' (c ∘ e.symm) (mem_reindexCode.mpr (hcomp.symm ▸ hc))
    rwa [← codeInner_comp_equiv e w₀' (c ∘ e.symm), ← codeInner_comp_equiv e w' (c ∘ e.symm),
      hcomp] at hb
  · have hb := hC (c' ∘ e) (mem_reindexCode.mp hc')
    rwa [codeInner_comp_equiv, codeInner_comp_equiv] at hb
@[simp] theorem isCodeSparsifier_reindexCode_iff [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (C : Finset (ι → Bool)) (ε : ℝ) (w' : ι' → ℝ) :
    IsCodeSparsifier (reindexCode e C) ε w' ↔ IsCodeSparsifier C ε (w' ∘ e) := by
  simpa [Function.comp_def] using isWeightedCodeSparsifier_reindexCode_iff e C (fun _ ↦ 1) ε w'

/-- Minimum support size of a `(w₀, ε)`-sparsifier of code `C` for a fixed weight `w₀`. -/
@[expose] noncomputable def wsprCodeFixed [Fintype ι] (C : Finset (ι → Bool)) (w₀ : ι → ℝ)
    (ε : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ w : ι → ℝ, IsWeightedCodeSparsifier C w₀ ε w ∧ weightSuppCard w = k}
theorem wsprCodeFixed_def [Fintype ι] (C : Finset (ι → Bool)) (w₀ : ι → ℝ) (ε : ℝ) :
    wsprCodeFixed C w₀ ε =
      sInf {k : ℕ | ∃ w : ι → ℝ, IsWeightedCodeSparsifier C w₀ ε w ∧ weightSuppCard w = k} := rfl
theorem wsprCodeFixed_le_of_isWeightedCodeSparsifier [Fintype ι] {C : Finset (ι → Bool)}
    {w₀ : ι → ℝ} {ε : ℝ} {w : ι → ℝ} (hw : IsWeightedCodeSparsifier C w₀ ε w) :
    wsprCodeFixed C w₀ ε ≤ weightSuppCard w := Nat.sInf_le ⟨w, hw, rfl⟩
theorem exists_isWeightedCodeSparsifier_eq_wsprCodeFixed [Fintype ι] (C : Finset (ι → Bool))
    {w₀ : ι → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ w : ι → ℝ, IsWeightedCodeSparsifier C w₀ ε w ∧ weightSuppCard w = wsprCodeFixed C w₀ ε :=
  Nat.sInf_mem (s := {k | ∃ w, IsWeightedCodeSparsifier C w₀ ε w ∧ weightSuppCard w = k})
    ⟨weightSuppCard w₀, w₀, isWeightedCodeSparsifier_self C hw₀ hε, rfl⟩
@[simp] theorem wsprCodeFixed_one [Fintype ι] (C : Finset (ι → Bool)) (ε : ℝ) :
    wsprCodeFixed C (fun _ ↦ 1) ε = sprCode C ε := by simp [wsprCodeFixed_def, sprCode_def]
theorem wsprCodeFixed_le_card [Fintype ι] (C : Finset (ι → Bool)) (w₀ : ι → ℝ) (ε : ℝ) :
    wsprCodeFixed C w₀ ε ≤ Fintype.card ι :=
  sInf_weightSuppCard_le_card (IsWeightedCodeSparsifier C w₀ ε)
@[simp] theorem wsprCodeFixed_reindexCode [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (C : Finset (ι → Bool)) (w₀' : ι' → ℝ) (ε : ℝ) :
    wsprCodeFixed (reindexCode e C) w₀' ε = wsprCodeFixed C (w₀' ∘ e) ε := by
  rw [wsprCodeFixed_def, wsprCodeFixed_def]; congr 1; ext k
  refine ⟨fun ⟨w', hw', hk⟩ ↦ ⟨w' ∘ e,
    (isWeightedCodeSparsifier_reindexCode_iff e C w₀' ε w').mp hw',
    (weightSuppCard_comp_equiv e w').trans hk⟩, fun ⟨w, hw, hk⟩ ↦ ?_⟩
  refine ⟨w ∘ e.symm, ?_, (weightSuppCard_comp_equiv e.symm w).trans hk⟩
  rw [isWeightedCodeSparsifier_reindexCode_iff]; have hcomp : (w ∘ e.symm) ∘ e = w := by ext i; simp
  rwa [hcomp]
@[simp] theorem sprCode_reindexCode [Fintype ι] [Fintype ι'] (e : ι ≃ ι') (C : Finset (ι → Bool))
    (ε : ℝ) : sprCode (reindexCode e C) ε = sprCode C ε := by
  simpa [Function.comp_def] using wsprCodeFixed_reindexCode e C (fun _ ↦ 1) ε

/-- Worst-case weighted `ε`-sparsity `\mathrm{wSPR}(C, ε)` over all `w₀ : ι → ℝ_{> 0}`. -/
@[expose] noncomputable def wsprCode [Fintype ι] (C : Finset (ι → Bool)) (ε : ℝ) : ℕ :=
  sSup {k : ℕ | ∃ w₀ : ι → ℝ, (∀ i, 0 < w₀ i) ∧ wsprCodeFixed C w₀ ε = k}
theorem wsprCode_def [Fintype ι] (C : Finset (ι → Bool)) (ε : ℝ) :
    wsprCode C ε = sSup {k : ℕ | ∃ w₀ : ι → ℝ, (∀ i, 0 < w₀ i) ∧ wsprCodeFixed C w₀ ε = k} := rfl
private lemma wsprCode_set_nonempty [Fintype ι] (C : Finset (ι → Bool)) (ε : ℝ) :
    {k : ℕ | ∃ w₀ : ι → ℝ, (∀ i, 0 < w₀ i) ∧ wsprCodeFixed C w₀ ε = k}.Nonempty :=
  ⟨wsprCodeFixed C (fun _ ↦ 1) ε, fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩
private lemma bddAbove_wsprCode_set [Fintype ι] (C : Finset (ι → Bool)) (ε : ℝ) :
    BddAbove {k : ℕ | ∃ w₀ : ι → ℝ, (∀ i, 0 < w₀ i) ∧ wsprCodeFixed C w₀ ε = k} :=
  ⟨Fintype.card ι, fun _ ⟨w₀, _, hk⟩ ↦ hk ▸ wsprCodeFixed_le_card C w₀ ε⟩
theorem wsprCodeFixed_le_wsprCode [Fintype ι] (C : Finset (ι → Bool)) {w₀ : ι → ℝ}
    (hw₀ : ∀ i, 0 < w₀ i) (ε : ℝ) : wsprCodeFixed C w₀ ε ≤ wsprCode C ε :=
  le_csSup (bddAbove_wsprCode_set C ε) ⟨w₀, hw₀, rfl⟩
theorem wsprCode_le_iff [Fintype ι] {C : Finset (ι → Bool)} {ε : ℝ} {k : ℕ} :
    wsprCode C ε ≤ k ↔ ∀ w₀ : ι → ℝ, (∀ i, 0 < w₀ i) → wsprCodeFixed C w₀ ε ≤ k := by
  rw [wsprCode_def, csSup_le_iff (bddAbove_wsprCode_set C ε) (wsprCode_set_nonempty C ε)]
  refine ⟨fun h w₀ hw₀ ↦ h _ ⟨w₀, hw₀, rfl⟩, ?_⟩; rintro h _ ⟨w₀, hw₀, rfl⟩; exact h w₀ hw₀
theorem wsprCode_le_card [Fintype ι] (C : Finset (ι → Bool)) (ε : ℝ) :
    wsprCode C ε ≤ Fintype.card ι := wsprCode_le_iff.mpr fun w₀ _ ↦ wsprCodeFixed_le_card C w₀ ε
/-- Unweighted code sparsity is at most weighted code sparsity. -/
theorem sprCode_le_wsprCode [Fintype ι] (C : Finset (ι → Bool)) (ε : ℝ) :
    sprCode C ε ≤ wsprCode C ε :=
  wsprCodeFixed_one C ε ▸ wsprCodeFixed_le_wsprCode C (fun _ ↦ zero_lt_one) ε
@[simp] theorem wsprCode_reindexCode [Fintype ι] [Fintype ι'] (e : ι ≃ ι') (C : Finset (ι → Bool))
    (ε : ℝ) : wsprCode (reindexCode e C) ε = wsprCode C ε := by
  rw [wsprCode_def, wsprCode_def]; congr 1; ext k
  refine ⟨fun ⟨w₀', hw₀', hk⟩ ↦ ⟨w₀' ∘ e, fun i ↦ hw₀' (e i),
    (wsprCodeFixed_reindexCode e C w₀' ε).symm.trans hk⟩, ?_⟩
  rintro ⟨w₀, hw₀, rfl⟩; refine ⟨w₀ ∘ e.symm, fun j ↦ hw₀ (e.symm j), ?_⟩
  rw [wsprCodeFixed_reindexCode]; have hcomp : (w₀ ∘ e.symm) ∘ e = w₀ := by ext i; simp
  rw [hcomp]

/-- Satisfiability codeword `c_σ : Ψ → Bool` associated to assignment `σ : X → D`. -/
noncomputable def satCodeword (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) (σ : X → D) :
    Ψ → Bool := fun y ↦ by classical exact decide ((σ ∘ y.1) ∈ R)
theorem satCodeword_def (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) (σ : X → D)
    [DecidablePred fun y : Ψ ↦ (σ ∘ y.1) ∈ R] :
    satCodeword R Ψ σ = fun y ↦ decide ((σ ∘ y.1) ∈ R) := by
  ext y; unfold satCodeword; by_cases h : (σ ∘ y.1) ∈ R <;> simp [h]
@[simp, grind =] theorem satCodeword_apply_eq_true {R : Set (Fin r → D)} {Ψ : Finset (Fin r → X)}
    {σ : X → D} {y : Ψ} : satCodeword R Ψ σ y = true ↔ (σ ∘ y.1) ∈ R := by
  classical
  rw [satCodeword_def]; simp
@[simp, grind =] theorem satCodeword_apply_eq_false {R : Set (Fin r → D)} {Ψ : Finset (Fin r → X)}
    {σ : X → D} {y : Ψ} : satCodeword R Ψ σ y = false ↔ (σ ∘ y.1) ∉ R := by
  classical
  rw [satCodeword_def]; simp
@[simp] theorem hammingWeight_satCodeword (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X))
    (σ : X → D) : hammingWeight (satCodeword R Ψ σ) = cspWeight R Ψ σ := by
  classical
  rw [hammingWeight_def, cspWeight_def]
  exact card_bij (fun y _ ↦ y.1)
    (fun y hy ↦ mem_filter.mpr ⟨y.2, satCodeword_apply_eq_true.mp (mem_filter.mp hy).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun y hy ↦
      ⟨⟨y, (mem_filter.mp hy).1⟩,
        mem_filter.mpr ⟨mem_univ _, satCodeword_apply_eq_true.mpr (mem_filter.mp hy).2⟩, rfl⟩
@[simp] theorem codeInner_satCodeword (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) (w : Ψ → ℝ)
    (σ : X → D) : codeInner w (satCodeword R Ψ σ) = cspWeightedVal R Ψ w σ := by
  classical
  rw [codeInner_def, cspWeightedVal_def]; refine sum_congr rfl fun y _ ↦ ?_
  by_cases hy : (σ ∘ y.1) ∈ R <;> simp [hy]

/-- Satisfiability code `C_{R, Ψ} = {c_σ : σ : X → D}` of a CSP instance `Ψ`. -/
noncomputable def satCode [Fintype X] [Fintype D] (R : Set (Fin r → D))
    (Ψ : Finset (Fin r → X)) : Finset (Ψ → Bool) := by
  classical exact Finset.univ.image (satCodeword R Ψ)
theorem satCode_def [Fintype X] [DecidableEq X] [Fintype D] (R : Set (Fin r → D))
    (Ψ : Finset (Fin r → X)) [DecidableEq (Ψ → Bool)] :
    satCode R Ψ = Finset.univ.image (satCodeword R Ψ) := by unfold satCode; ext; simp
@[simp, grind =] theorem mem_satCode [Fintype X] [Fintype D] {R : Set (Fin r → D)}
    {Ψ : Finset (Fin r → X)} {c : Ψ → Bool} :
    c ∈ satCode R Ψ ↔ ∃ σ : X → D, satCodeword R Ψ σ = c := by
  classical
  rw [satCode_def]; simp
@[simp] theorem isCodeSparsifier_satCode_iff [Fintype X] [Fintype D] (R : Set (Fin r → D))
    (Ψ : Finset (Fin r → X)) (ε : ℝ) (w : Ψ → ℝ) :
    IsCodeSparsifier (satCode R Ψ) ε w ↔ IsCSPSparsifier R Ψ ε w := by
  simp [IsCodeSparsifier, IsCSPSparsifier]

/-- Sparsity of a CSP instance `Ψ` equals the code sparsity of `C_{R, Ψ}`. -/
theorem sprCSPInstance_eq_sprCode_satCode [Fintype X] [Fintype D] (R : Set (Fin r → D))
    (Ψ : Finset (Fin r → X)) (ε : ℝ) : sprCSPInstance R Ψ ε = sprCode (satCode R Ψ) ε := by
  simp [sprCSPInstance_def, sprCode_def]

/-- Complement non-redundancy of a CSP instance `Ψ` equals the code non-redundancy of `C_{R, Ψ}`. -/
theorem nrdCSPInstance_compl_eq_nrdCode_satCode [Fintype X] [Fintype D] (R : Set (Fin r → D))
    (Ψ : Finset (Fin r → X)) : nrdCSPInstance Rᶜ Ψ = nrdCode (satCode R Ψ) := by
  classical
  refine le_antisymm (nrdCSPInstance_le_iff.mpr fun Y' hsub hnr ↦ ?_)
    (nrdCode_le_iff.mpr fun I hnr ↦ ?_)
  · let I : Finset Ψ := Ψ.attach.filter fun y ↦ y.1 ∈ Y'
    have hnrI : IsNonRedundantCode (satCode R Ψ) I := fun y hy ↦ by
      obtain ⟨σ, hnRc, hall⟩ := hnr y.1 (mem_filter.mp hy).2
      rw [Set.mem_compl_iff, not_not] at hnRc
      refine ⟨satCodeword R Ψ σ, mem_satCode.mpr ⟨σ, rfl⟩, fun y' hy' ↦ ?_⟩
      rw [satCodeword_apply_eq_true, Subtype.ext_iff]
      exact ⟨fun hR ↦ by by_contra hne; exact hall y'.1 (mem_filter.mp hy').2 hne hR,
        fun hEq ↦ hEq ▸ hnRc⟩
    have hcard : #Y' = #I := (card_bij (fun y _ ↦ y.1) (fun y hy ↦ (mem_filter.mp hy).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun z hz ↦
        ⟨⟨z, hsub hz⟩, mem_filter.mpr ⟨mem_attach _ _, hz⟩, rfl⟩).symm
    exact hcard ▸ hnrI.card_le_nrdCode
  · let Y' : Finset (Fin r → X) := I.image Subtype.val
    have hsub : Y' ⊆ Ψ := fun _ hz ↦ let ⟨y, _, hy⟩ := mem_image.mp hz; hy ▸ y.2
    have hnrY : IsNonRedundantCSP Rᶜ Y' := fun z hz ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz; obtain ⟨c, hc, hcy⟩ := hnr y hy
      obtain ⟨σ, rfl⟩ := mem_satCode.mp hc; refine ⟨σ, ?_, fun z' hz' hne ↦ ?_⟩
      · rw [Set.mem_compl_iff, not_not, ← satCodeword_apply_eq_true]; exact (hcy y hy).mpr rfl
      · obtain ⟨y', hy', rfl⟩ := mem_image.mp hz'
        rw [Set.mem_compl_iff, ← satCodeword_apply_eq_true]
        exact fun htrue ↦ hne (congr_arg Subtype.val ((hcy y' hy').mp htrue))
    exact (card_image_of_injective I Subtype.val_injective).symm ▸
      le_nrdCSPInstance_iff.mpr ⟨Y', hsub, hnrY, le_rfl⟩

/-- Worst-case CSP sparsity `\mathrm{SPR}(R, n, ε)` equals `\max_Ψ \mathrm{SPR}(C_{R, Ψ}, ε)`. -/
theorem sprCSP_eq_sup_sprCode_satCode [Fintype D] (R : Set (Fin r → D)) (n : ℕ) (ε : ℝ) :
    sprCSP R n ε =
      (Finset.univ : Finset (Finset (Fin r → Fin n))).sup fun Ψ ↦ sprCode (satCode R Ψ) ε := by
  rw [sprCSP_def]; exact sup_congr rfl fun Ψ _ ↦ sprCSPInstance_eq_sprCode_satCode R Ψ ε
/-- Complement CSP non-redundancy `\mathrm{NRD}(Rᶜ, n)` equals `\max_Ψ \mathrm{NRD}(C_{R, Ψ})`. -/
theorem nrdCSP_compl_eq_sup_nrdCode_satCode [Fintype D] (R : Set (Fin r → D)) (n : ℕ) :
    nrdCSP Rᶜ n =
      (Finset.univ : Finset (Finset (Fin r → Fin n))).sup fun Ψ ↦ nrdCode (satCode R Ψ) := by
  rw [nrdCSP_eq_sup_nrdCSPInstance]
  exact sup_congr rfl fun Ψ _ ↦ nrdCSPInstance_compl_eq_nrdCode_satCode R Ψ

/-- `w : Ψ → ℝ` is a `(w₀, ε)`-sparsifier of CSP instance `Ψ` for predicate `R`. -/
@[expose] def IsWeightedCSPSparsifier (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) (w₀ : Ψ → ℝ)
    (ε : ℝ) (w : Ψ → ℝ) : Prop :=
  (∀ y, 0 ≤ w y) ∧ ∀ σ : X → D,
    (1 - ε) * cspWeightedVal R Ψ w₀ σ ≤ cspWeightedVal R Ψ w σ ∧
      cspWeightedVal R Ψ w σ ≤ (1 + ε) * cspWeightedVal R Ψ w₀ σ
theorem isWeightedCSPSparsifier_def (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) (w₀ : Ψ → ℝ)
    (ε : ℝ) (w : Ψ → ℝ) : IsWeightedCSPSparsifier R Ψ w₀ ε w = ((∀ y, 0 ≤ w y) ∧ ∀ σ : X → D,
      (1 - ε) * cspWeightedVal R Ψ w₀ σ ≤ cspWeightedVal R Ψ w σ ∧
        cspWeightedVal R Ψ w σ ≤ (1 + ε) * cspWeightedVal R Ψ w₀ σ) := rfl

/-- Minimum support size of a `(w₀, ε)`-sparsifier of weighted CSP instance `(Ψ, w₀)`. -/
@[expose] noncomputable def wsprCSPInstance (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X))
    (w₀ : Ψ → ℝ) (ε : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ w : Ψ → ℝ, IsWeightedCSPSparsifier R Ψ w₀ ε w ∧ weightSuppCard w = k}
theorem wsprCSPInstance_def (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) (w₀ : Ψ → ℝ) (ε : ℝ) :
    wsprCSPInstance R Ψ w₀ ε =
      sInf {k : ℕ | ∃ w : Ψ → ℝ, IsWeightedCSPSparsifier R Ψ w₀ ε w ∧ weightSuppCard w = k} := rfl
theorem wsprCSPInstance_le_of_isWeightedCSPSparsifier {R : Set (Fin r → D)}
    {Ψ : Finset (Fin r → X)} {w₀ : Ψ → ℝ} {ε : ℝ} {w : Ψ → ℝ}
    (hw : IsWeightedCSPSparsifier R Ψ w₀ ε w) : wsprCSPInstance R Ψ w₀ ε ≤ weightSuppCard w :=
  Nat.sInf_le ⟨w, hw, rfl⟩
theorem wsprCSPInstance_eq_wsprCodeFixed_satCode [Fintype X] [Fintype D] (R : Set (Fin r → D))
    (Ψ : Finset (Fin r → X)) (w₀ : Ψ → ℝ) (ε : ℝ) :
    wsprCSPInstance R Ψ w₀ ε = wsprCodeFixed (satCode R Ψ) w₀ ε := by
  simp [wsprCSPInstance_def, wsprCodeFixed_def, IsWeightedCSPSparsifier, IsWeightedCodeSparsifier]
theorem wsprCSPInstance_le_card (R : Set (Fin r → D)) (Ψ : Finset (Fin r → X)) (w₀ : Ψ → ℝ)
    (ε : ℝ) : wsprCSPInstance R Ψ w₀ ε ≤ #Ψ :=
  (sInf_weightSuppCard_le_card (IsWeightedCSPSparsifier R Ψ w₀ ε)).trans_eq (Fintype.card_coe Ψ)

/-- Worst-case weighted `ε`-sparsity `\mathrm{wSPR}(R, n, ε)` of predicate `R` on `n` variables. -/
@[expose] noncomputable def wsprCSP (R : Set (Fin r → D)) (n : ℕ) (ε : ℝ) : ℕ :=
  sSup {k : ℕ | ∃ (Ψ : Finset (Fin r → Fin n)) (w₀ : Ψ → ℝ),
    (∀ y, 0 < w₀ y) ∧ wsprCSPInstance R Ψ w₀ ε = k}
theorem wsprCSP_def (R : Set (Fin r → D)) (n : ℕ) (ε : ℝ) :
    wsprCSP R n ε = sSup {k : ℕ | ∃ (Ψ : Finset (Fin r → Fin n)) (w₀ : Ψ → ℝ),
      (∀ y, 0 < w₀ y) ∧ wsprCSPInstance R Ψ w₀ ε = k} := rfl
private lemma wsprCSP_set_nonempty (R : Set (Fin r → D)) (n : ℕ) (ε : ℝ) :
    {k : ℕ | ∃ (Ψ : Finset (Fin r → Fin n)) (w₀ : Ψ → ℝ),
      (∀ y, 0 < w₀ y) ∧ wsprCSPInstance R Ψ w₀ ε = k}.Nonempty :=
  ⟨wsprCSPInstance R ∅ (fun _ ↦ 1) ε, ∅, fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩
private lemma bddAbove_wsprCSP_set (R : Set (Fin r → D)) (n : ℕ) (ε : ℝ) :
    BddAbove {k : ℕ | ∃ (Ψ : Finset (Fin r → Fin n)) (w₀ : Ψ → ℝ),
      (∀ y, 0 < w₀ y) ∧ wsprCSPInstance R Ψ w₀ ε = k} :=
  ⟨n ^ r, fun _ ⟨Ψ, w₀, _, hk⟩ ↦
    hk ▸ (wsprCSPInstance_le_card R Ψ w₀ ε).trans (by simpa using card_le_univ Ψ)⟩
/-- Unweighted CSP sparsity is at most weighted CSP sparsity. -/
theorem sprCSP_le_wsprCSP (R : Set (Fin r → D)) (n : ℕ) (ε : ℝ) :
    sprCSP R n ε ≤ wsprCSP R n ε := by
  rw [sprCSP_def]; refine Finset.sup_le fun Ψ _ ↦ ?_
  have h1 : sprCSPInstance R Ψ ε = wsprCSPInstance R Ψ (fun _ ↦ 1) ε := by
    simp [sprCSPInstance_def, wsprCSPInstance_def, IsCSPSparsifier, IsWeightedCSPSparsifier]
  exact h1 ▸ le_csSup (bddAbove_wsprCSP_set R n ε) ⟨Ψ, fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩
/-- Worst-case weighted CSP sparsity `\mathrm{wSPR}(R, n, ε)` equals
`\max_Ψ \mathrm{wSPR}(C_{R, Ψ}, ε)`. -/
theorem wsprCSP_eq_sup_wsprCode_satCode [Fintype D] (R : Set (Fin r → D)) (n : ℕ) (ε : ℝ) :
    wsprCSP R n ε =
      (Finset.univ : Finset (Finset (Fin r → Fin n))).sup fun Ψ ↦ wsprCode (satCode R Ψ) ε := by
  refine le_antisymm ?_ (Finset.sup_le fun Ψ _ ↦ wsprCode_le_iff.mpr fun w₀ hw₀ ↦ ?_)
  · rw [wsprCSP_def, csSup_le_iff (bddAbove_wsprCSP_set R n ε) (wsprCSP_set_nonempty R n ε)]
    rintro _ ⟨Ψ, w₀, hw₀, rfl⟩; rw [wsprCSPInstance_eq_wsprCodeFixed_satCode]
    exact (wsprCodeFixed_le_wsprCode (satCode R Ψ) hw₀ ε).trans
      (le_sup (f := fun Φ ↦ wsprCode (satCode R Φ) ε) (mem_univ Ψ))
  · rw [← wsprCSPInstance_eq_wsprCodeFixed_satCode]
    exact le_csSup (bddAbove_wsprCSP_set R n ε) ⟨Ψ, w₀, hw₀, rfl⟩

/-! ### Section 4: Code and CSP Chain Length -/

/-- A chain of length `ℓ` in Boolean code `C` is a pair of injective maps `a : Fin ℓ → ι` and
`c : Fin ℓ → ι → Bool` into `C` with `1`s on the diagonal and `0`s strictly below the diagonal. -/
@[expose] def IsCodeChain (C : Finset (ι → Bool)) (ℓ : ℕ) (a : Fin ℓ → ι) (c : Fin ℓ → ι → Bool) :
    Prop :=
  Function.Injective a ∧ Function.Injective c ∧ (∀ i, c i ∈ C) ∧
    (∀ i, c i (a i) = true) ∧ ∀ i j, i < j → c j (a i) = false
theorem isCodeChain_def (C : Finset (ι → Bool)) (ℓ : ℕ) (a : Fin ℓ → ι) (c : Fin ℓ → ι → Bool) :
    IsCodeChain C ℓ a c = (Function.Injective a ∧ Function.Injective c ∧ (∀ i, c i ∈ C) ∧
      (∀ i, c i (a i) = true) ∧ ∀ i j, i < j → c j (a i) = false) := rfl
theorem IsCodeChain.mk' {C : Finset (ι → Bool)} {ℓ : ℕ} {a : Fin ℓ → ι} {c : Fin ℓ → ι → Bool}
    (ha : Function.Injective a) (hcC : ∀ i, c i ∈ C) (hdiag : ∀ i, c i (a i) = true)
    (htri : ∀ i j, i < j → c j (a i) = false) : IsCodeChain C ℓ a c := by
  refine ⟨ha, fun i j hij ↦ ?_, hcC, hdiag, htri⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have h1 := hdiag i; have h2 := htri i j hlt; rw [hij] at h1; simp [h1] at h2
  · rfl
  · have h1 := hdiag j; have h2 := htri j i hgt; rw [← hij] at h1; simp [h1] at h2
theorem isCodeChain_zero (C : Finset (ι → Bool)) : IsCodeChain C 0 Fin.elim0 Fin.elim0 :=
  ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- Chain length `\mathrm{CL}(C)` of a Boolean code `C`. -/
@[expose] noncomputable def clCode (C : Finset (ι → Bool)) : ℕ :=
  sSup {ℓ : ℕ | ∃ (a : Fin ℓ → ι) (c : Fin ℓ → ι → Bool), IsCodeChain C ℓ a c}
theorem clCode_def (C : Finset (ι → Bool)) :
    clCode C = sSup {ℓ : ℕ | ∃ (a : Fin ℓ → ι) (c : Fin ℓ → ι → Bool), IsCodeChain C ℓ a c} := rfl
private lemma clCode_set_nonempty (C : Finset (ι → Bool)) :
    {ℓ : ℕ | ∃ (a : Fin ℓ → ι) (c : Fin ℓ → ι → Bool), IsCodeChain C ℓ a c}.Nonempty :=
  ⟨0, Fin.elim0, Fin.elim0, isCodeChain_zero C⟩
private lemma bddAbove_clCode_set [Finite ι] (C : Finset (ι → Bool)) :
    BddAbove {ℓ : ℕ | ∃ (a : Fin ℓ → ι) (c : Fin ℓ → ι → Bool), IsCodeChain C ℓ a c} := by
  cases nonempty_fintype ι
  exact ⟨Fintype.card ι, fun _ ⟨a, _, ha, _⟩ ↦ by simpa using Fintype.card_le_of_injective a ha⟩

theorem IsCodeChain.le_clCode [Finite ι] {C : Finset (ι → Bool)} {ℓ : ℕ} {a : Fin ℓ → ι}
    {c : Fin ℓ → ι → Bool} (h : IsCodeChain C ℓ a c) : ℓ ≤ clCode C :=
  le_csSup (bddAbove_clCode_set C) ⟨a, c, h⟩
theorem exists_isCodeChain_clCode [Finite ι] (C : Finset (ι → Bool)) :
    ∃ (a : Fin (clCode C) → ι) (c : Fin (clCode C) → ι → Bool), IsCodeChain C (clCode C) a c :=
  Nat.sSup_mem (clCode_set_nonempty C) (bddAbove_clCode_set C)
theorem le_clCode_iff [Finite ι] {C : Finset (ι → Bool)} {k : ℕ} :
    k ≤ clCode C ↔ ∃ (a : Fin k → ι) (c : Fin k → ι → Bool), IsCodeChain C k a c := by
  refine ⟨fun hk ↦ ?_, fun ⟨_, _, hch⟩ ↦ hch.le_clCode⟩
  obtain ⟨a, c, hch⟩ := exists_isCodeChain_clCode C; let emb := Fin.castLE hk
  exact ⟨a ∘ emb, c ∘ emb, IsCodeChain.mk' (hch.1.comp (Fin.castLE_injective hk))
    (fun i ↦ hch.2.2.1 (emb i)) (fun i ↦ hch.2.2.2.1 (emb i))
    (fun i j hij ↦ hch.2.2.2.2 (emb i) (emb j) hij)⟩
theorem clCode_le_iff [Finite ι] {C : Finset (ι → Bool)} {k : ℕ} :
    clCode C ≤ k ↔ ∀ ℓ a c, IsCodeChain C ℓ a c → ℓ ≤ k := by
  rw [clCode_def, csSup_le_iff (bddAbove_clCode_set C) (clCode_set_nonempty C)]
  exact ⟨fun h ℓ a c hch ↦ h ℓ ⟨a, c, hch⟩, fun h ℓ ⟨a, c, hch⟩ ↦ h ℓ a c hch⟩
theorem clCode_le_card [Fintype ι] (C : Finset (ι → Bool)) : clCode C ≤ Fintype.card ι :=
  clCode_le_iff.mpr fun _ a _ hch ↦ by simpa using Fintype.card_le_of_injective a hch.1
theorem clCode_mono [Finite ι] {C₁ C₂ : Finset (ι → Bool)} (h : C₁ ⊆ C₂) :
    clCode C₁ ≤ clCode C₂ :=
  clCode_le_iff.mpr fun _ _ _ hch ↦
    (IsCodeChain.mk' hch.1 (fun i ↦ h (hch.2.2.1 i)) hch.2.2.2.1 hch.2.2.2.2).le_clCode
@[simp] theorem clCode_empty [Finite ι] : clCode (∅ : Finset (ι → Bool)) = 0 := by
  rw [← Nat.le_zero, clCode_le_iff]; intro ℓ _ _ hch; by_cases h0 : ℓ = 0
  · omega
  · exact absurd (hch.2.2.1 ⟨0, Nat.pos_of_ne_zero h0⟩) (notMem_empty _)

private lemma clCode_reindexCode_le [Finite ι] [Finite ι'] (e : ι ≃ ι')
    (C : Finset (ι → Bool)) : clCode (reindexCode e C) ≤ clCode C :=
  clCode_le_iff.mpr fun _ a c hch ↦
    (IsCodeChain.mk' (a := e.symm ∘ a) (c := fun i ↦ c i ∘ e) (e.symm.injective.comp hch.1)
      (fun i ↦ mem_reindexCode.mp (hch.2.2.1 i)) (fun i ↦ by simpa using hch.2.2.2.1 i)
      (fun i j hij ↦ by simpa using hch.2.2.2.2 i j hij)).le_clCode
@[simp] theorem clCode_reindexCode [Finite ι] [Finite ι'] (e : ι ≃ ι') (C : Finset (ι → Bool)) :
    clCode (reindexCode e C) = clCode C := by
  refine le_antisymm (clCode_reindexCode_le e C) ?_
  simpa only [reindexCode_symm_reindexCode] using clCode_reindexCode_le e.symm (reindexCode e C)

/-- Chain length of a code is always at least its non-redundancy:
`\mathrm{NRD}(C) ≤ \mathrm{CL}(C)`. -/
theorem nrdCode_le_clCode [Fintype ι] (C : Finset (ι → Bool)) : nrdCode C ≤ clCode C := by
  obtain ⟨I, hnr, hcard⟩ := exists_isNonRedundantCode_card_eq_nrdCode C; rw [← hcard]
  let e : Fin #I ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  choose cw hcw_mem hcw_iff using fun i : I ↦ hnr i.1 i.2
  refine (IsCodeChain.mk' (a := fun k ↦ (e k).1) (c := fun k ↦ cw (e k))
    (Subtype.val_injective.comp e.injective) (fun k ↦ hcw_mem (e k))
    (fun k ↦ (hcw_iff (e k) (e k).1 (e k).2).mpr rfl) fun i j hij ↦ ?_).le_clCode
  cases hval : cw (e j) (e i).1
  · rfl
  · exact absurd (e.injective (Subtype.ext ((hcw_iff (e j) (e i).1 (e i).2).mp hval))) hij.ne

/-- A chain of length `ℓ` for CSP predicate `R` on variable type `X`. -/
@[expose] def IsCSPChain (R : Set (Fin r → D)) (X : Type*) (ℓ : ℕ)
    (Ψ : Fin ℓ → Finset (Fin r → X)) : Prop :=
  ∀ i j : Fin ℓ, i < j → satCSP R (Ψ i) ⊂ satCSP R (Ψ j)
theorem isCSPChain_def (R : Set (Fin r → D)) (X : Type*) (ℓ : ℕ) (Ψ : Fin ℓ → Finset (Fin r → X)) :
    IsCSPChain R X ℓ Ψ = (∀ i j : Fin ℓ, i < j → satCSP R (Ψ i) ⊂ satCSP R (Ψ j)) := rfl
theorem isCSPChain_one (R : Set (Fin r → D)) : IsCSPChain R X 1 (fun _ ↦ ∅) :=
  fun _ _ hij ↦ absurd hij (by omega)

/-- Chain length `\mathrm{CL}(R, n)` of CSP predicate `R` on `n` variables. -/
@[expose] noncomputable def clCSP (R : Set (Fin r → D)) (n : ℕ) : ℕ :=
  sSup {ℓ : ℕ | ∃ Ψ : Fin ℓ → Finset (Fin r → Fin n), IsCSPChain R (Fin n) ℓ Ψ}
theorem clCSP_def (R : Set (Fin r → D)) (n : ℕ) :
    clCSP R n = sSup {ℓ : ℕ | ∃ Ψ : Fin ℓ → Finset (Fin r → Fin n), IsCSPChain R (Fin n) ℓ Ψ} := rfl
private lemma clCSP_set_nonempty (R : Set (Fin r → D)) (n : ℕ) :
    {ℓ : ℕ | ∃ Ψ : Fin ℓ → Finset (Fin r → Fin n), IsCSPChain R (Fin n) ℓ Ψ}.Nonempty :=
  ⟨1, fun _ ↦ ∅, isCSPChain_one R⟩
private lemma bddAbove_clCSP_set (R : Set (Fin r → D)) (n : ℕ) :
    BddAbove {ℓ : ℕ | ∃ Ψ : Fin ℓ → Finset (Fin r → Fin n), IsCSPChain R (Fin n) ℓ Ψ} := by
  refine ⟨Fintype.card (Finset (Fin r → Fin n)), fun _ ⟨Ψ, hch⟩ ↦ ?_⟩
  have hinj : Function.Injective Ψ := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd (congr_arg (satCSP R) hij) (hch i j hlt).ne
    · rfl
    · exact absurd (congr_arg (satCSP R) hij.symm) (hch j i hgt).ne
  simpa using Fintype.card_le_of_injective Ψ hinj
theorem one_le_clCSP (R : Set (Fin r → D)) (n : ℕ) : 1 ≤ clCSP R n :=
  le_csSup (bddAbove_clCSP_set R n) ⟨fun _ ↦ ∅, isCSPChain_one R⟩
theorem exists_isCSPChain_clCSP (R : Set (Fin r → D)) (n : ℕ) :
    ∃ Ψ : Fin (clCSP R n) → Finset (Fin r → Fin n), IsCSPChain R (Fin n) (clCSP R n) Ψ :=
  Nat.sSup_mem (clCSP_set_nonempty R n) (bddAbove_clCSP_set R n)
theorem le_clCSP_iff {R : Set (Fin r → D)} {n k : ℕ} :
    k ≤ clCSP R n ↔ ∃ Ψ : Fin k → Finset (Fin r → Fin n), IsCSPChain R (Fin n) k Ψ :=
  ⟨fun hk ↦ let ⟨Ψ, hch⟩ := exists_isCSPChain_clCSP R n;
    ⟨Ψ ∘ Fin.castLE hk, fun i j hij ↦ hch (Fin.castLE hk i) (Fin.castLE hk j) hij⟩,
   fun ⟨Ψ, hch⟩ ↦ le_csSup (bddAbove_clCSP_set R n) ⟨Ψ, hch⟩⟩
theorem clCSP_le_iff {R : Set (Fin r → D)} {n k : ℕ} :
    clCSP R n ≤ k ↔ ∀ ℓ (Ψ : Fin ℓ → Finset (Fin r → Fin n)), IsCSPChain R (Fin n) ℓ Ψ → ℓ ≤ k := by
  rw [clCSP_def, csSup_le_iff (bddAbove_clCSP_set R n) (clCSP_set_nonempty R n)]
  exact ⟨fun h ℓ Ψ hch ↦ h ℓ ⟨Ψ, hch⟩, fun h ℓ ⟨Ψ, hch⟩ ↦ h ℓ Ψ hch⟩

/-- Combinatorial characterization of CSP chain length: `\mathrm{CL}(R, n) ≥ ℓ + 1` iff there exist
`ℓ` assignments and `ℓ` clauses on an `n`-element variable set forming an upper-triangular
satisfaction separation. -/
theorem add_one_le_clCSP_iff [Fintype X] (R : Set (Fin r → D)) {n ℓ : ℕ}
    (hn : Fintype.card X = n) :
    ℓ + 1 ≤ clCSP R n ↔ ∃ (σ : Fin ℓ → X → D) (y : Fin ℓ → Fin r → X),
      ∀ i : Fin ℓ, (∀ j : Fin ℓ, j < i → (σ i ∘ y j) ∈ R) ∧ (σ i ∘ y i) ∉ R := by
  classical
  let e : X ≃ Fin n := Fintype.equivFinOfCardEq hn; rw [le_clCSP_iff]
  constructor
  · rintro ⟨Φ, hch⟩
    have hstep : ∀ i : Fin ℓ, ∃ (τ : Fin n → D) (z : Fin r → Fin n),
        z ∈ Φ ⟨ℓ - 1 - i.1, by omega⟩ ∧ (τ ∘ z) ∉ R ∧ τ ∈ satCSP R (Φ ⟨ℓ - i.1, by omega⟩) := by
      intro i; obtain ⟨τ, hτ2, hτ1⟩ := Set.exists_of_ssubset
        (hch ⟨ℓ - 1 - i.1, by omega⟩ ⟨ℓ - i.1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
      rw [mem_satCSP] at hτ1; push Not at hτ1
      obtain ⟨z, hz, hnz⟩ := hτ1; exact ⟨τ, z, hz, hnz, hτ2⟩
    choose τ z hz hnz hτ using hstep
    refine ⟨fun i ↦ τ i ∘ e, fun i ↦ e.symm ∘ z i, fun i ↦ ⟨fun j hji ↦ ?_,
      by simpa [Function.comp_def] using hnz i⟩⟩
    have hsub : satCSP R (Φ ⟨ℓ - i.1, by omega⟩) ⊆ satCSP R (Φ ⟨ℓ - 1 - j.1, by omega⟩) := by
      rcases eq_or_lt_of_le (show ℓ - i.1 ≤ ℓ - 1 - j.1 by omega) with hEq | hlt
      · rw [show (⟨ℓ - i.1, by omega⟩ : Fin (ℓ + 1)) = ⟨ℓ - 1 - j.1, by omega⟩ from Fin.ext hEq]
      · exact (hch _ _ (Fin.mk_lt_mk.mpr hlt)).subset
    simpa [Function.comp_def] using hsub (hτ i) (z j) (hz j)
  · rintro ⟨σ, y, hsep⟩
    let Φ : Fin (ℓ + 1) → Finset (Fin r → Fin n) := fun m ↦
      ((Finset.univ : Finset (Fin ℓ)).filter fun j ↦ j.1 < ℓ - m.1).image fun j ↦ e ∘ y j
    refine ⟨Φ, fun m₁ m₂ hm ↦ ?_⟩
    have hm_val : m₁.1 < m₂.1 := hm
    have hΦsub : Φ m₂ ⊆ Φ m₁ := fun z hz ↦ by
      simp only [Φ, mem_image, mem_filter, mem_univ, true_and] at hz ⊢
      obtain ⟨j, hj, rfl⟩ := hz; exact ⟨j, by omega, rfl⟩
    refine Set.ssubset_iff_subset_ne.mpr ⟨satCSP_anti hΦsub, fun hEq ↦ ?_⟩
    let k : Fin ℓ := ⟨ℓ - m₂.1, by omega⟩
    let τ : Fin n → D := σ k ∘ e.symm
    have hτ2 : τ ∈ satCSP R (Φ m₂) := fun z hz ↦ by
      simp only [Φ, mem_image, mem_filter, mem_univ, true_and] at hz; obtain ⟨j, hj, rfl⟩ := hz
      simpa [τ, Function.comp_def] using (hsep k).1 j (Fin.mk_lt_mk.mpr hj)
    rw [← hEq] at hτ2
    have hk_mem : e ∘ y k ∈ Φ m₁ := by
      simp only [Φ, mem_image, mem_filter, mem_univ, true_and]; exact ⟨k, by simp [k]; omega, rfl⟩
    exact (by simpa [τ, Function.comp_def] using (hsep k).2 : (τ ∘ (e ∘ y k)) ∉ R)
      (hτ2 (e ∘ y k) hk_mem)

/-- Exact off-by-one identity `\mathrm{CL}(Rᶜ, n) - 1 = \max_Ψ \mathrm{CL}(C_{R, Ψ})`. -/
theorem clCSP_compl_sub_one_eq_sup_clCode_satCode [Fintype D] (R : Set (Fin r → D)) (n : ℕ) :
    clCSP Rᶜ n - 1 =
      (Finset.univ : Finset (Finset (Fin r → Fin n))).sup fun Ψ ↦ clCode (satCode R Ψ) := by
  classical
  have h1 : 1 ≤ clCSP Rᶜ n := one_le_clCSP Rᶜ n
  have hiff : ∀ ℓ : ℕ, ℓ ≤ clCSP Rᶜ n - 1 ↔
      ℓ ≤ (Finset.univ : Finset (Finset (Fin r → Fin n))).sup fun Ψ ↦ clCode (satCode R Ψ) := by
    intro ℓ; rw [show ℓ ≤ clCSP Rᶜ n - 1 ↔ ℓ + 1 ≤ clCSP Rᶜ n by omega,
      add_one_le_clCSP_iff Rᶜ (Fintype.card_fin n)]
    constructor
    · rintro ⟨σ, y, hsep⟩
      have hy_inj : Function.Injective y := fun i j hij ↦ by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact absurd (hij ▸ (hsep j).1 i hlt) (hsep j).2
        · rfl
        · exact absurd (hij.symm ▸ (hsep i).1 j hgt) (hsep i).2
      let Ψ : Finset (Fin r → Fin n) := Finset.univ.image y
      have hch : IsCodeChain (satCode R Ψ) ℓ (fun i ↦ ⟨y i, mem_image_of_mem y (mem_univ i)⟩)
          (fun i ↦ satCodeword R Ψ (σ i)) :=
        IsCodeChain.mk' (fun _ _ h ↦ hy_inj (congr_arg Subtype.val h))
          (fun i ↦ mem_satCode.mpr ⟨σ i, rfl⟩)
          (fun i ↦ satCodeword_apply_eq_true.mpr (Set.notMem_compl_iff.mp (hsep i).2))
          (fun i j hij ↦ satCodeword_apply_eq_false.mpr ((hsep j).1 i hij))
      exact hch.le_clCode.trans (le_sup (f := fun Φ ↦ clCode (satCode R Φ)) (mem_univ Ψ))
    · intro hle
      obtain ⟨Ψ, -, hsup⟩ := exists_mem_eq_sup (Finset.univ : Finset (Finset (Fin r → Fin n)))
        ⟨∅, mem_univ ∅⟩ (fun Ψ ↦ clCode (satCode R Ψ))
      obtain ⟨a, c, hch⟩ := le_clCode_iff.mp (hsup ▸ hle)
      choose σ hσ using fun i : Fin ℓ ↦ mem_satCode.mp (hch.2.2.1 i)
      refine ⟨σ, fun i ↦ (a i).1, fun i ↦ ⟨fun j hji ↦ ?_, ?_⟩⟩
      · rw [Set.mem_compl_iff, ← satCodeword_apply_eq_false (Ψ := Ψ) (y := a j), hσ i]
        exact hch.2.2.2.2 j i hji
      · rw [Set.mem_compl_iff, not_not, ← satCodeword_apply_eq_true (Ψ := Ψ) (y := a i), hσ i]
        exact hch.2.2.2.1 i
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

private lemma sup_polylog_bound {n k : ℕ} {K ε : ℝ} (hr : 1 ≤ r) (hn : 1 ≤ n) (hK : 0 ≤ K)
    (f g : Finset (Fin r → Fin n) → ℕ) (B : ℕ) (hf0 : f ∅ = 0) (hgB : ∀ Ψ, g Ψ ≤ B)
    (hfg : ∀ Ψ : Finset (Fin r → Fin n), Ψ.Nonempty →
      (f Ψ : ℝ) ≤ K * (g Ψ : ℝ) * (Real.logb 2 (4 * (#Ψ : ℝ))) ^ k / ε ^ 2) :
    (((Finset.univ : Finset (Finset (Fin r → Fin n))).sup f : ℕ) : ℝ) ≤
      K * (B : ℝ) * ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ k / ε ^ 2 := by
  have hn_real : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  obtain ⟨Ψ, -, hsup⟩ := exists_mem_eq_sup (Finset.univ : Finset (Finset (Fin r → Fin n)))
    ⟨∅, mem_univ ∅⟩ f
  rw [hsup]; by_cases hΨ : Ψ.Nonempty
  · have hm_real : (1 : ℝ) ≤ #Ψ := Nat.one_le_cast.mpr (card_pos.mpr hΨ)
    have hlog_m : 0 ≤ Real.logb 2 (4 * (#Ψ : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
    have hpow4 : (4 : ℝ) ≤ (4 : ℝ) ^ r := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hr
    have hm_le : 4 * (#Ψ : ℝ) ≤ (4 * (n : ℝ)) ^ r := by
      have hmn : (#Ψ : ℝ) ≤ (n : ℝ) ^ r := by exact_mod_cast (by simpa using card_le_univ Ψ)
      calc 4 * (#Ψ : ℝ) ≤ 4 * (n : ℝ) ^ r := by linarith
        _ ≤ (4 : ℝ) ^ r * (n : ℝ) ^ r :=
            mul_le_mul_of_nonneg_right hpow4 (pow_nonneg (by positivity) r)
        _ = (4 * (n : ℝ)) ^ r := (mul_pow 4 (n : ℝ) r).symm
    have hlog_le : (Real.logb 2 (4 * (#Ψ : ℝ))) ^ k ≤
        ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ k :=
      pow_le_pow_left₀ hlog_m ((Real.logb_le_logb_of_le (by norm_num) (by positivity)
        hm_le).trans_eq (Real.logb_pow 2 (4 * (n : ℝ)) r)) k
    have hg_le : (g Ψ : ℝ) ≤ (B : ℝ) := by exact_mod_cast hgB Ψ
    refine (hfg Ψ hΨ).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_le hK)
      (pow_nonneg hlog_m k)).trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  · rw [not_nonempty_iff_eq_empty.mp hΨ, hf0, Nat.cast_zero]
    have : 0 ≤ Real.logb 2 (4 * (n : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
    positivity

/-- General reduction from polylogarithmic code sparsification upper bounds to CSP sparsification
bounds. -/
theorem sprCSP_bounds_of_sprCode_bound [Finite D] {n k : ℕ} (R : Set (Fin r → D)) {K ε : ℝ}
    (hr : 1 ≤ r) (hn : 1 ≤ n) (hK : 0 ≤ K) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hCode : ∀ (m : ℕ) (C : Finset (Fin m → Bool)), 0 < m →
      (sprCode C ε : ℝ) ≤ K * (nrdCode C : ℝ) * (Real.logb 2 (4 * (m : ℝ))) ^ k / ε ^ 2) :
    nrdCSP Rᶜ n ≤ sprCSP R n ε ∧ (sprCSP R n ε : ℝ) ≤
      K * (nrdCSP Rᶜ n : ℝ) * ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ k / ε ^ 2 := by
  cases nonempty_fintype D; refine ⟨nrdCSP_compl_le_sprCSP R n hε0 hε1, ?_⟩
  rw [sprCSP_eq_sup_sprCode_satCode]
  refine sup_polylog_bound hr hn hK (fun Ψ ↦ sprCode (satCode R Ψ) ε)
    (fun Ψ ↦ nrdCode (satCode R Ψ)) (nrdCSP Rᶜ n) ?_ ?_ fun Ψ hΨ ↦ ?_
  · simpa using sprCode_le_card (satCode R (∅ : Finset (Fin r → Fin n))) ε
  · intro Ψ; rw [nrdCSP_compl_eq_sup_nrdCode_satCode]
    exact le_sup (f := fun Φ ↦ nrdCode (satCode R Φ)) (mem_univ Ψ)
  · let e : Ψ ≃ Fin #Ψ := Fintype.equivFinOfCardEq (by simp)
    simpa using hCode #Ψ (reindexCode e (satCode R Ψ)) (card_pos.mpr hΨ)

/-- General reduction from weighted code sparsification bounds in terms of `\mathrm{CL}(C)` to
weighted CSP sparsification bounds in terms of `\mathrm{CL}(Rᶜ, n)`. -/
theorem wsprCSP_bounds_of_wsprCode_bounds [Finite D] {n k : ℕ} (R : Set (Fin r → D))
    {K ε : ℝ} (hr : 1 ≤ r) (hn : 1 ≤ n) (hK : 0 ≤ K)
    (hCode : ∀ (m : ℕ) (C : Finset (Fin m → Bool)), 0 < m →
      clCode C ≤ wsprCode C ε ∧
        (wsprCode C ε : ℝ) ≤ K * (clCode C : ℝ) * (Real.logb 2 (4 * (m : ℝ))) ^ k / ε ^ 2) :
    clCSP Rᶜ n - 1 ≤ wsprCSP R n ε ∧ (wsprCSP R n ε : ℝ) ≤
      K * (clCSP Rᶜ n : ℝ) * ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ k / ε ^ 2 := by
  cases nonempty_fintype D; constructor
  · rw [clCSP_compl_sub_one_eq_sup_clCode_satCode, wsprCSP_eq_sup_wsprCode_satCode]
    refine Finset.sup_le fun Ψ _ ↦ ?_; by_cases hΨ : Ψ.Nonempty
    · let e : Ψ ≃ Fin #Ψ := Fintype.equivFinOfCardEq (by simp)
      have hb : clCode (satCode R Ψ) ≤ wsprCode (satCode R Ψ) ε := by
        simpa using (hCode #Ψ (reindexCode e (satCode R Ψ)) (card_pos.mpr hΨ)).1
      exact hb.trans (le_sup (f := fun Φ ↦ wsprCode (satCode R Φ) ε) (mem_univ Ψ))
    · rw [not_nonempty_iff_eq_empty.mp hΨ]
      have h0 : clCode (satCode R (∅ : Finset (Fin r → Fin n))) = 0 := by
        simpa using clCode_le_card (satCode R (∅ : Finset (Fin r → Fin n)))
      simp [h0]
  · rw [wsprCSP_eq_sup_wsprCode_satCode]
    refine sup_polylog_bound hr hn hK (fun Ψ ↦ wsprCode (satCode R Ψ) ε)
      (fun Ψ ↦ clCode (satCode R Ψ)) (clCSP Rᶜ n) ?_ ?_ fun Ψ hΨ ↦ ?_
    · simpa using wsprCode_le_card (satCode R (∅ : Finset (Fin r → Fin n))) ε
    · intro Ψ; have hle1 : clCode (satCode R Ψ) ≤ clCSP Rᶜ n - 1 :=
        clCSP_compl_sub_one_eq_sup_clCode_satCode R n ▸
          le_sup (f := fun Φ ↦ clCode (satCode R Φ)) (mem_univ Ψ)
      omega
    · let e : Ψ ≃ Fin #Ψ := Fintype.equivFinOfCardEq (by simp)
      simpa using (hCode #Ψ (reindexCode e (satCode R Ψ)) (card_pos.mpr hΨ)).2

end BridgeAndWeighted

end Papers.arxiv_2411_03451
