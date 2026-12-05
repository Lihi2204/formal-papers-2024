module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.FaithfulnessCold
public import Papers.arxiv_2408_02550.FaithfulnessDisjoint
public import Papers.arxiv_2408_02550.FaithfulnessToriCycs
public import Papers.arxiv_2408_02550.NexptimeTiling
public import Papers.arxiv_2408_02550.PredicatesCIPolyPowTwo
public import Papers.arxiv_2408_02550.PredicatesCIWitness
public import Papers.arxiv_2408_02550.TilingReductionPoly

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import all Papers.arxiv_2408_02550.Defs
import all Papers.arxiv_2408_02550.DisjointCI
import all Papers.arxiv_2408_02550.EntropyTools
import all Papers.arxiv_2408_02550.FaithfulnessDisjoint
import all Papers.arxiv_2408_02550.PredicatesCIPoly
import all Papers.arxiv_2408_02550.PredicatesCISlots
import all Papers.arxiv_2408_02550.PredicatesCIWitnessBase

/-!
# Main Theorems: $\mathrm{coNEXPTIME}$-Hardness of Bounded CI Implication (`arXiv:2408.02550v1`)

Assembles the full reduction chain and proves the headline theorems of Michał Makowski's paper
*On the Complexity of the Conditional Independence Implication Problem With Bounded Cardinalities*
(`arXiv:2408.02550v1`):

1. **Theorem `\label{thm:repr}` (`Section 4.7`) and Power-of-Two Variant (`Section 5`)**:
   - `mem_periodicBoundedTilingLang_iff_not_holds_reducePeriodicToCI`
   - `polyTimeManyOneReducible_periodic_boundedCI_compl`
   - `thm_repr`
   - `mem_powTwoPeriodicTilingLang_iff_not_holds_reducePowTwoToConstCI`
   - `polyTimeManyOneReducible_powTwoPeriodic_constBoundedCI_compl`
2. **Theorem `\label{thm:hard}` (`Section 2`) & Theorem `\label{thm:disjoint}` (`Section 6`)**:
   - `boundedCILang_isCoNEXPTIMEHard`
   - `constantBoundedCILang_isCoNEXPTIMEHard`
   - `disjointBoundedCILang_isCoNEXPTIMEHard`
   - `disjointConstantBoundedCILang_isCoNEXPTIMEHard`
   - `thm_hard`, `thm_disjoint`, `thm_disjoint_finite`
   - Dedicated no-bounds `ConstBoundedCIInst` and `encodeConstBoundedCIInst` variants
     (`constBoundedNoBoundsLang_isCoNEXPTIMEHard`,
     `disjointConstBoundedNoBoundsLang_isCoNEXPTIMEHard`)
3. **Carrier Faithfulness & Non-Vacuity Witnesses (`Section 2` & `Section 6`)**:
   - `boundedCIInst_holds_iff_general` & `boundedCIInst_holds_iff_card_codomain`
   - `extBoundedCIInst_holds_iff_general` & `extBoundedCIInst_holds_iff_card_codomain`
   - `isWangSystem_iff_exists_wangTileSystem`: van Emde Boas (1997) colored-edge Wang tile
     characterization.
   - Non-vacuity witnesses for all four CI implication languages, `ExtBoundedCIInst`, and
     `InCoNEXPTIME`.

## Source correspondence

- `ci-conexptime.tex`, Section 2, Section 3, Section 4.7, Section 5, and Section 6.

## Formalization notes

- See `Papers/arxiv_2408_02550/README.md` (`## Formalization Notes`) for verified Case-1
  counterexamples and sharp repairs on Section 4.6 ($\mathcal{D}_{21}$ and $m, n = 1$ boundary
  cases) and Section 4.1 ($\mathrm{Cycs}$ support uniformity).
-/

public section

namespace Papers.arxiv_2408_02550

open Computability InformationTheory
open scoped ENNReal

/-! ### Section 1: Theorem `\label{thm:repr}` and Power-of-Two Constant-Bounded Reduction -/

section RepresentationAndReductions

private lemma mod_succ_step_main {K : ℕ} (hK : 0 < K) {P : Fin K → Fin K → Prop}
    (h1 : ∀ m (hm : m + 1 < K), P ⟨m, by omega⟩ ⟨m + 1, hm⟩)
    (hw : P ⟨K - 1, by omega⟩ ⟨0, hK⟩) (x : ℕ) :
    P ⟨x % K, Nat.mod_lt _ hK⟩ ⟨(x + 1) % K, Nat.mod_lt _ hK⟩ := by
  by_cases hk1 : K = 1
  · subst hk1; simpa [Fin.ext_iff, Nat.mod_one] using hw
  · by_cases hlt : x % K + 1 < K
    · have hltK : 1 < K := by omega
      have hmod : (x + 1) % K = x % K + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hltK, Nat.mod_eq_of_lt hlt]
      rw [show (⟨(x + 1) % K, Nat.mod_lt _ hK⟩ : Fin K) = ⟨x % K + 1, hlt⟩ from Fin.ext hmod]
      exact h1 (x % K) hlt
    · have hxm : x % K = K - 1 := by have := Nat.mod_lt x hK; omega
      have heq : (x + 1) % K = 0 := by
        rw [Nat.add_mod, hxm, Nat.mod_eq_of_lt (show 1 < K by omega),
          Nat.sub_add_cancel hK, Nat.mod_self]
      rw [show (⟨x % K, Nat.mod_lt _ hK⟩ : Fin K) = ⟨K - 1, by omega⟩ from Fin.ext hxm,
        show (⟨(x + 1) % K, Nat.mod_lt _ hK⟩ : Fin K) = ⟨0, hK⟩ from Fin.ext heq]
      exact hw

private lemma isPeriodicTiling_double_main {D : TilingSystem} {K L : ℕ} (hK : 0 < K) (hL : 0 < L)
    (grid : Fin K → Fin L → Fin D.numTiles) (hper : IsPeriodicTiling D grid) :
    let K' := if K = 1 then 2 else K; let L' := if L = 1 then 2 else L
    IsPeriodicTiling D (fun (i : Fin K') (j : Fin L') ↦
      grid ⟨i.1 % K, Nat.mod_lt _ hK⟩ ⟨j.1 % L, Nat.mod_lt _ hL⟩) := by
  intro K' L'; rw [isPeriodicTiling_def, isValidTiling_def] at hper ⊢
  have hK'pos : 0 < K' := by dsimp [K']; split_ifs <;> omega
  have hL'pos : 0 < L' := by dsimp [L']; split_ifs <;> omega
  have hKdiv : K ∣ K' := by dsimp [K']; split_ifs with h <;> [exact ⟨2, by rw [h]⟩; exact dvd_rfl]
  have hLdiv : L ∣ L' := by dsimp [L']; split_ifs with h <;> [exact ⟨2, by rw [h]⟩; exact dvd_rfl]
  have hH := fun x y ↦ mod_succ_step_main hK (P := fun a b ↦ D.horiz (grid a y) (grid b y) = true)
    (fun m hm ↦ hper.1.1 m hm y) (hper.2.1 hK y) x
  have hV := fun x y ↦ mod_succ_step_main hL (P := fun a b ↦ D.vert (grid x a) (grid x b) = true)
    (fun n hn ↦ hper.1.2 x n hn) (hper.2.2 x hL) y
  refine ⟨⟨fun m _ n ↦ hH m _, fun m n _ ↦ hV _ n⟩, fun _ n ↦ ?_, fun m _ ↦ ?_⟩
  · have hi0 : (⟨0, hK'pos⟩ : Fin K').1 % K = ((K' - 1) + 1) % K := by
      dsimp; rw [Nat.sub_add_cancel hK'pos, Nat.dvd_iff_mod_eq_zero.1 hKdiv]
    simpa [hi0] using hH (K' - 1) ⟨n.1 % L, Nat.mod_lt _ hL⟩
  · have hj0 : (⟨0, hL'pos⟩ : Fin L').1 % L = ((L' - 1) + 1) % L := by
      dsimp; rw [Nat.sub_add_cancel hL'pos, Nat.dvd_iff_mod_eq_zero.1 hLdiv]
    simpa [hj0] using hV ⟨m.1 % K, Nat.mod_lt _ hK⟩ (L' - 1)

/-- Semantic equivalence of `reducePeriodicToCI` (`Section 4.7`, Theorem `\label{thm:repr}`):
`(D, targetTile, m, n) ∈ periodicBoundedTilingLang` iff `¬ (reducePeriodicToCI inst).Holds`. -/
theorem mem_periodicBoundedTilingLang_iff_not_holds_reducePeriodicToCI
    (inst : PeriodicBoundedTilingInst) :
    inst ∈ periodicBoundedTilingLang ↔ ¬ (reducePeriodicToCI inst).Holds := by
  rw [reducePeriodicToCI_def]
  by_cases h2 : 2 ≤ inst.maxWidth ∧ 2 ≤ inst.maxHeight
  · rw [ite_eq_left h2, compileAEIP_iff, not_not, mem_periodicBoundedTilingLang_iff]
    refine ⟨?_, fun ⟨K, L, hK, hKm, hL, hLn, grid, hper, i, j, hij⟩ ↦
      ⟨K, L, by omega, hKm, by omega, hLn, grid, hper, i, j, hij⟩⟩
    rintro ⟨K, L, hK, hKm, hL, hLn, grid, hper, i, j, hij⟩
    let K' := if K = 1 then 2 else K; let L' := if L = 1 then 2 else L
    have hK' : 2 ≤ K' := by dsimp [K']; split_ifs <;> omega
    have hK'm : K' ≤ inst.maxWidth := by dsimp [K']; split_ifs <;> omega
    have hL' : 2 ≤ L' := by dsimp [L']; split_ifs <;> omega
    have hL'n : L' ≤ inst.maxHeight := by dsimp [L']; split_ifs <;> omega
    refine ⟨K', L', hK', hK'm, hL', hL'n,
      fun x y ↦ grid ⟨x.1 % K, Nat.mod_lt _ hK⟩ ⟨y.1 % L, Nat.mod_lt _ hL⟩,
      isPeriodicTiling_double_main hK hL grid hper,
      ⟨i.1, by dsimp [K']; split_ifs <;> omega⟩, ⟨j.1, by dsimp [L']; split_ifs <;> omega⟩, ?_⟩
    simp only [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2, Fin.eta, hij]
  · have h1 : inst.maxWidth ≤ 1 ∨ inst.maxHeight ≤ 1 := by omega
    have h1d := hasOneDimPeriodicTiling_eq_true_iff inst.D inst.targetTile h1
    change hasOneDimPeriodicTiling inst.D inst.targetTile inst.maxWidth inst.maxHeight = true ↔
      inst ∈ periodicBoundedTilingLang at h1d
    rw [ite_eq_right h2, ← h1d]
    cases h1v : hasOneDimPeriodicTiling inst.D inst.targetTile inst.maxWidth inst.maxHeight
    · simp [trivTrueCIInst_holds]
    · simp [not_trivFalseCIInst_holds]

/-- Polynomial-time many-one reduction from `Periodic Bounded Tiling` to the complement of
`Bounded CI Implication` (`Section 4.7`, Theorem `\label{thm:repr}`). -/
theorem polyTimeManyOneReducible_periodic_boundedCI_compl :
    PolyTimeManyOneReducible encodePeriodicBoundedTilingInst encodeBoundedCIInst
      periodicBoundedTilingLang boundedCILangᶜ := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨reducePeriodicToCI, computableInPolyTime_reducePeriodicToCI, fun inst ↦ ?_⟩
  rw [Set.mem_compl_iff, mem_boundedCILang_iff]
  exact mem_periodicBoundedTilingLang_iff_not_holds_reducePeriodicToCI inst

/-- Representation theorem (`Section 4.7`, Theorem `\label{thm:repr}`): for any tiling system `D`,
designated tile `targetTile`, and bounds `m, n`, `reducePeriodicToCI ⟨D, targetTile, m, n⟩` holds
iff `D` admits no periodic tiling of size at most `m × n` using `targetTile`, and
`reducePeriodicToCI` is computable in polynomial time. -/
theorem thm_repr (D : TilingSystem) (targetTile : Fin D.numTiles) (m n : ℕ) :
    ∃ inst : BoundedCIInst,
      (inst.Holds ↔
        ¬ ∃ (K L : ℕ), 0 < K ∧ K ≤ m ∧ 0 < L ∧ L ≤ n ∧
          ∃ grid : Fin K → Fin L → Fin D.numTiles,
            IsPeriodicTiling D grid ∧ ∃ i j, grid i j = targetTile) ∧
      ComputableInPolyTime encodePeriodicBoundedTilingInst encodeBoundedCIInst
        reducePeriodicToCI := by
  let pInst : PeriodicBoundedTilingInst := ⟨D, targetTile, m, n⟩
  have h := mem_periodicBoundedTilingLang_iff_not_holds_reducePeriodicToCI pInst
  rw [mem_periodicBoundedTilingLang_iff] at h
  exact ⟨reducePeriodicToCI pInst, (not_iff_comm.mp h.symm).symm,
    computableInPolyTime_reducePeriodicToCI⟩

/-- Semantic equivalence of `reducePowTwoToConstCI` (`Section 5`):
`inst ∈ powTwoPeriodicTilingLang` iff `¬ (reducePowTwoToConstCI inst).Holds`. -/
theorem mem_powTwoPeriodicTilingLang_iff_not_holds_reducePowTwoToConstCI
    (inst : PowTwoPeriodicTilingInst) :
    inst ∈ powTwoPeriodicTilingLang ↔ ¬ (reducePowTwoToConstCI inst).Holds := by
  rw [reducePowTwoToConstCI_def, mem_powTwoPeriodicTilingLang_iff,
    mem_periodicBoundedTilingLang_iff]
  dsimp only
  by_cases h1 : 1 ≤ inst.expWidth ∧ 1 ≤ inst.expHeight
  · have h2W : 2 ≤ 2 ^ inst.expWidth :=
      (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) h1.1)
    have h2H : 2 ≤ 2 ^ inst.expHeight :=
      (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) h1.2)
    rw [ite_eq_left h1, compileAEIP_iff, not_not]
    refine ⟨?_, fun ⟨K, L, hK, hKm, hL, hLn, grid, hper, i, j, hij⟩ ↦
      ⟨K, L, by omega, hKm, by omega, hLn, grid, hper, i, j, hij⟩⟩
    rintro ⟨K, L, hK, hKm, hL, hLn, grid, hper, i, j, hij⟩
    let K' := if K = 1 then 2 else K; let L' := if L = 1 then 2 else L
    have hK' : 2 ≤ K' := by dsimp [K']; split_ifs <;> omega
    have hK'm : K' ≤ 2 ^ inst.expWidth := by dsimp [K']; split_ifs <;> omega
    have hL' : 2 ≤ L' := by dsimp [L']; split_ifs <;> omega
    have hL'n : L' ≤ 2 ^ inst.expHeight := by dsimp [L']; split_ifs <;> omega
    refine ⟨K', L', hK', hK'm, hL', hL'n,
      fun x y ↦ grid ⟨x.1 % K, Nat.mod_lt _ hK⟩ ⟨y.1 % L, Nat.mod_lt _ hL⟩,
      isPeriodicTiling_double_main hK hL grid hper,
      ⟨i.1, by dsimp [K']; split_ifs <;> omega⟩, ⟨j.1, by dsimp [L']; split_ifs <;> omega⟩, ?_⟩
    simp only [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2, Fin.eta, hij]
  · have hle1 : 2 ^ inst.expWidth ≤ 1 ∨ 2 ^ inst.expHeight ≤ 1 := by
      rcases not_and_or.mp h1 with hW | hH
      · left; have hw0 : inst.expWidth = 0 := by omega
        rw [hw0]; simp
      · right; have hh0 : inst.expHeight = 0 := by omega
        rw [hh0]; simp
    have h1d := hasOneDimPeriodicTiling_eq_true_iff inst.D inst.targetTile hle1
    rw [mem_periodicBoundedTilingLang_iff] at h1d
    rw [ite_eq_right h1, ← h1d]
    cases h1v : hasOneDimPeriodicTiling inst.D inst.targetTile
        (2 ^ inst.expWidth) (2 ^ inst.expHeight)
    · simp [trivTrueCIInst_holds]
    · simp [not_trivFalseCIInst_holds]

/-- Polynomial-time many-one reduction from `Power-of-two Periodic Bounded Tiling` to the
complement of `Constant-bounded CI Implication` (`Section 5`). -/
theorem polyTimeManyOneReducible_powTwoPeriodic_constBoundedCI_compl :
    PolyTimeManyOneReducible encodePowTwoPeriodicTilingInst encodeBoundedCIInst
      powTwoPeriodicTilingLang constantBoundedCILangᶜ := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨reducePowTwoToConstCI, computableInPolyTime_reducePowTwoToConstCI, fun inst ↦ ?_⟩
  rw [Set.mem_compl_iff, mem_constantBoundedCILang_iff,
    and_iff_right (isConstantBounded_reducePowTwoToConstCI inst)]
  exact mem_powTwoPeriodicTilingLang_iff_not_holds_reducePowTwoToConstCI inst

end RepresentationAndReductions

/-! ### Section 2: Theorem `\label{thm:hard}` ($\mathrm{coNEXPTIME}$-Hardness Results) -/

section MainHardness

/-- `Bounded CI Implication` is unconditionally $\mathrm{coNEXPTIME}$-hard
(`Theorem \label{thm:hard}`, `Section 2`). -/
theorem boundedCILang_isCoNEXPTIMEHard :
    IsCoNEXPTIMEHard encodeBoundedCIInst boundedCILang :=
  IsCoNEXPTIMEHard.of_manyOneReducible_compl binaryBoundedTilingLang_isNEXPTIMEHard
    (polyTimeManyOneReducible_binary_periodic.trans
      polyTimeManyOneReducible_periodic_boundedCI_compl)

/-- `Constant-bounded CI Implication` is unconditionally $\mathrm{coNEXPTIME}$-hard
(`Theorem \label{thm:hard}`, `Section 2`). -/
theorem constantBoundedCILang_isCoNEXPTIMEHard :
    IsCoNEXPTIMEHard encodeBoundedCIInst constantBoundedCILang :=
  IsCoNEXPTIMEHard.of_manyOneReducible_compl binaryBoundedTilingLang_isNEXPTIMEHard
    (polyTimeManyOneReducible_binary_powTwoPeriodic.trans
      polyTimeManyOneReducible_powTwoPeriodic_constBoundedCI_compl)

/-- Disjoint `Bounded CI Implication` is unconditionally $\mathrm{coNEXPTIME}$-hard
(`Theorem \label{thm:hard}`, `Section 2` & `Section 6`). -/
theorem disjointBoundedCILang_isCoNEXPTIMEHard :
    IsCoNEXPTIMEHard encodeBoundedCIInst disjointBoundedCILang :=
  boundedCILang_isCoNEXPTIMEHard.of_manyOneReducible polyTimeManyOneReducible_boundedCI_disjoint

/-- Disjoint `Constant-bounded CI Implication` is unconditionally $\mathrm{coNEXPTIME}$-hard
(`Theorem \label{thm:hard}`, `Section 2` & `Section 6`). -/
theorem disjointConstantBoundedCILang_isCoNEXPTIMEHard :
    IsCoNEXPTIMEHard encodeBoundedCIInst disjointConstantBoundedCILang :=
  constantBoundedCILang_isCoNEXPTIMEHard.of_manyOneReducible
    polyTimeManyOneReducible_constBoundedCI_disjoint

/-- Combined headline theorem (`Theorem \label{thm:hard}`, `Section 2`): all four variants of
`Bounded CI Implication` (general, constant-bounded binary, disjoint, and disjoint
constant-bounded binary) are unconditionally $\mathrm{coNEXPTIME}$-hard under standard Lean
axioms. -/
theorem thm_hard :
    IsCoNEXPTIMEHard encodeBoundedCIInst boundedCILang ∧
    IsCoNEXPTIMEHard encodeBoundedCIInst constantBoundedCILang ∧
    IsCoNEXPTIMEHard encodeBoundedCIInst disjointBoundedCILang ∧
    IsCoNEXPTIMEHard encodeBoundedCIInst disjointConstantBoundedCILang :=
  ⟨boundedCILang_isCoNEXPTIMEHard,
   constantBoundedCILang_isCoNEXPTIMEHard,
   disjointBoundedCILang_isCoNEXPTIMEHard,
   disjointConstantBoundedCILang_isCoNEXPTIMEHard⟩

/-- `Constant-bounded CI Implication` under the no-bounds encoding `encodeConstBoundedCIInst`
(`Section 2`, line 197) is unconditionally $\mathrm{coNEXPTIME}$-hard. -/
theorem constantBoundedCILang_noBounds_isCoNEXPTIMEHard :
    IsCoNEXPTIMEHard encodeConstBoundedCIInst constantBoundedCILang :=
  constantBoundedCILang_isCoNEXPTIMEHard.of_manyOneReducible
    polyTimeManyOneReducible_constBoundedCI_to_noBounds

/-- Disjoint `Constant-bounded CI Implication` under the no-bounds encoding
`encodeConstBoundedCIInst` (`Section 2`, line 197) is unconditionally $\mathrm{coNEXPTIME}$-hard. -/
theorem disjointConstantBoundedCILang_noBounds_isCoNEXPTIMEHard :
    IsCoNEXPTIMEHard encodeConstBoundedCIInst disjointConstantBoundedCILang :=
  disjointConstantBoundedCILang_isCoNEXPTIMEHard.of_manyOneReducible
    polyTimeManyOneReducible_disjointConstBoundedCI_to_noBounds

/-- Dedicated input type for `Constant-bounded CI Implication` (`Section 2`, line 197) where
variable bounds are fixed to `2` rather than included as input. -/
structure ConstBoundedCIInst where
  /-- Number `m` of premise CI statements (given in unary). -/
  numPremises : ℕ
  /-- Number `n` of random variables (given in unary). -/
  numVars : ℕ
  /-- The `m` premise CI triples `(A_i, B_i, C_i)`. -/
  premises : Fin numPremises → CITriple numVars
  /-- The conclusion CI triple `(A_{m+1}, B_{m+1}, C_{m+1})`. -/
  conclusion : CITriple numVars
  deriving DecidableEq

/-- Canonical embedding of `ConstBoundedCIInst` into `BoundedCIInst` with all bounds `2`. -/
@[expose] def ConstBoundedCIInst.toBoundedCIInst (inst : ConstBoundedCIInst) : BoundedCIInst where
  numPremises := inst.numPremises
  numVars := inst.numVars
  premises := inst.premises
  conclusion := inst.conclusion
  bounds _ := 2

/-- Pairwise disjointness of a `ConstBoundedCIInst`. -/
def ConstBoundedCIInst.IsDisjoint (inst : ConstBoundedCIInst) : Prop :=
  inst.toBoundedCIInst.IsDisjoint

/-- Definitional unfolding of `ConstBoundedCIInst.IsDisjoint`. -/
lemma constBoundedCIInst_isDisjoint_def (inst : ConstBoundedCIInst) :
    inst.IsDisjoint = inst.toBoundedCIInst.IsDisjoint := by
  unfold ConstBoundedCIInst.IsDisjoint; rfl

/-- Validity of a `ConstBoundedCIInst` (for all binary discrete random variables). -/
def ConstBoundedCIInst.Holds (inst : ConstBoundedCIInst) : Prop :=
  inst.toBoundedCIInst.Holds

/-- Definitional unfolding of `ConstBoundedCIInst.Holds`. -/
lemma constBoundedCIInst_holds_def (inst : ConstBoundedCIInst) :
    inst.Holds = inst.toBoundedCIInst.Holds := by
  unfold ConstBoundedCIInst.Holds; rfl

/-- Canonical binary list encoding of `ConstBoundedCIInst` (no `bounds` list in input). -/
def encodeConstBoundedCIInstRaw (inst : ConstBoundedCIInst) : List Bool :=
  encodeConstBoundedCIInst inst.toBoundedCIInst

/-- Definitional unfolding of `encodeConstBoundedCIInstRaw`. -/
lemma encodeConstBoundedCIInstRaw_def (inst : ConstBoundedCIInst) :
    encodeConstBoundedCIInstRaw inst = encodeConstBoundedCIInst inst.toBoundedCIInst := by
  unfold encodeConstBoundedCIInstRaw; rfl

/-- Language of valid `ConstBoundedCIInst` instances. -/
def constBoundedNoBoundsLang : Set ConstBoundedCIInst :=
  {inst | inst.Holds}

/-- Membership characterization for `constBoundedNoBoundsLang`. -/
@[simp] lemma mem_constBoundedNoBoundsLang_iff (inst : ConstBoundedCIInst) :
    inst ∈ constBoundedNoBoundsLang ↔ inst.Holds := by
  unfold constBoundedNoBoundsLang; rfl

/-- Language of valid pairwise-disjoint `ConstBoundedCIInst` instances. -/
def disjointConstBoundedNoBoundsLang : Set ConstBoundedCIInst :=
  {inst | inst.IsDisjoint ∧ inst.Holds}

/-- Membership characterization for `disjointConstBoundedNoBoundsLang`. -/
@[simp] lemma mem_disjointConstBoundedNoBoundsLang_iff (inst : ConstBoundedCIInst) :
    inst ∈ disjointConstBoundedNoBoundsLang ↔ inst.IsDisjoint ∧ inst.Holds := by
  unfold disjointConstBoundedNoBoundsLang; rfl

private def ofBoundedCIInst (inst : BoundedCIInst) : ConstBoundedCIInst where
  numPremises := inst.numPremises
  numVars := inst.numVars
  premises := inst.premises
  conclusion := inst.conclusion

private lemma toBoundedCIInst_ofBoundedCIInst_eq (inst : BoundedCIInst)
    (h : inst.IsConstantBounded) :
    (ofBoundedCIInst inst).toBoundedCIInst = inst := by
  rcases inst with ⟨m, n, p, c, b⟩
  rw [boundedCIInst_isConstantBounded_def] at h
  simp only [ConstBoundedCIInst.toBoundedCIInst, ofBoundedCIInst, BoundedCIInst.mk.injEq,
    heq_eq_eq, true_and]
  funext j; exact (h j).symm

private lemma computableInPolyTime_ofBoundedCIInst :
    ComputableInPolyTime encodeBoundedCIInst encodeConstBoundedCIInstRaw ofBoundedCIInst := by
  rcases computableInPolyTime_iff.mp computableInPolyTime_full_to_encodeConst with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun inst ↦ M.outputsFun inst }⟩

private lemma computableInPolyTime_reduceNoBoundsToDisjoint :
    ComputableInPolyTime encodeConstBoundedCIInstRaw encodeConstBoundedCIInstRaw
      (fun inst ↦ ofBoundedCIInst (reduceToDisjointCI inst.toBoundedCIInst)) := by
  rcases computableInPolyTime_iff.mp
      ((computableInPolyTime_encodeConst_to_full.comp
        computableInPolyTime_reduceToDisjointCI).comp
        computableInPolyTime_full_to_encodeConst) with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun inst ↦ M.outputsFun inst.toBoundedCIInst }⟩

/-- `constBoundedNoBoundsLang` on dedicated `ConstBoundedCIInst` (without `bounds` in input) is
unconditionally $\mathrm{coNEXPTIME}$-hard. -/
theorem constBoundedNoBoundsLang_isCoNEXPTIMEHard :
    IsCoNEXPTIMEHard encodeConstBoundedCIInstRaw constBoundedNoBoundsLang := by
  refine IsCoNEXPTIMEHard.of_manyOneReducible_compl binaryBoundedTilingLang_isNEXPTIMEHard
    (polyTimeManyOneReducible_binary_powTwoPeriodic.trans (polyTimeManyOneReducible_iff.mpr
      ⟨ofBoundedCIInst ∘ reducePowTwoToConstCI,
        computableInPolyTime_reducePowTwoToConstCI.comp computableInPolyTime_ofBoundedCIInst,
        fun inst ↦ ?_⟩))
  rw [Set.mem_compl_iff, mem_constBoundedNoBoundsLang_iff, constBoundedCIInst_holds_def,
    Function.comp_apply, toBoundedCIInst_ofBoundedCIInst_eq _
      (isConstantBounded_reducePowTwoToConstCI inst)]
  exact mem_powTwoPeriodicTilingLang_iff_not_holds_reducePowTwoToConstCI inst

/-- `disjointConstBoundedNoBoundsLang` on dedicated `ConstBoundedCIInst` (without `bounds` in
input) is unconditionally $\mathrm{coNEXPTIME}$-hard. -/
theorem disjointConstBoundedNoBoundsLang_isCoNEXPTIMEHard :
    IsCoNEXPTIMEHard encodeConstBoundedCIInstRaw disjointConstBoundedNoBoundsLang := by
  refine constBoundedNoBoundsLang_isCoNEXPTIMEHard.of_manyOneReducible
    (polyTimeManyOneReducible_iff.mpr
      ⟨fun inst ↦ ofBoundedCIInst (reduceToDisjointCI inst.toBoundedCIInst),
        computableInPolyTime_reduceNoBoundsToDisjoint, fun inst ↦ ?_⟩)
  have hConst : (reduceToDisjointCI inst.toBoundedCIInst).IsConstantBounded := by
    refine reduceToDisjointCI_isConstantBounded _ ?_
    rw [boundedCIInst_isConstantBounded_def]
    intro _; rfl
  have hEq := toBoundedCIInst_ofBoundedCIInst_eq _ hConst
  rw [mem_constBoundedNoBoundsLang_iff, mem_disjointConstBoundedNoBoundsLang_iff,
    constBoundedCIInst_isDisjoint_def, constBoundedCIInst_holds_def, hEq]
  refine ⟨fun h ↦ ⟨reduceToDisjointCI_isDisjoint _, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · exact (mem_boundedCILang_iff _).1
      ((mem_boundedCILang_iff_reduceToDisjointCI _).1 ((mem_boundedCILang_iff _).2 h))
  · exact (mem_boundedCILang_iff _).1
      ((mem_boundedCILang_iff_reduceToDisjointCI _).2 ((mem_boundedCILang_iff _).2 h))

/-- Disjoint CI reduction theorem (`Section 6`, Theorem `\label{thm:disjoint}`):
for any extended CI implication instance with bounds in `ℕ∞` (`ℕ ∪ {∞}`), `reduceExtToDisjointCI`
produces in polynomial time a pairwise-disjoint instance that holds iff the original holds and
has the exact same set of cardinality bounds (`Set.range`). -/
theorem thm_disjoint :
    ∃ f : ExtBoundedCIInst → ExtBoundedCIInst,
      ComputableInPolyTime encodeExtBoundedCIInst encodeExtBoundedCIInst f ∧
      ∀ inst : ExtBoundedCIInst,
        (f inst).IsDisjoint ∧
        (inst.Holds ↔ (f inst).Holds) ∧
        Set.range (f inst).bounds = Set.range inst.bounds :=
  ⟨reduceExtToDisjointCI, computableInPolyTime_reduceExtToDisjointCI, fun inst ↦
    ⟨reduceExtToDisjointCI_isDisjoint inst,
     extBoundedCIInst_holds_iff_reduceExtToDisjointCI inst,
     reduceExtToDisjointCI_bounds_range inst⟩⟩

/-- Finite-bounds disjoint CI reduction theorem (`Section 6`, Theorem `\label{thm:disjoint}`):
`reduceToDisjointCI` is computable in polynomial time, produces pairwise-disjoint instances,
preserves `Holds`, and preserves the exact set of cardinality bounds (`Set.range`). -/
theorem thm_disjoint_finite :
    ∃ f : BoundedCIInst → BoundedCIInst,
      ComputableInPolyTime encodeBoundedCIInst encodeBoundedCIInst f ∧
      ∀ inst : BoundedCIInst,
        (f inst).IsDisjoint ∧
        (inst.Holds ↔ (f inst).Holds) ∧
        Set.range (f inst).bounds = Set.range inst.bounds := by
  refine ⟨reduceToDisjointCI, computableInPolyTime_reduceToDisjointCI, fun inst ↦
    ⟨reduceToDisjointCI_isDisjoint inst, ?_, ?_⟩⟩
  · simpa only [mem_boundedCILang_iff] using mem_boundedCILang_iff_reduceToDisjointCI inst
  · ext b; simp only [Set.mem_range]
    exact ⟨fun ⟨k, hk⟩ ↦ let ⟨j, hj⟩ := reduceToDisjointCI_bounds_mem inst k; ⟨j, hj.symm.trans hk⟩,
      fun ⟨j, hj⟩ ↦ let ⟨k, hk⟩ := reduceToDisjointCI_bounds_mem_rev inst j; ⟨k, hk.trans hj⟩⟩

end MainHardness

/-! ### Section 3: Carrier Faithfulness Equivalences (`Section 2`) -/

section CarrierFaithfulness

/-- Equivalence of `BoundedCIInst.Holds` (quantified over `JointDiscreteTuple inst.numVars`)
with quantification over arbitrary finite probability spaces `(Ω, p)` and arbitrary finite
random-variable codomain families `(α j)` (`Section 2`, lines 189–195). -/
theorem boundedCIInst_holds_iff_general (inst : BoundedCIInst) :
    inst.Holds ↔
      ∀ (Ω : Type) [Fintype Ω] (p : PMF Ω)
        (α : Fin inst.numVars → Type) [∀ j, Fintype (α j)] (X : ∀ j, Ω → α j),
        (∀ j, supportCardRV p (X j) ≤ inst.bounds j) →
        (∀ i : Fin inst.numPremises,
          condMutualInfoBits p (fun ω (k : (inst.premises i).A) ↦ X k.1 ω)
            (fun ω (k : (inst.premises i).B) ↦ X k.1 ω)
            (fun ω (k : (inst.premises i).C) ↦ X k.1 ω) = 0) →
        condMutualInfoBits p (fun ω (k : inst.conclusion.A) ↦ X k.1 ω)
          (fun ω (k : inst.conclusion.B) ↦ X k.1 ω)
          (fun ω (k : inst.conclusion.C) ↦ X k.1 ω) = 0 := by
  classical
  refine ⟨fun hHolds Ω _ p α _ X hB hP ↦ ?_, fun hGen T hB hP ↦ ?_⟩
  · obtain ⟨ω₀, _⟩ := p.support_nonempty
    let eΩ : Fin (Fintype.card Ω) ≃ Ω := (Fintype.equivFin Ω).symm
    let SigmaTy := Σ j : Fin inst.numVars, α j
    let eVal : SigmaTy ≃ Fin (Fintype.card SigmaTy) := Fintype.equivFin SigmaTy
    let T : JointDiscreteTuple inst.numVars :=
      { cardΩ := Fintype.card Ω
        cardΩ_pos := Fintype.card_pos_iff.mpr ⟨ω₀⟩
        valBound := Fintype.card SigmaTy
        pmf := p.map eΩ.symm
        var := fun j k ↦ eVal ⟨j, X j (eΩ k)⟩ }
    have hInj : ∀ j : Fin inst.numVars,
        Function.Injective (fun a : α j ↦ eVal ⟨j, a⟩) := fun j a₁ a₂ h ↦ by
      have hsig := eVal.injective h
      exact eq_of_heq (Sigma.mk.inj hsig).2
    have hπ : T.pmf.map eΩ = p := by
      change (p.map eΩ.symm).map eΩ = p
      rw [PMF.map_comp, Equiv.self_comp_symm, PMF.map_id]
    have hTB : ∀ j : Fin inst.numVars, T.supportCard j ≤ inst.bounds j := fun j ↦ by
      rw [supportCard_eq_supportCardRV T j]
      have hvar : T.var j = (fun a : α j ↦ eVal ⟨j, a⟩) ∘ (X j ∘ eΩ) := rfl
      rw [hvar, supportCardRV_comp_inj_map T.pmf (X j ∘ eΩ) (hInj j),
        supportCardRV_comp_map hπ (X j)]
      exact hB j
    have hProjCMI : ∀ S₁ S₂ S₃ : Finset (Fin inst.numVars),
        condMutualInfoBits T.pmf (T.proj S₁) (T.proj S₂) (T.proj S₃) =
          condMutualInfoBits p (fun ω (k : S₁) ↦ X k.1 ω)
            (fun ω (k : S₂) ↦ X k.1 ω) (fun ω (k : S₃) ↦ X k.1 ω) := fun S₁ S₂ S₃ ↦ by
      have hInjS : ∀ S : Finset (Fin inst.numVars),
          ∀ ω₁ ω₂ : Fin T.cardΩ,
            T.proj S ω₁ = T.proj S ω₂ ↔
            ((fun ω (k : S) ↦ X k.1 ω) ∘ eΩ) ω₁ = ((fun ω (k : S) ↦ X k.1 ω) ∘ eΩ) ω₂ :=
        fun S ω₁ ω₂ ↦ by
          change (fun k : S ↦ eVal ⟨k.1, X k.1 (eΩ ω₁)⟩) =
              (fun k : S ↦ eVal ⟨k.1, X k.1 (eΩ ω₂)⟩) ↔
            (fun k : S ↦ X k.1 (eΩ ω₁)) = (fun k : S ↦ X k.1 (eΩ ω₂))
          constructor
          · intro h; exact funext fun k ↦ hInj k.1 (congrFun h k)
          · intro h; exact funext fun k ↦ congrArg (fun a ↦ eVal ⟨k.1, a⟩) (congrFun h k)
      rw [cmi_congr_of_eq_iff (hInjS S₁) (hInjS S₂) (hInjS S₃)]
      exact cmi_map_equiv p eΩ (fun ω (k : S₁) ↦ X k.1 ω)
        (fun ω (k : S₂) ↦ X k.1 ω) (fun ω (k : S₃) ↦ X k.1 ω)
    rw [← hProjCMI inst.conclusion.A inst.conclusion.B inst.conclusion.C]
    exact hHolds T hTB fun i ↦
      (hProjCMI (inst.premises i).A (inst.premises i).B (inst.premises i).C).trans (hP i)
  · refine hGen (Fin T.cardΩ) T.pmf (fun _ ↦ Fin T.valBound) T.var (fun j ↦ ?_) hP
    rw [← supportCard_eq_supportCardRV T j]; exact hB j

private lemma supportCardRV_le_fintype_card {Ω α : Type*} [Fintype Ω] [Fintype α]
    (p : PMF Ω) (X : Ω → α) : supportCardRV p X ≤ Fintype.card α := by
  classical
  rw [supportCardRV_def]
  exact Finset.card_le_univ _

/-- Equivalence of `BoundedCIInst.Holds` with quantification over arbitrary finite probability
spaces `(Ω, p)` and finite codomain types `(α j)` bounded directly by
`Fintype.card (α j) ≤ inst.bounds j` (`Section 2`, lines 189–195). -/
theorem boundedCIInst_holds_iff_card_codomain (inst : BoundedCIInst) :
    inst.Holds ↔
      ∀ (Ω : Type) [Fintype Ω] (p : PMF Ω)
        (α : Fin inst.numVars → Type) [∀ j, Fintype (α j)] (X : ∀ j, Ω → α j),
        (∀ j, Fintype.card (α j) ≤ inst.bounds j) →
        (∀ i : Fin inst.numPremises,
          condMutualInfoBits p (fun ω (k : (inst.premises i).A) ↦ X k.1 ω)
            (fun ω (k : (inst.premises i).B) ↦ X k.1 ω)
            (fun ω (k : (inst.premises i).C) ↦ X k.1 ω) = 0) →
        condMutualInfoBits p (fun ω (k : inst.conclusion.A) ↦ X k.1 ω)
          (fun ω (k : inst.conclusion.B) ↦ X k.1 ω)
          (fun ω (k : inst.conclusion.C) ↦ X k.1 ω) = 0 := by
  rw [boundedCIInst_holds_iff_general]
  refine ⟨fun hGen Ω _ p α _ X hCard hP ↦
      hGen Ω p α X (fun j ↦ (supportCardRV_le_fintype_card p (X j)).trans (hCard j)) hP,
    fun hCod Ω _ p α _ X hSupp hP ↦ ?_⟩
  let β : Fin inst.numVars → Type := fun j ↦ Fin (supportCardRV p (X j))
  let Y : ∀ j, Ω → β j := fun j ↦
    compressTo p (X j) le_rfl (supportCardRV_pos p (X j))
  have hEq : ∀ S : Finset (Fin inst.numVars), ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support,
      (fun k : S ↦ X k.1 ω₁) = (fun k : S ↦ X k.1 ω₂) ↔
      (fun k : S ↦ Y k.1 ω₁) = (fun k : S ↦ Y k.1 ω₂) := fun S ω₁ h1 ω₂ h2 ↦ by
    refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ funext fun k ↦ ?_⟩
    · exact (compressTo_eq_iff p (X k.1) le_rfl (supportCardRV_pos p (X k.1)) h1 h2).2
        (congrFun h k)
    · exact (compressTo_eq_iff p (X k.1) le_rfl (supportCardRV_pos p (X k.1)) h1 h2).1
        (congrFun h k)
  have hConcl := hCod Ω p β Y (fun j ↦ by simp [β, hSupp j]) fun i ↦ by
    rw [← cmi_congr_of_eq_iff_on_support
      (hEq (inst.premises i).A) (hEq (inst.premises i).B) (hEq (inst.premises i).C)]
    exact hP i
  rwa [← cmi_congr_of_eq_iff_on_support
    (hEq inst.conclusion.A) (hEq inst.conclusion.B) (hEq inst.conclusion.C)] at hConcl

/-- Equivalence of `ExtBoundedCIInst.Holds` (with `ℕ∞` bounds) with quantification over
arbitrary finite probability spaces `(Ω, p)` and finite random-variable codomain types `(α j)`
(`Section 6`, lines 1236–1251). -/
theorem extBoundedCIInst_holds_iff_general (inst : ExtBoundedCIInst) :
    inst.Holds ↔
      ∀ (Ω : Type) [Fintype Ω] (p : PMF Ω)
        (α : Fin inst.numVars → Type) [∀ j, Fintype (α j)] (X : ∀ j, Ω → α j),
        (∀ j, (supportCardRV p (X j) : ℕ∞) ≤ inst.bounds j) →
        (∀ i : Fin inst.numPremises,
          condMutualInfoBits p (fun ω (k : (inst.premises i).A) ↦ X k.1 ω)
            (fun ω (k : (inst.premises i).B) ↦ X k.1 ω)
            (fun ω (k : (inst.premises i).C) ↦ X k.1 ω) = 0) →
        condMutualInfoBits p (fun ω (k : inst.conclusion.A) ↦ X k.1 ω)
          (fun ω (k : inst.conclusion.B) ↦ X k.1 ω)
          (fun ω (k : inst.conclusion.C) ↦ X k.1 ω) = 0 := by
  classical
  refine ⟨fun hHolds Ω _ p α _ X hB hP ↦ ?_, fun hGen ↦ ?_⟩
  · obtain ⟨ω₀, _⟩ := p.support_nonempty
    let M := ∏ j : Fin inst.numVars, Fintype.card (α j)
    let finInst : BoundedCIInst :=
      { numPremises := inst.numPremises
        numVars := inst.numVars
        premises := inst.premises
        conclusion := inst.conclusion
        bounds := fun j ↦ match inst.bounds j with | ⊤ => M | (b : ℕ) => b }
    have hFin : finInst.Holds := by
      rw [extBoundedCIInst_holds_def] at hHolds
      intro T hTB hTP
      refine hHolds T (fun j ↦ ?_) hTP
      have hj := hTB j
      dsimp only [finInst] at hj
      rcases hb : inst.bounds j with _ | b
      · exact le_top
      · rw [hb] at hj; exact Nat.cast_le.2 hj
    refine (boundedCIInst_holds_iff_general finInst).1 hFin Ω p α X (fun j ↦ ?_) hP
    dsimp only [finInst]
    rcases hb : inst.bounds j with _ | b
    · change supportCardRV p (X j) ≤ M
      exact (supportCardRV_le_fintype_card p (X j)).trans
        (Finset.single_le_prod (f := fun k ↦ Fintype.card (α k))
          (fun k _ ↦ Fintype.card_pos_iff.mpr ⟨X k ω₀⟩) (Finset.mem_univ j))
    · change supportCardRV p (X j) ≤ b
      have hj := hB j; rw [hb] at hj; exact Nat.cast_le.1 hj
  · rw [extBoundedCIInst_holds_def]
    intro T hTB hTP
    refine hGen (Fin T.cardΩ) T.pmf (fun _ ↦ Fin T.valBound) T.var (fun j ↦ ?_) hTP
    rw [← supportCard_eq_supportCardRV T j]; exact hTB j

/-- Equivalence of `ExtBoundedCIInst.Holds` (with `ℕ∞` bounds) with quantification over
arbitrary finite probability spaces `(Ω, p)` and finite codomain types `(α j)` bounded directly
by `(Fintype.card (α j) : ℕ∞) ≤ inst.bounds j` (`Section 6`, lines 1236–1251). -/
theorem extBoundedCIInst_holds_iff_card_codomain (inst : ExtBoundedCIInst) :
    inst.Holds ↔
      ∀ (Ω : Type) [Fintype Ω] (p : PMF Ω)
        (α : Fin inst.numVars → Type) [∀ j, Fintype (α j)] (X : ∀ j, Ω → α j),
        (∀ j, (Fintype.card (α j) : ℕ∞) ≤ inst.bounds j) →
        (∀ i : Fin inst.numPremises,
          condMutualInfoBits p (fun ω (k : (inst.premises i).A) ↦ X k.1 ω)
            (fun ω (k : (inst.premises i).B) ↦ X k.1 ω)
            (fun ω (k : (inst.premises i).C) ↦ X k.1 ω) = 0) →
        condMutualInfoBits p (fun ω (k : inst.conclusion.A) ↦ X k.1 ω)
          (fun ω (k : inst.conclusion.B) ↦ X k.1 ω)
          (fun ω (k : inst.conclusion.C) ↦ X k.1 ω) = 0 := by
  rw [extBoundedCIInst_holds_iff_general]
  refine ⟨fun hGen Ω _ p α _ X hCard hP ↦ hGen Ω p α X
      (fun j ↦ (Nat.cast_le.2 (supportCardRV_le_fintype_card p (X j))).trans (hCard j)) hP,
    fun hCod Ω _ p α _ X hSupp hP ↦ ?_⟩
  let β : Fin inst.numVars → Type := fun j ↦ Fin (supportCardRV p (X j))
  let Y : ∀ j, Ω → β j := fun j ↦
    compressTo p (X j) le_rfl (supportCardRV_pos p (X j))
  have hEq : ∀ S : Finset (Fin inst.numVars), ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support,
      (fun k : S ↦ X k.1 ω₁) = (fun k : S ↦ X k.1 ω₂) ↔
      (fun k : S ↦ Y k.1 ω₁) = (fun k : S ↦ Y k.1 ω₂) := fun S ω₁ h1 ω₂ h2 ↦ by
    refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ funext fun k ↦ ?_⟩
    · exact (compressTo_eq_iff p (X k.1) le_rfl (supportCardRV_pos p (X k.1)) h1 h2).2
        (congrFun h k)
    · exact (compressTo_eq_iff p (X k.1) le_rfl (supportCardRV_pos p (X k.1)) h1 h2).1
        (congrFun h k)
  have hConcl := hCod Ω p β Y (fun j ↦ by simpa [β] using hSupp j) fun i ↦ by
    rw [← cmi_congr_of_eq_iff_on_support
      (hEq (inst.premises i).A) (hEq (inst.premises i).B) (hEq (inst.premises i).C)]
    exact hP i
  rwa [← cmi_congr_of_eq_iff_on_support
    (hEq inst.conclusion.A) (hEq inst.conclusion.B) (hEq inst.conclusion.C)] at hConcl

/-- A colored-edge Wang tile system (`Section 2`, lines 209–211): each tile `t : Fin numTiles`
has `top`, `right`, `bottom`, and `left` colors in `Color`. -/
structure WangTileSystem (Color : Type*) where
  /-- Number of distinct Wang tiles. -/
  numTiles : ℕ
  /-- Top edge color. -/
  top : Fin numTiles → Color
  /-- Right edge color. -/
  right : Fin numTiles → Color
  /-- Bottom edge color. -/
  bottom : Fin numTiles → Color
  /-- Left edge color. -/
  left : Fin numTiles → Color

/-- Tiling system induced by a colored-edge `WangTileSystem` (`Section 2`, lines 209–211):
adjacent edges must have matching colors. -/
@[expose] def WangTileSystem.toTilingSystem {Color : Type*} [DecidableEq Color]
    (W : WangTileSystem Color) : TilingSystem where
  numTiles := W.numTiles
  horiz a b := decide (W.right a = W.left b)
  vert a b := decide (W.top a = W.bottom b)

/-- Definitional unfolding of `WangTileSystem.toTilingSystem`. -/
lemma wangTileSystem_toTilingSystem_def {Color : Type*} [DecidableEq Color]
    (W : WangTileSystem Color) :
    W.toTilingSystem =
      { numTiles := W.numTiles
        horiz := fun a b ↦ decide (W.right a = W.left b)
        vert := fun a b ↦ decide (W.top a = W.bottom b) } := by
  unfold WangTileSystem.toTilingSystem; rfl

private lemma relation_wang_rect_iff {N : ℕ} (R : Fin N → Fin N → Bool) :
    (∀ a b c d : Fin N, R a b = true → R a c = true → R d b = true → R d c = true) ↔
      ∃ (C : Type) (_ : DecidableEq C) (fR fL : Fin N → C),
        ∀ a b : Fin N, decide (fR a = fL b) = R a b := by
  classical
  refine ⟨fun hRect ↦ ?_, ?_⟩
  · refine ⟨(Fin N ⊕ Fin N) ⊕ Finset (Fin N), inferInstance,
      fun a ↦ if ∃ y, R a y = true then Sum.inr (Finset.univ.filter fun b' ↦ R a b' = true)
        else Sum.inl (Sum.inl a),
      fun b ↦ if ∃ x, R x b = true then
        Sum.inr (Finset.univ.filter fun b' ↦ ∃ a', R a' b = true ∧ R a' b' = true)
        else Sum.inl (Sum.inr b),
      fun a b ↦ ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    dsimp only
    refine ⟨fun heq ↦ ?_, fun hab ↦ ?_⟩
    · by_cases ha : ∃ y, R a y = true
      · by_cases hb : ∃ x, R x b = true
        · rw [ite_eq_left ha, ite_eq_left hb] at heq
          have hmem : b ∈ Finset.univ.filter fun b' ↦ ∃ a', R a' b = true ∧ R a' b' = true := by
            obtain ⟨x, hx⟩ := hb
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, hx⟩
          rw [← Sum.inr.inj heq] at hmem
          exact (Finset.mem_filter.1 hmem).2
        · rw [ite_eq_left ha, ite_eq_right hb] at heq; cases heq
      · by_cases hb : ∃ x, R x b = true
        · rw [ite_eq_right ha, ite_eq_left hb] at heq; cases heq
        · rw [ite_eq_right ha, ite_eq_right hb] at heq; cases Sum.inl.inj heq
    · have ha : ∃ y, R a y = true := ⟨b, hab⟩
      have hb : ∃ x, R x b = true := ⟨a, hab⟩
      rw [ite_eq_left ha, ite_eq_left hb]
      congr 1; ext b'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hab' ↦ ⟨a, hab, hab'⟩, fun ⟨a', ha'b, ha'b'⟩ ↦ hRect a' b b' a ha'b ha'b' hab⟩
  · rintro ⟨C, _, fR, fL, hEq⟩ a b c d hab hac hdb
    rw [← hEq a b, decide_eq_true_eq] at hab
    rw [← hEq a c, decide_eq_true_eq] at hac
    rw [← hEq d b, decide_eq_true_eq] at hdb
    rw [← hEq d c, decide_eq_true_eq]
    exact hdb.trans (hab.symm.trans hac)

/-- Van Emde Boas (1997) characterization of Wang tile systems (`Section 2`, lines 209–211):
`IsWangSystem D` holds iff `D` is induced by a colored-edge `WangTileSystem`. -/
theorem isWangSystem_iff_exists_wangTileSystem (D : TilingSystem) :
    IsWangSystem D ↔
      ∃ (Color : Type) (_ : DecidableEq Color) (W : WangTileSystem Color),
        W.toTilingSystem = D := by
  classical
  rw [isWangSystem_def, relation_wang_rect_iff D.horiz, relation_wang_rect_iff D.vert]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨CH, _, fRH, fLH, hH⟩, ⟨CV, _, fRV, fLV, hV⟩⟩
    refine ⟨CH ⊕ CV, inferInstance,
      { numTiles := D.numTiles
        top := fun a ↦ Sum.inr (fRV a)
        right := fun a ↦ Sum.inl (fRH a)
        bottom := fun b ↦ Sum.inr (fLV b)
        left := fun b ↦ Sum.inl (fLH b) }, ?_⟩
    rcases D with ⟨N, horiz, vert⟩
    dsimp only at fRH fLH hH fRV fLV hV ⊢
    rw [wangTileSystem_toTilingSystem_def]
    congr 1 <;> funext a b
    · simp only [Sum.inl.injEq, hH a b]
    · simp only [Sum.inr.injEq, hV a b]
  · rintro ⟨C, _, W, rfl⟩
    refine ⟨⟨C, inferInstance, W.right, W.left, fun _ _ ↦ rfl⟩,
      ⟨C, inferInstance, W.top, W.bottom, fun _ _ ↦ rfl⟩⟩

end CarrierFaithfulness

/-! ### Section 4: Non-Vacuity Witnesses (`Section 2` & `Section 3`) -/

section NonVacuityWitnesses

/-- Non-trivial 3-variable pairwise-disjoint constant-bounded CI instance:
$I(X_0; X_1 \mid \emptyset) = 0 \implies I(X_0; X_1 \mid \emptyset) = 0$ with all bounds `2`. -/
def nonTrivDisjointConstCIInst : BoundedCIInst where
  numPremises := 1
  numVars := 3
  premises _ := ⟨{0}, {1}, ∅⟩
  conclusion := ⟨{0}, {1}, ∅⟩
  bounds _ := 2

/-- `nonTrivDisjointConstCIInst` belongs to all four positive CI languages (`boundedCILang`,
`constantBoundedCILang`, `disjointBoundedCILang`, and `disjointConstantBoundedCILang`). -/
theorem nonTrivDisjointConstCIInst_mem_all :
    nonTrivDisjointConstCIInst ∈ boundedCILang ∧
    nonTrivDisjointConstCIInst ∈ constantBoundedCILang ∧
    nonTrivDisjointConstCIInst ∈ disjointBoundedCILang ∧
    nonTrivDisjointConstCIInst ∈ disjointConstantBoundedCILang := by
  have hDisj : nonTrivDisjointConstCIInst.IsDisjoint := by
    rw [boundedCIInst_isDisjoint_def]
    refine ⟨fun _ ↦ ?_, ?_⟩ <;>
      simp only [ciTriple_isDisjoint_def, nonTrivDisjointConstCIInst, Finset.disjoint_left] <;>
      decide
  have hConst : nonTrivDisjointConstCIInst.IsConstantBounded := by
    rw [boundedCIInst_isConstantBounded_def]; intro _; rfl
  have hHolds : nonTrivDisjointConstCIInst.Holds := fun _ _ hp ↦ hp ⟨0, Nat.one_pos⟩
  exact ⟨hHolds, ⟨hConst, hHolds⟩, ⟨hDisj, hHolds⟩, ⟨hDisj, hConst, hHolds⟩⟩

/-- Non-trivial 3-variable pairwise-disjoint constant-bounded negative CI instance:
$\top \implies I(X_0; X_1 \mid \{X_2\}) = 0$ with all bounds `2`. -/
def nonTrivDisjointConstCINegInst : BoundedCIInst where
  numPremises := 0
  numVars := 3
  premises i := i.elim0
  conclusion := ⟨{0}, {1}, {2}⟩
  bounds _ := 2

private noncomputable def negDisjointTuple : JointDiscreteTuple 3 where
  cardΩ := 2
  cardΩ_pos := by decide
  valBound := 2
  pmf := PMF.uniformFintype (Fin 2)
  var j ω := if j.1 = 2 then 0 else ω

/-- `nonTrivDisjointConstCINegInst` is disjoint and constant-bounded, yet fails `Holds`,
witnessing strict non-triviality of `boundedCILangᶜ`, `constantBoundedCILangᶜ`,
`disjointBoundedCILangᶜ`, and `disjointConstantBoundedCILangᶜ`. -/
theorem nonTrivDisjointConstCINegInst_not_mem :
    nonTrivDisjointConstCINegInst.IsDisjoint ∧
    nonTrivDisjointConstCINegInst.IsConstantBounded ∧
    nonTrivDisjointConstCINegInst ∉ boundedCILang ∧
    nonTrivDisjointConstCINegInst ∉ constantBoundedCILang ∧
    nonTrivDisjointConstCINegInst ∉ disjointBoundedCILang ∧
    nonTrivDisjointConstCINegInst ∉ disjointConstantBoundedCILang := by
  classical
  have hDisj : nonTrivDisjointConstCINegInst.IsDisjoint := by
    simp only [boundedCIInst_isDisjoint_def, ciTriple_isDisjoint_def, nonTrivDisjointConstCINegInst,
      Finset.disjoint_left]
    exact ⟨fun i ↦ i.elim0, by decide⟩
  have hConst : nonTrivDisjointConstCINegInst.IsConstantBounded := by
    rw [boundedCIInst_isConstantBounded_def]; intro _; rfl
  have hNotHolds : ¬ nonTrivDisjointConstCINegInst.Holds := by
    intro hHolds
    have hB : ∀ j : Fin 3,
        negDisjointTuple.supportCard j ≤ nonTrivDisjointConstCINegInst.bounds j := by
      intro j
      dsimp only [nonTrivDisjointConstCINegInst]
      exact (Finset.card_le_univ _).trans (by
        change Fintype.card (Fin 2) ≤ 2; rw [Fintype.card_fin])
    have hc := hHolds negDisjointTuple hB (fun i ↦ i.elim0)
    change condMutualInfoBits negDisjointTuple.pmf (negDisjointTuple.proj {0})
      (negDisjointTuple.proj {1}) (negDisjointTuple.proj {2}) = 0 at hc
    have h0 : ∀ ω₁ ω₂ : Fin negDisjointTuple.cardΩ,
        negDisjointTuple.proj {0} ω₁ = negDisjointTuple.proj {0} ω₂ ↔ ω₁ = ω₂ := fun ω₁ ω₂ ↦ by
      constructor
      · intro h; exact congrFun h ⟨0, Finset.mem_singleton_self 0⟩
      · intro h; subst h; rfl
    have h1 : ∀ ω₁ ω₂ : Fin negDisjointTuple.cardΩ,
        negDisjointTuple.proj {1} ω₁ = negDisjointTuple.proj {1} ω₂ ↔ ω₁ = ω₂ := fun ω₁ ω₂ ↦ by
      constructor
      · intro h; exact congrFun h ⟨1, Finset.mem_singleton_self 1⟩
      · intro h; subst h; rfl
    have h2 : ∀ ω₁ ω₂ : Fin negDisjointTuple.cardΩ,
        negDisjointTuple.proj {2} ω₁ = negDisjointTuple.proj {2} ω₂ ↔
          (fun _ : Fin negDisjointTuple.cardΩ ↦ ()) ω₁ =
            (fun _ : Fin negDisjointTuple.cardΩ ↦ ()) ω₂ := fun ω₁ ω₂ ↦ by
      refine iff_of_true (funext fun k ↦ ?_) rfl
      have hk := Finset.mem_singleton.1 k.2
      change (if k.1.1 = 2 then (0 : Fin 2) else ω₁) =
        if k.1.1 = 2 then (0 : Fin 2) else ω₂
      simp [hk]
    rw [cmi_congr_of_eq_iff h0 h1 h2] at hc
    have hce : condEntropyBits negDisjointTuple.pmf
        (fun ω : Fin negDisjointTuple.cardΩ ↦ (ω, ω))
        (fun _ : Fin negDisjointTuple.cardΩ ↦ ()) =
        condEntropyBits negDisjointTuple.pmf id (fun _ : Fin negDisjointTuple.cardΩ ↦ ()) :=
      ce_congr_of_eq_iff (fun _ _ ↦ by simp) (fun _ _ ↦ Iff.rfl)
    rw [condMutualInfoBits_def, hce] at hc
    change condEntropyBits negDisjointTuple.pmf id (fun _ : Fin negDisjointTuple.cardΩ ↦ ()) +
        condEntropyBits negDisjointTuple.pmf id (fun _ : Fin negDisjointTuple.cardΩ ↦ ()) -
        condEntropyBits negDisjointTuple.pmf id (fun _ : Fin negDisjointTuple.cardΩ ↦ ()) = 0 at hc
    rw [add_sub_cancel_right] at hc
    obtain ⟨g, hg⟩ := (condEntropyBits_eq_zero_iff_exists_fun negDisjointTuple.pmf
      id (fun _ : Fin negDisjointTuple.cardΩ ↦ ())).1 hc
    have hmem : ∀ ω : Fin negDisjointTuple.cardΩ, ω ∈ negDisjointTuple.pmf.support := fun ω ↦ by
      dsimp only [negDisjointTuple]; rw [PMF.support_uniformFintype]; exact Set.mem_univ ω
    have h01 : (⟨0, by decide⟩ : Fin negDisjointTuple.cardΩ) = ⟨1, by decide⟩ :=
      (hg ⟨0, by decide⟩ (hmem ⟨0, by decide⟩)).trans
        (hg ⟨1, by decide⟩ (hmem ⟨1, by decide⟩)).symm
    exact absurd (congrArg Fin.val h01) (by decide)
  exact ⟨hDisj, hConst, hNotHolds, fun h ↦ hNotHolds h.2,
    fun h ↦ hNotHolds h.2, fun h ↦ hNotHolds h.2.2⟩

private abbrev constFalseΓ : Bool → Type
  | false => Bool ⊕ Bool
  | true => Bool

private def constFalseProg : Bool → Turing.TM2.Stmt constFalseΓ Bool Bool
  | false =>
    .pop false (fun _ o ↦ o.isSome)
      (.pop false (fun s o ↦ s && o.isSome)
        (.branch id (.load (fun _ ↦ false) (.goto fun _ ↦ false))
          (.load (fun _ ↦ false) (.goto fun _ ↦ true))))
  | true => .push true (fun _ ↦ false) .halt

private def constFalseVerifierTM : Turing.FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := constFalseΓ
  Λ := Bool
  main := false
  σ := Bool
  initialState := false
  m := constFalseProg

private def constFalseCfg (l : Option Bool) (u : List (Bool ⊕ Bool)) (v : List Bool) :
    Turing.TM2.Cfg constFalseΓ Bool Bool :=
  ⟨l, false, fun | false => u | true => v⟩

private lemma constFalseCfg_ext {l₁ l₂ : Option Bool} {v₁ v₂ : Bool}
    {s₁ s₂ : ∀ k : Bool, List (constFalseΓ k)}
    (hl : l₁ = l₂) (hv : v₁ = v₂) (hs : ∀ k, s₁ k = s₂ k) :
    (⟨l₁, v₁, s₁⟩ : Turing.TM2.Cfg constFalseΓ Bool Bool) = ⟨l₂, v₂, s₂⟩ := by
  subst hl; subst hv; congr; exact funext hs

private lemma constFalse_step_nil :
    Turing.TM2.step constFalseProg (constFalseCfg (some false) [] []) =
      some (constFalseCfg (some true) [] []) :=
  congrArg some (constFalseCfg_ext rfl rfl fun k ↦ by cases k <;> rfl)

private lemma constFalse_step_singleton (a : Bool ⊕ Bool) :
    Turing.TM2.step constFalseProg (constFalseCfg (some false) [a] []) =
      some (constFalseCfg (some true) [] []) :=
  congrArg some (constFalseCfg_ext rfl rfl fun k ↦ by cases k <;> rfl)

private lemma constFalse_step_cons₂ (a b : Bool ⊕ Bool) (u : List (Bool ⊕ Bool)) :
    Turing.TM2.step constFalseProg (constFalseCfg (some false) (a :: b :: u) []) =
      some (constFalseCfg (some false) u []) :=
  congrArg some (constFalseCfg_ext rfl rfl fun k ↦ by cases k <;> rfl)

private lemma constFalse_step_halt :
    Turing.TM2.step constFalseProg (constFalseCfg (some true) [] []) =
      some (constFalseCfg none [] [false]) :=
  congrArg some (constFalseCfg_ext rfl rfl fun k ↦ by cases k <;> rfl)

private lemma constFalse_flip_bind_some {α : Type*} (a : α) (f : α → Option α) :
    flip bind f (some a) = f a := rfl

private lemma constFalse_clear (u : List (Bool ⊕ Bool)) :
    ∃ s ≤ u.length / 2 + 1,
      (flip bind (Turing.TM2.step constFalseProg))^[s]
          (some (constFalseCfg (some false) u [])) =
        some (constFalseCfg (some true) [] []) := by
  suffices h : ∀ n (u : List (Bool ⊕ Bool)), u.length = n →
      ∃ s ≤ n / 2 + 1,
        (flip bind (Turing.TM2.step constFalseProg))^[s]
            (some (constFalseCfg (some false) u [])) =
          some (constFalseCfg (some true) [] []) from h u.length u rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu
    rcases u with _ | ⟨a, _ | ⟨b, u'⟩⟩
    · refine ⟨1, by omega, ?_⟩
      rw [Function.iterate_one, constFalse_flip_bind_some]; exact constFalse_step_nil
    · refine ⟨1, by omega, ?_⟩
      rw [Function.iterate_one, constFalse_flip_bind_some]; exact constFalse_step_singleton a
    · obtain ⟨s, hs, hrec⟩ := ih u'.length (by simp only [List.length_cons] at hu; omega) u' rfl
      refine ⟨s + 1, by simp only [List.length_cons] at hu; omega, ?_⟩
      rw [Function.iterate_succ_apply, constFalse_flip_bind_some, constFalse_step_cons₂]
      exact hrec

/-- Non-vacuity witness for `InNEXPTIME` and `InCoNEXPTIME`: the empty language `∅ : Set Bool`
belongs to `InNEXPTIME encodeBool`, and `Set.univ : Set Bool` belongs to
`InCoNEXPTIME encodeBool`. -/
theorem inNEXPTIME_empty_and_inCoNEXPTIME_univ :
    InNEXPTIME encodeBool (∅ : Set Bool) ∧ InCoNEXPTIME encodeBool (Set.univ : Set Bool) := by
  have hEmpty : InNEXPTIME encodeBool (∅ : Set Bool) := by
    refine ⟨Polynomial.C 3,
      ⟨constFalseVerifierTM, Equiv.refl (Bool ⊕ Bool), Equiv.refl Bool⟩, fun _ ↦ false,
      fun x w hw ↦ ?_, fun x ↦ by simp⟩
    obtain ⟨s, hs, hclear⟩ := constFalse_clear (encodeProdList encodeBool id (x, w))
    have hInit : Turing.initList constFalseVerifierTM
        ((encodeProdList encodeBool id (x, w)).map (Equiv.refl (Bool ⊕ Bool)).invFun) =
        constFalseCfg (some false) (encodeProdList encodeBool id (x, w)) [] :=
      constFalseCfg_ext rfl rfl fun k ↦ by
        cases k
        · simp [constFalseVerifierTM]; rfl
        · simp [constFalseVerifierTM]
    have hHalt : Turing.haltList constFalseVerifierTM
        ((encodeBool false).map (Equiv.refl Bool).invFun) =
        constFalseCfg none [] [false] :=
      constFalseCfg_ext rfl rfl fun k ↦ by
        cases k
        · simp [constFalseVerifierTM]
        · simp [constFalseVerifierTM]; rfl
    have hxlen : (encodeBool x).length = 1 := by cases x <;> simp [encodeBool]
    rw [Polynomial.eval_C] at hw
    rw [length_encodeProdList, hxlen] at hs
    dsimp only [id] at hs
    have hsteps : s + 1 ≤ 2 ^ (Polynomial.C 3).eval (encodeBool x).length := by
      rw [Polynomial.eval_C]
      omega
    refine ⟨{ steps := s + 1, evals_in_steps := ?_, steps_le_m := hsteps }⟩
    dsimp only
    change (flip bind (Turing.TM2.step constFalseProg))^[s + 1]
        (some (Turing.initList constFalseVerifierTM _)) =
      Option.map (Turing.haltList constFalseVerifierTM) _
    rw [hInit, Function.iterate_succ_apply', hclear, constFalse_flip_bind_some,
      constFalse_step_halt, Option.map_some, hHalt]; rfl
  refine ⟨hEmpty, ?_⟩
  change InNEXPTIME encodeBool (Set.univ : Set Bool)ᶜ
  rw [Set.compl_univ]
  exact hEmpty

/-- Non-trivial 3-variable extended CI implication instance with mixed finite (`2`) and
unbounded (`⊤ = ∞`) cardinality bounds (`Section 6`). -/
def nonTrivExtDisjointCIInst : ExtBoundedCIInst where
  numPremises := 1
  numVars := 3
  premises _ := ⟨{0}, {1}, ∅⟩
  conclusion := ⟨{0}, {1}, ∅⟩
  bounds j := if j.1 = 2 then ⊤ else 2

/-- `nonTrivExtDisjointCIInst` is pairwise disjoint, holds for all distributions respecting its
mixed finite/infinite bounds, and preserves `IsDisjoint`, `Holds`, and `Set.range bounds` under
`reduceExtToDisjointCI`. -/
theorem nonTrivExtDisjointCIInst_witness :
    nonTrivExtDisjointCIInst.IsDisjoint ∧
    nonTrivExtDisjointCIInst.Holds ∧
    (reduceExtToDisjointCI nonTrivExtDisjointCIInst).IsDisjoint ∧
    (reduceExtToDisjointCI nonTrivExtDisjointCIInst).Holds ∧
    Set.range (reduceExtToDisjointCI nonTrivExtDisjointCIInst).bounds =
      Set.range nonTrivExtDisjointCIInst.bounds := by
  have hDisj : nonTrivExtDisjointCIInst.IsDisjoint := by
    rw [extBoundedCIInst_isDisjoint_def]
    refine ⟨fun _ ↦ ?_, ?_⟩ <;>
      simp only [ciTriple_isDisjoint_def, nonTrivExtDisjointCIInst, Finset.disjoint_left] <;>
      decide
  have hHolds : nonTrivExtDisjointCIInst.Holds := by
    rw [extBoundedCIInst_holds_def]
    exact fun _ _ hp ↦ hp ⟨0, Nat.one_pos⟩
  exact ⟨hDisj, hHolds, reduceExtToDisjointCI_isDisjoint nonTrivExtDisjointCIInst,
    (extBoundedCIInst_holds_iff_reduceExtToDisjointCI nonTrivExtDisjointCIInst).1 hHolds,
    reduceExtToDisjointCI_bounds_range nonTrivExtDisjointCIInst⟩

end NonVacuityWitnesses

end Papers.arxiv_2408_02550
