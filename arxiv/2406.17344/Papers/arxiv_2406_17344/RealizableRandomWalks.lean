module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Keller, Anna Muranova, "Recurrence
   and transience for non-Archimedean and directed graphs", arXiv:2406.17344,
   https://arxiv.org/abs/2406.17344, DOI: https://doi.org/10.1002/mana.70040. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.IsRealClosed.Ultraproduct
public import Papers.arxiv_2406_17344.DirectedCycleAndNeighbours
public import Papers.arxiv_2406_17344.PosetHeightAndPowers

import Mathlib.Algebra.Field.ULift
import Mathlib.Basic.Denumerable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characterization of Finite and Countable Random Walks Realizable from Ordered-Field Graphs

This module characterizes which directed Markov transition matrices `π : V → V → ℝ` arise as the
real transition matrix `realTransMat b U` of a locally finite symmetric weighted graph `b` over a
non-Archimedean (or real closed non-Archimedean) ordered field `K`:

1. **Classwise detailed balance and necessity over arbitrary ordered fields**:
   `IsClassReversible π β` expresses positivity `0 < β x` and detailed balance
   `π x y * β x = π y x * β y` inside every irreducible class `C` of `π`. Whenever
   `π = realTransMat b U` for a locally finite weighted graph `b` over any ordered field `K`, `π`
   has no non-absorbing self-loops and admits a classwise reversible weight `β` normalized so that
   `β a = 1` for some `a ∈ C` and `β x = realPart K (vertexWeight b x / vertexWeight b a)` across
   `C` (`exists_isClassReversible_of_eq_realTransMat`,
   `exists_isClassReversible_normalized_of_eq_realTransMat`).
2. **Finite state-space realization over non-Archimedean ordered fields**:
   using `posetHeight` on `IrreducibleClass π` and an infinitesimal complete-graph backbone, any
   finite transition matrix `π` satisfying classwise reversibility and having no non-absorbing
   self-loops arises as `realTransMat b {x | ¬ IsAbsorbingState π x}` for a connected locally
   finite weighted graph `b` over any non-Archimedean ordered field `K` equipped with `ℝ →+*o K`
   (`exists_orderedFieldGraph_eq_realTransMat_of_finite`), yielding the equivalence
   `exists_nonarchimedean_graph_eq_realTransMat_finite_iff` (and its `IsWeightedGraph` counterpart
   `exists_nonarchimedean_weightedGraph_eq_realTransMat_finite_iff`) instantiated via `Hyperreal`.
3. **Countable state-space realization and incoming local-finiteness counterexample**:
   `exists_locallyFiniteTransMatrix_not_realizable_infinite_indegree` exhibits a transition matrix
   on `ℕ` with finite out-degrees, `β = 1`, and zero diagonal whose state `0` has infinite
   in-degree, preventing realization by any locally finite weighted graph. Adding finite in-degrees
   `∀ y, {x | π x y ≠ 0}.Finite` yields the sharp countable realization theorem over real closed
   non-Archimedean ordered fields via `exists_strictOrderHom_rat`, `rcRatPow`, and a chain backbone
   (`exists_orderedFieldGraph_eq_realTransMat_of_countable`,
   `exists_realClosed_nonarchimedean_graph_eq_realTransMat_countable_iff`,
   `exists_realClosed_nonarchimedean_weightedGraph_eq_realTransMat_countable_iff`).

## Main declarations

- `IsClassReversible`, `isClassReversible_def`, `isClassReversible_iff`
- `exists_isClassReversible_of_eq_realTransMat`,
  `exists_isClassReversible_normalized_of_eq_realTransMat`
- `hyperrealCoeOrderRingHom`, `exists_orderedFieldGraph_eq_realTransMat_of_finite`,
  `exists_nonarchimedean_graph_eq_realTransMat_finite_iff`,
  `exists_nonarchimedean_weightedGraph_eq_realTransMat_finite_iff`
- `exists_locallyFiniteTransMatrix_not_realizable_infinite_indegree`
- `exists_orderedFieldGraph_eq_realTransMat_of_countable`,
  `exists_realClosed_nonarchimedean_graph_eq_realTransMat_countable_iff`,
  `exists_realClosed_nonarchimedean_weightedGraph_eq_realTransMat_countable_iff`

## Source correspondence

- `main.tex` (`arXiv:2406.17344`, Section 3.3, lines 786–898):
  - `\label{thm:finitevsdirected}` (Theorem 3.20, lines 797–859): `IsClassReversible`,
    `exists_isClassReversible_normalized_of_eq_realTransMat`,
    `exists_orderedFieldGraph_eq_realTransMat_of_finite`,
    `exists_nonarchimedean_graph_eq_realTransMat_finite_iff`,
    `exists_nonarchimedean_weightedGraph_eq_realTransMat_finite_iff`.
  - `\label{thm:infinitevsdirected}` (Theorem 3.22, lines 881–891):
    `exists_locallyFiniteTransMatrix_not_realizable_infinite_indegree`,
    `exists_orderedFieldGraph_eq_realTransMat_of_countable`,
    `exists_realClosed_nonarchimedean_graph_eq_realTransMat_countable_iff`,
    `exists_realClosed_nonarchimedean_weightedGraph_eq_realTransMat_countable_iff`.

## Formalization Notes

- **Erratum 6 — Theorem 3.22 (`\label{thm:infinitevsdirected}`, line 881) requires finite
  in-neighborhoods `{x | π x y ≠ 0}.Finite`**: Section 2.2 (`main.tex` line 357) defines a locally
  finite transition matrix `π` by finite out-neighborhoods `{y | π x y ≠ 0}.Finite` alone, whereas
  all weighted graphs `b` in Section 2.1 (`main.tex` line 175) are locally finite symmetric graphs
  whose induced `realTransMat b U` necessarily has finite in-neighborhoods
  (`finite_inNeighborhood_realTransMat`). On `V = ℕ`, setting `π 0 1 = 1` and `π (n + 1) 0 = 1`
  (`0` elsewhere) with `β = 1` satisfies `IsTransitionMatrix π`, `IsLocallyFiniteTransMatrix π`,
  `IsClassReversible π β`, and `π x x = 0` for all `x`, yet `{x | π x 0 ≠ 0} = Set.range Nat.succ`
  is infinite so `π` cannot equal `realTransMat b U` for any locally finite weighted graph `b`
  (`exists_locallyFiniteTransMatrix_not_realizable_infinite_indegree`). Including
  `∀ y, {x | π x y ≠ 0}.Finite` yields the bidirectional characterization in
  `exists_realClosed_nonarchimedean_graph_eq_realTransMat_countable_iff`.
-/

public section

namespace Papers.arxiv_2406_17344

/-! ### Classwise reversibility and forward necessity -/

section ClassReversible

variable {V : Type*}

/-- Classwise detailed balance (reversibility) of `π : V → V → ℝ` with respect to a positive weight
`β : V → ℝ`: `0 < β x` for every `x : V` and `π x y * β x = π y x * β y` for every irreducible
class `C` of `π` and all `x, y ∈ C`. -/
def IsClassReversible (π : V → V → ℝ) (β : V → ℝ) : Prop :=
  (∀ x, 0 < β x) ∧ ∀ C, IsIrreducibleClass π C → ∀ x ∈ C, ∀ y ∈ C, π x y * β x = π y x * β y

theorem isClassReversible_def (π : V → V → ℝ) (β : V → ℝ) :
    IsClassReversible π β =
      ((∀ x, 0 < β x) ∧
        ∀ C, IsIrreducibleClass π C → ∀ x ∈ C, ∀ y ∈ C, π x y * β x = π y x * β y) := by rfl

@[simp, grind =]
theorem isClassReversible_iff {π : V → V → ℝ} {β : V → ℝ} :
    IsClassReversible π β ↔
      (∀ x, 0 < β x) ∧
        ∀ C, IsIrreducibleClass π C → ∀ x ∈ C, ∀ y ∈ C, π x y * β x = π y x * β y := .rfl

/-- Strict positivity of a classwise reversible weight `β`. -/
theorem IsClassReversible.pos {π : V → V → ℝ} {β : V → ℝ}
    (h : IsClassReversible π β) (x : V) : 0 < β x := h.1 x

/-- Detailed balance equation on an irreducible class `C`. -/
theorem IsClassReversible.reversible {π : V → V → ℝ} {β : V → ℝ}
    (h : IsClassReversible π β) {C : Set V} (hC : IsIrreducibleClass π C)
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) : π x y * β x = π y x * β y := h.2 C hC x hx y hy

/-- Detailed balance equation for any pair of communicating states `x` and `y`. -/
theorem IsClassReversible.reversible_of_communicates {π : V → V → ℝ} {β : V → ℝ}
    (h : IsClassReversible π β) {x y : V} (hxy : Communicates π x y) :
    π x y * β x = π y x * β y :=
  h.reversible (isIrreducibleClass_irreducibleClass π x)
    (mem_irreducibleClass_self x) (mem_irreducibleClass_iff.mpr hxy)

end ClassReversible

section ForwardDirection

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Forward necessity for `π = realTransMat b U` on any locally finite weighted graph `b`: every
non-absorbing state has zero diagonal entry, and there exists a classwise reversible weight `β`
normalized by `β a = 1` and `β x = realPart K (vertexWeight b x / vertexWeight b a)` on every
irreducible class containing a positive-weight vertex. -/
theorem exists_isClassReversible_of_eq_realTransMat {b : V → V → K}
    (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b)
    {U : Set V} {π : V → V → ℝ} (hπ : π = realTransMat b U) :
    (∀ x, ¬ IsAbsorbingState π x → π x x = 0) ∧
      ∃ β : V → ℝ, IsClassReversible π β ∧
        ∀ C, IsIrreducibleClass π C → (∃ u ∈ C, 0 < vertexWeight b u) →
          ∃ a ∈ C, β a = 1 ∧ ∀ x ∈ C,
            ∃ hmem : vertexWeight b x / vertexWeight b a ∈ ValuationSubring.archimedean K,
              β x = realPart K ⟨vertexWeight b x / vertexWeight b a, hmem⟩ := by
  subst hπ
  have hloop : ∀ x, ¬ IsAbsorbingState (realTransMat b U) x → realTransMat b U x x = 0 :=
    fun x hx ↦ by
      by_cases hxU : x ∈ U
      · exact realTransMat_diag_of_mem hb hlf hxU
      · exact (hx (isAbsorbingState_iff_forall_ne_eq_zero.mpr
          fun y hyx ↦ realTransMat_of_notMem_of_ne b hxU hyx.symm)).elim
  let rep : V → V := fun x ↦ (⟦x⟧ : Quotient (communicatesSetoid (realTransMat b U))).out
  have hrep_eq : ∀ {x y : V}, Communicates (realTransMat b U) x y → rep x = rep y := fun hxy ↦
    congrArg Quotient.out (quotientCommunicates_mk_eq_mk_iff.mpr hxy)
  have hrep_comm : ∀ x : V, Communicates (realTransMat b U) x (rep x) := fun x ↦
    quotientCommunicates_mk_eq_mk_iff.mp (Quotient.out_eq ⟦x⟧).symm
  have hrep_asymp : ∀ x : V, AsympEq (vertexWeight b x) (vertexWeight b (rep x)) := fun x ↦
    asympEq_vertexWeight_of_communicates_realTransMat hb hlf (hrep_comm x)
  have hrep_le : ∀ x : V, AsympLe (vertexWeight b x) (vertexWeight b (rep x)) := fun x ↦
    (asympEq_iff.mp (hrep_asymp x)).1
  classical
  let β : V → ℝ := fun x ↦
    if vertexWeight b (rep x) = 0 then 1
    else realPart K ⟨vertexWeight b x / vertexWeight b (rep x),
      div_mem_archimedean_of_asympLe (hrep_le x)⟩
  have hβ_pos : ∀ x : V, 0 < β x := fun x ↦ by
    by_cases h0 : vertexWeight b (rep x) = 0
    · simp [β, h0]
    · simp only [β, h0, ↓reduceIte]
      exact (realPart_div_pos_iff_asympEq (vertexWeight_nonneg hb x)
        ((vertexWeight_nonneg hb (rep x)).lt_of_ne' h0) (hrep_le x)).mpr (hrep_asymp x)
  have hβ_rev : ∀ C, IsIrreducibleClass (realTransMat b U) C → ∀ x ∈ C, ∀ y ∈ C,
      realTransMat b U x y * β x = realTransMat b U y x * β y := by
    intro C hC x hxC y hyC
    rcases eq_or_ne x y with rfl | hne
    · rfl
    · have hCU : C ⊆ U := by
        rcases irreducibleClass_realTransMat_subset_or_eq_singleton b hC with hsub | ⟨z, _, rfl⟩
        · exact hsub
        · exact (hne ((Set.mem_singleton_iff.mp hxC).trans
            (Set.mem_singleton_iff.mp hyC).symm)).elim
      have ha_eq : rep y = rep x := (hrep_eq (hC.communicates hxC hyC)).symm
      by_cases ha0 : vertexWeight b (rep x) = 0
      · have hzero : ∀ {u v : V}, u ∈ U → vertexWeight b u = 0 → realTransMat b U u v = 0 :=
          fun hu hbu0 ↦ by
            rw [realTransMat_of_mem hb hlf hu, show (⟨normWeight b _ _, _⟩ :
              ValuationSubring.archimedean K) = 0 from
              Subtype.ext (by simp [normWeight_def, hbu0]), realPart_zero]
        rw [hzero (hCU hxC) ((hrep_asymp x).eq_zero_iff.mpr ha0),
          hzero (hCU hyC) ((hrep_asymp y).eq_zero_iff.mpr (ha_eq ▸ ha0)), zero_mul, zero_mul]
      · have ha0_y : vertexWeight b (rep y) ≠ 0 := by rwa [ha_eq]
        have hbx_ne : vertexWeight b x ≠ 0 := (hrep_asymp x).eq_zero_iff.not.mpr ha0
        have hby_ne : vertexWeight b y ≠ 0 := (hrep_asymp y).eq_zero_iff.not.mpr ha0_y
        simp only [β, ha0, ha0_y, ↓reduceIte]
        rw [realTransMat_of_mem hb hlf (hCU hxC) y, realTransMat_of_mem hb hlf (hCU hyC) x,
          ← realPart_mul, ← realPart_mul]
        congr 1; apply Subtype.ext; push_cast
        rw [normWeight_def, normWeight_def, ha_eq, hb.symm x y]; field_simp [hbx_ne, hby_ne, ha0]
  refine ⟨hloop, β, ⟨hβ_pos, hβ_rev⟩, fun C hC ⟨u, huC, hbu_pos⟩ ↦ ?_⟩
  let a := rep u
  have haC : a ∈ C := hC.eq_irreducibleClass huC ▸ mem_irreducibleClass_iff.mpr (hrep_comm u)
  have ha_ne : vertexWeight b a ≠ 0 := (hrep_asymp u).eq_zero_iff.not.mp hbu_pos.ne'
  have hrep_C : ∀ x ∈ C, rep x = a := fun x hxC ↦ hrep_eq (hC.communicates hxC huC)
  refine ⟨a, haC, ?_, fun x hxC ↦ ?_⟩
  · have hrep_a : rep a = a := hrep_C a haC
    have ha_ne' : vertexWeight b (rep a) ≠ 0 := by rwa [hrep_a]
    simp only [β, ha_ne', ↓reduceIte]
    have h1 : (⟨vertexWeight b a / vertexWeight b (rep a),
        div_mem_archimedean_of_asympLe (hrep_le a)⟩ : ValuationSubring.archimedean K) = 1 :=
      Subtype.ext (by dsimp; rw [hrep_a, div_self ha_ne])
    rw [h1, realPart_one]
  · have hrx : rep x = a := hrep_C x hxC
    have ha_ne' : vertexWeight b (rep x) ≠ 0 := by rwa [hrx]
    refine ⟨hrx ▸ div_mem_archimedean_of_asympLe (hrep_le x), ?_⟩
    simp only [β, ha_ne', ↓reduceIte]
    exact congrArg (realPart K) (Subtype.ext (by dsimp; rw [hrx]))

/-- On a nontrivial ordered-field graph `b`, every state has positive vertex weight, so for
`π = realTransMat b U` there exists a classwise reversible weight `β` normalized by `β a = 1` and
`β x = realPart K (vertexWeight b x / vertexWeight b a)` on every irreducible class `C` of `π`
(including absorbing singleton classes). -/
theorem exists_isClassReversible_normalized_of_eq_realTransMat [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {U : Set V} {π : V → V → ℝ} (hπ : π = realTransMat b U) :
    (∀ x, ¬ IsAbsorbingState π x → π x x = 0) ∧
      ∃ β : V → ℝ, IsClassReversible π β ∧
        ∀ C, IsIrreducibleClass π C →
          ∃ a ∈ C, β a = 1 ∧ ∀ x ∈ C,
            ∃ hmem : vertexWeight b x / vertexWeight b a ∈ ValuationSubring.archimedean K,
              β x = realPart K ⟨vertexWeight b x / vertexWeight b a, hmem⟩ := by
  obtain ⟨hloop, β, hrev, hnorm⟩ :=
    exists_isClassReversible_of_eq_realTransMat hg.isWeighted hg.isLocallyFinite hπ
  refine ⟨hloop, β, hrev, fun C hC ↦ ?_⟩
  obtain ⟨u, huC⟩ := hC.nonempty
  exact hnorm C hC ⟨u, huC, vertexWeight_pos hg u⟩

end ForwardDirection

/-! ### Master scale-and-backbone realization construction -/

section RealizationConstruction

/-- Canonical order-preserving ring embedding `ℝ →+*o Hyperreal` wrapping `Hyperreal.coeRingHom`. -/
noncomputable def hyperrealCoeOrderRingHom : ℝ →+*o Hyperreal :=
  ⟨Hyperreal.coeRingHom, fun _ _ h ↦ Hyperreal.coe_le_coe.mpr h⟩

theorem hyperrealCoeOrderRingHom_def :
    hyperrealCoeOrderRingHom = ⟨Hyperreal.coeRingHom, fun _ _ h ↦ Hyperreal.coe_le_coe.mpr h⟩ := by
  rfl

@[simp] theorem hyperrealCoeOrderRingHom_apply (r : ℝ) :
    hyperrealCoeOrderRingHom r = (r : Hyperreal) := by rfl

section OrderedEmbeddingHelpers

private theorem orderRingHom_pos {K : Type*} [Field K] [LinearOrder K]
    (ι : ℝ →+*o K) {r : ℝ} (hr : 0 < r) : 0 < ι r := by
  simpa using ((OrderHomClass.mono ι).strictMono_of_injective ι.toRingHom.injective) hr

private theorem orderRingHom_nonneg {K : Type*} [Field K] [LinearOrder K]
    (ι : ℝ →+*o K) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ ι r := by simpa using OrderHomClass.mono ι hr

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem orderRingHom_mem_archimedean (ι : ℝ →+*o K) (r : ℝ) :
    ι r ∈ ValuationSubring.archimedean K :=
  ValuationSubring.mem_archimedean_map ι
    (by rw [(ValuationSubring.archimedean_eq_top_iff ℝ).mpr inferInstance]; trivial)

private theorem orderRingHom_isAtMostFinite (ι : ℝ →+*o K) (r : ℝ) : IsAtMostFinite (ι r) :=
  isAtMostFinite_iff_mem_archimedean.mpr (orderRingHom_mem_archimedean ι r)

private theorem realPart_orderRingHom (ι : ℝ →+*o K) (r : ℝ) :
    realPart K ⟨ι r, orderRingHom_mem_archimedean ι r⟩ = r := by
  have hr : r ∈ ValuationSubring.archimedean ℝ := by
    rw [(ValuationSubring.archimedean_eq_top_iff ℝ).mpr inferInstance]; trivial
  rw [realPart_def]
  exact (ValuationSubring.standardPartHom_map ι ⟨r, hr⟩).trans
    (ValuationSubring.standardPartHom_real ⟨r, hr⟩)

private theorem isInfinitesimal_div_of_asympLt {a b : K} (ha : 0 ≤ a) (hb : 0 < b)
    (h : AsympLt a b) : IsInfinitesimal (a / b) := by
  refine isInfinitesimal_iff_forall_rat_pos.mpr fun q hq ↦ ?_
  rw [abs_of_nonneg (div_nonneg ha hb.le), div_lt_iff₀ hb]
  have hlt := asympLt_iff.mp h q hq; rwa [abs_of_nonneg ha, abs_of_pos hb] at hlt

private theorem exists_orderedFieldGraph_eq_realTransMat_of_scale_backbone
    {V : Type*} (ι : ℝ →+*o K) {π : V → V → ℝ} {β : V → ℝ}
    (hπ : IsTransitionMatrix π) (hlf_out : IsLocallyFiniteTransMatrix π)
    (hfin_in : ∀ y : V, {x : V | π x y ≠ 0}.Finite)
    (hrev : IsClassReversible π β) (hloop : ∀ x, ¬ IsAbsorbingState π x → π x x = 0)
    {S : V → K} (hS_pos : ∀ x, 0 < S x) (hS_comm : ∀ {x y}, Communicates π x y → S x = S y)
    (hS_lt : ∀ {x y}, Reaches π x y → ¬ Reaches π y x → AsympLt (S x) (S y))
    {B : V → V → K} (hB_wg : IsWeightedGraph B) (hB_conn : IsConnectedGraph B)
    (hB_lf : IsLocallyFiniteGraph B) (hB_small : ∀ x y, AsympLt (B x y) (S x)) :
    ∃ b : V → V → K,
      IsOrderedFieldGraph b ∧ realTransMat b {x | ¬ IsAbsorbingState π x} = π := by
  classical
  let bMain : V → V → K := fun x y ↦
    if x = y then 0 else if 0 < π x y then ι (π x y * β x) * S x else ι (π y x * β y) * S y
  let b : V → V → K := fun x y ↦ bMain x y + B x y
  let U : Set V := {x | ¬ IsAbsorbingState π x}
  have hbMain_nn : ∀ x y, 0 ≤ bMain x y := fun x y ↦ by
    dsimp [bMain]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (orderRingHom_nonneg ι (mul_nonneg (hπ.nonneg x y) (hrev.pos x).le))
        (hS_pos x).le
    · exact mul_nonneg (orderRingHom_nonneg ι (mul_nonneg (hπ.nonneg y x) (hrev.pos y).le))
        (hS_pos y).le
  have hbMain_symm : ∀ x y, bMain x y = bMain y x := fun x y ↦ by
    rcases eq_or_ne x y with rfl | hxy
    · rfl
    · dsimp [bMain]; rw [ite_eq_right hxy, ite_eq_right hxy.symm]
      by_cases h1 : 0 < π x y <;> by_cases h2 : 0 < π y x
      · have hcomm : Communicates π x y := communicates_iff.mpr
          ⟨AdjStep.reaches (hπ.adjStep_iff_pos.mpr h1),
           AdjStep.reaches (hπ.adjStep_iff_pos.mpr h2)⟩
        rw [ite_eq_left h1, ite_eq_left h2, hrev.reversible_of_communicates hcomm, hS_comm hcomm]
      · rw [ite_eq_left h1, ite_eq_right h2]
      · rw [ite_eq_right h1, ite_eq_left h2]
      · simp [le_antisymm (not_lt.mp h1) (hπ.nonneg x y),
          le_antisymm (not_lt.mp h2) (hπ.nonneg y x)]
  have hb : IsWeightedGraph b := isWeightedGraph_iff.mpr
    ⟨fun x y ↦ add_nonneg (hbMain_nn x y) (hB_wg.nonneg x y),
     fun x y ↦ by dsimp [b]; rw [hbMain_symm x y, hB_wg.symm x y],
     fun x ↦ by dsimp [b, bMain]; simp [hB_wg.diag_eq_zero x]⟩
  have hconn : IsConnectedGraph b := isConnectedGraph_iff.mpr fun x y ↦ by
    obtain ⟨n, γ, h0, hlast, hpath⟩ := hB_conn.exists_path x y
    refine ⟨n, γ, h0, hlast, isGraphPath_iff.mpr ⟨hpath.mem, fun i ↦ ?_⟩⟩
    exact graphAdj_iff.mpr ((graphAdj_iff.mp (hpath.adj i)).trans_le
      (le_add_of_nonneg_left (hbMain_nn _ _)))
  have hlf : IsLocallyFiniteGraph b := isLocallyFiniteGraph_iff.mpr fun x ↦ by
    refine (((isLocallyFiniteTransMatrix_iff.mp hlf_out x).union (hfin_in x)).union
      (hB_lf.finite_adj x)).subset fun y hy ↦ ?_
    rw [Set.mem_ofPred_eq, graphAdj_iff] at hy; dsimp [b] at hy
    by_cases hBy : 0 < B x y
    · exact .inr (graphAdj_iff.mpr hBy)
    · rw [le_antisymm (not_lt.mp hBy) (hB_wg.nonneg x y), add_zero] at hy; dsimp [bMain] at hy
      split_ifs at hy with hxe hpos
      · exact (lt_irrefl 0 hy).elim
      · exact .inl (.inl hpos.ne')
      · exact .inl (.inr fun h0 ↦ by simp [h0] at hy)
  have hg : IsOrderedFieldGraph b := isOrderedFieldGraph_iff.mpr ⟨hb, hconn, hlf⟩
  refine ⟨b, hg, funext fun x ↦ funext fun y ↦ ?_⟩
  by_cases hx : x ∈ U
  · have hπxx : π x x = 0 := hloop x hx
    rcases eq_or_ne y x with rfl | hyx
    · rw [realTransMat_diag_of_mem hb hlf hx, hπxx]
    · let M : K := ι (β x) * S x
      have hβx_pos : 0 < ι (β x) := orderRingHom_pos ι (hrev.pos x)
      have hM_pos : 0 < M := mul_pos hβx_pos (hS_pos x)
      let rem : V → K := fun z ↦ (if π x z = 0 then ι (π z x * β z) * S z else 0) + B x z
      have hrem_nn : ∀ z, 0 ≤ rem z := fun z ↦ by
        dsimp [rem]; refine add_nonneg ?_ (hB_wg.nonneg x z); split_ifs
        · exact mul_nonneg (orderRingHom_nonneg ι (mul_nonneg (hπ.nonneg z x) (hrev.pos z).le))
            (hS_pos z).le
        · exact le_rfl
      have hb_decomp : ∀ z, b x z = ι (π x z * β x) * S x + rem z := fun z ↦ by
        dsimp [b, bMain, rem]; rcases eq_or_ne x z with rfl | hxz
        · simp [hπxx, hB_wg.diag_eq_zero x]
        · rw [ite_eq_right hxz]; by_cases hp : 0 < π x z
          · rw [ite_eq_left hp, ite_eq_right hp.ne']; ring
          · simp [le_antisymm (not_lt.mp hp) (hπ.nonneg x z)]
      have hrem_inf : ∀ z, IsInfinitesimal (rem z / M) := fun z ↦ by
        rw [show rem z / M = (if π x z = 0 then ι (π z x * β z) * S z else 0) / M + B x z / M
          from add_div _ _ _]
        refine IsInfinitesimal.add ?_ ?_
        · by_cases hp0 : π x z = 0
          · rw [ite_eq_left hp0]; by_cases hpz : π z x = 0
            · rw [hpz, zero_mul, map_zero, zero_mul, zero_div]; exact isInfinitesimal_zero
            · have hadj_zx : AdjStep π z x := adjStep_iff.mpr hpz
              have hnot_xz : ¬ Reaches π x z := fun hxz_r ↦ by
                have heq := hrev.reversible_of_communicates
                  (communicates_iff.mpr ⟨hxz_r, hadj_zx.reaches⟩)
                rw [hp0, zero_mul] at heq; exact mul_ne_zero hpz (hrev.pos z).ne' heq.symm
              rw [show (ι (π z x * β z) * S z) / M = ι (π z x * β z / β x) * (S z / S x) by
                dsimp [M]; rw [map_div₀ ι]; field_simp [hβx_pos.ne', (hS_pos x).ne']]
              exact (orderRingHom_isAtMostFinite ι _).mul_isInfinitesimal
                (isInfinitesimal_div_of_asympLt (hS_pos z).le (hS_pos x)
                  (hS_lt hadj_zx.reaches hnot_xz))
          · rw [ite_eq_right hp0, zero_div]; exact isInfinitesimal_zero
        · rw [show B x z / M = ι ((β x)⁻¹) * (B x z / S x) by
            dsimp [M]; rw [map_inv₀ ι]; field_simp [hβx_pos.ne', (hS_pos x).ne']]
          exact (orderRingHom_isAtMostFinite ι _).mul_isInfinitesimal
            (isInfinitesimal_div_of_asympLt (hB_wg.nonneg x z) (hS_pos x) (hB_small x z))
      have hfinN := (isLocallyFiniteTransMatrix_iff.mp hlf_out x).union (hlf.finite_adj x)
      let N : Finset V := hfinN.toFinset
      have hπ_zero_off : ∀ z ∉ N, π x z = 0 := fun z hzN ↦
        by_contra fun hne ↦ hzN (hfinN.mem_toFinset.mpr (.inl hne))
      have hbw_eq : vertexWeight b x = ∑ z ∈ N, b x z := by
        rw [vertexWeight_def]
        exact finsum_eq_sum_of_support_subset _ fun z hz ↦
          hfinN.mem_toFinset.mpr (.inr (graphAdj_iff.mpr ((hb.nonneg x z).lt_of_ne' hz)))
      have hsum_π : ∑ z ∈ N, π x z = 1 := by
        have h1 := hπ.tsum_eq_one x; rwa [tsum_eq_sum hπ_zero_off] at h1
      have hsum_main : ∑ z ∈ N, (ι (π x z * β x) * S x) = M := by
        have hterm : ∀ z ∈ N, ι (π x z * β x) * S x = ι (π x z) * M := fun z _ ↦ by
          dsimp [M]; rw [map_mul]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum ι, hsum_π, map_one, one_mul]
      let τ : K := ∑ z ∈ N, (rem z / M)
      have hτ_nn : 0 ≤ τ := Finset.sum_nonneg fun z _ ↦ div_nonneg (hrem_nn z) hM_pos.le
      have hτ_inf : IsInfinitesimal τ := isInfinitesimal_sum fun z _ ↦ hrem_inf z
      have h1τ_pos : 0 < 1 + τ := by linarith
      have hbw_fac : vertexWeight b x = (1 + τ) * M := by
        rw [hbw_eq, Finset.sum_congr rfl fun z _ ↦ hb_decomp z, Finset.sum_add_distrib, hsum_main]
        have hτM : τ * M = ∑ z ∈ N, rem z := by
          dsimp [τ]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ ↦ div_mul_cancel₀ _ hM_pos.ne'
        linarith
      have hnw_eq : normWeight b x y = ι (π x y) * (1 + τ)⁻¹ + (rem y / M) * (1 + τ)⁻¹ := by
        rw [normWeight_def, hb_decomp y, hbw_fac]
        have h1 : ι (π x y * β x) * S x = ι (π x y) * M := by dsimp [M]; rw [map_mul]; ring
        rw [h1]; field_simp [hM_pos.ne', h1τ_pos.ne']
      have hτ_mem : τ ∈ ValuationSubring.archimedean K :=
        isAtMostFinite_iff_mem_archimedean.mp hτ_inf.isAtMostFinite
      have h1τ_mem : 1 + τ ∈ ValuationSubring.archimedean K :=
        ((1 : ValuationSubring.archimedean K) + ⟨τ, hτ_mem⟩).2
      have h1τ_rp : realPart K ⟨1 + τ, h1τ_mem⟩ = 1 := by
        rw [show (⟨1 + τ, h1τ_mem⟩ : ValuationSubring.archimedean K) = 1 + ⟨τ, hτ_mem⟩ from
          Subtype.ext rfl, realPart_add, realPart_one, realPart_of_isInfinitesimal hτ_inf, add_zero]
      have h1τ_ne : realPart K ⟨1 + τ, h1τ_mem⟩ ≠ 0 := by rw [h1τ_rp]; exact one_ne_zero
      let inv1τ : ValuationSubring.archimedean K :=
        ⟨(1 + τ)⁻¹, inv_mem_archimedean_of_realPart_ne_zero h1τ_ne⟩
      have hinv_rp : realPart K inv1τ = 1 := by
        dsimp [inv1τ]; rw [realPart_inv h1τ_ne, h1τ_rp, inv_one]
      let u₁ : ValuationSubring.archimedean K :=
        ⟨ι (π x y), orderRingHom_mem_archimedean ι (π x y)⟩
      let u₂ : ValuationSubring.archimedean K :=
        ⟨rem y / M, isAtMostFinite_iff_mem_archimedean.mp (hrem_inf y).isAtMostFinite⟩
      rw [realTransMat_of_mem hb hlf hx y]
      rw [show (⟨normWeight b x y, normWeight_mem_archimedean hb hlf x y⟩ :
        ValuationSubring.archimedean K) = u₁ * inv1τ + u₂ * inv1τ from Subtype.ext hnw_eq,
        realPart_add, realPart_mul, realPart_mul, hinv_rp,
        realPart_orderRingHom ι (π x y), realPart_of_isInfinitesimal (hrem_inf y)]
      ring
  · have hx_abs : IsAbsorbingState π x := not_not.mp hx
    rcases eq_or_ne x y with rfl | hxy
    · rw [realTransMat_of_notMem_self b hx, hπ.isAbsorbingState_iff_eq_one.mp hx_abs]
    · rw [realTransMat_of_notMem_of_ne b hx hxy,
        isAbsorbingState_iff_forall_ne_eq_zero.mp hx_abs y hxy.symm]

end OrderedEmbeddingHelpers

/-! ### Finite state-space realization characterization -/

/-- Over any non-Archimedean ordered field `K` equipped with `ι : ℝ →+*o K`, any transition matrix
`π` on a finite state space `V` satisfying classwise reversibility and having no non-absorbing
self-loops arises as `realTransMat b {x | ¬ IsAbsorbingState π x}` for an ordered-field graph `b`.
-/
theorem exists_orderedFieldGraph_eq_realTransMat_of_finite
    {V K : Type*} [Finite V] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hK : ¬ Archimedean K) (ι : ℝ →+*o K) {π : V → V → ℝ} {β : V → ℝ}
    (hπ : IsTransitionMatrix π) (hrev : IsClassReversible π β)
    (hloop : ∀ x, ¬ IsAbsorbingState π x → π x x = 0) :
    ∃ b : V → V → K,
      IsOrderedFieldGraph b ∧ realTransMat b {x | ¬ IsAbsorbingState π x} = π := by
  obtain ⟨𝒩, h𝒩_pos, h𝒩_large⟩ := not_archimedean_iff_exists_isInfinitelyLarge.mp hK
  have h𝒩_gt_one : 1 < 𝒩 := by simpa [abs_of_pos h𝒩_pos] using isInfinitelyLarge_iff.mp h𝒩_large 1
  have h𝒩_inv_inf : IsInfinitesimal 𝒩⁻¹ :=
    (isInfinitesimal_iff_isInfinitelyLarge_inv (inv_ne_zero h𝒩_pos.ne')).mpr
      (by simpa using h𝒩_large)
  let S : V → K := fun x ↦ 𝒩 ^ posetHeight (IrreducibleClass.ofState π x)
  have hS_pos : ∀ x, 0 < S x := fun x ↦ pow_pos h𝒩_pos _
  have hS_one_le : ∀ x, 1 ≤ S x := fun x ↦ one_le_pow₀ h𝒩_gt_one.le
  have hS_comm : ∀ {x y}, Communicates π x y → S x = S y := fun hxy ↦
    congrArg (fun C ↦ 𝒩 ^ posetHeight C) (IrreducibleClass.ofState_eq_ofState_iff.mpr hxy)
  have hS_lt : ∀ {x y}, Reaches π x y → ¬ Reaches π y x → AsympLt (S x) (S y) := by
    intro x y hxy hyx
    have hlt_h : posetHeight (IrreducibleClass.ofState π x) <
        posetHeight (IrreducibleClass.ofState π y) :=
      posetHeight_strictMono (lt_of_le_not_ge (IrreducibleClass.ofState_le_ofState_iff.mpr hxy)
        (IrreducibleClass.ofState_le_ofState_iff.not.mpr hyx))
    have hpow_le : S x * 𝒩 ≤ S y := by
      simpa [S, pow_succ] using pow_le_pow_right₀ h𝒩_gt_one.le hlt_h
    refine (asympLt_iff_div (hS_pos x) (hS_pos y)).mpr fun q hq ↦ ?_
    have hdiv_le : S x / S y ≤ 𝒩⁻¹ := (div_le_iff₀ (hS_pos y)).mpr <| by
      calc S x = (S x * 𝒩) * 𝒩⁻¹ := by field_simp [h𝒩_pos.ne']
        _ ≤ S y * 𝒩⁻¹ := mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.mpr h𝒩_pos.le)
        _ = 𝒩⁻¹ * S y := mul_comm _ _
    have hq_gt := isInfinitesimal_iff_forall_rat_pos.mp h𝒩_inv_inf q hq
    rw [abs_of_pos (inv_pos.mpr h𝒩_pos)] at hq_gt
    exact hdiv_le.trans_lt hq_gt
  classical
  let B : V → V → K := fun x y ↦ if x = y then 0 else 𝒩⁻¹
  have hB_wg : IsWeightedGraph B := isWeightedGraph_iff.mpr
    ⟨fun x y ↦ by dsimp [B]; split_ifs <;> positivity,
     fun x y ↦ by dsimp [B]; simp [eq_comm], fun x ↦ by simp [B]⟩
  have hB_conn : IsConnectedGraph B := isConnectedGraph_iff.mpr fun x y ↦ by
    rcases eq_or_ne x y with rfl | hxy
    · exact ⟨0, fun _ ↦ x, rfl, rfl, isGraphPath_zero.mpr trivial⟩
    · refine ⟨1, ![x, y], rfl, rfl, isGraphPath_iff.mpr ⟨fun _ ↦ trivial, fun i ↦ ?_⟩⟩
      fin_cases i; simp [graphAdj_iff, B, hxy, inv_pos.mpr h𝒩_pos]
  have hB_lf : IsLocallyFiniteGraph B := isLocallyFiniteGraph_iff.mpr fun _ ↦ Set.toFinite _
  have hB_small : ∀ x y, AsympLt (B x y) (S x) := fun x y ↦ by
    refine asympLt_iff.mpr fun q hq ↦ ?_
    have hB_le : |B x y| ≤ 𝒩⁻¹ := by
      dsimp [B]; split_ifs
      · simp [inv_nonneg.mpr h𝒩_pos.le]
      · rw [abs_of_pos (inv_pos.mpr h𝒩_pos)]
    have hq_gt := isInfinitesimal_iff_forall_rat_pos.mp h𝒩_inv_inf q hq
    rw [abs_of_pos (inv_pos.mpr h𝒩_pos)] at hq_gt
    have hqK_pos : (0 : K) < (q : K) := by exact_mod_cast hq
    calc |B x y| ≤ 𝒩⁻¹ := hB_le
      _ < (q : K) := hq_gt
      _ = (q : K) * 1 := (mul_one _).symm
      _ ≤ (q : K) * |S x| := by
        rw [abs_of_pos (hS_pos x)]
        exact mul_le_mul_of_nonneg_left (hS_one_le x) hqK_pos.le
  exact exists_orderedFieldGraph_eq_realTransMat_of_scale_backbone ι hπ
    (isLocallyFiniteTransMatrix_iff.mpr fun _ ↦ Set.toFinite _) (fun _ ↦ Set.toFinite _)
    hrev hloop hS_pos hS_comm hS_lt hB_wg hB_conn hB_lf hB_small

private theorem exists_uliftHyperreal.{u} :
    ∃ (K : Type u) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K)
      (_ : IsRealClosed K), ¬ Archimedean K ∧ Nonempty (ℝ →+*o K) := by
  let _ : IsStrictOrderedRing (ULift.{u} Hyperreal) :=
    { add_le_add_left := fun _ _ h c ↦ add_le_add_left (α := Hyperreal) h c.down
      add_le_add_right := fun _ _ h c ↦ add_le_add_right (α := Hyperreal) h c.down
      le_of_add_le_add_left := fun _ _ _ h ↦ le_of_add_le_add_left (α := Hyperreal) h
      le_of_add_le_add_right := fun _ _ _ h ↦ le_of_add_le_add_right (α := Hyperreal) h
      zero_le_one := zero_le_one (α := Hyperreal)
      exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg ULift.down h)⟩
      mul_lt_mul_of_pos_left := fun _ ha _ _ hbc ↦
        mul_lt_mul_of_pos_left (α := Hyperreal) hbc ha
      mul_lt_mul_of_pos_right := fun _ hc _ _ hab ↦
        mul_lt_mul_of_pos_right (α := Hyperreal) hab hc }
  let _ : IsRealClosed (ULift.{u} Hyperreal) :=
    (RingEquiv.isRealClosed_iff (ULift.ringEquiv : ULift.{u} Hyperreal ≃+* Hyperreal)).mpr
      inferInstance
  let e : ULift.{u} Hyperreal ≃+*o Hyperreal :=
    { __ := (ULift.ringEquiv : ULift.{u} Hyperreal ≃+* Hyperreal)
      map_le_map_iff' := Iff.rfl }
  have hna : ¬ Archimedean (ULift.{u} Hyperreal) := fun harch ↦
    Hyperreal.not_archimedean ⟨fun x y hy ↦ by
      obtain ⟨n, hn⟩ := harch.arch (e.symm x) (show (0 : ULift.{u} Hyperreal) < e.symm y from hy)
      exact ⟨n, by simpa using OrderHomClass.mono e hn⟩⟩
  exact ⟨ULift.{u} Hyperreal, inferInstance, inferInstance, inferInstance, inferInstance, hna,
    ⟨e.symm.toOrderRingHom.comp hyperrealCoeOrderRingHom⟩⟩

/-- Characterization of transition matrices on a finite state space `V` arising from connected
locally finite weighted graphs over non-Archimedean ordered fields. -/
theorem exists_nonarchimedean_graph_eq_realTransMat_finite_iff
    {V : Type*} [Finite V] {π : V → V → ℝ} (hπ : IsTransitionMatrix π) :
    (∃ (K : Type*) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K),
      ¬ Archimedean K ∧ ∃ (b : V → V → K) (U : Set V),
        IsOrderedFieldGraph b ∧ realTransMat b U = π) ↔
      (∃ β : V → ℝ, IsClassReversible π β) ∧ ∀ x, ¬ IsAbsorbingState π x → π x x = 0 := by
  constructor
  · rintro ⟨K, _, _, _, _, b, U, hg, rfl⟩
    obtain ⟨hloop, β, hrev, -⟩ := exists_isClassReversible_of_eq_realTransMat
      hg.isWeighted hg.isLocallyFinite rfl
    exact ⟨⟨β, hrev⟩, hloop⟩
  · rintro ⟨⟨β, hrev⟩, hloop⟩
    obtain ⟨K, _, _, _, _, hK, ⟨ι⟩⟩ := exists_uliftHyperreal
    obtain ⟨b, hg, heq⟩ := exists_orderedFieldGraph_eq_realTransMat_of_finite hK ι hπ hrev hloop
    exact ⟨K, inferInstance, inferInstance, inferInstance, hK,
      b, {x | ¬ IsAbsorbingState π x}, hg, heq⟩

/-- Characterization of transition matrices on a finite state space `V` arising from weighted
graphs (without assuming graph connectivity) over non-Archimedean ordered fields. -/
theorem exists_nonarchimedean_weightedGraph_eq_realTransMat_finite_iff
    {V : Type*} [Finite V] {π : V → V → ℝ} (hπ : IsTransitionMatrix π) :
    (∃ (K : Type*) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K),
      ¬ Archimedean K ∧ ∃ (b : V → V → K) (U : Set V),
        IsWeightedGraph b ∧ realTransMat b U = π) ↔
      (∃ β : V → ℝ, IsClassReversible π β) ∧ ∀ x, ¬ IsAbsorbingState π x → π x x = 0 := by
  constructor
  · rintro ⟨K, _, _, _, _, b, U, hb, rfl⟩
    have hlf : IsLocallyFiniteGraph b := isLocallyFiniteGraph_iff.mpr fun _ ↦ Set.toFinite _
    obtain ⟨hloop, β, hrev, -⟩ := exists_isClassReversible_of_eq_realTransMat hb hlf rfl
    exact ⟨⟨β, hrev⟩, hloop⟩
  · rintro ⟨⟨β, hrev⟩, hloop⟩
    obtain ⟨K, _, _, _, _, hK, ⟨ι⟩⟩ := exists_uliftHyperreal
    obtain ⟨b, hg, heq⟩ := exists_orderedFieldGraph_eq_realTransMat_of_finite hK ι hπ hrev hloop
    exact ⟨K, inferInstance, inferInstance, inferInstance, hK,
      b, {x | ¬ IsAbsorbingState π x}, hg.isWeighted, heq⟩

/-! ### Infinite-indegree counterexample and countable state-space realization -/

/-- Counterexample on `V = ℕ` (`π 0 1 = 1`, `π (n + 1) 0 = 1`, `0` elsewhere, and `β = 1`): `π` is
an out-locally-finite transition matrix satisfying `IsClassReversible π β` and `π x x = 0` for all
`x`, yet `{x | π x 0 ≠ 0}` is infinite so `π` cannot equal `realTransMat b U` for any locally
finite weighted graph `b` over any ordered field `K`. -/
theorem exists_locallyFiniteTransMatrix_not_realizable_infinite_indegree :
    ∃ (π : ℕ → ℕ → ℝ) (β : ℕ → ℝ),
      IsTransitionMatrix π ∧ IsLocallyFiniteTransMatrix π ∧ IsClassReversible π β ∧
        (∀ x, ¬ IsAbsorbingState π x → π x x = 0) ∧
        ¬ ∃ (K : Type*) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K)
          (b : ℕ → ℕ → K) (U : Set ℕ),
          IsWeightedGraph b ∧ IsLocallyFiniteGraph b ∧ realTransMat b U = π := by
  let π : ℕ → ℕ → ℝ := fun x y ↦
    match x with
    | 0 => if y = 1 then 1 else 0
    | _ + 1 => if y = 0 then 1 else 0
  let β : ℕ → ℝ := fun _ ↦ 1
  have hπ : IsTransitionMatrix π := isTransitionMatrix_iff.mpr
    ⟨fun x y ↦ by cases x <;> (dsimp [π]; split_ifs <;> norm_num), fun x ↦ by
      cases x with
      | zero =>
        have hhas : HasSum (π 0) 1 := by simpa [π] using hasSum_ite_eq (1 : ℕ) (1 : ℝ)
        exact ⟨hhas.summable, hhas.tsum_eq⟩
      | succ n =>
        have hhas : HasSum (π (n + 1)) 1 := by simpa [π] using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
        exact ⟨hhas.summable, hhas.tsum_eq⟩⟩
  have hlf_out : IsLocallyFiniteTransMatrix π := isLocallyFiniteTransMatrix_iff.mpr fun x ↦ by
    cases x with
    | zero =>
      exact (Set.finite_singleton 1).subset fun y hy ↦
        by_contra fun hne ↦ hy (by dsimp [π]; exact ite_eq_right hne)
    | succ n =>
      exact (Set.finite_singleton 0).subset fun y hy ↦
        by_contra fun hne ↦ hy (by dsimp [π]; exact ite_eq_right hne)
  have hclosed01 : IsClosedStateSet π ({0, 1} : Set ℕ) :=
    isClosedStateSet_iff_forall_adjStep.mpr fun x hx y hxy ↦ by
      rw [adjStep_iff] at hxy
      rcases hx with rfl | rfl
      · by_cases hy1 : y = 1
        · simp [hy1]
        · exact (hxy (by dsimp [π]; exact ite_eq_right hy1)).elim
      · by_cases hy0 : y = 0
        · simp [hy0]
        · exact (hxy (by dsimp [π]; exact ite_eq_right hy0)).elim
  have hreach_ge2 : ∀ k ≥ 2, ∀ z, Reaches π z k → z = k := fun k hk z hzk ↦ by
    rw [reaches_iff] at hzk
    rcases hzk with _ | ⟨_, hstep⟩
    · rfl
    · rename_i u _
      rw [adjStep_iff] at hstep
      cases u <;> exact (hstep (by dsimp [π]; exact ite_eq_right (by omega))).elim
  have hrev : IsClassReversible π β := isClassReversible_iff.mpr
    ⟨fun _ ↦ one_pos, fun C hC x hxC y hyC ↦ by
      obtain ⟨w, rfl⟩ := isIrreducibleClass_iff.mp hC
      dsimp [β]; rw [mul_one, mul_one]
      rcases lt_or_ge w 2 with hw2 | hw2
      · have hw01 : w ∈ ({0, 1} : Set ℕ) := by simp; omega
        have hx01 : x ∈ ({0, 1} : Set ℕ) := hclosed01.mem_of_reaches hw01
          (communicates_iff.mp (mem_irreducibleClass_iff.mp hxC)).1
        have hy01 : y ∈ ({0, 1} : Set ℕ) := hclosed01.mem_of_reaches hw01
          (communicates_iff.mp (mem_irreducibleClass_iff.mp hyC)).1
        rcases hx01 with rfl | rfl <;> rcases hy01 with rfl | rfl <;> simp [π]
      · rw [hreach_ge2 w hw2 x (communicates_iff.mp (mem_irreducibleClass_iff.mp hxC)).2,
            hreach_ge2 w hw2 y (communicates_iff.mp (mem_irreducibleClass_iff.mp hyC)).2]⟩
  refine ⟨π, β, hπ, hlf_out, hrev, fun x _ ↦ by cases x <;> simp [π], ?_⟩
  rintro ⟨K, _, _, _, b, U, hb, hlf, heq⟩
  have hfin := finite_inNeighborhood_realTransMat hb hlf U 0
  rw [heq] at hfin
  exact (Set.infinite_range_of_injective Nat.succ_injective)
    (hfin.subset fun z hz ↦ by obtain ⟨n, rfl⟩ := hz; simp [π])

/-- Over any real closed non-Archimedean ordered field `K` equipped with `ι : ℝ →+*o K`, any
out- and in-locally-finite transition matrix `π` on a countable state space `V` satisfying
classwise reversibility and having no non-absorbing self-loops arises as
`realTransMat b {x | ¬ IsAbsorbingState π x}` for an ordered-field graph `b`. -/
theorem exists_orderedFieldGraph_eq_realTransMat_of_countable
    {V K : Type*} [Countable V] [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
    (hK : ¬ Archimedean K) (ι : ℝ →+*o K) {π : V → V → ℝ} {β : V → ℝ}
    (hπ : IsTransitionMatrix π) (hlf_out : IsLocallyFiniteTransMatrix π)
    (hfin_in : ∀ y : V, {x : V | π x y ≠ 0}.Finite)
    (hrev : IsClassReversible π β) (hloop : ∀ x, ¬ IsAbsorbingState π x → π x x = 0) :
    ∃ b : V → V → K,
      IsOrderedFieldGraph b ∧ realTransMat b {x | ¬ IsAbsorbingState π x} = π := by
  by_cases hfinV : Finite V
  · exact exists_orderedFieldGraph_eq_realTransMat_of_finite hK ι hπ hrev hloop
  · have _ : Infinite V := not_finite_iff_infinite.mp hfinV
    let _ : Encodable V := Encodable.ofCountable V
    let _ : Denumerable V := Denumerable.ofEncodableOfInfinite V
    let e : ℕ ≃ V := (Denumerable.eqv V).symm
    obtain ⟨h, hh⟩ := exists_strictOrderHom_rat (IrreducibleClass π)
    obtain ⟨𝒩, h𝒩_pos, h𝒩_large⟩ := not_archimedean_iff_exists_isInfinitelyLarge.mp hK
    let hx : V → ℚ := fun x ↦ h (IrreducibleClass.ofState π x)
    let S : V → K := fun x ↦ rcRatPow 𝒩 (hx x)
    have hS_pos : ∀ x, 0 < S x := fun x ↦ rcRatPow_pos h𝒩_pos (hx x)
    have hS_comm : ∀ {x y}, Communicates π x y → S x = S y := fun hxy ↦
      congrArg (fun C ↦ rcRatPow 𝒩 (h C)) (IrreducibleClass.ofState_eq_ofState_iff.mpr hxy)
    have hS_lt : ∀ {x y}, Reaches π x y → ¬ Reaches π y x → AsympLt (S x) (S y) :=
      fun hxy hyx ↦ asympLt_rcRatPow_of_lt h𝒩_pos h𝒩_large
        (hh (lt_of_le_not_ge (IrreducibleClass.ofState_le_ofState_iff.mpr hxy)
          (IrreducibleClass.ofState_le_ofState_iff.not.mpr hyx)))
    classical
    let B : V → V → K := fun u v ↦
      if e.symm u + 1 = e.symm v ∨ e.symm v + 1 = e.symm u then rcRatPow 𝒩 (min (hx u) (hx v) - 1)
      else 0
    have hB_wg : IsWeightedGraph B := isWeightedGraph_iff.mpr
      ⟨fun u v ↦ by dsimp [B]; split_ifs <;> [exact (rcRatPow_pos h𝒩_pos _).le; exact le_rfl],
       fun u v ↦ by
        dsimp [B]; by_cases hadj : e.symm u + 1 = e.symm v ∨ e.symm v + 1 = e.symm u
        · rw [ite_eq_left hadj, ite_eq_left hadj.symm, min_comm]
        · rw [ite_eq_right hadj, ite_eq_right (mt Or.symm hadj)],
       fun u ↦ by dsimp [B]; exact ite_eq_right (by omega)⟩
    have hB_step : ∀ k : ℕ, GraphAdj B (e k) (e (k + 1)) := fun k ↦ by
      rw [graphAdj_iff]; dsimp [B]; rw [ite_eq_left (.inl (by simp))]; exact rcRatPow_pos h𝒩_pos _
    have hB_chain : ∀ m d : ℕ, ∃ (n : ℕ) (γ : Fin (n + 1) → V),
        γ 0 = e m ∧ γ (Fin.last n) = e (m + d) ∧ IsGraphPath B Set.univ γ := fun m d ↦
      ⟨d, fun i ↦ e (m + i.1), by simp, by simp [Fin.last], isGraphPath_iff.mpr
        ⟨fun _ ↦ trivial, fun i ↦ by dsimp; rw [← Nat.add_assoc]; exact hB_step (m + i.1)⟩⟩
    have hB_conn : IsConnectedGraph B := isConnectedGraph_iff.mpr fun u v ↦ by
      rcases le_total (e.symm u) (e.symm v) with hle | hle
      · obtain ⟨n, γ, h0, hlast, hp⟩ := hB_chain (e.symm u) (e.symm v - e.symm u)
        rw [e.apply_symm_apply] at h0; rw [Nat.add_sub_of_le hle, e.apply_symm_apply] at hlast
        exact ⟨n, γ, h0, hlast, hp⟩
      · obtain ⟨n, γ, h0, hlast, hp⟩ := hB_chain (e.symm v) (e.symm u - e.symm v)
        rw [e.apply_symm_apply] at h0; rw [Nat.add_sub_of_le hle, e.apply_symm_apply] at hlast
        exact ⟨n, fun i ↦ γ i.rev, by simp [Fin.rev_zero, hlast],
          by simp [Fin.rev_last, h0], hp.reverse hB_wg⟩
    have hB_lf : IsLocallyFiniteGraph B := isLocallyFiniteGraph_iff.mpr fun u ↦ by
      refine (({e (e.symm u + 1), e (e.symm u - 1)} : Set V).toFinite).subset fun v hv ↦ ?_
      rw [Set.mem_ofPred_eq, graphAdj_iff] at hv; dsimp [B] at hv
      split_ifs at hv with hadj
      · rcases hadj with h1 | h2
        · exact Set.mem_insert_iff.mpr (.inl (by rw [h1, e.apply_symm_apply]))
        · exact Set.mem_insert_iff.mpr (.inr (Set.mem_singleton_iff.mpr
            (by rw [show e.symm u - 1 = e.symm v by omega, e.apply_symm_apply])))
      · exact (lt_irrefl 0 hv).elim
    have hB_small : ∀ x y, AsympLt (B x y) (S x) := fun x y ↦ by
      dsimp [B]; split_ifs
      · exact asympLt_rcRatPow_of_lt h𝒩_pos h𝒩_large (by linarith [min_le_left (hx x) (hx y)])
      · refine asympLt_iff.mpr fun q hq ↦ ?_
        have hqK_pos : (0 : K) < (q : K) := by exact_mod_cast hq
        rw [abs_zero, abs_of_pos (hS_pos x)]; exact mul_pos hqK_pos (hS_pos x)
    exact exists_orderedFieldGraph_eq_realTransMat_of_scale_backbone ι hπ hlf_out hfin_in
      hrev hloop hS_pos hS_comm hS_lt hB_wg hB_conn hB_lf hB_small

/-- Characterization of out-locally-finite transition matrices on an at most countable state space
`V` arising from connected locally finite weighted graphs over real closed non-Archimedean ordered
fields. -/
theorem exists_realClosed_nonarchimedean_graph_eq_realTransMat_countable_iff
    {V : Type*} [Countable V] {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) (hlf_out : IsLocallyFiniteTransMatrix π) :
    (∃ (K : Type*) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K)
      (_ : IsRealClosed K),
      ¬ Archimedean K ∧ ∃ (b : V → V → K) (U : Set V),
        IsOrderedFieldGraph b ∧ realTransMat b U = π) ↔
      (∀ y : V, {x : V | π x y ≠ 0}.Finite) ∧
        (∃ β : V → ℝ, IsClassReversible π β) ∧
        ∀ x, ¬ IsAbsorbingState π x → π x x = 0 := by
  constructor
  · rintro ⟨K, _, _, _, _, _, b, U, hg, rfl⟩
    obtain ⟨hloop, β, hrev, -⟩ := exists_isClassReversible_of_eq_realTransMat
      hg.isWeighted hg.isLocallyFinite rfl
    exact ⟨finite_inNeighborhood_realTransMat hg.isWeighted hg.isLocallyFinite U, ⟨β, hrev⟩, hloop⟩
  · rintro ⟨hfin_in, ⟨β, hrev⟩, hloop⟩
    obtain ⟨K, _, _, _, _, hK, ⟨ι⟩⟩ := exists_uliftHyperreal
    obtain ⟨b, hg, heq⟩ := exists_orderedFieldGraph_eq_realTransMat_of_countable
      hK ι hπ hlf_out hfin_in hrev hloop
    exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
      hK, b, {x | ¬ IsAbsorbingState π x}, hg, heq⟩

/-- Characterization of out-locally-finite transition matrices on an at most countable state space
`V` arising from locally finite weighted graphs (without assuming graph connectivity) over real
closed non-Archimedean ordered fields. -/
theorem exists_realClosed_nonarchimedean_weightedGraph_eq_realTransMat_countable_iff
    {V : Type*} [Countable V] {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) (hlf_out : IsLocallyFiniteTransMatrix π) :
    (∃ (K : Type*) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K)
      (_ : IsRealClosed K),
      ¬ Archimedean K ∧ ∃ (b : V → V → K) (U : Set V),
        IsWeightedGraph b ∧ IsLocallyFiniteGraph b ∧ realTransMat b U = π) ↔
      (∀ y : V, {x : V | π x y ≠ 0}.Finite) ∧
        (∃ β : V → ℝ, IsClassReversible π β) ∧
        ∀ x, ¬ IsAbsorbingState π x → π x x = 0 := by
  constructor
  · rintro ⟨K, _, _, _, _, _, b, U, hb, hlf, rfl⟩
    obtain ⟨hloop, β, hrev, -⟩ := exists_isClassReversible_of_eq_realTransMat hb hlf rfl
    exact ⟨finite_inNeighborhood_realTransMat hb hlf U, ⟨β, hrev⟩, hloop⟩
  · rintro ⟨hfin_in, ⟨β, hrev⟩, hloop⟩
    obtain ⟨K, _, _, _, _, hK, ⟨ι⟩⟩ := exists_uliftHyperreal
    obtain ⟨b, hg, heq⟩ := exists_orderedFieldGraph_eq_realTransMat_of_countable
      hK ι hπ hlf_out hfin_in hrev hloop
    exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
      hK, b, {x | ¬ IsAbsorbingState π x}, hg.isWeighted, hg.isLocallyFinite, heq⟩

end RealizationConstruction

end Papers.arxiv_2406_17344

end
