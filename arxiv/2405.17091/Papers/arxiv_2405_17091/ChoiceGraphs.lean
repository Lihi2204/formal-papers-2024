module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Rarovskii, "Non-invertible
   quasihomogeneous singularities and their Landau-Ginzburg orbifolds", arXiv:2405.17091,
   https://arxiv.org/abs/2405.17091v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Function.Iterate

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Functional Digraphs and Choice-Graph Theory

Combinatorial theory of choice maps $\kappa : \iota \to \iota$ and their functional digraphs
$\Gamma_\kappa$ (drawn without self-loops when $\kappa(j) = j$) under standard Lean axioms,
formalizing Section 3.2 of `arXiv:2405.17091` (updated 2025-07-18).

## Main declarations and source correspondence

- Graph types and three-variable classification: `SameGraphType`,
  `agvMap1`--`agvMap7`, `agvCanonicalMaps`, `agv_classification_fin3`,
  `agv_pairwise_not_sameGraphType`, `existsUnique_agvCanonicalMap`.
- Loop-with-branches decomposition and converse correspondence: `SameComponent`,
  `IsPeriodic`, `cycleLen`, `IsLoopWithBranches`, `choiceGraphEdge`, `distToCycle`, `cycleRoot`,
  `iterate_ne_of_lt_le_distToCycle`, `component_loop_with_branches_decomposition`,
  `existsUnique_choiceMap_of_outDegree_one`, `existsUnique_choiceMap_of_irrefl_outDegree_le_one`.
- Periodic vertices, leaves, incoming arrows, and point gluing: `periodicSet`, `leaves`,
  `incomingArrows`, `HasAtMostOneIncomingArrow`,
  `hasAtMostOneIncomingArrow_iff_card_incomingArrows_le_one`, `gluePoint`, `gluePoints`,
  `leaves_gluePoint`, `leaves_gluePoints`, `example576_gluing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_17091

/-! ### Section 1: Graph Types, Components, Periodicity, and Out-Degree Correspondence -/

section FunctionalDigraphGeneral

variable {ι : Type*}

/-- Two choice maps $\kappa_1, \kappa_2 : \iota \to \iota$ have the same graph type if they are
conjugate under $\sigma \in \mathrm{Perm}(\iota)$: $\kappa_2(\sigma(i)) = \sigma(\kappa_1(i))$. -/
def SameGraphType (κ₁ κ₂ : ι → ι) : Prop :=
  ∃ σ : Equiv.Perm ι, ∀ i : ι, κ₂ (σ i) = σ (κ₁ i)
@[grind =] theorem sameGraphType_iff (κ₁ κ₂ : ι → ι) :
    SameGraphType κ₁ κ₂ ↔ ∃ σ : Equiv.Perm ι, ∀ i : ι, κ₂ (σ i) = σ (κ₁ i) := by rfl

@[refl] theorem sameGraphType_refl (κ : ι → ι) : SameGraphType κ κ := ⟨1, fun _ ↦ rfl⟩
@[symm] theorem SameGraphType.symm {κ₁ κ₂ : ι → ι} (h : SameGraphType κ₁ κ₂) :
    SameGraphType κ₂ κ₁ :=
  let ⟨σ, hσ⟩ := h; ⟨σ.symm, fun i ↦ by simpa using (congrArg σ.symm (hσ (σ.symm i))).symm⟩
@[trans] theorem SameGraphType.trans {κ₁ κ₂ κ₃ : ι → ι} (h₁₂ : SameGraphType κ₁ κ₂)
    (h₂₃ : SameGraphType κ₂ κ₃) : SameGraphType κ₁ κ₃ :=
  let ⟨σ₁, hσ₁⟩ := h₁₂; let ⟨σ₂, hσ₂⟩ := h₂₃
  ⟨σ₁.trans σ₂, fun i ↦ by simp [Equiv.trans_apply, hσ₂, hσ₁]⟩

/-- `SameGraphType` is an equivalence relation on $\iota \to \iota$. -/
theorem equivalence_sameGraphType : Equivalence (@SameGraphType ι) :=
  ⟨sameGraphType_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Decidability of `SameGraphType` on a finite index type with decidable equality. -/
instance instDecidableRelSameGraphType [Fintype ι] [DecidableEq ι] :
    DecidableRel (@SameGraphType ι) :=
  fun κ₁ κ₂ ↦ decidable_of_iff (∃ σ : Equiv.Perm ι, ∀ i : ι, κ₂ (σ i) = σ (κ₁ i))
    (sameGraphType_iff κ₁ κ₂).symm

/-- Undirected connected-component relation of $\Gamma_\kappa$: forward $\kappa$-iterates meet. -/
def SameComponent (κ : ι → ι) (i j : ι) : Prop :=
  ∃ m n : ℕ, κ^[m] i = κ^[n] j
@[grind =] theorem sameComponent_iff (κ : ι → ι) (i j : ι) :
    SameComponent κ i j ↔ ∃ m n : ℕ, κ^[m] i = κ^[n] j := by rfl

@[refl] theorem sameComponent_refl (κ : ι → ι) (i : ι) : SameComponent κ i i := ⟨0, 0, rfl⟩
@[symm] theorem SameComponent.symm {κ : ι → ι} {i j : ι} (h : SameComponent κ i j) :
    SameComponent κ j i :=
  let ⟨m, n, hmn⟩ := h; ⟨n, m, hmn.symm⟩
@[trans] theorem SameComponent.trans {κ : ι → ι} {i j k : ι} (hij : SameComponent κ i j)
    (hjk : SameComponent κ j k) : SameComponent κ i k := by
  obtain ⟨m₁, n₁, h₁⟩ := hij; obtain ⟨m₂, n₂, h₂⟩ := hjk
  refine ⟨m₂ + m₁, n₁ + n₂, ?_⟩
  rw [Function.iterate_add_apply, h₁, ← Function.iterate_add_apply, add_comm m₂ n₁,
    Function.iterate_add_apply, h₂, ← Function.iterate_add_apply]

/-- `SameComponent κ` is an equivalence relation on $\iota$. -/
theorem equivalence_sameComponent (κ : ι → ι) : Equivalence (SameComponent κ) :=
  ⟨sameComponent_refl κ, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp] theorem sameComponent_apply_left (κ : ι → ι) (i : ι) : SameComponent κ (κ i) i :=
  ⟨0, 1, rfl⟩
@[simp] theorem sameComponent_iterate_left (κ : ι → ι) (m : ℕ) (i : ι) :
    SameComponent κ (κ^[m] i) i := ⟨0, m, rfl⟩

/-- A vertex $i \in \iota$ is periodic under $\kappa$ if $\kappa^{[k]}(i) = i$ for some
$k > 0$. -/
def IsPeriodic (κ : ι → ι) (i : ι) : Prop :=
  ∃ k : ℕ, 0 < k ∧ κ^[k] i = i
@[grind =] theorem isPeriodic_iff (κ : ι → ι) (i : ι) :
    IsPeriodic κ i ↔ ∃ k : ℕ, 0 < k ∧ κ^[k] i = i := by rfl

/-- Every fixed point of $\kappa$ is periodic (with period $1$). -/
theorem isPeriodic_of_fixed {κ : ι → ι} {i : ι} (hi : κ i = i) : IsPeriodic κ i :=
  ⟨1, Nat.one_pos, hi⟩

/-- Periodicity is preserved under applying $\kappa$. -/
theorem IsPeriodic.apply {κ : ι → ι} {i : ι} (hi : IsPeriodic κ i) : IsPeriodic κ (κ i) :=
  let ⟨k, hk0, hk⟩ := hi
  ⟨k, hk0, by rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hk]⟩

/-- Periodicity is preserved under any iterate $\kappa^{[m]}$. -/
theorem IsPeriodic.iterate {κ : ι → ι} {i : ι} (hi : IsPeriodic κ i) :
    ∀ m : ℕ, IsPeriodic κ (κ^[m] i)
  | 0 => hi
  | m + 1 => by rw [Function.iterate_succ_apply']; exact (hi.iterate m).apply

private lemma iterate_mul_eq_self {κ : ι → ι} {i : ι} {k : ℕ} (hk : κ^[k] i = i) :
    ∀ r : ℕ, κ^[k * r] i = i
  | 0 => rfl
  | r + 1 => by rw [Nat.mul_succ, Function.iterate_add_apply, hk, iterate_mul_eq_self hk r]

/-- The map $\kappa$ is injective on periodic vertices. -/
theorem IsPeriodic.injective_on {κ : ι → ι} {i j : ι} (hi : IsPeriodic κ i) (hj : IsPeriodic κ j)
    (heq : κ i = κ j) : i = j := by
  obtain ⟨k₁, hk₁0, hk₁⟩ := hi; obtain ⟨k₂, hk₂0, hk₂⟩ := hj
  have hiM : κ^[k₁ * k₂] i = i := iterate_mul_eq_self hk₁ k₂
  have hjM : κ^[k₁ * k₂] j = j := by rw [mul_comm]; exact iterate_mul_eq_self hk₂ k₁
  have hsub : k₁ * k₂ = (k₁ * k₂ - 1) + 1 := (Nat.sub_add_cancel (Nat.mul_pos hk₁0 hk₂0)).symm
  rw [← hiM, ← hjM, hsub, Function.iterate_succ_apply, heq, ← Function.iterate_succ_apply]

/-- Any iterate $\kappa^{[m]}$ is injective on periodic vertices. -/
theorem IsPeriodic.iterate_injective_on {κ : ι → ι} {i j : ι} (hi : IsPeriodic κ i)
    (hj : IsPeriodic κ j) : ∀ m : ℕ, κ^[m] i = κ^[m] j → i = j
  | 0, h => h
  | m + 1, h => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact hi.injective_on hj (hi.apply.iterate_injective_on hj.apply m h)

/-- A vertex $i$ lies in the same component as a periodic vertex $j$ iff $j$ is reachable from $i$
by a directed forward path $\kappa^{[r]}(i) = j$. -/
theorem sameComponent_iff_exists_iterate_of_isPeriodic {κ : ι → ι} {i j : ι}
    (hj : IsPeriodic κ j) : SameComponent κ i j ↔ ∃ r : ℕ, κ^[r] i = j := by
  refine ⟨fun ⟨m, n, hmn⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨r, 0, hr⟩⟩
  obtain ⟨k, hk0, hk⟩ := hj
  refine ⟨(k * n - n) + m, ?_⟩
  rw [Function.iterate_add_apply, hmn, ← Function.iterate_add_apply,
    Nat.sub_add_cancel (Nat.le_mul_of_pos_left n hk0)]
  exact iterate_mul_eq_self hk n

/-- Any vertex in the same component as a periodic vertex $j$ reaches $j$ by a forward iterate. -/
theorem exists_iterate_eq_of_sameComponent_isPeriodic {κ : ι → ι} {i j : ι}
    (hsc : SameComponent κ i j) (hj : IsPeriodic κ j) : ∃ r : ℕ, κ^[r] i = j :=
  (sameComponent_iff_exists_iterate_of_isPeriodic hj).mp hsc

/-- Minimal positive period of a periodic vertex $i$ under $\kappa$ (and $0$ if non-periodic). -/
noncomputable def cycleLen (κ : ι → ι) (i : ι) : ℕ := by
  classical exact if h : IsPeriodic κ i then Nat.find h else 0
theorem cycleLen_eq_zero_of_not_isPeriodic {κ : ι → ι} {i : ι} (hi : ¬ IsPeriodic κ i) :
    cycleLen κ i = 0 := by classical simp [cycleLen, hi]
theorem IsPeriodic.cycleLen_pos {κ : ι → ι} {i : ι} (hi : IsPeriodic κ i) :
    0 < cycleLen κ i := by classical simpa [cycleLen, hi] using (Nat.find_spec hi).1
theorem IsPeriodic.iterate_cycleLen {κ : ι → ι} {i : ι} (hi : IsPeriodic κ i) :
    κ^[cycleLen κ i] i = i := by classical simpa [cycleLen, hi] using (Nat.find_spec hi).2
theorem IsPeriodic.cycleLen_le {κ : ι → ι} {i : ι} (hi : IsPeriodic κ i) {k : ℕ} (hk0 : 0 < k)
    (hk : κ^[k] i = i) : cycleLen κ i ≤ k := by
  classical simpa [cycleLen, hi] using Nat.find_min' hi ⟨hk0, hk⟩

/-- For periodic $i$, reducing an iterate count modulo `cycleLen κ i` preserves the vertex. -/
theorem IsPeriodic.iterate_mod_cycleLen {κ : ι → ι} {i : ι} (hi : IsPeriodic κ i) (m : ℕ) :
    κ^[m % cycleLen κ i] i = κ^[m] i := by
  calc κ^[m % cycleLen κ i] i
      = κ^[m % cycleLen κ i] (κ^[cycleLen κ i * (m / cycleLen κ i)] i) := by
          rw [iterate_mul_eq_self hi.iterate_cycleLen]
    _ = κ^[m] i := by rw [← Function.iterate_add_apply, add_comm, Nat.div_add_mod]

/-- For periodic $i$, $\kappa^{[m]}(i) = i$ iff `cycleLen κ i` divides $m$. -/
theorem IsPeriodic.cycleLen_dvd_iff {κ : ι → ι} {i : ι} (hi : IsPeriodic κ i) (m : ℕ) :
    cycleLen κ i ∣ m ↔ κ^[m] i = i := by
  refine ⟨fun ⟨q, hq⟩ ↦ by rw [hq]; exact iterate_mul_eq_self hi.iterate_cycleLen q, fun hm ↦ ?_⟩
  have hmod : κ^[m % cycleLen κ i] i = i := (hi.iterate_mod_cycleLen m).trans hm
  by_cases h0 : m % cycleLen κ i = 0
  · exact Nat.dvd_of_mod_eq_zero h0
  · exact absurd (hi.cycleLen_le (Nat.pos_of_ne_zero h0) hmod)
      (not_le_of_gt (Nat.mod_lt m hi.cycleLen_pos))

/-- Every vertex on a periodic cycle shares the same minimal cycle length. -/
@[simp] theorem IsPeriodic.cycleLen_apply {κ : ι → ι} {i : ι} (hi : IsPeriodic κ i) :
    cycleLen κ (κ i) = cycleLen κ i := by
  refine le_antisymm (hi.apply.cycleLen_le hi.cycleLen_pos
    (by rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hi.iterate_cycleLen])) ?_
  refine hi.cycleLen_le hi.apply.cycleLen_pos
    ((hi.iterate (cycleLen κ (κ i))).injective_on hi ?_)
  rw [← Function.iterate_succ_apply' κ, Function.iterate_succ_apply κ, hi.apply.iterate_cycleLen]

@[simp] theorem IsPeriodic.cycleLen_iterate {κ : ι → ι} {i : ι} (hi : IsPeriodic κ i) :
    ∀ m : ℕ, cycleLen κ (κ^[m] i) = cycleLen κ i
  | 0 => rfl
  | m + 1 => by
      rw [Function.iterate_succ_apply', (hi.iterate m).cycleLen_apply, hi.cycleLen_iterate]

/-- Uniqueness of the periodic orbit per component: any two periodic vertices in the same
component satisfy $\kappa^{[r]}(i) = j$ for some $r < \mathrm{cycleLen}(i)$. -/
theorem exists_iterate_lt_cycleLen_of_sameComponent_isPeriodic {κ : ι → ι} {i j : ι}
    (hsc : SameComponent κ i j) (hi : IsPeriodic κ i) (hj : IsPeriodic κ j) :
    ∃ r < cycleLen κ i, κ^[r] i = j := by
  obtain ⟨R, hR⟩ := exists_iterate_eq_of_sameComponent_isPeriodic hsc hj
  exact ⟨R % cycleLen κ i, Nat.mod_lt R hi.cycleLen_pos, by rw [hi.iterate_mod_cycleLen, hR]⟩

/-- Vertices along a minimal cycle $\kappa^{[r]}(i)$ ($r < \mathrm{cycleLen}(i)$) are distinct. -/
theorem IsPeriodic.iterate_ne_of_lt_cycleLen {κ : ι → ι} {i : ι} (hi : IsPeriodic κ i)
    {r₁ r₂ : ℕ} (hlt : r₁ < r₂) (hbound : r₂ < cycleLen κ i) :
    κ^[r₁] i ≠ κ^[r₂] i := fun heq ↦ by
  rw [(Nat.add_sub_cancel' hlt.le).symm, Function.iterate_add_apply] at heq
  have hle := hi.cycleLen_le (Nat.sub_pos_of_lt hlt)
    (hi.iterate_injective_on (hi.iterate (r₂ - r₁)) r₁ heq).symm
  omega

/-- A vertex has `cycleLen κ i = 1` iff it is a fixed point of $\kappa$. -/
theorem cycleLen_eq_one_iff (κ : ι → ι) (i : ι) : cycleLen κ i = 1 ↔ κ i = i := by
  refine ⟨fun h1 ↦ ?_, fun hfix ↦ ?_⟩
  · have hi : IsPeriodic κ i := by
      by_contra hni; rw [cycleLen_eq_zero_of_not_isPeriodic hni] at h1; omega
    simpa [h1] using hi.iterate_cycleLen
  · have hi := isPeriodic_of_fixed hfix
    exact le_antisymm (hi.cycleLen_le Nat.one_pos hfix) hi.cycleLen_pos

/-- Every periodic vertex is either a fixed point (period $1$) or on a cycle of length $\ge 2$. -/
theorem IsPeriodic.fixed_or_two_le_cycleLen {κ : ι → ι} {i : ι} (hi : IsPeriodic κ i) :
    κ i = i ∨ 2 ≤ cycleLen κ i := by
  have hpos := hi.cycleLen_pos
  by_cases h1 : cycleLen κ i = 1
  · exact Or.inl ((cycleLen_eq_one_iff κ i).mp h1)
  · exact Or.inr (by omega)

/-- A functional digraph $\Gamma_\kappa$ is a loop-with-branches graph if it has one component. -/
def IsLoopWithBranches (κ : ι → ι) : Prop := ∀ i j : ι, SameComponent κ i j
@[grind =] theorem isLoopWithBranches_iff (κ : ι → ι) :
    IsLoopWithBranches κ ↔ ∀ i j : ι, SameComponent κ i j := by rfl

/-- Drawn loopless edge relation of $\Gamma_\kappa$: directed edge $i \to j$ iff $i \ne j$ and
$\kappa(i) = j$ (omitting self-loops $\kappa(i) = i$). -/
def choiceGraphEdge (κ : ι → ι) (i j : ι) : Prop := i ≠ j ∧ κ i = j
@[simp, grind =] theorem choiceGraphEdge_iff (κ : ι → ι) (i j : ι) :
    choiceGraphEdge κ i j ↔ i ≠ j ∧ κ i = j := by rfl

/-- Converse functional-digraph correspondence: any directed edge relation `E` in which every
vertex has a unique out-neighbor arises from a unique choice map `κ : ι → ι`. -/
theorem existsUnique_choiceMap_of_outDegree_one (E : ι → ι → Prop)
    (hE : ∀ i : ι, ∃! j : ι, E i j) : ∃! κ : ι → ι, ∀ i j : ι, κ i = j ↔ E i j := by
  let κ : ι → ι := fun i ↦ (hE i).choose
  have hκ : ∀ i j : ι, κ i = j ↔ E i j := fun i j ↦
    ⟨fun h ↦ h ▸ (hE i).choose_spec.1, fun hj ↦ ((hE i).choose_spec.2 j hj).symm⟩
  exact ⟨κ, hκ, fun κ' hκ' ↦ funext fun i ↦ (hκ' i (κ i)).mpr ((hκ i (κ i)).mp rfl)⟩

/-- Converse correspondence for loopless directed graphs (omitting self-loops at tree roots): any
irreflexive directed edge relation `E` in which every vertex has out-degree at most $1$ is the
drawn edge relation `choiceGraphEdge κ` of a unique choice map `κ : ι → ι`. -/
theorem existsUnique_choiceMap_of_irrefl_outDegree_le_one (E : ι → ι → Prop)
    (hirr : ∀ i : ι, ¬ E i i) (hdeg : ∀ i j₁ j₂ : ι, E i j₁ → E i j₂ → j₁ = j₂) :
    ∃! κ : ι → ι, ∀ i j : ι, choiceGraphEdge κ i j ↔ E i j := by
  classical
  let κ : ι → ι := fun i ↦ if h : ∃ k : ι, E i k then h.choose else i
  have hκ : ∀ i j : ι, choiceGraphEdge κ i j ↔ E i j := fun i j ↦ by
    rw [choiceGraphEdge_iff]
    by_cases h : ∃ k : ι, E i k
    · rw [show κ i = h.choose by simp [κ, h]]
      exact ⟨fun ⟨_, heq⟩ ↦ heq ▸ h.choose_spec,
        fun hij ↦ ⟨fun heq ↦ hirr i (heq ▸ hij), hdeg i h.choose j h.choose_spec hij⟩⟩
    · rw [show κ i = i by simp [κ, h]]
      exact ⟨fun ⟨hne, heq⟩ ↦ absurd heq hne, fun hij ↦ absurd ⟨j, hij⟩ h⟩
  refine ⟨κ, hκ, fun κ' hκ' ↦ funext fun i ↦ ?_⟩
  by_cases h : ∃ k : ι, E i k
  · obtain ⟨k, hk⟩ := h; exact ((hκ' i k).mpr hk).2.trans ((hκ i k).mpr hk).2.symm
  · rw [show κ i = i by simp [κ, h]]
    by_contra hne; exact h ⟨κ' i, (hκ' i (κ' i)).mp ⟨Ne.symm hne, rfl⟩⟩

end FunctionalDigraphGeneral

/-! ### Section 2: Finite Functional Digraphs and Loop-with-Branches Decomposition -/

section FunctionalDigraphFinite

variable {ι : Type*} [Finite ι]

/-- On any finite vertex set, every vertex eventually reaches a periodic vertex under $\kappa$. -/
theorem exists_iterate_isPeriodic (κ : ι → ι) (i : ι) : ∃ m : ℕ, IsPeriodic κ (κ^[m] i) := by
  obtain ⟨m₁, m₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ ↦ κ^[m] i)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨m₁, m₂ - m₁, Nat.sub_pos_of_lt hlt, by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq.symm]⟩
  · exact ⟨m₂, m₁ - m₂, Nat.sub_pos_of_lt hgt, by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le, heq]⟩

/-- Minimal directed distance from $i$ to the periodic locus of $\kappa$ (branch-tree depth). -/
noncomputable def distToCycle (κ : ι → ι) (i : ι) : ℕ := by
  classical exact Nat.find (exists_iterate_isPeriodic κ i)

/-- The iterate $\kappa^{[\mathrm{distToCycle}(i)]}(i)$ is periodic. -/
theorem isPeriodic_iterate_distToCycle (κ : ι → ι) (i : ι) :
    IsPeriodic κ (κ^[distToCycle κ i] i) := by
  classical exact Nat.find_spec (exists_iterate_isPeriodic κ i)

/-- An iterate $\kappa^{[m]}(i)$ is periodic iff $\mathrm{distToCycle}(i) \le m$. -/
theorem isPeriodic_iterate_iff_distToCycle_le (κ : ι → ι) (i : ι) (m : ℕ) :
    IsPeriodic κ (κ^[m] i) ↔ distToCycle κ i ≤ m := by
  classical
  refine ⟨fun hm ↦ Nat.find_min' (exists_iterate_isPeriodic κ i) hm, fun hle ↦ ?_⟩
  rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply]
  exact (isPeriodic_iterate_distToCycle κ i).iterate (m - distToCycle κ i)

@[simp, grind =] theorem distToCycle_eq_zero_iff (κ : ι → ι) (i : ι) :
    distToCycle κ i = 0 ↔ IsPeriodic κ i := by
  simpa using (isPeriodic_iterate_iff_distToCycle_le κ i 0).symm

/-- Along every edge out of a non-periodic vertex $i$, the distance to the cycle drops by $1$. -/
theorem distToCycle_apply_add_one {κ : ι → ι} {i : ι} (hi : ¬ IsPeriodic κ i) :
    distToCycle κ (κ i) + 1 = distToCycle κ i := by
  have hd0 : 0 < distToCycle κ i :=
    Nat.pos_of_ne_zero fun h0 ↦ hi ((distToCycle_eq_zero_iff κ i).mp h0)
  have hle1 : distToCycle κ (κ i) ≤ distToCycle κ i - 1 := by
    rw [← isPeriodic_iterate_iff_distToCycle_le]
    have hsub : κ^[distToCycle κ i - 1] (κ i) = κ^[distToCycle κ i] i := by
      conv_rhs => rw [← Nat.sub_add_cancel hd0, Function.iterate_add_apply, Function.iterate_one]
    rw [hsub]; exact isPeriodic_iterate_distToCycle κ i
  have hle2 : distToCycle κ i ≤ distToCycle κ (κ i) + 1 := by
    rw [← isPeriodic_iterate_iff_distToCycle_le, Function.iterate_add_apply, Function.iterate_one]
    exact isPeriodic_iterate_distToCycle κ (κ i)
  omega

/-- The unique periodic root on the cycle where the forward path from $i$ enters the cycle. -/
noncomputable def cycleRoot (κ : ι → ι) (i : ι) : ι := κ^[distToCycle κ i] i
theorem cycleRoot_def (κ : ι → ι) (i : ι) : cycleRoot κ i = κ^[distToCycle κ i] i := by rfl
theorem isPeriodic_cycleRoot (κ : ι → ι) (i : ι) : IsPeriodic κ (cycleRoot κ i) :=
  isPeriodic_iterate_distToCycle κ i
@[simp] theorem sameComponent_cycleRoot (κ : ι → ι) (i : ι) :
    SameComponent κ (cycleRoot κ i) i := sameComponent_iterate_left κ (distToCycle κ i) i
@[simp] theorem cycleRoot_eq_self_of_isPeriodic {κ : ι → ι} {i : ι} (hi : IsPeriodic κ i) :
    cycleRoot κ i = i := by
  rw [cycleRoot_def, (distToCycle_eq_zero_iff κ i).mpr hi, Function.iterate_zero_apply]

/-- Non-periodic vertices in the same directed branch share the same root on the cycle. -/
theorem cycleRoot_apply_of_not_isPeriodic {κ : ι → ι} {i : ι} (hi : ¬ IsPeriodic κ i) :
    cycleRoot κ (κ i) = cycleRoot κ i := by
  rw [cycleRoot_def, cycleRoot_def, ← distToCycle_apply_add_one hi, Function.iterate_add_apply,
    Function.iterate_one]

/-- Globally oriented tree property of the branches: the path from $i$ to `cycleRoot κ i` visits
pairwise distinct vertices. -/
theorem iterate_ne_of_lt_le_distToCycle {κ : ι → ι} {i : ι} {m₁ m₂ : ℕ} (hlt : m₁ < m₂)
    (hle : m₂ ≤ distToCycle κ i) : κ^[m₁] i ≠ κ^[m₂] i := fun heq ↦ by
  have hper : IsPeriodic κ (κ^[m₁] i) := ⟨m₂ - m₁, Nat.sub_pos_of_lt hlt, by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq.symm]⟩
  have := (isPeriodic_iterate_iff_distToCycle_le κ i m₁).mp hper
  omega

/-- Component-wise loop-with-branches decomposition of a finite functional digraph: every
connected component `SameComponent κ · i` contains a unique periodic orbit (either a fixed point
of length $1$, yielding a globally oriented rooted tree, or a directed cycle of length $\ge 2$),
and every non-periodic vertex strictly decreases `distToCycle` along $\kappa$ to its `cycleRoot`
along an acyclic rooted branch path. -/
theorem component_loop_with_branches_decomposition (κ : ι → ι) (i : ι) :
    IsPeriodic κ (cycleRoot κ i) ∧
      SameComponent κ (cycleRoot κ i) i ∧
      (κ (cycleRoot κ i) = cycleRoot κ i ∨ 2 ≤ cycleLen κ (cycleRoot κ i)) ∧
      (∀ j : ι, SameComponent κ j i → IsPeriodic κ j →
        (∃ r < cycleLen κ (cycleRoot κ i), κ^[r] (cycleRoot κ i) = j) ∧
          cycleLen κ j = cycleLen κ (cycleRoot κ i)) ∧
      (∀ j : ι, SameComponent κ j i →
        IsPeriodic κ (cycleRoot κ j) ∧
          SameComponent κ (cycleRoot κ j) (cycleRoot κ i) ∧
          (¬ IsPeriodic κ j →
            distToCycle κ (κ j) + 1 = distToCycle κ j ∧
              cycleRoot κ (κ j) = cycleRoot κ j) ∧
          (∀ m₁ m₂ : ℕ, m₁ < m₂ → m₂ ≤ distToCycle κ j → κ^[m₁] j ≠ κ^[m₂] j)) := by
  have hc := isPeriodic_cycleRoot κ i; have hci := sameComponent_cycleRoot κ i
  refine ⟨hc, hci, hc.fixed_or_two_le_cycleLen, fun j hji hj ↦ ?_, fun j hji ↦ ?_⟩
  · obtain ⟨r, hr, heq⟩ :=
      exists_iterate_lt_cycleLen_of_sameComponent_isPeriodic (hci.trans hji.symm) hc hj
    exact ⟨⟨r, hr, heq⟩, by rw [← heq, hc.cycleLen_iterate]⟩
  · exact ⟨isPeriodic_cycleRoot κ j, (sameComponent_cycleRoot κ j).trans (hji.trans hci.symm),
      fun hnj ↦ ⟨distToCycle_apply_add_one hnj, cycleRoot_apply_of_not_isPeriodic hnj⟩,
      fun _ _ hlt hle ↦ iterate_ne_of_lt_le_distToCycle hlt hle⟩

/-- On a finite vertex set, $\Gamma_\kappa$ is a loop-with-branches graph iff all periodic
vertices form a single cyclic orbit. -/
theorem isLoopWithBranches_iff_periodic_same_orbit (κ : ι → ι) :
    IsLoopWithBranches κ ↔ ∀ i j : ι, IsPeriodic κ i → IsPeriodic κ j → ∃ r : ℕ, κ^[r] i = j := by
  refine ⟨fun h i j _ hj ↦ exists_iterate_eq_of_sameComponent_isPeriodic (h i j) hj,
    fun horb i j ↦ ?_⟩
  obtain ⟨r, hr⟩ := horb (cycleRoot κ i) (cycleRoot κ j)
    (isPeriodic_cycleRoot κ i) (isPeriodic_cycleRoot κ j)
  exact ⟨r + distToCycle κ i, distToCycle κ j, by rw [Function.iterate_add_apply]; exact hr⟩

end FunctionalDigraphFinite

/-! ### Section 3: Periodic Vertices, Leaves, Incoming Arrows, and Point Gluing -/

section PeriodicFinsetAndGluing

/-- The finset of periodic vertices of $\kappa : \iota \to \iota$. -/
noncomputable def periodicSet {ι : Type*} [Fintype ι] (κ : ι → ι) : Finset ι := by
  classical exact Finset.univ.filter (IsPeriodic κ)
@[simp, grind =] theorem mem_periodicSet_iff {ι : Type*} [Fintype ι] (κ : ι → ι) (i : ι) :
    i ∈ periodicSet κ ↔ IsPeriodic κ i := by classical simp [periodicSet]

/-- Every nonempty finite functional digraph has a nonempty periodic set. -/
theorem periodicSet_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] (κ : ι → ι) :
    (periodicSet κ).Nonempty := by
  inhabit ι
  exact ⟨cycleRoot κ default, (mem_periodicSet_iff κ _).mpr (isPeriodic_cycleRoot κ default)⟩

/-- Leaves $T_\kappa$ of $\Gamma_\kappa$: vertices with in-degree $0$ under $\kappa$. -/
def leaves {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ι → ι) : Finset ι :=
  Finset.univ.filter fun t ↦ ∀ j : ι, κ j ≠ t
theorem leaves_def {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ι → ι) :
    leaves κ = Finset.univ.filter fun t ↦ ∀ j : ι, κ j ≠ t := by rfl
@[simp, grind =] theorem mem_leaves_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ι → ι)
    (t : ι) : t ∈ leaves κ ↔ ∀ j : ι, κ j ≠ t := by simp [leaves]

/-- No leaf of $\Gamma_\kappa$ is periodic. -/
theorem not_isPeriodic_of_mem_leaves {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → ι} {t : ι}
    (ht : t ∈ leaves κ) : ¬ IsPeriodic κ t := by
  rintro ⟨k, hk0, hk⟩
  rw [show k = 1 + (k - 1) by omega, Function.iterate_add_apply, Function.iterate_one] at hk
  exact (mem_leaves_iff κ t).mp ht (κ^[k - 1] t) hk

/-- Drawn incoming arrows into vertex $m$ in $\Gamma_\kappa$ (excluding self-loops). -/
def incomingArrows {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ι → ι) (m : ι) : Finset ι :=
  Finset.univ.filter fun j ↦ j ≠ m ∧ κ j = m
theorem incomingArrows_def {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ι → ι) (m : ι) :
    incomingArrows κ m = Finset.univ.filter fun j ↦ j ≠ m ∧ κ j = m := by rfl
@[simp, grind =] theorem mem_incomingArrows_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : ι → ι) (m j : ι) : j ∈ incomingArrows κ m ↔ j ≠ m ∧ κ j = m := by
  simp [incomingArrows]
theorem mem_incomingArrows_iff_choiceGraphEdge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : ι → ι) (m j : ι) : j ∈ incomingArrows κ m ↔ choiceGraphEdge κ j m := by simp

/-- Combinatorial condition that every vertex in $\Gamma_\kappa$ has at most one drawn incoming
arrow (excluding omitted self-loops $\kappa(j) = j$). -/
def HasAtMostOneIncomingArrow {ι : Type*} (κ : ι → ι) : Prop :=
  ∀ j₁ j₂ : ι, κ j₁ ≠ j₁ → κ j₂ ≠ j₂ → κ j₁ = κ j₂ → j₁ = j₂
@[grind =] theorem hasAtMostOneIncomingArrow_iff {ι : Type*} (κ : ι → ι) :
    HasAtMostOneIncomingArrow κ ↔
      ∀ j₁ j₂ : ι, κ j₁ ≠ j₁ → κ j₂ ≠ j₂ → κ j₁ = κ j₂ → j₁ = j₂ := by rfl

/-- `HasAtMostOneIncomingArrow κ` holds iff every vertex has at most one drawn incoming arrow. -/
theorem hasAtMostOneIncomingArrow_iff_card_incomingArrows_le_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (κ : ι → ι) :
    HasAtMostOneIncomingArrow κ ↔ ∀ m : ι, (incomingArrows κ m).card ≤ 1 := by
  refine ⟨fun h m ↦ Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_,
    fun h j₁ j₂ hj₁ hj₂ heq ↦ ?_⟩
  · rw [mem_incomingArrows_iff] at hj₁ hj₂
    exact h j₁ j₂ (hj₁.2.symm ▸ hj₁.1.symm) (hj₂.2.symm ▸ hj₂.1.symm) (hj₁.2.trans hj₂.2.symm)
  · exact Finset.card_le_one.mp (h (κ j₁)) j₁
      ((mem_incomingArrows_iff κ (κ j₁) j₁).mpr ⟨hj₁.symm, rfl⟩)
      j₂ ((mem_incomingArrows_iff κ (κ j₁) j₂).mpr ⟨heq ▸ hj₂.symm, heq.symm⟩)

section GluingFin

variable {n k : ℕ}

/-- Single-point gluing $\circ_{\Gamma_\kappa}(n + 1, t)$: adds a new vertex `Fin.last n` with an
arrow to `t.castSucc`. -/
def gluePoint (κ : Fin n → Fin n) (t : Fin n) : Fin (n + 1) → Fin (n + 1) :=
  Fin.lastCases t.castSucc fun j ↦ (κ j).castSucc
theorem gluePoint_def (κ : Fin n → Fin n) (t : Fin n) :
    gluePoint κ t = Fin.lastCases t.castSucc fun j ↦ (κ j).castSucc := by rfl
@[simp, grind =] theorem gluePoint_castSucc (κ : Fin n → Fin n) (t j : Fin n) :
    gluePoint κ t j.castSucc = (κ j).castSucc := Fin.lastCases_castSucc j
@[simp, grind =] theorem gluePoint_last (κ : Fin n → Fin n) (t : Fin n) :
    gluePoint κ t (Fin.last n) = t.castSucc := Fin.lastCases_last

@[simp] theorem iterate_gluePoint_castSucc (κ : Fin n → Fin n) (t : Fin n) :
    ∀ (m : ℕ) (j : Fin n), (gluePoint κ t)^[m] j.castSucc = (κ^[m] j).castSucc
  | 0, _ => rfl
  | m + 1, j => by
    rw [Function.iterate_succ_apply, gluePoint_castSucc, iterate_gluePoint_castSucc κ t m (κ j),
      Function.iterate_succ_apply]

/-- Multi-point gluing $\circ_{\Gamma_\kappa}((n + 1, \dots, n + k), (t_1, \dots, t_k))$ attaching
$k$ new vertices `Fin.natAdd n r` to targets `t r`. -/
def gluePoints (κ : Fin n → Fin n) (t : Fin k → Fin n) : Fin (n + k) → Fin (n + k) :=
  Fin.addCases (fun j ↦ Fin.castAdd k (κ j)) (fun r ↦ Fin.castAdd k (t r))
theorem gluePoints_def (κ : Fin n → Fin n) (t : Fin k → Fin n) :
    gluePoints κ t =
      Fin.addCases (fun j ↦ Fin.castAdd k (κ j)) (fun r ↦ Fin.castAdd k (t r)) := by rfl
@[simp, grind =] theorem gluePoints_castAdd (κ : Fin n → Fin n) (t : Fin k → Fin n) (j : Fin n) :
    gluePoints κ t (Fin.castAdd k j) = Fin.castAdd k (κ j) := Fin.addCases_left j
@[simp, grind =] theorem gluePoints_natAdd (κ : Fin n → Fin n) (t : Fin k → Fin n) (r : Fin k) :
    gluePoints κ t (Fin.natAdd n r) = Fin.castAdd k (t r) := Fin.addCases_right r

@[simp] theorem iterate_gluePoints_castAdd (κ : Fin n → Fin n) (t : Fin k → Fin n) :
    ∀ (m : ℕ) (j : Fin n), (gluePoints κ t)^[m] (Fin.castAdd k j) = Fin.castAdd k (κ^[m] j)
  | 0, _ => rfl
  | m + 1, j => by
    rw [Function.iterate_succ_apply, gluePoints_castAdd, iterate_gluePoints_castAdd κ t m (κ j),
      Function.iterate_succ_apply]

/-- Specializing `gluePoints` to $k = 1$ recovers `gluePoint`. -/
theorem gluePoints_one_eq_gluePoint (κ : Fin n → Fin n) (t : Fin n) :
    gluePoints κ (fun _ : Fin 1 ↦ t) = gluePoint κ t := by
  funext x; refine Fin.lastCases ?_ (fun j ↦ ?_) x
  · rw [gluePoint_last, show Fin.last n = Fin.natAdd n (0 : Fin 1) by ext; simp,
      gluePoints_natAdd]; rfl
  · rw [gluePoint_castSucc]; exact gluePoints_castAdd κ (fun _ : Fin 1 ↦ t) j

/-- Multi-point gluing preserves the loop-with-branches property. -/
theorem isLoopWithBranches_gluePoints_iff (κ : Fin n → Fin n) (t : Fin k → Fin n) :
    IsLoopWithBranches (gluePoints κ t) ↔ IsLoopWithBranches κ := by
  refine ⟨fun h i j ↦ ?_, fun h x y ↦ ?_⟩
  · obtain ⟨m, r, hmr⟩ := h (Fin.castAdd k i) (Fin.castAdd k j)
    rw [iterate_gluePoints_castAdd, iterate_gluePoints_castAdd, Fin.castAdd_inj] at hmr
    exact ⟨m, r, hmr⟩
  · cases n with
    | zero => refine Fin.addCases (fun i ↦ Fin.elim0 i) (fun r ↦ Fin.elim0 (t r)) x
    | succ n' =>
      have hcast : ∀ i : Fin (n' + 1),
          SameComponent (gluePoints κ t) (Fin.castAdd k i) (Fin.castAdd k 0) := fun i ↦
        let ⟨m, r, hmr⟩ := h i 0
        ⟨m, r, by rw [iterate_gluePoints_castAdd, iterate_gluePoints_castAdd, hmr]⟩
      have hnat : ∀ r : Fin k,
          SameComponent (gluePoints κ t) (Fin.natAdd (n' + 1) r) (Fin.castAdd k 0) := fun r ↦
        SameComponent.trans ⟨1, 0, by simp⟩ (hcast (t r))
      exact (Fin.addCases hcast hnat x : SameComponent _ x _).trans
        (Fin.addCases hcast hnat y : SameComponent _ y _).symm

/-- Periodic vertices of `gluePoints κ t` are the embedded periodic vertices of `κ`. -/
theorem periodicSet_gluePoints (κ : Fin n → Fin n) (t : Fin k → Fin n) :
    periodicSet (gluePoints κ t) = (periodicSet κ).image (Fin.castAdd k) := by
  ext x; refine Fin.addCases (fun i ↦ by simp [isPeriodic_iff, Fin.castAdd_inj]) (fun r ↦ ?_) x
  simp only [mem_periodicSet_iff, Finset.mem_image,
    show ∀ i : Fin n, Fin.castAdd k i ≠ Fin.natAdd n r from fun i h ↦ by
      have := congrArg Fin.val h; simp at this; omega,
    and_false, exists_false, iff_false]
  rintro ⟨m, hm0, hm⟩
  rw [← Nat.sub_add_cancel hm0, Function.iterate_succ_apply, gluePoints_natAdd,
    iterate_gluePoints_castAdd] at hm
  have := congrArg Fin.val hm; simp at this; omega

/-- Leaves of `gluePoints κ t`: removes glued targets `t r` from `leaves κ` and adds all $k$ new
vertices `Fin.natAdd n r`. -/
theorem leaves_gluePoints (κ : Fin n → Fin n) (t : Fin k → Fin n) :
    leaves (gluePoints κ t) =
      ((leaves κ \ Finset.univ.image t).image (Fin.castAdd k)) ∪
        Finset.univ.image (Fin.natAdd n) := by
  ext x; refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) x
  · have hnot : Fin.castAdd k i ∉ Finset.univ.image (Fin.natAdd n) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro r h; have := congrArg Fin.val h; simp at this; omega
    simp only [mem_leaves_iff, Finset.mem_union, hnot, or_false, Finset.mem_image,
      Fin.castAdd_inj, exists_eq_right, Finset.mem_sdiff, Finset.mem_univ, true_and, not_exists]
    refine ⟨fun h ↦ ⟨fun j hji ↦ h (Fin.castAdd k j) (by simp [hji]),
      fun r htr ↦ h (Fin.natAdd n r) (by simp [htr])⟩, fun ⟨hi, ht⟩ y ↦ ?_⟩
    refine Fin.addCases (fun j ↦ ?_) (fun r ↦ ?_) y <;> simp [hi, ht]
  · simp only [mem_leaves_iff, Finset.mem_union, Finset.mem_image_of_mem _ (Finset.mem_univ r),
      or_true, iff_true]
    intro y; refine Fin.addCases (fun j ↦ ?_) (fun s ↦ ?_) y <;> intro h <;>
      (have := congrArg Fin.val h; simp at this; omega)

/-- Gluing an isolated vertex to $t$ preserves the loop-with-branches property. -/
theorem isLoopWithBranches_gluePoint_iff (κ : Fin n → Fin n) (t : Fin n) :
    IsLoopWithBranches (gluePoint κ t) ↔ IsLoopWithBranches κ := by
  rw [← gluePoints_one_eq_gluePoint, isLoopWithBranches_gluePoints_iff]
theorem isLoopWithBranches_gluePoint {κ : Fin n → Fin n} (h : IsLoopWithBranches κ) (t : Fin n) :
    IsLoopWithBranches (gluePoint κ t) := (isLoopWithBranches_gluePoint_iff κ t).mpr h

/-- The periodic set of `gluePoint κ t` is the embedded periodic set of `κ`. -/
theorem periodicSet_gluePoint (κ : Fin n → Fin n) (t : Fin n) :
    periodicSet (gluePoint κ t) = (periodicSet κ).image Fin.castSucc := by
  rw [← gluePoints_one_eq_gluePoint, periodicSet_gluePoints]; rfl
theorem not_isPeriodic_gluePoint_last (κ : Fin n → Fin n) (t : Fin n) :
    ¬ IsPeriodic (gluePoint κ t) (Fin.last n) := by
  rw [← mem_periodicSet_iff, periodicSet_gluePoint]; simp [Fin.castSucc_ne_last]
@[simp] theorem isPeriodic_gluePoint_castSucc_iff (κ : Fin n → Fin n) (t i : Fin n) :
    IsPeriodic (gluePoint κ t) i.castSucc ↔ IsPeriodic κ i := by
  simp only [isPeriodic_iff, iterate_gluePoint_castSucc, Fin.castSucc_inj]

/-- Leaves of `gluePoint κ t`: replaces $t$ by the new leaf `Fin.last n`. -/
theorem leaves_gluePoint (κ : Fin n → Fin n) (t : Fin n) :
    leaves (gluePoint κ t) = insert (Fin.last n) (((leaves κ).erase t).image Fin.castSucc) := by
  ext x; refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · simp only [mem_leaves_iff, Finset.mem_insert_self, iff_true]
    intro y; refine Fin.lastCases ?_ (fun j ↦ ?_) y <;> simp [Fin.castSucc_ne_last]
  · simp only [mem_leaves_iff, Finset.mem_insert, Fin.castSucc_ne_last, false_or,
      Finset.mem_image, Finset.mem_erase, Fin.castSucc_inj, exists_eq_right]
    refine ⟨fun h ↦ ⟨fun hit ↦ h (Fin.last n) (by simp [hit]),
      fun j hji ↦ h j.castSucc (by simp [hji])⟩, fun ⟨hit, hi⟩ y ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) y <;> simp [Ne.symm hit, hi]

/-- Concrete single-point gluing verification on the 9-vertex loop-with-branches graph
$\kappa = ![1, 2, 3, 0, 0, 0, 7, 1, 3]$ (4-cycle $\{0, 1, 2, 3\}$ with leaves $\{4, 5, 6, 8\}$),
comparing gluings at leaf $8$ and at leaf $4$. -/
theorem example576_gluing :
    let κ : Fin 9 → Fin 9 := ![1, 2, 3, 0, 0, 0, 7, 1, 3]
    IsLoopWithBranches κ ∧ periodicSet κ = {0, 1, 2, 3} ∧ leaves κ = {4, 5, 6, 8} ∧
      IsLoopWithBranches (gluePoint κ 8) ∧ leaves (gluePoint κ 8) = {4, 5, 6, 9} ∧
      IsLoopWithBranches (gluePoint κ 4) ∧ leaves (gluePoint κ 4) = {5, 6, 8, 9} := by
  intro κ
  have hreach : ∀ i : Fin 9, SameComponent κ i 0 := fun i ↦ by
    fin_cases i <;> first
      | exact ⟨0, 0, rfl⟩ | exact ⟨1, 0, rfl⟩ | exact ⟨2, 0, rfl⟩
      | exact ⟨3, 0, rfl⟩ | exact ⟨4, 0, rfl⟩ | exact ⟨5, 0, rfl⟩
  have hloop : IsLoopWithBranches κ := fun i j ↦ (hreach i).trans (hreach j).symm
  have hp : ∀ i : Fin 9, i ∈ ({0, 1, 2, 3} : Finset (Fin 9)) → IsPeriodic κ i := fun i hi ↦
    ⟨4, by decide, by fin_cases i <;> first | rfl | (simp at hi)⟩
  have hper : periodicSet κ = {0, 1, 2, 3} := by
    ext i; rw [mem_periodicSet_iff]; refine ⟨fun hi ↦ ?_, hp i⟩; by_contra hni
    fin_cases i <;> first
      | exact hni (by decide)
      | exact (by decide : _ ≠ (3 : Fin 9)) (hi.iterate_injective_on (hp 3 (by decide)) 2 rfl)
      | exact (by decide : _ ≠ (0 : Fin 9)) (hi.iterate_injective_on (hp 0 (by decide)) 2 rfl)
      | exact (by decide : _ ≠ (2 : Fin 9)) (hi.iterate_injective_on (hp 2 (by decide)) 2 rfl)
  have hleaves : leaves κ = {4, 5, 6, 8} := by decide
  refine ⟨hloop, hper, hleaves, isLoopWithBranches_gluePoint hloop 8, ?_,
    isLoopWithBranches_gluePoint hloop 4, ?_⟩
  · rw [leaves_gluePoint, hleaves]; decide
  · rw [leaves_gluePoint, hleaves]; decide

end GluingFin

end PeriodicFinsetAndGluing

/-! ### Section 4: Classification of Three-Variable Choice Graphs up to $S_3$-Conjugacy -/

section AgvThreeVariableClassification

/-- Canonical 3-vertex choice map 1 (`![0, 1, 2]`): three fixed points. -/
def agvMap1 : Fin 3 → Fin 3 := ![0, 1, 2]
/-- Canonical 3-vertex choice map 2 (`![2, 1, 2]`): $1 \to 3$, with $2, 3$ fixed. -/
def agvMap2 : Fin 3 → Fin 3 := ![2, 1, 2]
/-- Canonical 3-vertex choice map 3 (`![1, 1, 1]`): $1 \to 2 \leftarrow 3$, with $2$ fixed. -/
def agvMap3 : Fin 3 → Fin 3 := ![1, 1, 1]
/-- Canonical 3-vertex choice map 4 (`![2, 1, 0]`): 2-cycle $1 \leftrightarrow 3$, $2$ fixed. -/
def agvMap4 : Fin 3 → Fin 3 := ![2, 1, 0]
/-- Canonical 3-vertex choice map 5 (`![2, 1, 1]`): 3-chain $1 \to 3 \to 2$, with $2$ fixed. -/
def agvMap5 : Fin 3 → Fin 3 := ![2, 1, 1]
/-- Canonical 3-vertex choice map 6 (`![1, 2, 1]`): branch $1 \to 2 \leftrightarrow 3$. -/
def agvMap6 : Fin 3 → Fin 3 := ![1, 2, 1]
/-- Canonical 3-vertex choice map 7 (`![1, 2, 0]`): 3-cycle $1 \to 2 \to 3 \to 1$. -/
def agvMap7 : Fin 3 → Fin 3 := ![1, 2, 0]

theorem agvMap1_def : agvMap1 = ![0, 1, 2] := by rfl
theorem agvMap2_def : agvMap2 = ![2, 1, 2] := by rfl
theorem agvMap3_def : agvMap3 = ![1, 1, 1] := by rfl
theorem agvMap4_def : agvMap4 = ![2, 1, 0] := by rfl
theorem agvMap5_def : agvMap5 = ![2, 1, 1] := by rfl
theorem agvMap6_def : agvMap6 = ![1, 2, 1] := by rfl
theorem agvMap7_def : agvMap7 = ![1, 2, 0] := by rfl

/-- Indexed family of the seven canonical 3-vertex choice maps `agvMap1`--`agvMap7`. -/
def agvCanonicalMaps : Fin 7 → Fin 3 → Fin 3 :=
  ![agvMap1, agvMap2, agvMap3, agvMap4, agvMap5, agvMap6, agvMap7]
theorem agvCanonicalMaps_def :
    agvCanonicalMaps = ![agvMap1, agvMap2, agvMap3, agvMap4, agvMap5, agvMap6, agvMap7] := by rfl

/-- Exhaustive 3-variable choice-graph classification: every map $\kappa : \mathrm{Fin}\,3 \to
\mathrm{Fin}\,3$ is $S_3$-conjugate to one of `agvMap1`--`agvMap7`. -/
theorem agv_classification_fin3 (κ : Fin 3 → Fin 3) :
    SameGraphType κ agvMap1 ∨ SameGraphType κ agvMap2 ∨ SameGraphType κ agvMap3 ∨
      SameGraphType κ agvMap4 ∨ SameGraphType κ agvMap5 ∨ SameGraphType κ agvMap6 ∨
      SameGraphType κ agvMap7 := by revert κ; decide

/-- Pairwise non-conjugacy of the seven canonical 3-vertex choice maps `agvMap1`--`agvMap7`. -/
theorem agv_pairwise_not_sameGraphType :
    Pairwise fun r s : Fin 7 ↦ ¬ SameGraphType (agvCanonicalMaps r) (agvCanonicalMaps s) := by
  intro r s hrs; revert hrs; revert s; revert r; decide

/-- Existence and uniqueness of the canonical 3-vertex graph type representative for every
$\kappa : \mathrm{Fin}\,3 \to \mathrm{Fin}\,3$. -/
theorem existsUnique_agvCanonicalMap (κ : Fin 3 → Fin 3) :
    ∃! r : Fin 7, SameGraphType κ (agvCanonicalMaps r) := by
  have hex : ∃ r : Fin 7, SameGraphType κ (agvCanonicalMaps r) := by
    rcases agv_classification_fin3 κ with h | h | h | h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩, ⟨5, h⟩, ⟨6, h⟩]
  obtain ⟨r, hr⟩ := hex
  exact ⟨r, hr, fun s hs ↦ by
    by_contra hne; exact agv_pairwise_not_sameGraphType (Ne.symm hne) (hr.symm.trans hs)⟩

end AgvThreeVariableClassification

end Papers.arxiv_2405_17091
